import { readdirSync, readFileSync } from "node:fs";
import path from "node:path";

/**
 * Build-time index of Lean declarations by full name, so a statement or result
 * page can show the declaration it binds to and link to its line on GitHub.
 * A textual scan: it tracks `namespace X` / `end X` and reads declaration
 * headers. It only locates source text; Lean and Comparator remain the
 * authority on what the declaration means.
 */

export type LeanLocation = {
  name: string;
  /** Path relative to the repository root. */
  file: string;
  /** 1-based line of the declaration keyword. */
  line: number;
  /** Official pinned source URL for declarations outside this repository. */
  sourceUrl?: string;
  /** Preceding doc comment (if any) and the declaration block. */
  snippet: string;
};

const DECLARATION =
  /^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|private|protected|partial|unsafe)\s+)*(?:def|abbrev|theorem|lemma|structure|inductive|class|opaque|axiom|instance)\s+([^\s(:{[]+)/;

const repositoryRoot = path.resolve(process.cwd(), "../..");

function leanFiles(directory: string): string[] {
  return readdirSync(directory, { withFileTypes: true })
    .flatMap((entry) => {
      const full = path.join(directory, entry.name);
      if (entry.isDirectory()) return leanFiles(full);
      return entry.name.endsWith(".lean") ? [full] : [];
    })
    .sort();
}

/** Lines of the declaration, up to the next line at its indentation or less. */
function blockFrom(lines: string[], start: number) {
  const indentation = lines[start].length - lines[start].trimStart().length;
  let end = start + 1;
  while (end < lines.length) {
    const line = lines[end];
    if (line.trim() && line.length - line.trimStart().length <= indentation) break;
    end += 1;
  }
  while (end > start + 1 && !lines[end - 1].trim()) end -= 1;
  return lines.slice(start, end);
}

/** The `/-- … -/` doc comment that ends directly above line `start`, if any. */
function docCommentAbove(lines: string[], start: number) {
  let end = start - 1;
  while (end >= 0 && lines[end].trimStart().startsWith("@[")) end -= 1;
  if (end < 0 || !lines[end].trimEnd().endsWith("-/")) return [];
  let begin = end;
  while (begin >= 0 && !lines[begin].trimStart().startsWith("/--")) {
    if (begin < end && lines[begin].includes("-/")) return [];
    begin -= 1;
  }
  return begin >= 0 ? lines.slice(begin, start) : [];
}

/** Locate directly declared fields of a `structure … where` (or class).
 * These are source locations for the generated projections, not an elaborated
 * inventory: inherited projections and anonymous instance fields are omitted.
 */
function structureFieldLocations(relativeFile: string, lines: string[], start: number, name: string): LeanLocation[] {
  const block = blockFrom(lines, start);
  const found: LeanLocation[] = [];
  let body = false;
  let fieldIndentation: number | undefined;
  let inBlockComment = 0;
  block.forEach((line, offset) => {
    const opens = (line.match(/\/-/g) ?? []).length;
    const closes = (line.match(/-\//g) ?? []).length;
    const wasInComment = inBlockComment > 0;
    inBlockComment = Math.max(0, inBlockComment + opens - closes);
    if (wasInComment || opens > 0) return;
    const header = line.trimStart();
    if (!body) {
      if (/\bwhere\b/.test(header)) body = true;
      return;
    }
    if (!header || header.startsWith("--") || header.startsWith("@[")) return;
    const indentation = line.length - header.length;
    fieldIndentation ??= indentation;
    if (indentation !== fieldIndentation) return;
    const field = /^([^\s(:{[]+)\s*:(?!:)/.exec(header);
    if (!field) return;
    const index = start + offset;
    found.push({
      name: `${name}.${field[1]}`,
      file: relativeFile,
      line: index + 1,
      snippet: [...docCommentAbove(lines, index), ...blockFrom(lines, index)].join("\n"),
    });
  });
  return found;
}

export function indexLeanSource(relativeFile: string, text: string): LeanLocation[] {
  const lines = text.split("\n");
  const namespaces: string[] = [];
  const found: LeanLocation[] = [];
  let inBlockComment = 0;
  lines.forEach((line, index) => {
    // Skip `/- … -/` comment bodies (nested), which may contain example syntax.
    const opens = (line.match(/\/-/g) ?? []).length;
    const closes = (line.match(/-\//g) ?? []).length;
    const wasInComment = inBlockComment > 0;
    inBlockComment = Math.max(0, inBlockComment + opens - closes);
    if (wasInComment) return;

    const header = line.trimStart();
    const namespace = /^namespace\s+(\S+)/.exec(header);
    if (namespace) {
      namespaces.push(namespace[1]);
      return;
    }
    const end = /^end\s+(\S+)/.exec(header);
    if (end && namespaces.at(-1) === end[1]) {
      namespaces.pop();
      return;
    }
    const declaration = DECLARATION.exec(header);
    if (!declaration) return;
    const local = declaration[1];
    const name = local.startsWith("_root_.")
      ? local.slice("_root_.".length)
      : [...namespaces, local].join(".");
    found.push({
      name,
      file: relativeFile,
      line: index + 1,
      snippet: [...docCommentAbove(lines, index), ...blockFrom(lines, index)].join("\n"),
    });
    if (/\b(?:structure|class)\s/.test(declaration[0])) {
      found.push(...structureFieldLocations(relativeFile, lines, index, name));
    }
  });
  return found;
}

/** Source-location metadata only, not proof certification. Declarations and
 * lines were inspected in this exact installed Lean release (Init/WF.lean:60
 * and Init/Prelude.lean:839) and, for the one Mathlib class a statement names,
 * in the Mathlib revision of lake-manifest.json.
 * An uninspected toolchain gets no guessed location. No library fetch is needed.
 */
export function pinnedCoreLocations(toolchain: string): LeanLocation[] {
  if (toolchain.trim() !== "leanprover/lean4:v4.35.0") return [];
  return [{
    name: "WellFounded",
    file: "src/Init/WF.lean",
    line: 60,
    sourceUrl: "https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/WF.lean#L60",
    snippet: "Lean core accessibility predicate; see the pinned official declaration.",
  }, {
    name: "Nonempty",
    file: "src/Init/Prelude.lean",
    line: 839,
    sourceUrl: "https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Prelude.lean#L839",
    snippet: "Lean core carrier inhabitation typeclass; see the pinned official declaration.",
  }, {
    // Mathlib at the revision in lake-manifest.json for this toolchain.
    name: "MeasurableSingletonClass",
    file: "Mathlib/MeasureTheory/MeasurableSpace/Defs.lean",
    line: 240,
    sourceUrl: "https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/MeasurableSpace/Defs.lean#L240",
    snippet: "Mathlib typeclass: every singleton of the space is measurable; see the pinned declaration.",
  }];
}

let cached: Map<string, LeanLocation> | null = null;

export function leanIndex(root = repositoryRoot): Map<string, LeanLocation> {
  if (cached && root === repositoryRoot) return cached;
  const index = new Map<string, LeanLocation>();
  for (const file of leanFiles(path.join(root, "TruthCore"))) {
    const relative = path.relative(root, file);
    for (const location of indexLeanSource(relative, readFileSync(file, "utf8"))) {
      if (!index.has(location.name)) index.set(location.name, location);
    }
  }
  for (const location of pinnedCoreLocations(readFileSync(path.join(root, "lean-toolchain"), "utf8"))) {
    if (!index.has(location.name)) index.set(location.name, location);
  }
  if (root === repositoryRoot) cached = index;
  return index;
}

/** The theorem `theorem` as stated in a module (e.g. the frozen Challenge). */
export function theoremInModule(module: string, theorem: string, root = repositoryRoot): LeanLocation | undefined {
  const relative = `${module.split(".").join("/")}.lean`;
  let text: string;
  try {
    text = readFileSync(path.join(root, relative), "utf8");
  } catch {
    return undefined;
  }
  const locations = indexLeanSource(relative, text);
  const local = theorem.split(".").at(-1);
  return locations.find((location) => location.name === theorem) ?? locations.find((location) => location.name.split(".").at(-1) === local);
}

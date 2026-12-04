/**
 * Static-export size control for GitHub Pages (#2364).
 *
 *   bun scripts/export-size.ts prune    remove export files no client ever requests
 *   bun scripts/export-size.ts budget   report the size of out/ and fail above the budget
 *
 * GitHub Pages refuses an artifact above 1 GB, and the deploy failed silently
 * for days once the export crossed it. `budget` prints the largest route
 * families and pages so a regression is visible in the pull request that causes
 * it. Pages measures the uploaded artifact, a tar of out/ that upload-artifact
 * deflates, so the budget applies to the gzip-compressed size of each file
 * (an estimate of that artifact within a few percent); the raw size is printed
 * beside it. The budget defaults to 800 MB and can be overridden with
 * EXPLORER_EXPORT_BUDGET_MB.
 */
import { readdirSync, readFileSync, rmSync, statSync } from "node:fs";
import path from "node:path";
import { gzipSync } from "node:zlib";

const root = path.resolve(process.env.EXPLORER_EXPORT_DIR ?? "out");
const MB = 1024 * 1024;

type FileEntry = { relative: string; size: number; compressed?: number };

function walk(directory: string, files: FileEntry[] = []): FileEntry[] {
  for (const entry of readdirSync(directory, { withFileTypes: true })) {
    const full = path.join(directory, entry.name);
    if (entry.isDirectory()) walk(full, files);
    else if (entry.isFile()) files.push({ relative: path.relative(root, full), size: statSync(full).size });
  }
  return files;
}

/**
 * Next writes `__next.*.txt` flight files beside every exported page: the
 * whole-page `_full` payload for its server-side segment cache, the route
 * `_tree`, and one file per segment for client prefetches. In `output: "export"`
 * the client router fetches `index.txt` for a navigation and reads the
 * `__next.*` files only to prefetch; explorer links do not prefetch
 * (`@/components/link`), so each of them is an unrequested copy of the page's
 * payload. `index.txt` stays.
 */
function isUnrequestedExportFile(relative: string) {
  const name = path.basename(relative);
  return name.startsWith("__next.") && name.endsWith(".txt");
}

function prune() {
  let removed = 0;
  let bytes = 0;
  for (const file of walk(root)) {
    if (!isUnrequestedExportFile(file.relative)) continue;
    rmSync(path.join(root, file.relative));
    removed += 1;
    bytes += file.size;
  }
  console.log(`Pruned ${removed} unrequested export files (${(bytes / MB).toFixed(1)} MB).`);
}

/** The route family a file belongs to: its first path segment, or the file itself at the top level. */
function routeFamily(relative: string) {
  const [first, ...rest] = relative.split(/[\\/]/);
  return rest.length ? `/${first}` : first;
}

/** The page a file belongs to: its directory (pages export as `<route>/index.html` plus flight files). */
function pageOf(relative: string) {
  const directory = path.dirname(relative);
  return directory === "." ? "/" : `/${directory}/`;
}

function top<T>(map: Map<string, T>, size: (value: T) => number, count: number) {
  return [...map.entries()].sort((left, right) => size(right[1]) - size(left[1])).slice(0, count);
}

function budget() {
  const limitMb = Number(process.env.EXPLORER_EXPORT_BUDGET_MB ?? 800);
  const files = walk(root);
  for (const file of files) file.compressed = gzipSync(readFileSync(path.join(root, file.relative)), { level: 6 }).length;
  const raw = files.reduce((sum, file) => sum + file.size, 0);
  const total = files.reduce((sum, file) => sum + file.compressed!, 0);
  const families = new Map<string, { bytes: number; raw: number; pages: Set<string> }>();
  const pages = new Map<string, number>();
  const kinds = new Map<string, number>();
  for (const file of files) {
    const family = families.get(routeFamily(file.relative)) ?? { bytes: 0, raw: 0, pages: new Set<string>() };
    family.bytes += file.compressed!;
    family.raw += file.size;
    if (file.relative.endsWith("index.html")) family.pages.add(pageOf(file.relative));
    families.set(routeFamily(file.relative), family);
    if (!file.relative.startsWith("_next/")) pages.set(pageOf(file.relative), (pages.get(pageOf(file.relative)) ?? 0) + file.compressed!);
    const kind = path.extname(file.relative) || path.basename(file.relative);
    kinds.set(kind, (kinds.get(kind) ?? 0) + file.compressed!);
  }
  const lines = [
    `Static export: ${(total / MB).toFixed(1)} MB compressed (${(raw / MB).toFixed(1)} MB raw) in ${files.length} files.`,
    `Budget: ${limitMb} MB compressed; GitHub Pages refuses an artifact above 1 GB.`,
    "",
    "Route families (compressed, raw):",
    ...top(families, (value) => value.bytes, 20).map(
      ([name, value]) =>
        `  ${(value.bytes / MB).toFixed(1).padStart(8)} MB ${(value.raw / MB).toFixed(1).padStart(9)} MB  ${String(value.pages.size).padStart(6)} pages  ${name}`,
    ),
    "",
    "File types (compressed):",
    ...top(kinds, (value) => value, 8).map(([name, bytes]) => `  ${(bytes / MB).toFixed(1).padStart(8)} MB  ${name}`),
    "",
    "Largest pages (compressed; HTML and flight files together):",
    ...top(pages, (value) => value, 15).map(([name, bytes]) => `  ${(bytes / 1024).toFixed(0).padStart(8)} KB  ${name}`),
  ];
  console.log(lines.join("\n"));
  if (total > limitMb * MB) {
    console.error(`\nThe static export is ${(total / MB).toFixed(1)} MB, compressed, above the ${limitMb} MB budget. Trim what the largest routes ship per page.`);
    process.exit(1);
  }
}

const command = process.argv[2];
if (command === "prune") prune();
else if (command === "budget") budget();
else {
  console.error("usage: bun scripts/export-size.ts prune|budget (run from apps/corpus-explorer)");
  process.exit(2);
}

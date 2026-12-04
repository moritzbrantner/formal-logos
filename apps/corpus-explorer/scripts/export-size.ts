/**
 * Static-export size control for GitHub Pages (#2364).
 *
 *   bun scripts/export-size.ts prune    remove export files no client ever requests
 *   bun scripts/export-size.ts budget   report the size of out/ and fail above the budget
 *
 * GitHub Pages refuses an artifact above 1 GB, and the deploy failed silently
 * for days once the export crossed it. `budget` prints the largest route
 * families and pages so a regression is visible in the pull request that causes
 * it. Two limits apply, and the budget enforces both:
 *
 * - the uploaded artifact, a tar of out/ that upload-artifact deflates. Above
 *   1 GB the deploy failed intermittently (2.23 GB succeeded once, 2.235 GB
 *   failed 20 minutes later), so the compressed size, estimated as gzip of each
 *   file (within a few percent of the artifact), must stay at or under
 *   EXPLORER_EXPORT_BUDGET_MB (default 800);
 * - the uncompressed site, which the deploy error bounds at 10 GB. The raw size
 *   must stay at or under EXPLORER_EXPORT_RAW_BUDGET_MB (default 6144). Above
 *   GitHub's documented 1 GB published-site guideline it prints a warning.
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
  const rawLimitMb = Number(process.env.EXPLORER_EXPORT_RAW_BUDGET_MB ?? 6144);
  const guidelineMb = 1024;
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
    `Static export: ${(raw / MB).toFixed(1)} MB raw (uncompressed site), ${(total / MB).toFixed(1)} MB compressed (uploaded artifact), ${files.length} files.`,
    `Budgets: ${limitMb} MB compressed (Pages deploys fail intermittently above a 1 GB artifact); ${rawLimitMb} MB raw (Pages rejects a site above 10 GB).`,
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
  if (raw > guidelineMb * MB) {
    console.log(`\nWARNING: the uncompressed site is ${(raw / MB).toFixed(1)} MB, above GitHub's documented 1 GB guideline for a published Pages site.`);
  }
  const failures = [
    total > limitMb * MB ? `the compressed artifact is ${(total / MB).toFixed(1)} MB, above the ${limitMb} MB budget` : null,
    raw > rawLimitMb * MB ? `the uncompressed site is ${(raw / MB).toFixed(1)} MB, above the ${rawLimitMb} MB budget` : null,
  ].filter(Boolean);
  if (failures.length) {
    console.error(`\nOver budget: ${failures.join("; ")}. Trim what the largest routes ship per page.`);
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

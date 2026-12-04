import { afterAll, beforeAll, expect, test } from "bun:test";
import path from "node:path";
import { chromium, type Browser } from "playwright";

import { findDefinition, getCorpus, resultsForArgument } from "../src/lib/corpus";
import { termIndex } from "../src/lib/terms";
import { expectCount, expectCountAbove } from "./browser-waits";

let browser: Browser;
let server: ReturnType<typeof Bun.serve>;
const root = path.resolve(import.meta.dir, "../out");
const basePath = process.env.TEST_BASE_PATH ?? "";
const corpus = getCorpus();

beforeAll(async () => {
  server = Bun.serve({
    port: 0,
    async fetch(request) {
      const requested = decodeURIComponent(new URL(request.url).pathname);
      const pathname = basePath && requested.startsWith(`${basePath}/`) ? requested.slice(basePath.length) : requested;
      const relative = pathname.endsWith("/") ? `${pathname}index.html` : pathname;
      const file = path.resolve(root, `.${relative}`);
      if (!file.startsWith(`${root}${path.sep}`)) {
        return new Response("Not found", { status: 404 });
      }
      const artifact = Bun.file(file);
      return await artifact.exists() ? new Response(artifact) : new Response("Not found", { status: 404 });
    },
  });
  browser = await chromium.launch({ headless: true });
}, 30000);

afterAll(async () => {
  await browser?.close();
  server?.stop();
});

const url = (pathname: string) => new URL(`${basePath}${pathname}`, server.url).toString();

test("definitions: the index loads its entries on demand, filters by basis and searches", async () => {
  const page = await browser.newPage();
  const errors: string[] = [];
  page.on("pageerror", (error) => errors.push(error.message));
  await page.goto(url("/definitions/"));
  await page.getByRole("heading", { name: "Definitions", exact: true }).waitFor();
  const results = page.locator("[data-finder-results] li");
  // Only one page of rows is rendered, never all definitions at once.
  await expectCount(results, Math.min(60, corpus.definitions.length));
  await page.getByLabel("Basis").selectOption("stipulative");
  const stipulative = corpus.definitions.filter((definition) => definition.basis === "stipulative").length;
  await page.getByText(`${stipulative} of ${corpus.definitions.length} entries`, { exact: true }).waitFor();
  const target = corpus.definitions.find((definition) => definition.basis === "stipulative" && definition.term.length > 6)!;
  await page.getByLabel("Find a definition").fill(target.id);
  await expectCount(results, 1);
  await results.getByRole("link").click();
  await page.waitForURL((value) => value.pathname === `${basePath}/definitions/${target.id}/`);
  await page.getByRole("heading", { name: target.term, exact: true }).waitFor();
  expect(errors).toEqual([]);
  await page.close();
}, 60000);

test("disambiguation: senses with labels, uuids, Lean links, retired reasons, bridges and allowlist", async () => {
  const index = termIndex(corpus);
  const disambiguation = corpus.disambiguations.find((entry) =>
    entry.senses?.some((sense) => sense.retired) && entry.senses.some((sense) => sense.lean_declaration && !sense.retired),
  )!;
  const page = await browser.newPage();
  const errors: string[] = [];
  page.on("pageerror", (error) => errors.push(error.message));
  await page.goto(url(`/disambiguations/${disambiguation.id}/`));
  await page.getByRole("heading", { name: disambiguation.label ?? disambiguation.term, exact: true }).waitFor();
  for (const sense of disambiguation.senses ?? []) {
    const item = page.locator(`li[id="${sense.id}"]`);
    await expectCount(item.getByRole("heading", { name: sense.label, exact: true }), 1);
    await expectCount(item.getByText(sense.id, { exact: true }), 1);
    await expectCount(item.locator(`a[href="${basePath}/definitions/${sense.definition_id}/"]`), findDefinition(corpus, sense.definition_id) ? 1 : 0);
    if (sense.retired) await expectCount(item.locator("[data-retired-reason]"), 1);
  }
  await expectCountAbove(page.locator('a[href*="github.com"][href*="/TruthCore/"]'), 0);
  await page.getByRole("heading", { name: "Declared bridges", exact: true }).waitFor();
  await page.getByRole("heading", { name: "Legacy allowlist", exact: true }).waitFor();
  // Long TERM_n labels and uuids wrap on a phone instead of widening the page.
  await page.setViewportSize({ width: 390, height: 844 });
  expect(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth + 1)).toBe(true);
  await page.setViewportSize({ width: 1280, height: 900 });

  // A term with legacy allowlist entries lists them.
  const [term, entries] = [...index.allowlist.entries()][0];
  const allowlisted = corpus.disambiguations.find((entry) => entry.term_label === term && entry.senses?.some((sense) => entries[0].senseIds.includes(sense.id)))!;
  await page.goto(url(`/disambiguations/${allowlisted.id}/`));
  const allowlist = page.locator("section", { has: page.getByRole("heading", { name: "Legacy allowlist", exact: true }) });
  await expectCountAbove(allowlist.locator("li"), 0);

  // Statements and results link their disambiguations' own pages.
  const argument = corpus.arguments.find((entry) => entry.disambiguation_ids?.length && resultsForArgument(corpus, entry.id).length)!;
  await page.goto(url(`/results/${resultsForArgument(corpus, argument.id)[0].id}/`));
  await expectCountAbove(page.locator(`a[href="${basePath}/disambiguations/${argument.disambiguation_ids![0]}/"]`), 0);
  expect(errors).toEqual([]);
  await page.close();
}, 60000);

test("lexicon: search by lemma, filter by class, entry pages with forms and linked definitions", async () => {
  const lexicon = termIndex(corpus).lexicon;
  const entry = lexicon.find((candidate) => candidate.definition_ids?.length && candidate.forms?.length) ?? lexicon.find((candidate) => candidate.definition_ids?.length)!;
  const page = await browser.newPage();
  const errors: string[] = [];
  page.on("pageerror", (error) => errors.push(error.message));
  await page.goto(url("/"));
  await page.locator("summary", { hasText: "Reference" }).click();
  await page.getByRole("link", { name: "Lexicon", exact: true }).click();
  await page.waitForURL((value) => value.pathname === `${basePath}/lexicon/`);
  await page.getByLabel("Class").selectOption(entry.class);
  await page.getByLabel("Find a word").fill(entry.lemma);
  const link = page.locator(`[data-finder-results] a[href="${basePath}/lexicon/${entry.id}/"]`);
  await expectCount(link, 1);
  await link.click();
  await page.getByRole("heading", { name: entry.lemma, exact: true }).waitFor();
  if (entry.forms?.length) await page.getByText(entry.forms.join(", "), { exact: true }).waitFor();
  await expectCount(page.locator(`a[href="${basePath}/definitions/${entry.definition_ids![0]}/"]`), 1);
  expect(errors).toEqual([]);
  await page.close();
}, 60000);

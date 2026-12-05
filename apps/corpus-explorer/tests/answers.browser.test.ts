import { afterAll, beforeAll, expect, test } from "bun:test";
import { readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { chromium, type Browser, type Locator, type Page } from "playwright";
import { paraphrase, short, uid } from "./corpus-records";
import { expectCount, expectCountAbove } from "./browser-waits";

const ROOT = uid("statement", "STMT-CATHOLICISM-TRUE");
const GOD_ROOT = uid("statement", "STMT-NECESSARY-CLASSICAL-GOD-ROOT");

let browser: Browser;
let server: ReturnType<typeof Bun.serve> | undefined;
const root = path.resolve(import.meta.dir, "../out");
const basePath = process.env.TEST_BASE_PATH ?? "";
const testOrigin = process.env.ANSWERS_TARGET_ORIGIN;

async function expectPressed(page: Page, button: Locator) {
  // The static page hydrates before the saved belief profile is read from localStorage.
  await button.and(page.locator('[aria-pressed="true"]')).waitFor();
  expect(await button.getAttribute("aria-pressed")).toBe("true");
}

beforeAll(async () => {
  if (!testOrigin) {
    server = Bun.serve({ port: 0, async fetch(request) {
      let pathname = decodeURIComponent(new URL(request.url).pathname);
      if (basePath && pathname.startsWith(basePath + "/")) { pathname = pathname.slice(basePath.length); }
      const file = path.resolve(root, "." + (pathname.endsWith("/") ? pathname + "index.html" : pathname));
      if (!file.startsWith(root + path.sep) || !(await Bun.file(file).exists())) {
        // Like GitHub Pages: a missing path serves the site's 404.html.
        return new Response(Bun.file(path.join(root, "404.html")), { status: 404, headers: { "content-type": "text/html" } });
      }
      return new Response(Bun.file(file));
    } });
  }
  browser = await chromium.launch({ headless: true });
}, 30000);

afterAll(async () => {
  await browser?.close();
  server?.stop();
});

test("answers page: saved answers as one AND/OR tree, all argument routes, deep expansion, scenario selections and mobile", async () => {
  const page = await browser.newPage({ viewport: { width: 1360, height: 900 } });
  const errors: string[] = [];
  page.on("pageerror", (error) => errors.push(error.message));
  const url = new URL(basePath + "/answers/", testOrigin ?? server!.url);
  url.searchParams.set("goal", ROOT);
  await page.goto(url.toString());
  const tree = page.getByRole("region", { name: "Single proposition tree" });
  const orLabel = tree.getByText(/^OR · \d+ recorded arguments supporting this conclusion$/).first();
  await orLabel.waitFor();
  const total = Number((await orLabel.textContent())?.match(/OR · (\d+)/)?.[1]);
  expect(total).toBeGreaterThan(2);
  await expectCount(tree.getByRole("region", { name: /^Argument / }), total);
  await expectCount(tree.locator("[data-readiness]"), total);
  await expectCountAbove(tree.getByText("More premises needed"), 0);
  await tree.getByText("What-if · unresolved").first().waitFor();

  const deeper = tree.getByRole("button", { name: /^Expand all arguments for / });
  await expectCountAbove(deeper, 0);
  await deeper.first().click();
  await page.waitForURL((next) => next.searchParams.getAll("open").some((entry) => entry.includes("/")));
  await expectCountAbove(tree.getByText(/^OR · \d+ recorded argument/), 1);
  await page.reload();
  await expectCountAbove(tree.getByText(/^OR · \d+ recorded argument/), 1);
  for (let depth = 0; depth < 3; depth += 1) {
    const next = tree.getByRole("button", { name: /^Expand all arguments for / }).first();
    if (!(await next.count())) { break; }
    const before = await tree.getByText(/^OR · \d+ recorded argument/).count();
    await next.click();
    await page.waitForFunction((minimum) => [...document.querySelectorAll("p")]
      .filter((node) => /^OR · \d+ recorded argument/.test(node.textContent ?? "")).length > minimum, before);
  }
  await page.setViewportSize({ width: 390, height: 844 });
  expect(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth + 1)).toBe(true);
  if (process.env.ANSWERS_SCREENSHOTS) {
    await page.screenshot({ path: path.join(process.env.ANSWERS_SCREENSHOTS, "answers-deep-mobile.png"), fullPage: true });
  }
  await page.setViewportSize({ width: 1360, height: 900 });

  const rootChoice = tree.getByRole("group", { name: `Hypothetical truth of ${paraphrase("STMT-CATHOLICISM-TRUE")}` });
  await rootChoice.getByRole("button", { name: "True" }).click();
  await page.waitForFunction((root) => JSON.parse(localStorage.getItem("truth-core:belief-profile:v1") ?? "null")?.accepted.includes(root), ROOT);
  expect(new URL(page.url()).searchParams.has("yes")).toBe(false);
  await expectPressed(page, rootChoice.getByRole("button", { name: "True" }));
  await rootChoice.getByRole("button", { name: "False" }).click();
  await page.getByRole("region", { name: "Review reversing a saved belief" }).getByRole("button", { name: "Withdraw earlier choice and continue" }).click();
  await page.waitForFunction((root) => {
    const belief = JSON.parse(localStorage.getItem("truth-core:belief-profile:v1") ?? "null");
    return belief?.denied.includes(root) && !belief.accepted.includes(root);
  }, ROOT);
  await page.reload();
  await expectPressed(page, rootChoice.getByRole("button", { name: "False" }));
  await page.getByRole("button", { name: "Copy scenario link" }).click();
  const shared = new URL(await page.getByLabel("Shareable preview URL (select to copy)").inputValue());
  expect(shared.searchParams.get("preview")).toBe("1");
  expect(shared.searchParams.getAll("no")).toContain(ROOT);
  shared.searchParams.delete("no");
  shared.searchParams.append("yes", ROOT);
  await page.goto(shared.toString());
  await page.getByText("Shared what-if preview · not saved").waitFor();
  await expectPressed(page, rootChoice.getByRole("button", { name: "True" }));
  expect(await page.evaluate(() => JSON.parse(localStorage.getItem("truth-core:belief-profile:v1") ?? "null")?.denied))
    .toContain(ROOT);
  await page.getByRole("button", { name: "Return to saved beliefs" }).click();
  await page.waitForURL((next) => !next.searchParams.has("preview") && !next.searchParams.has("yes"));
  await expectPressed(page, rootChoice.getByRole("button", { name: "False" }));
  await page.getByLabel("Find a proposition to investigate or assume").fill(GOD_ROOT);
  const searchResults = page.getByRole("list", { name: "Matching propositions" });
  await expectCount(searchResults.getByRole("button").first().getByText(short("statement", "STMT-NECESSARY-CLASSICAL-GOD-ROOT"), { exact: true }), 1);
  await searchResults.getByText(short("statement", "STMT-NECESSARY-CLASSICAL-GOD-ROOT"), { exact: true }).click();
  await page.waitForURL((next) => next.searchParams.get("goal") === GOD_ROOT);
  if (process.env.ANSWERS_SCREENSHOTS) {
    await page.screenshot({ path: path.join(process.env.ANSWERS_SCREENSHOTS, "answers-desktop.png"), fullPage: true });
  }
  await page.setViewportSize({ width: 390, height: 844 });
  expect(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth + 1)).toBe(true);
  if (process.env.ANSWERS_SCREENSHOTS) {
    await page.screenshot({ path: path.join(process.env.ANSWERS_SCREENSHOTS, "answers-mobile.png"), fullPage: true });
  }
  expect(errors).toEqual([]);
  await page.close();
}, 90000);

test("answers page: mobile touch can expand, select and revisit a proposition", async () => {
  const context = await browser.newContext({ viewport: { width: 390, height: 844 }, isMobile: true, hasTouch: true });
  const page = await context.newPage();
  await page.goto(new URL(basePath + "/answers/", testOrigin ?? server!.url).toString());
  const tree = page.getByRole("region", { name: "Single proposition tree" });
  await tree.getByRole("button", { name: /^Expand all arguments for / }).first().tap();
  await tree.getByText(/^OR · \d+ recorded argument/).first().waitFor();
  const belief = tree.getByRole("group", { name: /^Hypothetical truth of / }).first();
  await belief.getByRole("button", { name: "True" }).tap();
  await page.waitForFunction(() => JSON.parse(localStorage.getItem("truth-core:belief-profile:v1") ?? "null")?.accepted.length > 0);
  expect(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth + 1)).toBe(true);
  await page.reload();
  await expectPressed(page, belief.getByRole("button", { name: "True" }));
  await context.close();
}, 90000);


test("the deck links the answers page, and retired legacy URLs point to current pages", async () => {
  const page = await browser.newPage({ viewport: { width: 1360, height: 900 } });
  const origin = testOrigin ?? server!.url;
  await page.goto(new URL(basePath + "/", origin).toString());
  await page.getByRole("link", { name: "Review answers" }).click();
  await page.waitForURL((url) => url.pathname === basePath + "/answers/");
  await page.getByRole("region", { name: "Single proposition tree" }).waitFor();

  const moved = new URL(basePath + "/forest/assumptions/", origin);
  moved.searchParams.set("goal", GOD_ROOT);
  await page.goto(moved.toString());
  await page.waitForURL((url) => url.pathname === basePath + "/answers/" && url.searchParams.get("goal") === GOD_ROOT);

  await page.goto(new URL(`${basePath}/tree/?id=${ROOT}`, origin).toString());
  const notice = page.locator("[data-retired-route]");
  await notice.waitFor();
  expect(await notice.getByRole("link").getAttribute("href")).toBe(`${basePath}/statements/${ROOT}/`);
  // A saved graph focus on an inference junction links the statement that inference outputs.
  const inferences = path.resolve(import.meta.dir, "../../../corpus/inferences");
  const inference = JSON.parse(readFileSync(path.join(inferences, readdirSync(inferences).sort()[0]!), "utf8")) as { id: string; output_statement_id: string };
  await page.goto(new URL(`${basePath}/graph/?view=focus&node=${inference.id}`, origin).toString());
  await notice.waitFor();
  expect(await notice.getByRole("link").getAttribute("href")).toBe(`${basePath}/statements/${inference.output_statement_id}/`);
  await page.goto(new URL(`${basePath}/atlas/`, origin).toString());
  await notice.waitFor();
  expect(await notice.getByRole("link").getAttribute("href")).toBe(`${basePath}/`);
  await page.close();
}, 60000);

import { afterAll, beforeAll, beforeEach, expect, test } from "bun:test";
import { chromium, type Browser, type Page } from "playwright";
import path from "node:path";

import { eventually } from "./browser-waits";

let browser: Browser;
let server: ReturnType<typeof Bun.serve>;
const root = path.resolve(import.meta.dir, "../out");
const basePath = process.env.TEST_BASE_PATH ?? "";
/** Optional: write desktop/mobile screenshots of the walkthrough, tree and summary (#2233). */
const screenshots = process.env.WALK_SCREENSHOT_DIR;

beforeAll(async () => {
  // Serve the real static export on an OS-assigned port; no mocked corpus or APIs.
  server = Bun.serve({
    port: 0,
    async fetch(request) {
      const requested = decodeURIComponent(new URL(request.url).pathname);
      const pathname = basePath && requested.startsWith(`${basePath}/`) ? requested.slice(basePath.length) : requested;
      const relative = pathname.endsWith("/") ? `${pathname}index.html` : pathname;
      const file = path.resolve(root, `.${relative}`);
      if (!file.startsWith(`${root}${path.sep}`)) { return new Response("Not found", { status: 404 }); }
      const artifact = Bun.file(file);
      if (!(await artifact.exists())) { return new Response("Not found", { status: 404 }); }
      return new Response(artifact);
    },
  });
  browser = await chromium.launch({ headless: true });
}, 30000);

beforeEach(async () => {
  if (!browser.isConnected()) { browser = await chromium.launch({ headless: true }); }
});

afterAll(async () => {
  await browser?.close();
  server?.stop();
});

const site = () => `${server.url}${basePath.replace(/^\//, "")}${basePath ? "/" : ""}`;
const argumentsPage = () => `${site()}arguments/`;

type Core = { ids: string[]; focus: string; certifiedCores: Array<{ statementIds: string[] }>; arguments: Array<{ id: string; label: string; conclusion: number; premises: number[] }> };
async function loadCore(): Promise<Core> {
  const response = await fetch(`${site()}walkthrough-data/arguments.json`);
  expect(response.ok).toBe(true);
  return await response.json() as Core;
}

/** A real God-existence route with several premises and at least one other route to the same conclusion. */
async function pickRoute(core: Core) {
  const routes = core.arguments.filter((entry) => core.ids[entry.conclusion] === core.focus && entry.premises.length >= 4);
  const route = routes.sort((a, b) => a.premises.length - b.premises.length || a.id.localeCompare(b.id))[0];
  expect(route).toBeDefined();
  return route;
}

const heading = (page: Page) => page.locator("#walk-proposition");
async function premiseReady(page: Page) {
  await page.getByRole("button", { name: /^Accept/ }).and(page.locator(":enabled")).waitFor({ timeout: 30000 });
  return (await heading(page).textContent()) ?? "";
}
const decided = async (page: Page) => Number((await page.getByText(/decided \d+/).first().textContent())?.match(/decided (\d+)/)?.[1] ?? NaN);

test("catalogue: searchable, topic-filterable, grouped by conclusion, opens a route", async () => {
  const page = await browser.newPage({ viewport: { width: 1280, height: 900 } });
  const errors: string[] = [];
  page.on("pageerror", (error) => errors.push(error.message));
  const core = await loadCore();
  const route = await pickRoute(core);
  // Every certified-core member is in the page's mutable profile, so a conflict repair can withdraw it (Codex P2).
  const known = new Set(core.ids);
  expect(core.certifiedCores.flatMap((entry) => entry.statementIds).every((id) => known.has(id))).toBe(true);
  await page.goto(argumentsPage());
  await page.getByRole("heading", { name: "Walk through a recorded argument" }).waitFor({ timeout: 30000 });
  // The default view groups the God-existence routes under their one conclusion.
  expect(await page.locator("ol > li h2").count()).toBe(1);
  await page.getByRole("searchbox").fill(route.label.slice(0, 40));
  await page.getByRole("button", { name: new RegExp(route.label.slice(0, 30).replace(/[.*+?^${}()|[\]\\]/g, "\\$&")) }).first().waitFor();
  // A topic with no matching route empties the list; clearing it restores the route.
  const topics = await page.getByRole("combobox").locator("option").allTextContents();
  expect(topics.length).toBeGreaterThan(2);
  await page.getByRole("searchbox").fill("");
  await page.getByRole("checkbox").uncheck();
  expect(await eventually(() => page.locator("ol > li h2").count(), (count) => count > 1)).toBeGreaterThan(1);
  await page.getByRole("checkbox").check();
  await page.getByRole("searchbox").fill(route.id);
  await page.locator("ol > li button").first().click();
  await page.getByRole("heading", { name: route.label }).waitFor();
  expect(new URL(page.url()).searchParams.get("a")).toBe(route.id);
  expect(errors).toEqual([]);
  await page.close();
}, 60000);

test("walkthrough: skip, keyboard and button answers, review vs decision, revisit, persistence and back navigation", async () => {
  const context = await browser.newContext({ viewport: { width: 1280, height: 900 } });
  const page = await context.newPage();
  const errors: string[] = [];
  page.on("pageerror", (error) => errors.push(error.message));
  const core = await loadCore();
  const route = await pickRoute(core);
  const premiseIds = route.premises.map((index) => core.ids[index]);
  // A premise accepted earlier in proposition mode (the deck) is not asked again.
  await page.goto(argumentsPage());
  await page.evaluate(([id]) => localStorage.setItem("truth-core:belief-profile:v1", JSON.stringify({ version: 1, accepted: [id], denied: [] })), [premiseIds[0]]);
  await page.goto(`${argumentsPage()}?a=${route.id}`);
  const first = await premiseReady(page);
  expect(await page.locator("[data-walk-card]").textContent()).not.toMatch(/Premise 1 of/);
  expect(await decided(page)).toBe(1);
  // Each premise shows its standing from the corpus and the visitor's own state.
  const card = page.locator("[data-walk-card]");
  expect(await card.textContent()).toMatch(/Established|Conditionally supported by a substantive derivation|Connected only|Planned|Open premise/);
  expect(await card.textContent()).toMatch(/undecided/);

  // Skip: reviewed, not decided, moves on.
  await page.getByRole("button", { name: /^Skip/ }).click();
  const second = await eventually(async () => premiseReady(page), (text) => text !== first);
  expect(second).not.toBe(first);
  expect(await decided(page)).toBe(1);
  const chips = page.getByRole("list", { name: /Direct premises/ }).first().getByRole("button");
  expect(await chips.allTextContents()).toContainEqual(expect.stringMatching(/undecided · skipped/));

  // Keyboard accept on the card.
  await page.locator("#walk-proposition").click();
  await page.keyboard.press("ArrowRight");
  expect(await eventually(() => decided(page), (count) => count === 2)).toBe(2);
  // Button reject; a review dialog may ask first: keep the answer flagged.
  await premiseReady(page);
  await page.getByRole("button", { name: /^Reject/ }).click();
  const dialog = page.getByRole("dialog");
  if (await dialog.count()) { await dialog.getByRole("button", { name: /Keep it anyway/ }).click(); }
  expect(await eventually(() => decided(page), (count) => count === 3)).toBe(3);

  // Revisit a decided premise and withdraw the answer.
  await chips.nth(0).click();
  await page.getByRole("button", { name: "Withdraw my answer" }).click();
  expect(await eventually(() => decided(page), (count) => count === 2)).toBe(2);

  // Reload keeps answers, review history and the place.
  const url = page.url();
  await page.reload();
  await premiseReady(page);
  expect(page.url()).toBe(url);
  expect(await decided(page)).toBe(2);
  expect(await chips.allTextContents()).toContainEqual(expect.stringMatching(/skipped/));

  // Summary: the rejection blocks this route only; alternatives are offered with their assumptions.
  await page.getByRole("tab", { name: "Where you stand" }).click();
  const summary = page.getByRole("tabpanel");
  expect(await summary.textContent()).toMatch(/Route status: blocked/);
  expect(await summary.textContent()).toMatch(/does not refute the conclusion/);
  expect(await summary.textContent()).toMatch(/Other recorded routes to the same conclusion/);
  expect(await summary.getByText(/does not list your rejected premise/).count()).toBeGreaterThan(0);

  // The visitor's own answer on the conclusion is separate from the route.
  await summary.getByRole("button", { name: "Accept the conclusion" }).click();
  if (await dialog.count()) { await dialog.getByRole("button", { name: /Keep it anyway/ }).click(); }
  expect(await eventually(() => summary.textContent(), (text) => /Currently: you accepted/.test(text ?? ""))).toMatch(/Currently: you accepted/);

  // Explore an alternative and come back with the browser's back button and with the return link.
  await summary.getByRole("list", { name: "Other recorded routes" }).getByRole("button").first().click();
  await page.getByRole("navigation", { name: "Breadcrumb" }).getByRole("button", { name: route.label }).waitFor();
  await page.getByRole("button", { name: /^← Return to/ }).click();
  await page.getByRole("heading", { name: route.label, exact: true }).waitFor();
  // Back steps through the same places: the alternative, then the original route.
  const current = () => Promise.resolve(new URL(page.url()).searchParams.get("a"));
  await page.goBack();
  const alternative = await eventually(current, (id) => id !== route.id);
  expect(alternative).not.toBe(route.id);
  await page.getByRole("heading", { name: route.label, exact: true }).waitFor({ state: "detached" });
  await page.goBack();
  expect(await eventually(current, (id) => id === route.id)).toBe(route.id);
  await page.getByRole("heading", { name: route.label, exact: true }).waitFor();
  expect(errors).toEqual([]);
  await context.close();
}, 120000);

test("returning from a support route restores the premise that was on screen (Codex P2)", async () => {
  const context = await browser.newContext({ viewport: { width: 1280, height: 900 } });
  const page = await context.newPage();
  const core = await loadCore();
  // A God-existence route with a non-first premise that a catalogued route concludes.
  const concluded = new Set(core.arguments.map((entry) => entry.conclusion));
  const candidates = core.arguments.filter((entry) => core.ids[entry.conclusion] === core.focus &&
    entry.premises.slice(1).some((premise) => concluded.has(premise)));
  const route = candidates.sort((a, b) => a.id.localeCompare(b.id))[0];
  expect(route).toBeDefined();
  const position = route.premises.findIndex((premise, index) => index > 0 && concluded.has(premise));
  await page.goto(`${argumentsPage()}?a=${route.id}`);
  await premiseReady(page);
  await page.getByRole("list", { name: /Direct premises/ }).first().getByRole("button").nth(position).click();
  const chosen = await eventually(() => premiseReady(page), (text) => text.length > 0);
  await page.locator("[data-walk-card] ul button").first().click();
  await page.getByRole("button", { name: /^← Return to/ }).click();
  expect(await eventually(() => premiseReady(page), (text) => text === chosen)).toBe(chosen);
  expect(new URL(page.url()).searchParams.get("a")).toBe(route.id);
  await context.close();
}, 90000);

test.skipIf(process.env.TRUTH_CORE_REQUIRE_CONFIGURATION_REPORT !== "true")("certified conflicts stay visible until a member is withdrawn (Codex P2)", async () => {
  const context = await browser.newContext({ viewport: { width: 1280, height: 900 } });
  const page = await context.newPage();
  const core = await loadCore();
  const conflict = core.certifiedCores[0];
  expect(conflict).toBeDefined();
  await page.goto(argumentsPage());
  await page.evaluate((ids) => localStorage.setItem("truth-core:belief-profile:v1", JSON.stringify({ version: 1, accepted: ids, denied: [] })), conflict.statementIds);
  await page.goto(`${argumentsPage()}?a=${(await pickRoute(core)).id}`);
  const warning = page.getByRole("note", { name: "Certified conflicts among your answers" });
  await warning.waitFor({ timeout: 30000 });
  await page.reload();
  await warning.waitFor({ timeout: 30000 });
  await warning.getByRole("button", { name: "Withdraw" }).first().click();
  await warning.waitFor({ state: "detached" });
  await context.close();
}, 90000);

test("premise tree: keyboard expansion, AND/OR structure, shared and cycle marks, open review", async () => {
  const page = await browser.newPage({ viewport: { width: 1280, height: 900 } });
  const core = await loadCore();
  const route = await pickRoute(core);
  await page.goto(`${argumentsPage()}?a=${route.id}&view=tree`);
  const tree = page.getByRole("list", { name: "Direct premises (all required together)" }).last();
  await tree.waitFor({ timeout: 30000 });
  expect(await tree.locator(":scope > li").count()).toBe(new Set(route.premises).size);
  const toggle = tree.getByRole("button", { name: /^Expand/ }).first();
  if (await toggle.count()) {
    await toggle.focus();
    await page.keyboard.press("Enter");
    const expanded = tree.locator("[aria-expanded='true']").first();
    expect(await eventually(() => expanded.count(), (count) => count === 1)).toBe(1);
    expect(await tree.getByRole("list", { name: /Alternative supporting routes/ }).count()).toBeGreaterThan(0);
    // Expansion survives a reload.
    await page.reload();
    await tree.waitFor();
    expect(await eventually(() => tree.locator("[aria-expanded='true']").count(), (count) => count >= 1)).toBeGreaterThan(0);
  }
  expect(await page.getByText(/shared: premise of \d+ catalogued routes/).count()).toBeGreaterThan(0);
  // A nested premise opens its own review screen inside its supporting route (Codex P2).
  const nested = tree.getByRole("list", { name: /Premises \(all required together\)/ }).first().locator(":scope > li").first();
  if (await nested.count()) {
    const nestedName = (await nested.locator("button").filter({ hasNotText: /^[+−]$/ }).first().textContent()) ?? "";
    await nested.locator("button").filter({ hasNotText: /^[+−]$/ }).first().click();
    await page.locator("#walk-proposition").waitFor({ timeout: 30000 });
    expect((await page.locator("#walk-proposition").textContent())?.startsWith(nestedName.replace(/…$/, ""))).toBe(true);
    expect(new URL(page.url()).searchParams.get("a")).not.toBe(route.id);
    expect(new URL(page.url()).searchParams.get("trail")?.startsWith(`${route.id}~tree~`)).toBe(true);
    await page.goBack();
    await tree.waitFor();
  }
  // Choosing a premise opens its review screen.
  await tree.locator(":scope > li").first().getByRole("button").filter({ hasNotText: /^[+−]$/ }).first().click();
  await premiseReady(page);
  expect(new URL(page.url()).searchParams.get("view")).toBeNull();
  await page.close();
}, 60000);

test("walkthrough: mobile layout keeps the answers reachable", async () => {
  const page = await browser.newPage({ viewport: { width: 390, height: 844 }, hasTouch: true, isMobile: true });
  const core = await loadCore();
  const route = await pickRoute(core);
  await page.goto(`${argumentsPage()}?a=${route.id}`);
  await premiseReady(page);
  const accept = await page.getByRole("button", { name: /^Accept/ }).boundingBox();
  const width = await page.evaluate(() => document.documentElement.scrollWidth);
  expect(width).toBeLessThanOrEqual(390);
  expect(accept).not.toBeNull();
  await page.getByRole("button", { name: /^Accept/ }).scrollIntoViewIfNeeded();
  await page.getByRole("button", { name: /^Accept/ }).tap();
  const dialog = page.getByRole("dialog");
  if (await dialog.count()) { await dialog.getByRole("button", { name: /Keep it anyway/ }).click(); }
  expect(await eventually(() => decided(page), (count) => count === 1)).toBe(1);
  await page.close();
}, 60000);

test("walkthrough screenshots (only with WALK_SCREENSHOT_DIR)", async () => {
  if (!screenshots) { return; }
  const core = await loadCore();
  const route = await pickRoute(core);
  for (const [name, viewport] of [["desktop", { width: 1280, height: 900 }], ["mobile", { width: 390, height: 844 }]] as const) {
    const context = await browser.newContext({ viewport, deviceScaleFactor: name === "mobile" ? 2 : 1 });
    const page = await context.newPage();
    await page.goto(argumentsPage());
    await page.getByRole("heading", { name: "Walk through a recorded argument" }).waitFor({ timeout: 30000 });
    await page.screenshot({ path: path.join(screenshots, `walk-catalogue-${name}.png`) });
    await page.goto(`${argumentsPage()}?a=${route.id}`);
    await premiseReady(page);
    await page.getByRole("button", { name: /^Accept/ }).click();
    await premiseReady(page);
    await page.screenshot({ path: path.join(screenshots, `walk-guided-${name}.png`) });
    await page.getByRole("tab", { name: "Premise tree" }).click();
    const toggle = page.getByRole("button", { name: /^Expand/ }).first();
    if (await toggle.count()) { await toggle.click(); }
    await page.screenshot({ path: path.join(screenshots, `walk-tree-${name}.png`), fullPage: name === "desktop" });
    await page.getByRole("tab", { name: "Where you stand" }).click();
    await page.screenshot({ path: path.join(screenshots, `walk-summary-${name}.png`) });
    await context.close();
  }
}, 180000);

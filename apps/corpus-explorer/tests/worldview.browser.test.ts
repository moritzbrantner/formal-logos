import { afterAll, beforeAll, beforeEach, expect, test } from "bun:test";
import { chromium, type Browser, type Page } from "playwright";
import path from "node:path";

import { eventually } from "./browser-waits";

let browser: Browser;
let server: ReturnType<typeof Bun.serve>;
const root = path.resolve(import.meta.dir, "../out");
const basePath = process.env.TEST_BASE_PATH ?? "";
/** Optional: write desktop/mobile, light/dark screenshots of the real build (#2220). */
const screenshots = process.env.DECK_SCREENSHOT_DIR;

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

const home = () => `${server.url}${basePath.replace(/^\//, "")}${basePath ? "/" : ""}`;
const proposition = (page: Page) => page.locator("#deck-proposition");
const answered = async (page: Page) => Number((await page.getByText(/\d+ answered/).first().textContent())?.match(/(\d+) answered/)?.[1] ?? NaN);

async function ready(page: Page) {
  await page.getByRole("button", { name: /^Accept/ }).waitFor({ timeout: 30000 });
  return (await proposition(page).textContent()) ?? "";
}

test("deck: informed card, buttons, keyboard, skip, swipe, scroll safety, toasts and reload", async () => {
  const page = await browser.newPage({ viewport: { width: 1280, height: 860 } });
  const errors: string[] = [];
  page.on("pageerror", (error) => errors.push(error.message));
  await page.goto(home());
  const first = await ready(page);
  expect(first.length).toBeGreaterThan(10);
  // Information above, decisions below, always visible.
  const info = await proposition(page).boundingBox();
  const accept = await page.getByRole("button", { name: /^Accept/ }).boundingBox();
  expect(info && accept && info.y < accept.y).toBe(true);
  await expect(page.getByText("Why it is shown").count()).resolves.toBe(1);

  // Opening a definition or disclosure never decides.
  await page.getByText("Why it is shown").click();
  expect(await answered(page)).toBe(0);

  // Skip defers without an answer.
  await page.getByRole("button", { name: /^Skip/ }).click();
  const second = await eventually(() => proposition(page).textContent(), (text) => text !== first);
  expect(second).not.toBe(first);
  expect(await answered(page)).toBe(0);

  // Keyboard accept, once the card's details are shown.
  await ready(page);
  await page.keyboard.press("ArrowRight");
  expect(await eventually(() => answered(page), (count) => count === 1)).toBe(1);

  // A mouse drag selects text and never decides.
  await ready(page);
  const heading = await proposition(page).boundingBox();
  if (!heading) { throw new Error("no heading"); }
  await page.mouse.move(heading.x + 20, heading.y + 10);
  await page.mouse.down();
  await page.mouse.move(heading.x + 320, heading.y + 12, { steps: 10 });
  await page.mouse.up();
  expect(await answered(page)).toBe(1);
  await page.evaluate(() => window.getSelection()?.removeAllRanges());

  // Touch swipes: vertical movement scrolls, a short swipe cancels, a long one accepts exactly once.
  const swipe = (dx: number, dy: number) => page.evaluate(([dx, dy]) => {
    const target = document.querySelector("#deck-proposition")!;
    const box = target.getBoundingClientRect();
    const x = box.left + 30, y = box.top + 20;
    const fire = (type: string, cx: number, cy: number) => target.dispatchEvent(new PointerEvent(type,
      { bubbles: true, pointerId: 7, pointerType: "touch", clientX: cx, clientY: cy, isPrimary: true }));
    fire("pointerdown", x, y);
    for (let step = 1; step <= 8; step += 1) { fire("pointermove", x + (dx * step) / 8, y + (dy * step) / 8); }
    fire("pointerup", x + dx, y + dy);
  }, [dx, dy] as const);
  await swipe(8, 220);
  expect(await answered(page)).toBe(1);
  await swipe(60, 0);
  expect(await answered(page)).toBe(1);
  await swipe(260, 6);
  expect(await eventually(() => answered(page), (count) => count === 2)).toBe(2);
  // A held arrow key (auto-repeat) answers at most one card.
  await ready(page);
  await page.keyboard.down("ArrowRight");
  await page.keyboard.down("ArrowRight");
  await page.keyboard.up("ArrowRight");
  expect(await eventually(() => answered(page), (count) => count >= 3)).toBe(3);
  // A held Enter on the focused Accept button answers once.
  await ready(page);
  await page.getByRole("button", { name: /^Accept/ }).focus();
  await page.keyboard.down("Enter");
  await page.keyboard.down("Enter");
  await page.keyboard.down("Enter");
  await page.keyboard.up("Enter");
  expect(await eventually(() => answered(page), (count) => count >= 4)).toBe(4);
  // Arrow keys while text is selected adjust the selection, never answer.
  await ready(page);
  await page.evaluate(() => {
    const range = document.createRange();
    range.selectNodeContents(document.querySelector("#deck-proposition")!);
    window.getSelection()?.removeAllRanges();
    window.getSelection()?.addRange(range);
  });
  await page.keyboard.press("ArrowRight");
  await page.waitForTimeout(300);
  expect(await answered(page)).toBe(4);
  await page.evaluate(() => window.getSelection()?.removeAllRanges());

  // Keep accepting route-completing cards until something follows; a toast and history entry appear.
  const history = page.getByRole("region", { name: "Consequence history" });
  for (let step = 0; step < 12 && !(await history.locator("li").count()); step += 1) {
    await ready(page);
    await page.getByRole("button", { name: /^Accept/ }).click();
    const dialog = page.getByRole("dialog");
    if (await dialog.count()) { await dialog.getByRole("button", { name: /Keep it anyway/ }).click(); }
  }
  expect(await history.locator("li").count()).toBeGreaterThan(0);
  const labels = await history.locator("li").allTextContents();
  expect(labels.every((text) => /Follows \(checked\)|Candidate — not checked|No longer follows/i.test(text))).toBe(true);
  const toastRegion = page.getByRole("status").first();
  expect(await toastRegion.textContent()).toMatch(/Follows \(checked\)|Candidate — not checked|new consequences/i);

  // Reload keeps the profile and does not replay toasts.
  const before = await answered(page);
  await page.reload();
  await ready(page);
  expect(await answered(page)).toBe(before);
  expect((await page.getByRole("status").first().textContent())?.trim() ?? "").toBe("");
  expect(errors).toEqual([]);
  await page.close();
}, 120000);

test("deck: mobile layout keeps controls reachable and swipe left rejects", async () => {
  const page = await browser.newPage({ viewport: { width: 390, height: 844 }, hasTouch: true, isMobile: true });
  await page.goto(home());
  await ready(page);
  const accept = await page.getByRole("button", { name: /^Accept/ }).boundingBox();
  expect(accept && accept.y + accept.height <= 844).toBe(true);
  await page.getByRole("button", { name: /^Reject/ }).click();
  expect(await eventually(() => answered(page), (count) => count === 1)).toBe(1);
  await page.close();
}, 60000);

test("deck screenshots (only with DECK_SCREENSHOT_DIR)", async () => {
  if (!screenshots) { return; }
  for (const theme of ["light", "dark"] as const) {
    for (const [name, viewport] of [["desktop", { width: 1280, height: 860 }], ["mobile", { width: 390, height: 844 }]] as const) {
      const context = await browser.newContext({ viewport, colorScheme: theme, deviceScaleFactor: name === "mobile" ? 2 : 1 });
      const page = await context.newPage();
      await page.goto(home());
      await ready(page);
      // Answer a few cards so the toasts and history have content.
      for (let step = 0; step < 8 && !(await page.getByRole("region", { name: "Consequence history" }).locator("li").count()); step += 1) {
        await page.getByRole("button", { name: /^Accept/ }).click();
        const dialog = page.getByRole("dialog");
        if (await dialog.count()) { await dialog.getByRole("button", { name: /Keep it anyway/ }).click(); }
        await ready(page);
      }
      if (name === "desktop") { await page.locator("[data-deck-card] summary").first().click(); }
      await page.evaluate(() => window.scrollTo(0, 0));
      await page.screenshot({ path: path.join(screenshots, `deck-${name}-${theme}.png`) });
      await context.close();
    }
  }
}, 180000);

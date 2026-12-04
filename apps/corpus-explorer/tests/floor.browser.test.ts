import { afterAll, beforeAll, beforeEach, expect, test } from "bun:test";
import { chromium, type Browser } from "playwright";
import path from "node:path";

import { truthJson } from "../src/lib/truth-cli";

let browser: Browser;
let server: ReturnType<typeof Bun.serve>;
const root = path.resolve(import.meta.dir, "../out");
const basePath = process.env.TEST_BASE_PATH ?? "";

beforeAll(async () => {
  // Serve the real static export on an OS-assigned port; no mocked corpus or APIs.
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
      if (!(await artifact.exists())) {
        return new Response("Not found", { status: 404 });
      }
      return new Response(artifact);
    },
  });
  browser = await chromium.launch({ headless: true });
}, 30000);

// A test that exceeds its timeout has its spawned processes killed by bun,
// including the shared browser. Relaunch it so one timeout is reported once,
// not again as "browser has been closed" in every later test (#1377).
beforeEach(async () => {
  if (!browser.isConnected()) {
    browser = await chromium.launch({ headless: true });
  }
});

afterAll(async () => {
  await browser?.close();
  server?.stop();
});

test("statement pages show the floor basis and criterion that truth frontier reports", async () => {
  const report = truthJson(["frontier"]) as { floor: Array<{ statement_id: string; basis: string; met: boolean }> };
  const page = await browser.newPage();
  const prefix = `${server.url}${basePath.replace(/^\//, "")}${basePath ? "/" : ""}`;
  expect(report.floor.length).toBeGreaterThan(0);
  for (const entry of report.floor) {
    await page.goto(`${prefix}statements/${entry.statement_id}/`);
    const marking = page.locator("#floor");
    expect([await marking.getAttribute("data-floor-basis"), await marking.getAttribute("data-floor-met")]).toEqual([
      entry.basis,
      String(entry.met),
    ]);
  }
  await page.close();
}, 180000);

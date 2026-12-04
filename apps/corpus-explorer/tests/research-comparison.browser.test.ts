import { afterAll, beforeAll, expect, test } from "bun:test";
import path from "node:path";
import { chromium, type Browser } from "playwright";
import { uid } from "./corpus-records";
import { expectCount, expectCountAbove } from "./browser-waits";
let browser: Browser;
let server: ReturnType<typeof Bun.serve>;
const root = path.resolve(import.meta.dir, "../out");
const basePath = process.env.TEST_BASE_PATH ?? "";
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


test("dossier comparison drills into results and senses with the deployment prefix", async () => {
  const page = await browser.newPage();
  const errors: string[] = [];
  page.on("pageerror", (error) => errors.push(error.message));
  const id = uid("statement", "STMT-ACT-SIMPLY-PRIOR-TO-POTENCY");
  await page.goto(new URL(`${basePath}/dossiers/${id}/#research-comparison`, server.url).toString());
  await page.getByRole("heading", { name: "Sense and rival comparison", exact: true }).waitFor();
  await expectCountAbove(page.getByText("Not established.", { exact: false }), 0);
  await page.getByRole("heading", { name: "Remaining gap and next step", exact: true }).waitFor();
  const proof = page.locator('article a[href*="/results/"]').first();
  await expectCount(proof, 1);
  await proof.click();
  await page.getByRole("heading", { name: "The advertised theorem", exact: true }).waitFor();
  await page.goto(new URL(`${basePath}/dossiers/${id}/#research-comparison`, server.url).toString());
  const definition = page.locator('#research-comparison a[href*="/definitions/"]').first();
  await definition.click();
  await page.waitForURL((url) => url.pathname.startsWith(`${basePath}/definitions/`));
  await page.reload();
  expect(errors).toEqual([]);
  await page.close();
}, 60000);


test("comparison includes an explicit configuration application that is not its seed", async () => {
  const page = await browser.newPage();
  try {
    const id = uid("statement", "STMT-NOTHING-IN-ACT-AND-POTENCY-IN-SAME-RESPECT");
    const configuration = uid("configuration", "CONFIG-NIGHT-ACTUALIZATION");
    await page.goto(new URL(`${basePath}/dossiers/${id}/#research-comparison`, server.url).toString());
    const comparison = page.locator("#research-comparison");
    await comparison.getByRole("heading", { name: "Scoped assumption comparisons", exact: true }).waitFor();
    await comparison.locator(`a[href^="${basePath}/configurations/${configuration}"]`).waitFor();
    await expectCount(comparison.getByText("Untested: no assumption comparison registered for this target.", { exact: false }), 0);
  } finally {
    await page.close();
  }
}, 60000);

import { afterAll, beforeAll, expect, test } from "bun:test";
import { chromium, type Browser } from "playwright";
import path from "node:path";
import { getPropositionGraph } from "../src/lib/proposition-graph-data";
import { expectCount, expectCountAbove } from "./browser-waits";

let browser: Browser;
let server: ReturnType<typeof Bun.serve>;
const root = path.resolve(import.meta.dir, "../out");
const basePath = process.env.TEST_BASE_PATH ?? "";
const screenshots = process.env.NETWORK_SCREENSHOTS;
beforeAll(async () => {
  server = Bun.serve({ port: 0, async fetch(request) {
    let pathname = decodeURIComponent(new URL(request.url).pathname);
    if (basePath && pathname.startsWith(`${basePath}/`)) { pathname = pathname.slice(basePath.length); }
    const file = path.resolve(root, `.${pathname.endsWith("/") ? `${pathname}index.html` : pathname}`);
    if (!file.startsWith(`${root}${path.sep}`) || !(await Bun.file(file).exists())) { return new Response("Not found", { status: 404 }); }
    return new Response(Bun.file(file));
  } });
  browser = await chromium.launch({ headless: true });
}, 30000);
afterAll(async () => { await browser?.close(); server?.stop(); });

for (const mobile of [false, true]) {
  test(`real corpus network: ${mobile ? "mobile touch" : "desktop keyboard"}, layered comparison, focus return and stable layout`, async () => {
    const page = await browser.newPage({ viewport: mobile ? { width: 390, height: 844 } : { width: 1440, height: 1000 }, hasTouch: mobile, isMobile: mobile });
    const errors: string[] = [];
    page.on("pageerror", (error) => errors.push(error.message));
    const start = performance.now();
    const url = new URL(`${basePath}/graph/`, server.url);
    await page.goto(url.toString());
    const shell = page.locator(".graph-shell");
    await page.locator(".network-marker").first().waitFor();
    await shell.scrollIntoViewIfNeeded();
    const mounted = await page.locator(".network-marker").count();
    // The overview loads the root bucket only (#491); other buckets load on demand.
    expect(mounted).toBeGreaterThan(100);
    const corpus = getPropositionGraph();
    expect(mounted).toBeLessThanOrEqual(corpus.statements.length + corpus.inferences.length);
    const initialMs = Math.round(performance.now() - start);
    if (screenshots) { await shell.screenshot({ path: `${screenshots}/${mobile ? "mobile" : "desktop"}-network.png` }); }
    if (!mobile) {
      const keyboardNode = page.locator(".react-flow__node-marker").first();
      const keyboardId = await keyboardNode.getAttribute("data-id");
      await keyboardNode.focus();
      await page.keyboard.press("Enter");
      await page.waitForURL((location) => location.searchParams.get("sel") === keyboardId);
    }
    const queue = page.getByRole("complementary", { name: "Research obligations" });
    const interaction = performance.now();
    const beforeQueue = page.url();
    await queue.locator(".research-select").first().click();
    await page.waitForURL((location) => location.searchParams.has("obligation") && location.toString() !== beforeQueue);
    const selected = new URL(page.url()).searchParams.get("sel")!;
    const marker = page.locator(`[data-id="${selected}"]`);
    await marker.locator('[data-selected="true"]').waitFor();
    await marker.scrollIntoViewIfNeeded();
    if (mobile) { await marker.tap(); }
    else {
      await marker.focus();
      await page.keyboard.press("Enter");
      expect(await marker.getAttribute("tabindex")).toBe("0");
    }
    const selectionMs = Math.round(performance.now() - interaction);
    await page.getByText(/Each application requires all its premises/).waitFor();
    await page.getByRole("button", { name: "Focus here", exact: true }).click();
    await page.waitForURL((location) => location.searchParams.get("view") === "focus");
    await expectCountAbove(page.locator(".graph-node-statement"), 0);
    await page.getByRole("button", { name: "Return to overview", exact: true }).click();
    await page.waitForURL((location) => location.searchParams.get("view") !== "focus");
    await marker.locator(".network-marker").waitFor();
    await shell.scrollIntoViewIfNeeded();
    await page.getByRole("button", { name: /^zoom in$/i }).click();
    const box = await shell.boundingBox();
    if (!box) { throw new Error("Missing graph viewport"); }
    await page.mouse.move(box.x + box.width / 2, box.y + box.height / 2);
    await page.mouse.wheel(0, -100);
    if (mobile) {
      const cdp = await page.context().newCDPSession(page);
      const x = Math.round(box.x + box.width / 2);
      const y = Math.round(box.y + Math.min(box.height / 2, 200));
      await cdp.send("Input.dispatchTouchEvent", { type: "touchStart", touchPoints: [{ x: x - 20, y }, { x: x + 20, y }] });
      await cdp.send("Input.dispatchTouchEvent", { type: "touchMove", touchPoints: [{ x: x - 10, y: y + 30 }, { x: x + 50, y: y + 30 }] });
      await cdp.send("Input.dispatchTouchEvent", { type: "touchEnd", touchPoints: [] });
      await cdp.detach();
    } else {
      // Start the drag on empty pane. A press on a dot focuses it, and React Flow's
      // focus auto-pan then moves the viewport programmatically, which ends the
      // user's gesture without an event, so no viewport is written (#1377).
      const start = await page.evaluate(({ x, y, width, height }) => {
        for (let top = y + 60; top < y + height - 60; top += 12) {
          for (let left = x + 12; left < x + width - 70; left += 12) {
            if (document.elementFromPoint(left, top)?.classList.contains("react-flow__pane")) return { x: left, y: top };
          }
        }
        return null;
      }, box);
      if (!start) { throw new Error("No empty pane to drag"); }
      await page.mouse.move(start.x, start.y);
      await page.mouse.down();
      await page.mouse.move(start.x + 58, start.y + 33, { steps: 5 });
      await page.mouse.up();
    }
    await page.waitForURL((location) => location.searchParams.has("viewport"));
    const transform = await marker.getAttribute("style");
    // A settled network owns no animation: frames cannot change node positions.
    await page.waitForTimeout(350);
    expect(await marker.getAttribute("style")).toBe(transform);
    await page.getByRole("button", { name: "Layered", exact: true }).click();
    await page.waitForURL((location) => location.searchParams.get("layout") === "layered");
    // The selected cluster is expanded and centered; other clusters may be
    // virtualized outside this viewport. Check the selected statement instead.
    await shell.scrollIntoViewIfNeeded();
    await marker.locator('.graph-node-statement[data-selected="true"]').waitFor();
    const layeredBox = await shell.boundingBox();
    const selectedBox = await marker.boundingBox();
    if (!layeredBox || !selectedBox) { throw new Error("Missing layered selection geometry"); }
    expect(selectedBox.x).toBeGreaterThanOrEqual(layeredBox.x);
    expect(selectedBox.y).toBeGreaterThanOrEqual(layeredBox.y);
    expect(selectedBox.x + selectedBox.width).toBeLessThanOrEqual(layeredBox.x + layeredBox.width);
    expect(selectedBox.y + selectedBox.height).toBeLessThanOrEqual(layeredBox.y + layeredBox.height);
    // Reload the actual selected-cluster view, rather than opening every
    // passage at once: off-screen nodes are intentionally virtualized.
    const comparison = new URL(page.url());
    comparison.searchParams.delete("viewport");
    const response = await page.goto(comparison.toString());
    expect(response?.status()).toBe(200);
    await page.locator(`[data-id="${selected}"] .graph-node-statement[data-selected="true"]`).waitFor();

    await shell.scrollIntoViewIfNeeded();
    if (screenshots) { await shell.screenshot({ path: `${screenshots}/${mobile ? "mobile" : "desktop"}-layered.png` }); }
    console.info(JSON.stringify({ workload: "real-corpus-network-browser", mobile, mounted, initialMs, selectionMs, browser: browser.version(), bun: Bun.version }));
    expect(errors).toEqual([]);
    await page.close();
  }, 60000);
}

test("frontier at /graph (the home page is the Worldview Explorer, #2220): dot statuses, direct workspace, and durable emphasis", async () => {
  const page = await browser.newPage({ viewport: { width: 1440, height: 900 } });
  const errors: string[] = [];
  page.on("pageerror", (error) => errors.push(error.message));
  await page.goto(new URL(`${basePath}/graph/`, server.url).toString());
  await page.getByRole("heading", { name: "Epistemic frontier" }).waitFor();
  await page.locator(".network-marker[data-kind='statement']").first().waitFor();
  // Count only once every wanted graph bucket has loaded (#491, #1609).
  await page.locator('.graph-buckets[aria-busy="false"]').waitFor({ state: "attached" });
  await expectCountAbove(page.locator(".network-marker[data-frontier='true']"), 0);
  await expectCountAbove(page.locator(".network-marker[data-frontier-depth='bare']"), 0);
  await expectCountAbove(page.locator(".network-marker[data-established='true']"), 0);
  const established = page.locator('.network-marker[data-established="true"][data-dimmed="false"]:not([data-selected="true"])').first();
  expect(await established.evaluate((element) => getComputedStyle(element).opacity)).toBe("0.85");
  await expectCountAbove(page.locator(".network-marker[data-kind='inference']"), 0);
  expect(await page.locator(".frontier-map-key").isVisible()).toBe(true);
  expect(await page.getByRole("link", { name: "Case", exact: true }).getAttribute("href")).toContain("/state");
  const count = await page.locator(".network-marker[data-frontier='true']").count();
  await page.getByRole("button", { name: "Frontier highlighted" }).click();
  await page.waitForURL((url) => url.searchParams.get("emphasis") === "all");
  await page.reload();
  // Graph data loads asynchronously in buckets (#491).
  await page.locator(".network-marker[data-frontier='true']").first().waitFor();
  await page.locator('.graph-buckets[aria-busy="false"]').waitFor({ state: "attached" });
  expect(await page.getByRole("button", { name: "Show all equally" }).getAttribute("aria-pressed")).toBe("false");
  await expectCount(page.locator(".network-marker[data-frontier='true']"), count);
  await page.goto(new URL(`${basePath}/graph/?q=no-statement-has-this-query`, server.url).toString());
  const dimmedEstablished = page.locator('.network-marker[data-established="true"][data-dimmed="true"]').first();
  await dimmedEstablished.waitFor();
  expect(await dimmedEstablished.evaluate((element) => getComputedStyle(element).opacity)).toBe("0.16");
  expect(errors).toEqual([]);
  await page.close();
}, 60000);

test("recorded claim evidence links related propositions without changing proof controls", async () => {
  const projected = getPropositionGraph().relations.find((relation) => relation.originKind === "claim" && relation.subject !== relation.object);
  if (!projected) { throw new Error("The corpus needs an inspectable claim evidence relation"); }
  const page = await browser.newPage({ viewport: { width: 1440, height: 900 } });
  const url = new URL(`${basePath}/graph/`, server.url);
  url.searchParams.set("sel", projected.subject);
  await page.goto(url.toString());
  await page.locator(".network-marker[data-kind='statement']").first().waitFor();
  await page.locator(".graph-detail").getByRole("link", { name: `${projected.originId} →`, exact: true }).first().waitFor();
  await expectCountAbove(page.locator('.react-flow__edge[data-id^="relation:"]'), 0);
  await page.locator(".frontier-advanced > summary").click();
  const relationsToggle = page.getByRole("checkbox", { name: "Recorded research links (not proof)" });
  await relationsToggle.click();
  await page.waitForURL((location) => location.searchParams.get("relations") === "0");
  await page.locator('.react-flow__edge[data-id^="relation:"]').first().waitFor({ state: "detached" });
  expect(await relationsToggle.isChecked()).toBe(false);
  await expectCount(page.locator('.react-flow__edge[data-id^="relation:"]'), 0);
  await expectCountAbove(page.locator(".network-marker[data-kind='inference']"), 0);
  await page.reload();
  await page.locator(".frontier-advanced > summary").click();
  expect(await page.getByRole("checkbox", { name: "Recorded research links (not proof)" }).isChecked()).toBe(false);
  await page.close();
}, 60000);

for (const mobile of [false, true]) {
  test(`local constellation: ${mobile ? "touch" : "pointer"}, depth, research toggle, and URL return`, async () => {
    const relation = getPropositionGraph().relations.find((entry) => entry.originKind === "claim" && entry.subject !== entry.object);
    if (!relation) { throw new Error("Expected a claim-backed research relation"); }
    const page = await browser.newPage({ viewport: mobile ? { width: 390, height: 844 } : { width: 1440, height: 900 }, hasTouch: mobile, isMobile: mobile });
    const errors: string[] = [];
    page.on("pageerror", (error) => errors.push(error.message));
    // A retained research-queue selection must not suppress fit-to-view when
    // switching to a local constellation with multiple visible neighbors.
    const url = new URL(`${basePath}/graph/?sel=${encodeURIComponent(relation.subject)}&obligation=VIEW-TEST`, server.url);
    await page.goto(url.toString());
    await page.locator(".graph-detail").getByRole("button", { name: "Local graph", exact: true }).click();
    await page.waitForURL((location) => location.searchParams.get("view") === "local" && location.searchParams.get("node") === relation.subject);
    const depth = page.getByLabel("Neighborhood depth");
    await depth.selectOption("0");
    await page.waitForURL((location) => location.searchParams.get("hops") === "0");
    await expectCount(page.locator(".network-marker"), 1);
    await depth.selectOption("1");
    await page.waitForURL((location) => location.searchParams.get("hops") === "1");
    const peer = page.locator(`.react-flow__node[data-id="${relation.object}"]`);
    await peer.locator(".network-marker").waitFor();
    // React Flow draws an edge only after measuring both end handles, which can
    // lag a frame behind the markers themselves.
    await page.locator('.react-flow__edge[data-id^="relation:"]').first().waitFor({ state: "attached" });
    if (!mobile) {
      await page.locator(`.react-flow__node[data-id="${relation.subject}"]`).hover();
      await expectCount(peer.locator('.network-marker[data-hover-neighbor="true"]'), 1);
    }
    await depth.selectOption("2");
    // The serializer omits the default two-hop depth from shareable URLs.
    await page.waitForURL((location) => !location.searchParams.has("hops"));
    if (screenshots) { await page.locator(".graph-shell").screenshot({ path: `${screenshots}/${mobile ? "mobile" : "desktop"}-local.png` }); }
    await page.reload();
    expect(await page.getByLabel("Neighborhood depth").inputValue()).toBe("2");
    await page.locator(".frontier-advanced > summary").click();
    const researchLinks = page.getByRole("checkbox", { name: "Recorded research links (not proof)" });
    await researchLinks.click();
    await page.waitForURL((location) => location.searchParams.get("relations") === "0");
    expect(await researchLinks.isChecked()).toBe(false);
    await expectCount(page.locator('.react-flow__edge[data-id^="relation:"]'), 0);
    await page.getByRole("button", { name: "Return to overview", exact: true }).click();
    await page.waitForURL((location) => location.searchParams.get("view") !== "local");
    expect(errors).toEqual([]);
    await page.close();
  }, 60000);
}

for (const mobile of [false, true]) {
  test(`unified graph journey: ${mobile ? "touch" : "keyboard"}, AND/OR support, dispute, history and viewport`, async () => {
    const corpus = getPropositionGraph();
    const argument = corpus.arguments.find((entry) => entry.resultIds.length > 0 && entry.inferenceIds.some((id) =>
      corpus.inferences.some((step) => step.id === id && step.output === entry.conclusion && step.inputs.length > 1)));
    if (!argument) throw new Error("Expected a checked argument with an AND inference concluding its target");
    const concludingStep = corpus.inferences.find((step) => argument.inferenceIds.includes(step.id) && step.output === argument.conclusion && step.inputs.length > 1)!;
    const page = await browser.newPage({
      viewport: mobile ? { width: 390, height: 844 } : { width: 1440, height: 900 },
      hasTouch: mobile,
      isMobile: mobile,
    });
    const errors: string[] = [];
    page.on("pageerror", (error) => errors.push(error.message));
    const url = new URL(`${basePath}/graph/`, server.url);
    url.searchParams.set("sel", argument.conclusion);
    url.searchParams.set("viewport", "120,-30,0.8");
    url.searchParams.set("relations", "0");
    url.searchParams.set("emphasis", "all");
    await page.goto(url.toString());
    await page.locator(".graph-detail").waitFor();

    // The URL alone is insufficient: assert React Flow actually applies the
    // stored transform, both before leaving and after returning to the graph.
    const waitForOriginalViewport = () => page.waitForFunction(() => {
      const viewport = document.querySelector(".react-flow__viewport");
      if (!viewport) return false;
      const transform = new DOMMatrixReadOnly(getComputedStyle(viewport).transform);
      return Math.abs(transform.a - 0.8) < 0.001
        && Math.abs(transform.e - 120) < 1
        && Math.abs(transform.f + 30) < 1;
    });
    await waitForOriginalViewport();

    const activate = async (name: string) => {
      const button = page.getByRole("button", { name, exact: true }).first();
      await button.scrollIntoViewIfNeeded();
      if (mobile) await button.tap();
      else { await button.focus(); await page.keyboard.press("Enter"); }
    };
    await activate("Trace support");
    await page.waitForURL((value) => value.searchParams.get("view") === "focus" && value.searchParams.get("layout") === "layered" && value.searchParams.get("dir") === "down" && value.searchParams.get("hops") === "1");
    await page.locator(`.react-flow__node[data-id="${concludingStep.id}"] .graph-node-inference[data-result-checked="true"]`).waitFor();
    // A layered edge between vertically aligned nodes is a straight line with an
    // empty bounding box, which Playwright reports as hidden: require presence.
    await page.locator(`.react-flow__edge[data-id="${concludingStep.id}->${argument.conclusion}"]`).waitFor({ state: "attached" });
    for (const premise of concludingStep.inputs) {
      await page.locator(`.react-flow__edge[data-id="${premise}->${concludingStep.id}"]`).waitFor({ state: "attached" });
    }
    if (screenshots) await page.locator(".graph-shell").screenshot({ path: `${screenshots}/${mobile ? "mobile" : "desktop"}-support-journey.png` });
    await page.getByLabel("Support depth").selectOption("2");
    await page.waitForURL((value) => !value.searchParams.has("hops"));
    await activate("P versus ¬P");
    await page.waitForURL((value) => value.searchParams.get("view") === "dispute" && value.searchParams.has("support"));
    await page.locator('.graph-node-statement[data-recorded-denial="true"], .graph-node-negation').first().waitFor();
    await page.locator('.react-flow__edge[data-id^="opposition:"]').first().waitFor({ state: "attached" });
    if (screenshots) await page.locator(".graph-shell").screenshot({ path: `${screenshots}/${mobile ? "mobile" : "desktop"}-dispute-journey.png` });
    expect(await page.getByRole("button", { name: "Back to support" }).isVisible()).toBe(true);

    await page.goBack();
    await page.waitForURL((value) => value.searchParams.get("view") === "focus" && value.searchParams.get("layout") === "layered");
    expect(await page.getByLabel("Support depth").inputValue()).toBe("2");
    await page.goBack();
    await page.waitForURL((value) => !value.searchParams.has("view"));
    expect(new URL(page.url()).searchParams.get("sel")).toBe(argument.conclusion);
    expect(new URL(page.url()).searchParams.get("viewport")).toBe("120,-30,0.8");
    expect(new URL(page.url()).searchParams.get("relations")).toBe("0");
    expect(new URL(page.url()).searchParams.get("emphasis")).toBe("all");
    await waitForOriginalViewport();

    await page.goForward();
    await page.waitForURL((value) => value.searchParams.get("view") === "focus");
    await page.goForward();
    await page.waitForURL((value) => value.searchParams.get("view") === "dispute");
    await page.reload();
    await page.getByRole("button", { name: "Back to support" }).click();
    await page.waitForURL((value) => value.searchParams.get("view") === "focus");
    expect(await page.getByLabel("Support depth").inputValue()).toBe("2");
    await activate("Return to overview");
    await page.waitForURL((value) => !value.searchParams.has("view"));
    expect(new URL(page.url()).searchParams.get("viewport")).toBe("120,-30,0.8");
    await waitForOriginalViewport();
    expect(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth + 1)).toBe(true);
    expect(errors).toEqual([]);
    await page.close();
  }, 60000);
}

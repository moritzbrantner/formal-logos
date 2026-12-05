/**
 * Old public URLs of the legacy explorer views retired in #2236, mapped to
 * their nearest current page. Used only by the 404 page; no retired page is
 * kept to serve them.
 */
export type RetiredRouteTarget = {
  /** Current path (no base path), with any query to carry over. */
  href: string;
  /** Whether the old page moved unchanged, so the 404 page may forward at once. */
  moved: boolean;
  label: string;
  /**
   * A record id the old view centred on. A graph node may be a statement or an
   * inference junction, so it is resolved with `resolveRetiredNode` before linking.
   */
  nodeId?: string;
};

export const HOME_TARGET: RetiredRouteTarget = { href: "/", moved: false, label: "The Worldview Explorer" };

/** Static file mapping each inference id to its output statement, loaded only by the 404 page. */
export const INFERENCE_OUTPUTS_FILE = "/retired-data/inference-outputs.json";

const RETIRED_PREFIXES = [
  "/graph", "/forest", "/tree", "/atlas", "/guide", "/state", "/next", "/progress",
  "/skeleton", "/modal", "/objective-truth", "/comparisons", "/candidates",
];

const UUID = /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/;

function under(pathname: string, prefix: string) {
  return pathname === prefix || pathname.startsWith(prefix + "/");
}

/** The current page for a retired URL, or null when `pathname` was never a legacy view. */
export function retiredRouteTarget(pathname: string, search: string): RetiredRouteTarget | null {
  const path = pathname.replace(/\/+$/, "") || "/";
  if (!RETIRED_PREFIXES.some((prefix) => under(path, prefix))) { return null; }
  const params = new URLSearchParams(search);
  if (under(path, "/forest/assumptions")) {
    const query = params.toString();
    return { href: "/answers/" + (query ? "?" + query : ""), moved: true, label: "Your answers" };
  }
  // /tree?id=…, /graph?node=…|target=…|sel=…, /forest?sel=…|goal=…: the record the old view centred on.
  const nodeId = ["id", "node", "target", "sel", "goal", "focus"].map((key) => params.get(key)).find((value) => value && UUID.test(value));
  return nodeId ? { ...HOME_TARGET, nodeId } : HOME_TARGET;
}

/**
 * Link a retired view's centre: a statement to its page, an inference
 * junction to the statement it outputs, anything else to the home page.
 */
export function resolveRetiredNode(
  nodeId: string,
  inferenceOutputs: Readonly<Record<string, string>>,
  isStatement: (id: string) => boolean,
): RetiredRouteTarget {
  if (isStatement(nodeId)) {
    return { href: `/statements/${nodeId}/`, moved: false, label: "The proposition this view was centred on" };
  }
  const output = inferenceOutputs[nodeId];
  if (output && isStatement(output)) {
    return { href: `/statements/${output}/`, moved: false, label: "The proposition this inference step concludes" };
  }
  return HOME_TARGET;
}

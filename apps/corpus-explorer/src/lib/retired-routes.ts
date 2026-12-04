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
};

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
  // /tree?id=…, /graph?node=…|target=…|sel=…, /forest?sel=…|goal=…: the statement the old view centred on.
  const statementId = ["id", "node", "target", "sel", "goal", "focus"].map((key) => params.get(key)).find((value) => value && UUID.test(value));
  if (statementId) {
    return { href: `/statements/${statementId}/`, moved: false, label: "The proposition this view was centred on" };
  }
  return { href: "/", moved: false, label: "The Worldview Explorer" };
}

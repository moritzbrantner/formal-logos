"use client";

import { useEffect, useState } from "react";

import Link from "@/components/link";
import { INFERENCE_OUTPUTS_FILE, resolveRetiredNode, retiredRouteTarget, type RetiredRouteTarget } from "@/lib/retired-routes";

const basePath = process.env.NEXT_PUBLIC_BASE_PATH ?? "";

/** On the 404 page: say where a retired legacy view's content now lives (#2236). */
export function RetiredRouteNotice() {
  const [target, setTarget] = useState<RetiredRouteTarget | null>(null);
  useEffect(() => {
    const pathname = basePath && window.location.pathname.startsWith(basePath)
      ? window.location.pathname.slice(basePath.length) : window.location.pathname;
    const found = retiredRouteTarget(pathname, window.location.search);
    if (found?.moved) {
      window.location.replace(basePath + found.href);
      return;
    }
    if (!found?.nodeId) {
      // Reads the URL only after hydration, so the static 404 markup is the same for every path.
      // eslint-disable-next-line react-hooks/set-state-in-effect
      setTarget(found);
      return;
    }
    const nodeId = found.nodeId;
    let cancelled = false;
    void (async () => {
      let outputs: Record<string, string> = {};
      try {
        const response = await fetch(basePath + INFERENCE_OUTPUTS_FILE);
        if (response.ok) { outputs = await response.json() as Record<string, string>; }
      } catch {
        // Without the map an inference id falls back to the home page.
      }
      // A statement id has an exported page; probe it rather than ship every statement id.
      const candidates = [nodeId, outputs[nodeId]].filter((id): id is string => Boolean(id));
      const pages = new Set<string>();
      await Promise.all(candidates.map(async (id) => {
        try {
          const response = await fetch(`${basePath}/statements/${id}/`, { method: "HEAD" });
          if (response.ok) { pages.add(id); }
        } catch {
          // Unreachable: treated as no page.
        }
      }));
      if (!cancelled) { setTarget(resolveRetiredNode(nodeId, outputs, (id) => pages.has(id))); }
    })();
    return () => { cancelled = true; };
  }, []);
  if (!target) { return null; }
  return <p className="mt-4" data-retired-route>
    This address belonged to the earlier research explorer, which the Worldview Explorer replaced (#2236).{" "}
    <Link className="link-quiet" href={target.href}>{target.label} →</Link>
  </p>;
}

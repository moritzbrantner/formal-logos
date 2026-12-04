"use client";

import { useEffect, useState } from "react";

import Link from "@/components/link";
import { retiredRouteTarget, type RetiredRouteTarget } from "@/lib/retired-routes";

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
    // Reads the URL only after hydration, so the static 404 markup is the same for every path.
    // eslint-disable-next-line react-hooks/set-state-in-effect
    setTarget(found);
  }, []);
  if (!target) { return null; }
  return <p className="mt-4" data-retired-route>
    This address belonged to the earlier research explorer, which the Worldview Explorer replaced (#2236).{" "}
    <Link className="link-quiet" href={target.href}>{target.label} →</Link>
  </p>;
}

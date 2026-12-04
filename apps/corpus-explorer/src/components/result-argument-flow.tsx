"use client";

import { useEffect, useMemo, useState } from "react";

import { ArgumentFlow } from "@/components/argument-flow";
import { restrictProjection, type ArgumentProjectionCorpus } from "@/lib/argument-projection";
import type { ResultProjectionProps } from "@/lib/result-projection";

const basePath = process.env.NEXT_PUBLIC_BASE_PATH ?? "";
let shared: Promise<ArgumentProjectionCorpus> | undefined;

function sharedProjection(version: string) {
  shared ??= fetch(`${basePath}/argument-flow-data/corpus.json?v=${encodeURIComponent(version)}`).then((response) => {
    if (!response.ok) throw new Error(`${response.status} loading the proof projection`);
    return response.json() as Promise<ArgumentProjectionCorpus>;
  });
  shared.catch(() => { shared = undefined; });
  return shared;
}

/**
 * A result's proof projection. Small projections arrive inline; large ones are
 * restricted on the client from the one shared corpus file (#2364), so the
 * static export does not repeat them in every page.
 */
export function ResultArgumentFlow({ projection, rootArgumentId, version }: {
  projection: ResultProjectionProps; rootArgumentId: string; version: string;
}) {
  const [source, setSource] = useState<ArgumentProjectionCorpus | null>(null);
  const [error, setError] = useState("");
  useEffect(() => {
    if (projection.kind !== "shared") return;
    let live = true;
    sharedProjection(version).then((data) => live && setSource(data), (cause: Error) => live && setError(cause.message));
    return () => { live = false; };
  }, [projection.kind, version]);
  const corpus = useMemo(
    () => (projection.kind === "inline" ? projection.corpus : source ? restrictProjection(source, rootArgumentId) : null),
    [projection, rootArgumentId, source],
  );
  if (corpus) return <ArgumentFlow corpus={corpus} rootArgumentId={rootArgumentId} />;
  return (
    <p className="text-sm text-[var(--muted)]" role="status">
      {error
        ? `The proof projection could not be loaded (${error}).`
        : `Loading the proof projection (${projection.kind === "shared" ? projection.argumentCount : 0} arguments)…`}
    </p>
  );
}

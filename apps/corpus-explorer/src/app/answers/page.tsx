import type { Metadata } from "next";
import { Suspense } from "react";

import { buildAssumptionTree } from "@/lib/argument-forest";
import { nameOf } from "@/lib/corpus";
import { getPropositionGraph } from "@/lib/proposition-graph-data";
import { certifiedBeliefCores, getVerifiedConfigurations } from "@/lib/verified-configurations";
import { AssumptionExplorer } from "./assumption-explorer";

export const metadata: Metadata = {
  title: "Your answers — Worldview Explorer",
  description: "Review and revise your saved answers, and follow every recorded argument route and conditional implication.",
};

/** Answer review for the Worldview Explorer (#2220, #2236): the saved belief profile as a recursive AND/OR tree. */
export default function AnswersPage() {
  const model = buildAssumptionTree(getPropositionGraph());
  const verified = getVerifiedConfigurations();
  return <article className="min-w-0">
    <h1 className="sr-only">Your answers</h1>
    <Suspense fallback={<p className="text-sm text-[var(--muted)]">Loading proposition tree…</p>}>
      <AssumptionExplorer model={model} certifiedCores={certifiedBeliefCores(verified, nameOf)} hasCertifiedEvidence={Boolean(verified)} />
    </Suspense>
  </article>;
}

import Link from "@/components/link";

import type { Corpus, CorpusResult } from "@/lib/corpus";
import { findStatement, idOf, nameOf } from "@/lib/corpus";
import { forkConsumers, forkContinuation } from "@/lib/fork-use";
import type { FrontierReport } from "@/lib/site-state";

/** Typed state of a fork use the corpus does not record; stated, never inferred. */
export function ForkScope() {
  return (
    <dl className="mt-4 grid gap-2 text-sm sm:grid-cols-[11rem_minmax(0,1fr)]">
      <dt className="text-[var(--muted)]">Coverage, exclusivity</dt>
      <dd>Not recorded as typed fields. The bound theorem&rsquo;s statement is what was checked; this page reads neither from prose.</dd>
      <dt className="text-[var(--muted)]">Branch states</dt>
      <dd>Eliminated, witnessed or unresolved under the background is not recorded per branch; the step&rsquo;s own description says how each branch is handled.</dd>
      <dt className="text-[var(--muted)]">Semantic profile</dt>
      <dd>Not recorded. The use matches the fork by exact statement ID, which does not by itself show that both sides use the same semantic profile.</dd>
    </dl>
  );
}

/** Where a branch consequence continues in the computed frontier projection. */
export function ForkContinuationNote({ corpus, report, statementId }: { corpus: Corpus; report: FrontierReport; statementId: string }) {
  const continuation = forkContinuation(report, statementId);
  return (
    <div className="mt-3 text-sm leading-6">
      <p>
        Branch consequence:{" "}
        <Link className="link-quiet font-mono text-xs break-all" href={`/statements/${statementId}`}>
          {nameOf(statementId)}
        </Link>
      </p>
      <p className="mt-1 text-[var(--muted)]">
        {continuation.reachesRoot ? "Reaches the root through recorded arguments (placement, not support)" : "Does not reach the root through recorded arguments"}
        {continuation.stages.length ? `; rests under skeleton stage ${continuation.stages.join(", ")}` : ""}.
      </p>
      {continuation.dependentStatements.length ? (
        <details className="mt-2">
          <summary className="cursor-pointer text-[var(--muted)]">
            Used as a premise on the way to {continuation.dependentStatements.length} statement{continuation.dependentStatements.length === 1 ? "" : "s"}
          </summary>
          <ul className="mt-2 space-y-1">
            {continuation.dependentStatements.map((id) => (
              <li key={id}>
                <Link className="link-quiet text-xs" href={`/statements/${id}`}>
                  {findStatement(corpus, id)?.paraphrase ?? nameOf(id)}
                </Link>
              </li>
            ))}
          </ul>
        </details>
      ) : (
        <p className="mt-1 text-[var(--muted)]">No recorded argument uses it as a premise.</p>
      )}
    </div>
  );
}

/** The converse fork-use list on a result whose conclusion a declared case split consumes. */
export function ForkUsedBy({ corpus, report, result }: { corpus: Corpus; report: FrontierReport; result: CorpusResult }) {
  const uses = forkConsumers(corpus, result);
  if (!uses.length) return null;
  return (
    <section aria-label="Fork used by" className="record-section max-w-4xl">
      <p className="eyebrow">Fork used by</p>
      <h2 className="mt-3 font-serif text-3xl tracking-[-0.03em]">Where this result is case-split</h2>
      <p className="mt-3 text-sm leading-6 text-[var(--muted)]">
        Each declared disjunction-elimination step below takes this result&rsquo;s conclusion as an exact input.
        A use counts only when a verified result binds the step; a related link or a mention in prose is not a use.
        Each use holds under the consuming theorem&rsquo;s own premises, and none establishes them.
      </p>
      {uses.map(({ step, consumers }) => (
        <div className="mt-6 border-l-2 border-[var(--accent)] pl-4" key={step.id}>
          <p className="font-mono text-xs break-all">{nameOf(step.id)} · {idOf(step.id)}</p>
          <p className="mt-3 text-sm leading-6">{step.meaning}</p>
          {consumers.length ? (
            <ul className="mt-4 space-y-3">
              {consumers.map((consumer) => (
                <li key={consumer.id}>
                  <Link className="link-quiet font-mono text-xs break-all" href={`/results/${consumer.id}`}>
                    {nameOf(consumer.id)}
                  </Link>
                  <p className="mt-1 font-mono text-xs break-all text-[var(--muted)]">{consumer.theorem}</p>
                  <p className="mt-1 text-sm text-[var(--muted)]">
                    Advertised premises: {consumer.argument.premise_statement_ids.length
                      ? consumer.argument.premise_statement_ids.map((id) => nameOf(id)).join("; ")
                      : "none advertised; inspect the theorem’s explicit quantified background"}.
                  </p>
                </li>
              ))}
            </ul>
          ) : (
            <p className="mt-4 text-sm">No verified use yet: no verified result binds this declared step.</p>
          )}
          <ForkContinuationNote corpus={corpus} report={report} statementId={step.output_statement_id} />
        </div>
      ))}
      <ForkScope />
    </section>
  );
}

import Link from "@/components/link";
import { notFound } from "next/navigation";

import { ResultArgumentFlow } from "@/components/result-argument-flow";
import { BundleAuditSection } from "@/components/bundle-audit";
import { getBundleAudit } from "@/lib/bundle-audit";
import { StrengthComparisons } from "@/components/strength-comparisons";
import { comparisonsForResult, getStrengthComparisons } from "@/lib/strength-comparisons";
import { ResultKindMark, StatementStateMark } from "@/components/state-mark";
import { StatementLink } from "@/components/statement-link";
import { TermsSection } from "@/components/terms-section";
import { claimsForResult, comparatorForResult, findResult, findStatement, getCorpus, idOf, nameOf } from "@/lib/corpus";
import { caseArgumentHref, GOD_EXISTS } from "@/lib/current-case";
import { ForkContinuationNote, ForkScope, ForkUsedBy } from "@/components/fork-use";
import { forkUses } from "@/lib/fork-use";
import { theoremInModule } from "@/lib/lean-source";
import { resultProjectionProps } from "@/lib/result-projection";
import { TRANSCRIPTION_KIND_DESCRIPTIONS, getBuildInfo, getFrontierReport, resultKind, sourceUrl, statementState } from "@/lib/site-state";

type ResultPageProps = {
  params: Promise<{ resultId: string }>;
};

export function generateStaticParams() {
  const corpus = getCorpus();
  return [
    ...corpus.results.map((result) => ({ resultId: result.id })),
    ...Array.from(corpus.supersededResults.keys(), (resultId) => ({ resultId })),
  ];
}

export default async function ResultPage({ params }: ResultPageProps) {
  const { resultId } = await params;
  const corpus = getCorpus();
  const result = findResult(corpus, resultId) ?? corpus.supersededResults.get(resultId);

  if (!result) {
    notFound();
  }

  const report = getFrontierReport();
  const kind = resultKind(report, result.id);
  const claims = claimsForResult(corpus, result);
  const comparator = comparatorForResult(result);
  const challenge = theoremInModule(result.challenge_module, result.theorem);
  const solution = theoremInModule(result.solution_module, result.theorem);
  const argument = result.argument;
  const supersession = argument.superseded;
  const conclusion = findStatement(corpus, argument.conclusion_statement_id);
  const openPremises = argument.premise_statement_ids.filter((premise) => !report.closed_statements[premise]);
  const projection = supersession ? null : resultProjectionProps(corpus, argument);
  const appliedForks = forkUses(corpus, result);
  const heuristic = kind.flag && kind.kind === "derivation";

  return (
    <article className="max-w-6xl">
      <Link className="link-quiet text-sm" href="/results">
        ← All verified arguments
      </Link>
      <div className="mt-10 flex flex-wrap items-center gap-3">
        {supersession ? <span className="eyebrow">Superseded result</span> : <ResultKindMark kind={kind} />}
        <p className="font-mono text-xs break-all text-[var(--muted)]">{result.label ?? result.id} · {idOf(result.id)}</p>
      </div>
      <h1 className="mt-5 max-w-4xl font-serif text-4xl leading-[1.02] tracking-[-0.04em] sm:text-5xl">
        {conclusion?.paraphrase ?? argument.conclusion_statement_id}
      </h1>
      <section id="lean-evidence" className="record-section max-w-4xl">
        <p className="eyebrow">Lean</p>
        <h2 className="mt-3 font-serif text-3xl tracking-[-0.03em]">The advertised theorem</h2>
        <p className="mt-3 text-sm leading-6 text-[var(--muted)]">
          As frozen in the Challenge module (with <code className="font-mono">sorry</code>). The Solution module proves the same
          statement; Comparator checks that the two agree and that the proof uses only the permitted axioms.
        </p>
        {challenge ? <pre className="lean-snippet">{challenge.snippet}</pre> : null}
        <p className="mt-3 flex flex-wrap gap-4 text-sm">
          {challenge ? (
            <a className="link-quiet" href={sourceUrl(challenge.file, challenge.line)} rel="noreferrer" target="_blank">
              Challenge ↗
            </a>
          ) : null}
          {solution ? (
            <a className="link-quiet" href={sourceUrl(solution.file, solution.line)} rel="noreferrer" target="_blank">
              Solution (proof) ↗
            </a>
          ) : null}
          <a className="link-quiet" href={sourceUrl(result.comparator_config)} rel="noreferrer" target="_blank">
            Comparator config ↗
          </a>
        </p>
        <dl className="mt-6 grid gap-4 text-sm sm:grid-cols-[11rem_minmax(0,1fr)]">
          <dt className="text-[var(--muted)]">Theorem</dt>
          <dd className="font-mono break-all">{result.theorem}</dd>
          <dt className="text-[var(--muted)]">Permitted axioms</dt>
          <dd>{comparator.permitted_axioms.length ? comparator.permitted_axioms.join(", ") : "None"}</dd>
          <dt className="text-[var(--muted)]">NanoDa kernel check</dt>
          <dd>{comparator.enable_nanoda ? "Enabled" : "Disabled"}</dd>
          {comparator.theorem_names && comparator.theorem_names.length > 1 ? (
            <>
              <dt className="text-[var(--muted)]">Also checked</dt>
              <dd className="font-mono break-all">
                {comparator.theorem_names.filter((name) => name !== result.theorem).join(", ")}
              </dd>
            </>
          ) : null}
          <dt className="text-[var(--muted)]">Gate</dt>
          <dd>Comparator, NanoDa and the premise binding check run on every change before it merges to main.</dd>
        </dl>
      </section>

      <p className="mt-6 max-w-4xl text-lg leading-8 text-[var(--muted)]">{result.meaning}</p>
      {!supersession && kind.kind === "derivation" && argument.conclusion_statement_id === GOD_EXISTS ? (
        <Link className="link-quiet mt-3 inline-block" href={caseArgumentHref(argument.id)}>Compare premise assumptions for this argument</Link>
      ) : null}

      <StrengthComparisons comparisons={comparisonsForResult(getStrengthComparisons(), result.id)} />
      <BundleAuditSection audit={getBundleAudit(result.id)} />

      <aside className="mt-10 max-w-4xl border-l-2 border-[var(--accent)] bg-[var(--callout)] px-5 py-5 text-sm leading-6 text-[var(--muted)]">
        {supersession ? (
          <>
            <p>{supersession.reason}</p>
            <Link className="link-quiet mt-3 inline-block" href={`/statements/${argument.conclusion_statement_id}`}>
              View the proposition and its current arguments
            </Link>
          </>
        ) : kind.kind === "restatement" ? (
          <>
            <strong className="font-semibold text-[var(--ink)]">Restates its conclusion.</strong> The Lean proof is verified, but
            the lemma {result.restates_conclusion?.lemma ?? "named in the record"} shows that its premises, with free parameters
            existentially closed, re-present the conclusion{result.restates_conclusion?.note ? `: ${result.restates_conclusion.note}` : "."}{" "}
            It adds no warrant beyond the conclusion itself and closes it only if every premise is closed (rule (d), #2190).
          </>
        ) : kind.kind === "transcription" ? (
          <>
            <strong className="font-semibold text-[var(--ink)]">A transcription, not a proof.</strong>{" "}
            {kind.transcription?.declared
              ? `The result record declares it (${kind.transcription.kind}): ${TRANSCRIPTION_KIND_DESCRIPTIONS[kind.transcription.kind]}`
              : kind.flag?.single_application_of
                ? `The Lean proof applies the single hypothesis ${kind.flag.single_application_of}, which already contains the conclusion.`
                : `The Lean proof only assembles the hypotheses ${(kind.flag?.assembly_of ?? []).join(", ")}.`}{" "}
            It maps the source&apos;s &ldquo;therefore&rdquo; faithfully, and it closes its conclusion only if every premise is
            closed (AGENTS.md invariant 16).
          </>
        ) : (
          <>
            <strong className="font-semibold text-[var(--ink)]">Formal consequence only.</strong> This result verifies that the
            conclusion follows from the premises below. It does not make those premises true or confirm a source reading.
            {heuristic
              ? ` Heuristic note: the proof has ${kind.flag?.proof_steps} step${kind.flag?.proof_steps === 1 ? "" : "s"}${
                  kind.flag?.goal_consequent_premises.length ? " and a premise whose consequent is the goal" : ""
                }, so check that the premises carry no more than the source says.`
              : ""}
          </>
        )}
      </aside>

      <section className="record-section max-w-4xl">
        <p className="eyebrow">Conclusion</p>
        <div className="mt-3 flex flex-wrap items-center gap-3">
          <StatementStateMark state={statementState(report, argument.conclusion_statement_id)} />
          <Link className="link-quiet font-mono text-xs" href={`/statements/${argument.conclusion_statement_id}`}>
            {nameOf(argument.conclusion_statement_id)}
          </Link>
        </div>
      </section>

      <section className="record-section max-w-4xl">
        <p className="eyebrow">
          Premises · {argument.premise_statement_ids.length} total · {openPremises.length} open
        </p>
        {argument.premise_statement_ids.length ? (
          <ul className="premise-list mt-3">
            {argument.premise_statement_ids.map((premise) => (
              <StatementLink corpus={corpus} id={premise} key={premise} report={report} />
            ))}
          </ul>
        ) : (
          <p className="mt-3 text-sm text-[var(--muted)]">None: the conclusion is a theorem of logic.</p>
        )}
        {argument.commitment_statement_ids?.length ? (
          <>
            <p className="eyebrow mt-8">Commitments shown jointly consistent</p>
            <ul className="premise-list mt-3">
              {argument.commitment_statement_ids.map((id) => (
                <StatementLink corpus={corpus} id={id} key={id} report={report} />
              ))}
            </ul>
          </>
        ) : null}
      </section>

      <div className="max-w-4xl">
        <TermsSection
          corpus={corpus}
          records={[
            argument,
            ...[argument.conclusion_statement_id, ...argument.premise_statement_ids, ...(argument.commitment_statement_ids ?? [])].flatMap(
              (id) => findStatement(corpus, id) ?? [],
            ),
          ]}
          title="Terms and senses the derivation depends on"
        />
      </div>

      {appliedForks.length ? (
        <section aria-label="Fork applied here" className="record-section max-w-4xl">
          <p className="eyebrow">Fork applied here</p>
          <h2 className="mt-3 font-serif text-3xl tracking-[-0.03em]">Certified case-split inputs</h2>
          <p className="mt-3 text-sm leading-6 text-[var(--muted)]">
            These declared disjunction-elimination steps consume the exact result inputs below.
            Follow the coverage result to inspect its theorem, background and branch scope;
            the advertised theorem above binds this use and its remaining premises.
          </p>
          {appliedForks.map(({ step, evidence }) => (
            <div className="mt-6 border-l-2 border-[var(--accent)] pl-4" key={step.id}>
              <p className="font-mono text-xs break-all">{nameOf(step.id)} · {idOf(step.id)}</p>
              <p className="mt-3 text-sm leading-6">{step.meaning}</p>
              <ul className="mt-4 space-y-3">
                {evidence.map((producer) => (
                  <li key={producer.id}>
                    <Link className="link-quiet font-mono text-xs break-all" href={`/results/${producer.id}`}>
                      {nameOf(producer.id)}
                    </Link>
                    <p className="mt-1 font-mono text-xs break-all text-[var(--muted)]">{producer.theorem}</p>
                    <p className="mt-1 text-sm text-[var(--muted)]">
                      Advertised premises: {producer.argument.premise_statement_ids.length
                        ? producer.argument.premise_statement_ids.join(", ")
                        : "none; inspect the theorem’s explicit quantified background"}.
                    </p>
                  </li>
                ))}
              </ul>
              <ForkContinuationNote corpus={corpus} report={report} statementId={step.output_statement_id} />
            </div>
          ))}
          <ForkScope />
        </section>
      ) : null}

      {supersession ? null : <ForkUsedBy corpus={corpus} report={report} result={result} />}

      {projection ? <section id="proof-projection" className="record-section">
        <p className="eyebrow">Argument composition</p>
        <h2 className="mt-3 font-serif text-3xl tracking-[-0.03em]">Proof projection</h2>
        <p className="mt-3 max-w-3xl text-sm leading-6 text-[var(--muted)]">
          Each argument is a reusable block. Expand a block to inspect its premises and inference steps.
        </p>
        <div className="mt-6">
          <ResultArgumentFlow projection={projection} rootArgumentId={result.argument_id} version={getBuildInfo().shortCommit} />
        </div>
      </section> : null}

      {claims.length ? (
        <section className="record-section max-w-4xl">
          <p className="eyebrow">Source readings of the premises</p>
          <div className="mt-4 divide-y divide-[var(--line)] border-y border-[var(--line)]">
            {claims.map((claim) => (
              <Link className="block py-5 transition hover:text-[var(--accent)]" href={`/claims/${claim.id}`} key={claim.id}>
                <p className="font-serif text-xl leading-tight">{claim.paraphrase}</p>
                <p className="mt-2 font-mono text-xs text-[var(--muted)]">
                  {nameOf(claim.id)} · {claim.locator}
                </p>
              </Link>
            ))}
          </div>
        </section>
      ) : null}
    </article>
  );
}

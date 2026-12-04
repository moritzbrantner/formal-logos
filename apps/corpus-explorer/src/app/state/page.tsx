import Link from "@/components/link";

import { DepthMark, ResultKindMark, StatementStateMark } from "@/components/state-mark";
import { findStatement, getCorpus, idOf, nameOf } from "@/lib/corpus";
import { describeDisagreement, FLOOR_BASIS_DESCRIPTIONS } from "@/lib/floor";
import {
  CLOSURE_DESCRIPTIONS,
  CLOSURE_LABELS,
  DEFAULT_ROOT_STATEMENT_ID,
  type ClosureReason,
  type FrontierItem,
  formatUtc,
  getBuildInfo,
  getFrontierReport,
  resultKind,
  rivals,
  statementState,
} from "@/lib/site-state";

const STAGE_TITLES: Record<number, string> = {
  1: "God exists",
  2: "The classical attributes",
  3: "Revelation is possible and recognizable",
  4: "Jesus' claims and the Resurrection",
  5: "Christ founded a visible Church",
  6: "That Church is the Catholic Church",
};

function Count({ label, value, note }: { label: string; value: number | string; note?: string }) {
  return (
    <div>
      <dt className="eyebrow">{label}</dt>
      <dd className="mt-1 font-serif text-4xl">{value}</dd>
      {note ? <dd className="mt-1 text-xs text-[var(--muted)]">{note}</dd> : null}
    </div>
  );
}

function PremiseRow({ item, stages }: { item: FrontierItem; stages: number[] }) {
  return (
    <li>
      <div className="flex flex-wrap items-center gap-2">
        <DepthMark depth={item.depth} />
        {stages.map((stage) => (
          <span className="eyebrow" key={stage}>
            Stage {stage}
          </span>
        ))}
        {item.transcription_only ? <span className="eyebrow">transcribed only</span> : null}
      </div>
      <Link className="mt-2 block font-serif text-xl leading-snug hover:text-[var(--accent)]" href={`/statements/${item.statement_id}`}>
        {item.paraphrase}
      </Link>
      <p className="mt-1 font-mono text-xs break-all text-[var(--muted)]">
        {idOf(item.statement_id)} · {item.transitive_dependent_arguments.length} dependent arguments
        {item.stating_claims.length ? ` · stated by ${item.stating_claims.length} source claim${item.stating_claims.length === 1 ? "" : "s"}` : ""}
        {item.supporting_claims.length ? ` · supported by ${item.supporting_claims.length}` : ""}
        {item.objections.length ? ` · ${item.objections.length} objection${item.objections.length === 1 ? "" : "s"}` : ""}
      </p>
    </li>
  );
}

export default function StatePage() {
  const corpus = getCorpus();
  const report = getFrontierReport();
  const build = getBuildInfo();
  const root = findStatement(corpus, DEFAULT_ROOT_STATEMENT_ID);
  const rootState = statementState(report, DEFAULT_ROOT_STATEMENT_ID);

  const reaching = report.items.filter((item) => item.path_to_root);
  const stagesOf = (statementId: string) => report.statement_stages[statementId] ?? [];

  // The root's paths: the route-aware upward walk of `truth frontier` (#527), not every stage member.
  const onRootPath = new Set(report.reaching_root_statements);

  const stages = report.stages.map(({ stage, statement_id: statementId }) => {
    const members = Object.entries(report.statement_stages)
      .filter(([, memberOf]) => memberOf.includes(stage))
      .map(([id]) => id);
    const closed = members.filter((id) => onRootPath.has(id) && report.closed_statements[id]);
    return {
      stage,
      statementId,
      statement: findStatement(corpus, statementId),
      state: statementState(report, statementId),
      onRoute: onRootPath.has(statementId),
      closed: closed.length,
      offRoute: members.filter((id) => !onRootPath.has(id)).length,
    };
  });
  const rootLevel = reaching.filter((item) => stagesOf(item.statement_id).length === 0);

  const rootArguments = corpus.arguments.filter((argument) => argument.conclusion_statement_id === DEFAULT_ROOT_STATEMENT_ID);
  const kinds = corpus.results.map((result) => resultKind(report, result.id));
  const derivations = kinds.filter((kind) => kind.kind === "derivation").length;
  const restatements = kinds.filter((kind) => kind.kind === "restatement").length;
  const transcriptions = kinds.length - derivations - restatements;

  const closedByReason: Partial<Record<ClosureReason, number>> = {};
  for (const [id, reason] of Object.entries(report.closed_statements)) {
    if (onRootPath.has(id)) closedByReason[reason] = (closedByReason[reason] ?? 0) + 1;
  }
  const establishedOnPath = report.established_statements.filter((id) => onRootPath.has(id)).length;
  const provedOnPath = corpus.results
    .filter((result) => resultKind(report, result.id).kind === "derivation")
    .filter((result) => onRootPath.has(result.argument.conclusion_statement_id))
    .sort((a, b) => (stagesOf(a.argument.conclusion_statement_id)[0] ?? 9) - (stagesOf(b.argument.conclusion_statement_id)[0] ?? 9) || a.id.localeCompare(b.id));

  const { alternatives, objections } = rivals(corpus, report);
  const paraphrase = (id: string) => findStatement(corpus, id)?.paraphrase ?? id;
  const sortedReaching = [...reaching].sort((a, b) => a.paraphrase.localeCompare(b.paraphrase) || a.statement_id.localeCompare(b.statement_id));

  return (
    <>
      <section className="grid gap-8 lg:grid-cols-[minmax(0,1fr)_19rem] lg:items-end">
        <div>
          <p className="eyebrow">The case for Catholicism · current state</p>
          <h1 className="mt-4 max-w-3xl font-serif text-5xl leading-[0.95] tracking-[-0.055em] sm:text-6xl">
            What is proved, and what is still open.
          </h1>
          <p className="mt-6 max-w-2xl text-lg leading-8 text-[var(--muted)]">
            Lean checks conditional consequences. Inspect the assumptions below alongside source evidence and arguments; source and closure status do not determine philosophical warrant.
          </p>
          <p className="mt-4 text-sm text-[var(--muted)]">
            As of{" "}
            <a className="link-quiet font-mono" href={`${build.repositoryUrl}/commit/${build.commit}`} rel="noreferrer" target="_blank">
              main@{build.shortCommit}
            </a>
            {build.commitTime ? `, committed ${formatUtc(build.commitTime)}` : ""}. Rebuilt on every push to main.
          </p>
        </div>
        <dl className="grid grid-cols-2 gap-x-6 gap-y-5 border-l border-[var(--line)] pl-5">
          <Count
            label="Established"
            value={report.established_statements.length}
            note={`of ${Object.keys(report.closed_statements).length} closed statements`}
          />
          <Count label="Verified derivations" value={derivations} />
          <Count label="Transcriptions" value={transcriptions} note="verified, but close nothing alone" />
          <Count label="Restatements" value={restatements} note="premises restate the conclusion; close nothing alone (#2190)" />
        </dl>
      </section>

      <aside className="mt-10 border-l-2 border-[var(--accent)] bg-[var(--callout)] px-5 py-5 text-sm leading-6 text-[var(--muted)]">
        <strong className="font-semibold text-[var(--ink)]">Three different kinds of record.</strong> A{" "}
        <em>verified derivation</em> is a Lean proof, checked by Comparator with no permitted axioms, that its conclusion
        follows from its premises. A <em>transcription</em> is also checked, but only restates a premise that already
        contains the conclusion. A <em>source reading</em> (claim) is a scholarly interpretation of a pinned passage; no
        machine checks it. Proof never makes a premise true: that is what the open premises are for.
      </aside>

      <section className="record-section">
        <p className="eyebrow">Root</p>
        <div className="mt-4 flex flex-wrap items-center gap-3">
          <StatementStateMark state={rootState} />
          <span className="font-mono text-xs text-[var(--muted)]">{idOf(DEFAULT_ROOT_STATEMENT_ID)}</span>
        </div>
        <Link className="mt-3 block max-w-4xl font-serif text-3xl leading-tight tracking-[-0.03em] hover:text-[var(--accent)]" href={`/statements/${DEFAULT_ROOT_STATEMENT_ID}`}>
          {root?.paraphrase ?? "The root statement is not in the corpus yet."}
        </Link>
        <p className="mt-4 max-w-3xl text-sm leading-6 text-[var(--muted)]">
          {rootState.kind === "closed" && rootState.established
            ? "The root is established: every premise beneath it is closed."
            : "The root is not established under the recorded closure rules. Recorded arguments that conclude the root:"}
        </p>
        {rootArguments.length ? (
          <ul className="mt-3 grid gap-2 text-sm text-[var(--muted)]">
            {rootArguments.map((argument) => {
              const result = corpus.results.find((entry) => entry.argument_id === argument.id);
              return (
                <li key={argument.id}>
                  {result ? (
                    <Link className="link-quiet font-mono text-xs" href={`/results/${result.id}`}>
                      {nameOf(argument.id)}
                    </Link>
                  ) : (
                    <span className="text-xs">{nameOf(argument.id)}</span>
                  )}
                </li>
              );
            })}
          </ul>
        ) : null}
      </section>

      <section className="record-section">
        <p className="eyebrow">The six stages</p>
        <h2 className="mt-3 font-serif text-3xl tracking-[-0.03em]">Stage by stage</h2>
        <p className="mt-3 max-w-3xl text-sm leading-6 text-[var(--muted)]">
          Each stage shows its recorded formal status and whether its conclusion lies on a route to the root.
        </p>
        <div className="mt-6">
          {stages.map((stage) => {
            return (
              <div
                className="stage-row"
                data-stage={stage.stage}
                data-stage-closed={stage.closed}
                data-stage-off-route={stage.offRoute}
                data-stage-on-route={stage.onRoute}
                key={stage.stage}
              >
                <span className="stage-number">{stage.stage}</span>
                <div>
                  <Link className="font-serif text-2xl leading-tight hover:text-[var(--accent)]" href={`/statements/${stage.statementId}`}>
                    {STAGE_TITLES[stage.stage]}
                  </Link>
                  <p className="mt-1 text-sm leading-6 text-[var(--muted)]">{stage.statement?.paraphrase}</p>
                  {stage.onRoute ? null : (
                    <p className="mt-1 text-xs leading-5 text-[var(--muted)]">
                      The root&apos;s route does not pass through this stage&apos;s conclusion.
                    </p>
                  )}
                </div>
                <div className="grid gap-2">
                  <StatementStateMark state={stage.state} />
                </div>
                <p className="text-sm leading-6 text-[var(--muted)]">
                  <span className="text-[var(--ink)]">{stage.closed}</span> closed
                  {stage.offRoute ? (
                    <>
                      {" "}
                      · <span className="text-[var(--ink)]">{stage.offRoute}</span> off the root&apos;s route
                    </>
                  ) : null}
                </p>
              </div>
            );
          })}
          {rootLevel.length ? (
            <div className="stage-row">
              <span className="stage-number">+</span>
              <div>
                <p className="font-serif text-2xl leading-tight">Bridges to the root</p>
                <p className="mt-1 text-sm leading-6 text-[var(--muted)]">Premises of the root arguments outside the six stages.</p>
              </div>
              <div />
              <p className="text-sm leading-6 text-[var(--muted)]">
                Inspect the assumptions below.
              </p>
            </div>
          ) : null}
        </div>
      </section>

      <section className="record-section">
        <p className="eyebrow">The frontier</p>
        <h2 className="mt-3 font-serif text-3xl tracking-[-0.03em]">Open premises on the way to the root</h2>
        <p className="mt-3 max-w-3xl text-sm leading-6 text-[var(--muted)]">
          <strong className="text-[var(--ink)]">Bare</strong>: no source states or supports it.{" "}
          <strong className="text-[var(--ink)]">Sourced</strong>: a source states or supports it, but it is not yet defended.
          These are source-status descriptions, not a ranking of philosophical credibility. Same list as{" "}
          <code className="font-mono">truth frontier --reaching-root</code>.
        </p>
        <ul className="premise-list mt-6">
          {sortedReaching.map((item) => (
            <PremiseRow item={item} key={item.statement_id} stages={stagesOf(item.statement_id)} />
          ))}
        </ul>
        <p className="mt-4 text-sm text-[var(--muted)]">
          To inspect other propositions, {" "}
          <Link className="link-quiet" href="/graph">
            open the graph
          </Link>
          .
        </p>
      </section>

      <section className="record-section">
        <p className="eyebrow">Closed</p>
        <h2 className="mt-3 font-serif text-3xl tracking-[-0.03em]">Closed on the root&apos;s paths</h2>
        <p className="mt-3 max-w-3xl text-sm leading-6 text-[var(--muted)]">
          A closed statement is off the frontier. It is <em>established</em> only when everything beneath it is closed too;
          most closed statements are still proved from open premises. The root&apos;s paths are the{" "}
          <span data-root-path-count={onRootPath.size}>{onRootPath.size}</span> statements whose route-aware upward walk
          reaches the root; of them, <span data-root-path-established={establishedOnPath}>{establishedOnPath}</span> are
          established.
        </p>
        <dl className="mt-6 grid gap-x-8 gap-y-4 text-sm sm:grid-cols-2 lg:grid-cols-4">
          {(Object.keys(CLOSURE_LABELS) as ClosureReason[]).map((reason) => (
            <div data-closed-count={closedByReason[reason] ?? 0} data-closed-reason={reason} key={reason}>
              <dt className="eyebrow">{CLOSURE_LABELS[reason]}</dt>
              <dd className="mt-1 font-serif text-3xl">{closedByReason[reason] ?? 0}</dd>
              <dd className="mt-1 text-xs leading-5 text-[var(--muted)]">{CLOSURE_DESCRIPTIONS[reason]}</dd>
            </div>
          ))}
        </dl>
        <div className="mt-8 grid gap-3">
          {provedOnPath.map((result) => (
            <Link className="record-link" href={`/results/${result.id}`} key={result.id}>
              <div className="flex flex-wrap items-center gap-2">
                <ResultKindMark kind={resultKind(report, result.id)} />
                {stagesOf(result.argument.conclusion_statement_id).slice(0, 1).map((stage) => (
                  <span className="eyebrow" key={stage}>
                    Stage {stage}
                  </span>
                ))}
              </div>
              <p className="mt-3 font-serif text-xl leading-snug">{paraphrase(result.argument.conclusion_statement_id)}</p>
              <p className="mt-2 font-mono text-xs text-[var(--muted)]">{idOf(result.id)}</p>
            </Link>
          ))}
        </div>
      </section>

      <section className="record-section" id="floor">
        <p className="eyebrow">The floor</p>
        <h2 className="mt-3 font-serif text-3xl tracking-[-0.03em]">Self-evident markings and their bases</h2>
        <p className="mt-3 max-w-3xl text-sm leading-6 text-[var(--muted)]">
          A self_evident marking closes its statement only while its basis criterion holds on the current records, as{" "}
          <code className="font-mono">truth frontier</code> recomputes it. Closure of the root is relative to the met
          bases that reach it.
        </p>
        {report.floor.length ? (
          <ul className="premise-list mt-6">
            {report.floor.map((entry) => (
              <li data-floor-basis={entry.basis} data-floor-met={entry.met} key={entry.statement_id}>
                <div className="flex flex-wrap items-center gap-2">
                  <span className="state-mark" data-tone={entry.met ? "self-evident" : "open"}>
                    <span className="state-mark-dot" /> {entry.met ? "Criterion holds" : "Criterion fails"}
                  </span>
                  <span className="eyebrow">{entry.basis}</span>
                  {entry.reaches_root ? <span className="eyebrow">reaches the root</span> : null}
                </div>
                <Link className="mt-2 block font-serif text-lg leading-snug hover:text-[var(--accent)]" href={`/statements/${entry.statement_id}`}>
                  {paraphrase(entry.statement_id)}
                </Link>
                <p className="mt-1 text-xs leading-5 text-[var(--muted)]">{FLOOR_BASIS_DESCRIPTIONS[entry.basis]}</p>
                {entry.reasons.length ? (
                  <p className="mt-1 text-xs leading-5 text-[var(--muted)]">Fails because: {entry.reasons.join("; ")}.</p>
                ) : null}
                <p className="mt-1 text-xs leading-5 text-[var(--muted)]">Disagreement: {describeDisagreement(entry.disagreement)}</p>
              </li>
            ))}
          </ul>
        ) : (
          <p className="mt-6 text-sm text-[var(--muted)]">No statement carries a self_evident marking.</p>
        )}
      </section>

      <section className="record-section">
        <p className="eyebrow">Rivals and objections</p>
        <h2 className="mt-3 font-serif text-3xl tracking-[-0.03em]">Alternatives, refuted and not</h2>
        <div className="mt-6 grid gap-8 lg:grid-cols-2">
          <div>
            <p className="eyebrow">Recorded alternatives ({alternatives.length})</p>
            <ul className="premise-list mt-3">
              {alternatives.map((alternative) => (
                <li key={alternative.relationId}>
                  {alternative.refutedBy.length ? (
                    <span className="state-mark" data-tone="defended">
                      <span className="state-mark-dot" /> Refuted
                    </span>
                  ) : (
                    <span className="state-mark" data-tone="open">
                      <span className="state-mark-dot" /> Not yet refuted
                    </span>
                  )}
                  <Link className="mt-2 block font-serif text-lg leading-snug hover:text-[var(--accent)]" href={`/statements/${alternative.subject}`}>
                    {paraphrase(alternative.subject)}
                  </Link>
                  <p className="mt-1 text-xs text-[var(--muted)]">
                    alternative to{" "}
                    <Link className="link-quiet" href={`/statements/${alternative.target}`}>
                      {nameOf(alternative.target)}
                    </Link>
                    {alternative.refutedBy.map((argumentId) => {
                      const result = corpus.results.find((entry) => entry.argument_id === argumentId);
                      return result ? (
                        <span key={argumentId}>
                          {" "}
                          · refuted by{" "}
                          <Link className="link-quiet font-mono" href={`/results/${result.id}`}>
                            {nameOf(argumentId)}
                          </Link>
                        </span>
                      ) : null;
                    })}
                  </p>
                </li>
              ))}
            </ul>
          </div>
          <div>
            <p className="eyebrow">Recorded objections ({objections.length})</p>
            <ul className="premise-list mt-3">
              {objections.map((objection) => (
                <li key={objection.relationId}>
                  <span className="state-mark" data-tone="objection">
                    <span className="state-mark-dot" /> Attacks
                  </span>
                  {objection.subjectKind === "statement" ? (
                    <Link className="mt-2 block font-serif text-lg leading-snug hover:text-[var(--accent)]" href={`/statements/${objection.subject}`}>
                      {paraphrase(objection.subject)}
                    </Link>
                  ) : (
                    <p className="mt-2 font-mono text-sm">{objection.subject}</p>
                  )}
                  <p className="mt-1 text-xs text-[var(--muted)]">
                    against{" "}
                    <Link className="link-quiet" href={`/statements/${objection.target}`}>
                      {nameOf(objection.target)}
                    </Link>
                  </p>
                </li>
              ))}
            </ul>
          </div>
        </div>
      </section>
    </>
  );
}

import Link from "@/components/link";
import { CRUX_LIMIT, headline, STANDING_LABELS, type Chain, type Crux, type CruxMap, type Named, type RivalEntry, type Standing, type StageGate } from "@/lib/cruxes";

const short = (id: string) => id.slice(0, 8);
const NONE = "None recorded.";

function Statement({ entry }: { entry: Named }) {
  return <Link className="link-quiet" href={`/statements/${entry.id}`}>{entry.label}</Link>;
}
function Attempt({ entry, text }: { entry: Named; text?: string }) {
  return <Link className="link-quiet" href={`/attempts/${entry.id}`} title={entry.label}>{text ?? entry.label}</Link>;
}
function standingText(standing: Standing | null) {
  return standing ? STANDING_LABELS[standing] : "no verified result";
}
function gateText(gates: Array<{ stage: number; needs: number; of: number }>, stages: CruxMap["stages"]) {
  return gates.map((gate) => `${stages.find((stage) => stage.stage === gate.stage)?.name ?? `stage ${gate.stage}`}: ${gate.needs} of ${gate.of}`).join(" · ");
}

function ChainView({ chain, gate }: { chain: Chain; gate: StageGate }) {
  const body = <ol className="mt-2 ml-5 list-decimal text-sm">
    <li><Statement entry={gate.destination} /> <span className="text-[var(--muted)]">(stage {gate.stage} conclusion)</span></li>
    {chain.hops.map((hop, index) => <li className="mt-1" key={`${hop.argument.id}/${hop.premise.id}`}>
      <span className="text-[var(--muted)]">by {index === 0 && chain.routes.length > 1
        ? `each of the ${chain.routes.length} arguments above`
        : <><Link className="link-quiet" href={`/arguments?a=${hop.argument.id}`}>{hop.argument.label}</Link> ({standingText(hop.standing)})</>}, from </span>
      <Statement entry={hop.premise} />{index === chain.hops.length - 1 ? <strong> · this crux</strong> : null}
    </li>)}
  </ol>;
  const routes = <ul className="mt-1 ml-5 list-disc text-sm">{chain.routes.map((route) => <li key={route.id}>
    <Link className="link-quiet" href={`/arguments?a=${route.id}`}>{route.label}</Link> <span className="text-[var(--muted)]">({standingText(route.standing)})</span>
  </li>)}</ul>;
  const summary = `${chain.routes.length} ${chain.routes.length === 1 ? "argument" : "arguments"} for the conclusion · ${chain.hops.length} ${chain.hops.length === 1 ? "step" : "steps"} down, entering at “${chain.hops[0].premise.label}”`;
  // A long chain is collapsed; a direct premise of one argument is short enough to stay open.
  return <details className="mt-3" open={chain.hops.length <= 2 && chain.routes.length <= 2}>
    <summary className="cursor-pointer text-sm">{summary}</summary>
    {routes}
    {body}
  </details>;
}

function Rivals({ entries, empty }: { entries: RivalEntry[]; empty: string }) {
  if (!entries.length) return <p className="mt-1 text-sm">{empty}</p>;
  return <ul className="mt-1 ml-5 list-disc text-sm">{entries.map((entry) => <li className="mt-1" key={entry.relationId}>
    {entry.href ? <Link className="link-quiet" href={entry.href}>{entry.subject.label}</Link> : entry.subject.label}
    {entry.kind !== "statement" ? <span className="text-[var(--muted)]"> ({entry.kind})</span> : null}
    {entry.note ? <> — {entry.note}</> : <span className="text-[var(--muted)]"> — no price or parity point recorded on the relation</span>}
    {entry.kind === "statement" ? <span className="text-[var(--muted)]"> {entry.refutedBy.length
      ? `Refutation recorded: ${entry.refutedBy.map((argument) => `${argument.label}${argument.verified ? "" : " (unverified)"}`).join("; ")}.`
      : "No refutation recorded."}</span> : null}
  </li>)}</ul>;
}

function CruxSection({ crux, view }: { crux: Crux; view: CruxMap }) {
  const { statement, judgment } = crux;
  const supported = crux.derivations.filter((entry) => entry.standing === "conditionally_supported");
  const connected = crux.derivations.filter((entry) => entry.standing === "connected_only");
  const planned = crux.derivations.filter((entry) => entry.standing === "planned");
  const results = (entries: Crux["derivations"]) => entries.length
    ? entries.map((entry, index) => <span key={entry.result.id}>{index ? "; " : ""}<Link className="link-quiet" href={`/results/${entry.result.id}`}>{entry.result.label}</Link>{entry.provenance ? ` (${entry.provenance.replaceAll("_", " ")})` : ""}</span>)
    : "none";
  return <section className="record-section" id={`crux-${statement.id}`}>
    <h2 className="eyebrow">Crux {crux.rank} · needed by {crux.gated} routes ({gateText(crux.stages, view.stages)})</h2>
    <h3 className="mt-3 font-serif text-2xl">{statement.paraphrase}</h3>
    <p className="mt-2 text-sm">{statement.label !== statement.paraphrase ? <>With sense labels: {statement.label} · </> : null}
      <Statement entry={{ id: statement.id, label: "Statement" }} /> · <Link className="link-quiet" href={`/dossiers/${statement.id}`}>Dossier</Link> · <code>{short(statement.id)}</code></p>

    <h4 className="mt-5 font-medium">Senses</h4>
    {crux.senses.length ? <ul className="mt-1 ml-5 list-disc text-sm">{crux.senses.map((sense) => <li className="mt-1" key={sense.id}>
      <Link className="link-quiet" href={`/definitions/${sense.id}`}>{sense.label}</Link>: {sense.definition}</li>)}</ul>
      : <p className="mt-1 text-sm">No sense definition is linked from this statement.</p>}
    {crux.disambiguations.length ? <p className="mt-1 text-sm">Disambiguations: {crux.disambiguations.map((entry, index) =>
      <span key={entry.id}>{index ? " · " : ""}<Link className="link-quiet" href={`/disambiguations/${entry.id}`}>{entry.label}</Link></span>)}</p> : null}

    <h4 className="mt-5 font-medium">The chain leading up to it</h4>
    {crux.stages.map((gate) => <div className="mt-2" key={gate.stage}>
      <p className="text-sm"><strong>To {gate.name}.</strong> Every proof of {gate.needs} of the {gate.of} recorded routes needs this premise; {gate.uses} use it in some proof.{" "}
        {gate.chains.length ? "Each chain below is the shortest descent through verified derivations from one argument for the conclusion; arguments that descend alike share a chain." : "No chain through recorded verified derivations reaches it from this conclusion."}</p>
      {gate.chains.map((chain) => <ChainView chain={chain} gate={gate} key={`${chain.routes[0].id}/${chain.hops.length}`} />)}
    </div>)}

    <h4 className="mt-5 font-medium">Formal status</h4>
    <p className="mt-1 text-sm">Open premise ({crux.depth}); {crux.consumingArguments} arguments take it as a premise. A direct assumption remains an option beside any derivation. Formal status is not recorded warrant.</p>
    <ul className="mt-1 ml-5 list-disc text-sm">
      <li>Established: no.</li>
      <li>Conditionally supported by a substantive derivation: {results(supported)}.</li>
      <li>Connected only: {results(connected)}.</li>
      <li>Planned: {results(planned)}.</li>
    </ul>

    <h4 className="mt-5 font-medium">Recorded judgment</h4>
    {judgment ? <>
      <p className="mt-1 text-sm">{judgment.date} · {judgment.review === "accepted_qualified" ? "accepted with qualifications" : judgment.review.replaceAll("_", " ")} · {judgment.publication} · source record: <Attempt entry={judgment.attempt} /></p>
      <p className="mt-2 text-sm"><strong>Scope. </strong>{judgment.scope}</p>
      <p className="mt-2 whitespace-pre-wrap leading-7">{judgment.assessment}</p>
      <p className="mt-2 text-sm">Last recorded entry on this premise: {crux.lastMoved}. {crux.timeline.length > 1 ? "All entries, newest first:" : "No earlier assessment or revision of it is recorded."}</p>
      {crux.timeline.length > 1 ? <ul className="mt-1 ml-5 list-disc text-sm">{crux.timeline.map((entry, index) => <li key={`${entry.attempt.id}/${entry.kind}/${index}`}>
        {entry.date} · {entry.kind === "current" ? "scoped assessment" : entry.kind === "earlier" ? "earlier assessment" : "revision"} · <Attempt entry={entry.attempt} text={short(entry.attempt.id)} /> — {headline(entry.text)}</li>)}</ul> : null}
    </> : <p className="mt-1 text-sm">No scoped current assessment covers this premise.</p>}

    <h4 className="mt-5 font-medium">Standing rivals</h4>
    <p className="mt-1 text-sm font-medium">Rival statements</p>
    <Rivals entries={crux.alternatives} empty={NONE} />
    <p className="mt-2 text-sm font-medium">Objections</p>
    <Rivals entries={crux.objections} empty={NONE} />
    <p className="mt-2 text-sm font-medium">Checked sense and rival comparisons</p>
    {crux.comparisons.length ? <ul className="mt-1 ml-5 list-disc text-sm">{crux.comparisons.map((entry, index) => <li className="mt-1" key={`${entry.resultId}/${index}`}>
      <Statement entry={entry.rival} /> · <strong>{entry.cell.outcome}</strong>{entry.sense ? <> on {entry.sense.label}</> : null} (<Link className="link-quiet" href={`/results/${entry.resultId}`}>result</Link>).
      {entry.cell.gap ? ` Gap: ${entry.cell.gap}` : ""}{entry.cell.witness ? ` Witness: ${entry.cell.witness}` : ""} Next step: {entry.cell.next_step}</li>)}</ul>
      : <p className="mt-1 text-sm">{NONE}</p>}
    <p className="mt-2 text-sm font-medium">Diagnostics, controls and countermodels that test it</p>
    {crux.diagnostics.length ? <ul className="mt-1 ml-5 list-disc text-sm">{crux.diagnostics.map((entry) => <li className="mt-1" key={entry.relationId}>
      {entry.href ? <Link className="link-quiet" href={entry.href}>{entry.subject.label}</Link> : entry.subject.label}{entry.note ? ` — ${entry.note}` : ""}</li>)}</ul>
      : <p className="mt-1 text-sm">{NONE}</p>}
    <p className="mt-1 text-sm text-[var(--muted)]">A model or control is a fact about one formal interpretation: it shows what a derivation needs there, not that the premise is doubtful.</p>

    <h4 className="mt-5 font-medium">Angles tried</h4>
    <ul className="mt-1 ml-5 list-disc text-sm">{crux.angles.map((angle) => <li className="mt-1" key={angle.kind}>
      <strong>{angle.kind}</strong>: {angle.attempts.length ? null : "none recorded."}
      {angle.attempts.length ? <ul className="ml-5 list-[circle]">{angle.attempts.map((attempt) => <li key={attempt.id}>
        {attempt.date} · {attempt.outcome} · <Attempt entry={attempt} />{attempt.outcome === "blocked" && attempt.blocker ? <span className="text-[var(--muted)]"> Blocker: {headline(attempt.blocker, 220)}</span> : null}</li>)}</ul> : null}
    </li>)}</ul>
    <p className="mt-2 text-sm font-medium">Criteria-profile comparisons (Pareto and stopping-rule dominance)</p>
    {crux.dominance.length ? <ul className="mt-1 ml-5 list-disc text-sm">{crux.dominance.map((entry) => <li className="mt-1" key={entry.statement.id}>
      <Statement entry={entry.statement} /> — recorded profile and comparison: {entry.profile} <span className="text-[var(--muted)]">Linked through {entry.via.map((via) => `${via.kind} ${short(via.id)}`).join(", ")}.</span></li>)}</ul>
      : <p className="mt-1 text-sm">None recorded: no dominance result is linked to this premise by an attempt, relation or argument.</p>}

    <h4 className="mt-5 font-medium">Next test</h4>
    {crux.nextTest ? <p className="mt-1 whitespace-pre-wrap text-sm">{crux.nextTest.text} <span className="text-[var(--muted)]">({crux.nextTest.date}, <Attempt entry={crux.nextTest.attempt} text={short(crux.nextTest.attempt.id)} />)</span></p>
      : <p className="mt-1 text-sm">{NONE}</p>}

    <h4 className="mt-5 font-medium">Not recorded for this crux</h4>
    {crux.missing.length ? <ul className="mt-1 ml-5 list-disc text-sm">{crux.missing.map((entry) => <li key={entry}>{entry}</li>)}</ul>
      : <p className="mt-1 text-sm">Every part of this section is backed by a record.</p>}
  </section>;
}

export function CruxMapView({ view }: { view: CruxMap }) {
  return <article className="max-w-5xl [overflow-wrap:anywhere]">
    <h1 className="font-serif text-4xl">Cruxes</h1>
    <p className="mt-4 text-xl">Where the case for God’s existence and the divine attributes stands, by the open premises its routes share.</p>
    <p className="mt-4">A crux is an open premise that every proof of a recorded route to a stage conclusion needs. The page follows {view.stages.map((stage, index) =>
      <span key={stage.stage}>{index ? " and " : ""}<Statement entry={stage.destination} /> (stage {stage.stage}, {stage.routes} routes)</span>)}; premises are ordered by how many of those routes need them, and the first {CRUX_LIMIT} are shown in full.</p>
    <p className="mt-3 text-sm text-[var(--muted)]">The order is computed by <code>truth bottlenecks</code> from the argument records. It shows shared dependency: where one answer bears on many routes. It is not a measure of progress or of philosophical strength, and a premise outside the list is not thereby better supported. Formal status and recorded judgment are shown separately for each crux. <Link className="link-quiet" href="/case/god-exists">The current case for God’s existence</Link> lists the routes themselves.</p>

    <section className="record-section" id="overview">
      <h2 className="eyebrow">Overview</h2>
      <ol className="mt-3 ml-5 list-decimal">{view.cruxes.map((crux) => <li className="mt-3" key={crux.statement.id}>
        <a className="link-quiet font-medium" href={`#crux-${crux.statement.id}`}>{crux.statement.label}</a>
        <p className="text-sm"><strong>Judgment: </strong>{crux.judgment ? headline(crux.judgment.assessment) : "none recorded."}</p>
        <p className="text-sm text-[var(--muted)]">Last entry {crux.lastMoved ?? "none"} · needed by {crux.gated} routes ({gateText(crux.stages, view.stages)}) · <code>{short(crux.statement.id)}</code></p>
      </li>)}</ol>
      {view.tiedAtCut ? <p className="mt-3 text-sm">{view.tiedAtCut} further {view.tiedAtCut === 1 ? "premise is" : "premises are"} needed by as many routes as the last crux shown; the cut between them follows the report’s tie-break (consuming arguments, dependents, id) and means nothing more.</p> : null}
    </section>

    {view.cruxes.map((crux) => <CruxSection crux={crux} key={crux.statement.id} view={view} />)}

    <section className="record-section" id="further">
      <h2 className="eyebrow">Further shared open premises</h2>
      <p className="mt-3 text-sm">The next premises in the same order, with the routes whose every proof needs them.{view.furtherOmitted ? ` ${view.furtherOmitted} more follow.` : ""}</p>
      <ul className="mt-2 text-sm">{view.further.map((entry) => <li className="mt-2" key={entry.statement.id}>
        <Link className="link-quiet" href={`/dossiers/${entry.statement.id}`}>{entry.statement.label}</Link>
        <span className="text-[var(--muted)]"> · {gateText(entry.stages, view.stages)} · {entry.depth} · last assessment entry {entry.lastMoved ?? "none"}</span></li>)}</ul>
      {!view.further.length ? <p className="mt-2 text-sm">{NONE}</p> : null}
    </section>

    <section className="record-section" id="recent">
      <h2 className="eyebrow">Recent judgments elsewhere in the case</h2>
      <p className="mt-3 text-sm">The latest scoped assessments on statements that the routes to these conclusions use but that are not among the cruxes above. Research on one route’s own premise appears here, not in the shared list.</p>
      <ul className="mt-2 text-sm">{view.recent.map((entry) => <li className="mt-3" key={entry.attempt.id}>
        {entry.date} · <Attempt entry={entry.attempt} />{entry.dominance ? <strong> · criteria-profile comparison</strong> : null}
        <p><strong>Judgment: </strong>{entry.headline}</p>
        <p className="text-[var(--muted)]">On {entry.statements.map((statement, index) => <span key={statement.id}>{index ? "; " : ""}<Statement entry={statement} /></span>)}{entry.more ? ` and ${entry.more} more` : ""} · {entry.review.replaceAll("_", " ")}</p>
      </li>)}</ul>
      {!view.recent.length ? <p className="mt-2 text-sm">{NONE}</p> : null}
    </section>
  </article>;
}

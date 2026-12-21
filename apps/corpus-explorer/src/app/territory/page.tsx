import type { Metadata } from "next";
import type { ReactNode } from "react";

import { LeanDeclarationLink } from "@/components/lean-declaration-link";
import Link from "@/components/link";
import { idOf, nameOf } from "@/lib/corpus";
import { getBuildInfo, sourceUrl } from "@/lib/site-state";
import {
  getTerritoryReport,
  territoryView,
  witnessModels,
  type MatrixRow,
  type StatingAuthor,
  type TerritoryConflict,
  type TerritoryPosition,
  type TerritoryWitness,
} from "@/lib/territory";

export const metadata: Metadata = {
  title: "Territory — Formal Logos",
  description: "Conditional positions computed from certified conflicts, entailments, models and claims; no worldview is named or decided.",
};

const th = "border-b border-[var(--line-strong)] py-2 pr-4 align-bottom font-medium";
const td = "border-b border-[var(--line)] py-2 pr-4 align-top";

function Statement({ id }: { id: string }) {
  return <span className="block">
    <Link className="link-quiet" href={`/statements/${id}`}>{nameOf(id)}</Link>
    <span className="block font-mono text-xs break-all text-[var(--muted)]">{idOf(id)}</span>
  </span>;
}

function Statements({ ids, empty = "none" }: { ids: string[]; empty?: string }) {
  if (!ids.length) return <span className="text-[var(--muted)]">{empty}</span>;
  return <ul className="grid gap-1">{ids.map((id) => <li key={id}><Statement id={id} /></li>)}</ul>;
}

function PositionIds({ ids }: { ids: string[] }) {
  if (!ids.length) return <span className="text-[var(--muted)]">none</span>;
  return <span className="font-mono text-xs">{ids.map((id, index) => <span key={id}>{index ? ", " : ""}<a className="link-quiet" href={`#${id}`}>{id}</a></span>)}</span>;
}

function Conflict({ conflict }: { conflict: TerritoryConflict }) {
  return <div className="text-sm">
    <p><span className="font-medium">Certified {conflict.kind === "refutes" ? "refutation" : "core"}</span>
      {conflict.relation_id ? <> · relation <span className="font-mono text-xs">{conflict.relation_id}</span></> : null}
    </p>
    <p className="mt-1">Jointly excluded:</p>
    <Statements ids={conflict.core_statement_ids} />
    <p className="mt-1">Verified by {conflict.result_ids.map((id, index) => <span key={id}>{index ? ", " : ""}<Link className="link-quiet" href={`/results/${id}`}>{nameOf(id)}</Link> <span className="font-mono text-xs text-[var(--muted)]">{idOf(id)}</span></span>)}</p>
  </div>;
}

function Witness({ witness }: { witness: TerritoryWitness }) {
  if (witness.kind === "model") {
    const model = witnessModels().get(witness.id);
    if (!model) return <span className="font-mono text-xs">model {witness.id}</span>;
    return <span className="block text-sm">
      Model <a className="link-quiet" href={sourceUrl(model.file)} rel="noreferrer" target="_blank">{model.label}</a>
      <span className="block text-xs text-[var(--muted)]">Interpretation (vocabulary) <span className="font-mono">{model.vocabulary || "unrecorded"}</span> · <LeanDeclarationLink name={model.lean_declaration} /> · <span className="font-mono">{idOf(witness.id)}</span></span>
    </span>;
  }
  return <span className="block text-sm">
    Consistency result <Link className="link-quiet" href={`/results/${witness.id}`}>{nameOf(witness.id)}</Link>
    <span className="block font-mono text-xs text-[var(--muted)]">{idOf(witness.id)}</span>
  </span>;
}

function Authors({ authors }: { authors: StatingAuthor[] }) {
  if (!authors.length) return <span className="text-[var(--muted)]">no stating claim recorded</span>;
  return <ul className="grid gap-1">{authors.map((author) => <li key={author.author}>
    {author.author}{author.covers_all ? " (covers every atom)" : " (covers some atoms)"}:{" "}
    {author.claim_ids.map((id, index) => <span key={id}>{index ? ", " : ""}<Link className="link-quiet" href={`/claims/${id}`}>{nameOf(id)}</Link></span>)}
  </li>)}</ul>;
}

function Position({ position, inRows }: { position: TerritoryPosition; inRows: string[] }) {
  const extra = inRows.filter((id) => !position.atom_ids.includes(id));
  return <li className="border-l-2 border-[var(--line)] pl-4" id={position.id}>
    <p className="font-mono text-sm">{position.id} <span className="text-[var(--muted)]">· {position.status === "witnessed" ? "witnessed" : "not known inconsistent"}</span></p>
    <div className="mt-2 grid gap-3 text-sm md:grid-cols-2">
      <div><p className="font-medium">Atoms ({position.atom_ids.length})</p><Statements ids={position.atom_ids} /></div>
      <div>
        <p className="font-medium">Witnesses</p>
        {position.witnesses.length ? position.witnesses.map((witness) => <Witness key={witness.id} witness={witness} />)
          : <span className="text-[var(--muted)]">none: no registered model or consistency result satisfies this set. This is unresolved, not consistent.</span>}
        <p className="mt-2 font-medium">Stating claims</p>
        <Authors authors={position.stating_authors} />
        {position.entailed_statement_ids.length ? <><p className="mt-2 font-medium">Entailed by verified results</p><Statements ids={position.entailed_statement_ids} /></> : null}
        {position.excluded_atom_ids.length ? <><p className="mt-2 font-medium">Excluded atoms of its component</p><Statements ids={position.excluded_atom_ids} /></> : null}
        {extra.length ? <><p className="mt-2 font-medium">Further matrix rows marked in</p><Statements ids={extra} /></> : null}
      </div>
    </div>
  </li>;
}

function RowTable({ rows, extra }: { rows: MatrixRow[]; extra: { heading: string; cell: (row: MatrixRow) => ReactNode } }) {
  return <div className="mt-4 overflow-x-auto"><table className="w-full text-left text-sm">
    <thead><tr>
      <th className={th}>Root-path premise</th>
      <th className={th}>In</th>
      <th className={th}>Out</th>
      <th className={th}>{extra.heading}</th>
      <th className={th}>Root routes · dependents</th>
    </tr></thead>
    <tbody>{rows.map((row) => <tr key={row.statement_id}>
      <td className={td}><Statement id={row.statement_id} /></td>
      <td className={td}><PositionIds ids={row.in_position_ids} /></td>
      <td className={td}><PositionIds ids={row.out_position_ids} /></td>
      <td className={td}>{extra.cell(row)}</td>
      <td className={`${td} whitespace-nowrap`}>{row.routes} · {row.transitive_dependents}</td>
    </tr>)}</tbody>
  </table></div>;
}

const compact = "w-full text-left text-sm [&_td]:border-b [&_td]:border-[var(--line)] [&_td]:py-1 [&_td]:pr-3 [&_td]:align-top [&_th]:border-b [&_th]:border-[var(--line-strong)] [&_th]:py-1 [&_th]:pr-3 [&_th]:font-medium";

/** A statement in one line: label linked, exact ID in the tooltip (the long lists stay light). */
function Brief({ id }: { id: string }) {
  return <Link className="link-quiet" href={`/statements/${id}`} title={`${idOf(id)} · ${id}`}>{nameOf(id)}</Link>;
}
function Briefs({ ids }: { ids: string[] }) {
  return <>{ids.map((id, index) => <span key={id}>{index ? "; " : ""}<Brief id={id} /></span>)}</>;
}

function Collapsed({ summary, children }: { summary: string; children: ReactNode }) {
  return <details className="mt-4"><summary className="cursor-pointer text-sm font-medium">{summary}</summary><div className="mt-3">{children}</div></details>;
}

/** The territory matrix (#512, #1564): a presentation of `truth territory --json`, which alone computes it. */
export default function TerritoryPage() {
  const report = getTerritoryReport();
  const view = territoryView(report);
  const build = getBuildInfo();
  const counts = report.classification_counts;
  return <article className="max-w-6xl [overflow-wrap:anywhere]">
    <h1 className="font-serif text-4xl">Territory</h1>
    <p className="mt-4 max-w-3xl text-xl">Which premises on the root&apos;s routes certified conflicts split, which are not split, and which no recorded evidence reaches. Positions here are computed, carry IDs rather than names, and decide no worldview.</p>

    <section className="record-section">
      <h2 className="font-serif text-2xl">What this is computed from</h2>
      <p className="mt-3 max-w-3xl">{report.scope}</p>
      <ul className="mt-3 max-w-3xl list-disc pl-6 text-sm">
        <li><span className="font-medium">Witnessed:</span> a registered model or consistency result satisfies every atom of the position, under that model&apos;s interpretation only.</li>
        <li><span className="font-medium">Not known inconsistent:</span> no certified conflict lies inside the position and nothing witnesses it. This is unresolved; it is not shown to be consistent.</li>
        <li><span className="font-medium">Certified elimination:</span> a verified result derives a conflict from a set of atoms, so no position holds all of them. It holds under that result&apos;s premises and vocabulary, and establishes none of the premises.</li>
      </ul>
      <dl className="mt-4 grid max-w-3xl grid-cols-[max-content_1fr] gap-x-4 gap-y-1 text-sm">
        <dt className="font-medium">Revision</dt><dd><a className="link-quiet font-mono" href={`${build.repositoryUrl}/commit/${build.commit}`}>{build.commit}</a></dd>
        <dt className="font-medium">Input identity</dt><dd className="font-mono">{report.input_identity}</dd>
        <dt className="font-medium">Root</dt><dd><Statement id={report.root} /></dd>
        <dt className="font-medium">Universe</dt><dd>{report.universe.length} atoms from {report.inputs.seed_statement_ids.length} root-path premises and {report.inputs.rival_statement_ids.length} recorded rivals; {String(report.bounds.universe)}</dd>
        <dt className="font-medium">Evidence read</dt><dd>{report.inputs.certified_cores} certified cores, {report.inputs.entailment_result_ids} verified entailments, {report.inputs.witnesses} witnesses</dd>
        <dt className="font-medium">Enumeration</dt><dd>{String(report.bounds.enumeration)}</dd>
        <dt className="font-medium">Bounds</dt><dd className="font-mono text-xs">{Object.entries(report.bounds).filter(([, value]) => typeof value !== "string").map(([key, value]) => `${key} ${String(value)}`).join(" · ")}</dd>
        <dt className="font-medium">Truncated</dt><dd>{view.truncations.length ? view.truncations.join(", ") : "nothing"}</dd>
        <dt className="font-medium">Positions</dt><dd>{view.positions.witnessed.length} witnessed, {view.positions.not_known_inconsistent.length} not known inconsistent; {report.global_positions.count} global combinations ({report.global_positions.enumerated} enumerated)</dd>
        <dt className="font-medium">Matrix rows</dt><dd>{counts.split ?? 0} split, {counts.contested_uncertified ?? 0} contested without a certified conflict, {counts.common_ground_candidate ?? 0} common-ground candidates, {counts.unwitnessed ?? 0} unwitnessed, {counts.outside_bound ?? 0} outside the bound</dd>
        <dt className="font-medium">Defects</dt><dd>{report.defects.length ? JSON.stringify(report.defects) : "none"}</dd>
      </dl>
      {view.truncations.includes("universe_truncated") ? <p className="mt-3 max-w-3xl text-sm">The atom universe reached its bound, so {counts.outside_bound ?? 0} root-path premises are outside it. Their matrix values are not computed here; nothing follows about them from this page.</p> : null}
      <p className="mt-3 max-w-3xl text-sm text-[var(--muted)]">Attestation lists recorded claims grouped by author, not that author&apos;s whole position. Where rival sources are sparse, &ldquo;no recorded rival&rdquo; usually means not yet examined. Exact theorem-to-core backfill (#548), the rival classes (#1565) and the Rust port (#954) are tracked separately.</p>
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">Certified eliminations</h2>
      <p className="mt-3 max-w-3xl">The conflicts inside the universe. They are the only source of an <span className="font-medium">out</span> value in the matrix.</p>
      {report.conflicts.length ? <ul className="mt-4 grid gap-4">{report.conflicts.map((conflict) => <li className="border-l-2 border-[var(--line)] pl-4" key={[...conflict.result_ids, conflict.relation_id ?? ""].join(":")}><Conflict conflict={conflict} /></li>)}</ul>
        : <p className="mt-3 text-[var(--muted)]">No certified conflict lies inside the universe.</p>}
      {view.conflictComponents.length ? <div className="mt-4 text-sm">{view.conflictComponents.map((component) => <p className="mt-1" key={component.index}>
        Component {component.index}: {component.atom_ids.length} atoms, positions <PositionIds ids={component.position_ids} />
        {component.eliminated_atom_ids.length ? <>; atoms in no position: {component.eliminated_atom_ids.map(nameOf).join(", ")}</> : null}
      </p>)}</div> : null}
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">Split rows</h2>
      <p className="mt-3 max-w-3xl">Root-path premises that some positions hold and others exclude, ranked by root routes and dependents. These are where the conflicts above divide the computed positions.</p>
      {view.rows.split.length ? <RowTable extra={{ heading: "Excluding conflicts", cell: (row) => (row.excluding_conflicts ?? []).map((conflict) => <Conflict conflict={conflict} key={conflict.result_ids.join(":")} />) }} rows={view.rows.split} />
        : <p className="mt-3 text-[var(--muted)]">None at this revision.</p>}
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">Contested without a certified conflict</h2>
      <p className="mt-3 max-w-3xl">A rival is recorded, but no verified result derives a conflict between them, so the matrix cannot split the row.</p>
      {view.rows.contested_uncertified.length ? <RowTable extra={{ heading: "Recorded rivals", cell: (row) => <Statements ids={row.rivals.map((rival) => rival.statement_id)} /> }} rows={view.rows.contested_uncertified} />
        : <p className="mt-3 text-[var(--muted)]">None at this revision.</p>}
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">Common-ground candidates</h2>
      <p className="mt-3 max-w-3xl">In every position of their component, witnessed at least once, with no recorded rival. They are candidates only: marking one as common ground needs proponent claims and a disagreement record (#501, #378).</p>
      {view.rows.common_ground_candidate.length ? <RowTable extra={{ heading: "Witnessed in", cell: (row) => <PositionIds ids={row.witnessed_in_position_ids ?? []} /> }} rows={view.rows.common_ground_candidate} />
        : <p className="mt-3 text-[var(--muted)]">None at this revision.</p>}
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">Unknowns</h2>
      <p className="mt-3 max-w-3xl">Rows inside the universe that nothing witnesses, and rows outside the bound. Both are open: the absence of a witness is not inconsistency.</p>
      <Collapsed summary={`Unwitnessed rows (${view.rows.unwitnessed.length})`}>
        <div className="overflow-x-auto"><table className={compact}>
          <thead><tr><th>Root-path premise</th><th>In</th><th>Authors stating it</th><th>Routes · dependents</th></tr></thead>
          <tbody>{view.rows.unwitnessed.map((row) => <tr key={row.statement_id}>
            <td><Brief id={row.statement_id} /></td>
            <td><PositionIds ids={row.in_position_ids} /></td>
            <td>{row.stating_authors.join(", ")}</td>
            <td>{row.routes} · {row.transitive_dependents}</td>
          </tr>)}</tbody>
        </table></div>
      </Collapsed>
      <Collapsed summary={`Outside the bound (${view.rows.outside_bound.length})`}>
        <ul className="grid gap-1 text-sm">{view.rows.outside_bound.map((row) => <li key={row.statement_id}><Brief id={row.statement_id} /> <span className="text-[var(--muted)]">· {row.routes} · {row.transitive_dependents}</span></li>)}</ul>
      </Collapsed>
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">Positions</h2>
      <p className="mt-3 max-w-3xl">Each local position is a maximal set of atoms of one component containing no certified conflict, closed under verified entailment. Its ID is a hash of its atoms.</p>
      <h3 className="mt-6 font-medium">Witnessed ({view.positions.witnessed.length})</h3>
      <ul className="mt-3 grid gap-5">{view.positions.witnessed.map((position) => <Position inRows={view.inRows.get(position.id) ?? []} key={position.id} position={position} />)}</ul>
      <Collapsed summary={`Not known inconsistent (${view.positions.not_known_inconsistent.length})`}>
        <p className="text-sm text-[var(--muted)]">No registered model or consistency result satisfies any of these sets. Each is unresolved, not shown consistent.</p>
        <div className="mt-2 overflow-x-auto"><table className={compact}>
          <thead><tr><th>Position</th><th>Atoms</th><th>Entailed by verified results</th><th>Excluded atoms</th><th>Authors stating atoms</th></tr></thead>
          <tbody>{view.positions.not_known_inconsistent.map((position) => <tr id={position.id} key={position.id}>
            <td className="font-mono text-xs">{position.id}</td>
            <td><Briefs ids={position.atom_ids} /></td>
            <td><Briefs ids={position.entailed_statement_ids} /></td>
            <td><Briefs ids={position.excluded_atom_ids} /></td>
            <td>{position.stating_authors.map((item) => item.author).join(", ")}</td>
          </tr>)}</tbody>
        </table></div>
      </Collapsed>
      <p className="mt-8 text-sm">Computed by <a className="link-quiet font-mono" href={sourceUrl("truth/src/territory.rs")}>truth territory</a>; method in the <a className="link-quiet" href={sourceUrl("docs/configuration-elimination-loop.md")}>configuration elimination loop</a>.</p>
    </section>
  </article>;
}

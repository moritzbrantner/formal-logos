import Link from "@/components/link";
import { notFound } from "next/navigation";

import { LeanDeclarationLink } from "@/components/lean-declaration-link";
import { getCorpus, idOf, nameOf, resultsForArgument, type Corpus } from "@/lib/corpus";
import { disambiguationView, findDisambiguation, senseById, type SenseView } from "@/lib/terms";

type DisambiguationPageProps = {
  params: Promise<{ disambiguationId: string }>;
};

export function generateStaticParams() {
  return getCorpus().disambiguations.map((disambiguation) => ({ disambiguationId: disambiguation.id }));
}

/** An argument has no page of its own: link its first result, else name it. */
function ArgumentRef({ corpus, id }: { corpus: Corpus; id: string }) {
  const results = resultsForArgument(corpus, id);
  return results.length ? (
    <Link className="link-quiet" href={`/results/${results[0].id}`} title={idOf(id)}>{nameOf(id)}</Link>
  ) : (
    <span title={idOf(id)}>{nameOf(id)}</span>
  );
}

function senseName(corpus: Corpus, senseId: string) {
  return senseById(corpus, senseId)?.sense.label ?? senseId;
}

function Sense({ corpus, view }: { corpus: Corpus; view: SenseView }) {
  const { sense, definition, uses, selectedBy } = view;
  const used = uses.statements.length + uses.arguments.length + uses.claims.length + selectedBy.length;
  return (
    <li className="border-t border-[var(--line)] py-5" data-retired={view.retired ? "true" : "false"} id={sense.id}>
      <div className="flex flex-wrap items-baseline gap-x-3 gap-y-1">
        <h3 className="font-mono text-lg">{sense.label}</h3>
        {view.retired ? <span className="eyebrow">Retired · {sense.retired?.category.replaceAll("_", " ")}</span> : null}
        <span className="font-mono text-xs break-all text-[var(--muted)]">{sense.id}</span>
      </div>
      {definition ? (
        <p className="mt-2 text-sm leading-6">
          <Link className="font-serif text-base hover:text-[var(--accent)]" href={`/definitions/${definition.id}`}>{definition.term}</Link>{" "}
          <span className="eyebrow">{definition.basis}</span> {definition.definition}
        </p>
      ) : (
        <p className="mt-2 text-sm text-[var(--muted)]">Definition {sense.definition_id} is not in the corpus.</p>
      )}
      {view.retired && sense.retired ? (
        <p className="mt-2 text-sm leading-6" data-retired-reason>
          <span className="eyebrow">Why retired</span> {sense.retired.reason}
          {sense.retired.reference ? <span className="text-[var(--muted)]"> ({sense.retired.reference})</span> : null}
          {sense.duplicate_of ? <> Duplicate of <a className="link-quiet font-mono" href={`#${sense.duplicate_of}`}>{senseName(corpus, sense.duplicate_of)}</a>.</> : null}
        </p>
      ) : null}
      <dl className="mt-3 grid gap-2 text-sm sm:grid-cols-[10rem_1fr]">
        <dt className="text-[var(--muted)]">Lean declaration</dt>
        <dd>
          {sense.lean_declaration ? <LeanDeclarationLink name={sense.lean_declaration} /> : <span className="text-[var(--muted)]">none recorded</span>}
          {view.withoutLeanDeclaration ? <span className="ml-2 text-xs text-[var(--muted)]">(legacy allowlist: sense without a distinct Lean declaration)</span> : null}
        </dd>
        {sense.lean_parameters?.length ? (
          <>
            <dt className="text-[var(--muted)]">Parameter tags</dt>
            <dd>
              <ul className="grid gap-1">
                {sense.lean_parameters.map((tag) => (
                  <li key={`${tag.declaration}:${tag.parameter}`}>
                    <span className="font-mono text-xs">{tag.parameter}</span> in <LeanDeclarationLink name={tag.declaration} />
                    {tag.arguments?.length ? <span className="text-xs text-[var(--muted)]"> ({tag.arguments.join(", ")})</span> : null}
                  </li>
                ))}
              </ul>
            </dd>
          </>
        ) : null}
        <dt className="text-[var(--muted)]">Uses</dt>
        <dd>
          {used ? (
            <ul className="grid gap-1">
              {selectedBy.map((argument) => (
                <li key={`select:${argument.id}`}><span className="eyebrow">selects</span> <ArgumentRef corpus={corpus} id={argument.id} /></li>
              ))}
              {uses.arguments.map((argument) => (
                <li key={`argument:${argument.id}`}><span className="eyebrow">argument</span> <ArgumentRef corpus={corpus} id={argument.id} /></li>
              ))}
              {uses.statements.map((statement) => (
                <li key={`statement:${statement.id}`}>
                  <span className="eyebrow">statement</span>{" "}
                  <Link className="link-quiet" href={`/statements/${statement.id}`} title={idOf(statement.id)}>{nameOf(statement.id)}</Link>
                </li>
              ))}
              {uses.claims.map((claim) => (
                <li key={`claim:${claim.id}`}>
                  <span className="eyebrow">claim</span> <Link className="link-quiet" href={`/claims/${claim.id}`}>{nameOf(claim.id)}</Link>
                </li>
              ))}
            </ul>
          ) : (
            <span className="text-[var(--muted)]">No record links or selects this sense.</span>
          )}
        </dd>
      </dl>
    </li>
  );
}

export default async function DisambiguationPage({ params }: DisambiguationPageProps) {
  const { disambiguationId } = await params;
  const corpus = getCorpus();
  const disambiguation = findDisambiguation(corpus, disambiguationId);
  if (!disambiguation) {
    notFound();
  }
  const view = disambiguationView(corpus, disambiguation);
  const active = view.senses.filter((entry) => !entry.retired);
  const retired = view.senses.filter((entry) => entry.retired);

  return (
    <article className="max-w-5xl [overflow-wrap:anywhere]">
      <Link className="link-quiet text-sm" href="/disambiguations">← Disambiguations</Link>
      <div className="mt-10 flex flex-wrap items-center gap-3">
        <span className="eyebrow">Disambiguation · {disambiguation.term_label ?? disambiguation.term}</span>
        <p className="font-mono text-xs break-all text-[var(--muted)]">{idOf(disambiguation.id)}</p>
      </div>
      <h1 className="mt-5 font-serif text-4xl leading-[1.02] tracking-[-0.04em] sm:text-5xl">{disambiguation.label ?? disambiguation.term}</h1>
      <p className="mt-3 text-sm text-[var(--muted)]">Term: {disambiguation.term}</p>

      <section className="record-section">
        <h2 className="eyebrow">Resolution</h2>
        <p className="mt-3 leading-7">{disambiguation.resolution}</p>
        {disambiguation.coverage_statement_id || disambiguation.exclusivity_statement_id ? (
          <p className="mt-3 text-sm">
            {disambiguation.coverage_statement_id ? <>Coverage: <Link className="link-quiet" href={`/statements/${disambiguation.coverage_statement_id}`}>{nameOf(disambiguation.coverage_statement_id)}</Link>. </> : null}
            {disambiguation.exclusivity_statement_id ? <>Exclusivity: <Link className="link-quiet" href={`/statements/${disambiguation.exclusivity_statement_id}`}>{nameOf(disambiguation.exclusivity_statement_id)}</Link>.</> : null}
          </p>
        ) : null}
      </section>

      <section className="record-section" aria-labelledby="senses-heading">
        <h2 className="eyebrow" id="senses-heading">Senses ({active.length})</h2>
        <ul className="mt-3">{active.map((entry) => <Sense corpus={corpus} key={entry.sense.id} view={entry} />)}</ul>
        {retired.length ? (
          <>
            <h2 className="eyebrow mt-8">Retired entries ({retired.length})</h2>
            <p className="mt-2 text-sm text-[var(--muted)]">
              A retired entry keeps its uuid and label, which stay reserved, but it is no longer a sense of the term.
            </p>
            <ul className="mt-3">{retired.map((entry) => <Sense corpus={corpus} key={entry.sense.id} view={entry} />)}</ul>
          </>
        ) : null}
      </section>

      <section className="record-section" aria-labelledby="bridges-heading">
        <h2 className="eyebrow" id="bridges-heading">Declared bridges</h2>
        {view.bridges.length ? (
          <ul className="mt-3 grid gap-2 text-sm">
            {view.bridges.map((bridge, index) => (
              <li key={`${bridge.argumentId}:${index}`}>
                <span className="font-mono">{senseName(corpus, bridge.from)} → {senseName(corpus, bridge.to)}</span> in{" "}
                <ArgumentRef corpus={corpus} id={bridge.argumentId} />
                {bridge.statementId ? <> through <Link className="link-quiet" href={`/statements/${bridge.statementId}`}>{nameOf(bridge.statementId)}</Link></> : null}
              </li>
            ))}
          </ul>
        ) : (
          <p className="mt-3 text-sm text-[var(--muted)]">No argument declares a bridge between senses of this term.</p>
        )}
      </section>

      <section className="record-section" aria-labelledby="allowlist-heading">
        <h2 className="eyebrow" id="allowlist-heading">Legacy allowlist</h2>
        <p className="mt-2 text-sm text-[var(--muted)]">
          Arguments that already mixed senses of this term when the sense rules were introduced. The list may only shrink (#1233).
        </p>
        {view.allowlist.length ? (
          <ul className="mt-3 grid gap-2 text-sm">
            {view.allowlist.map((entry) => (
              <li key={entry.argumentId}>
                <ArgumentRef corpus={corpus} id={entry.argumentId} />{" "}
                <span className="font-mono text-xs">{entry.senseIds.map((id) => senseName(corpus, id)).join(" + ")}</span>
              </li>
            ))}
          </ul>
        ) : (
          <p className="mt-3 text-sm">No allowlist entry for this term.</p>
        )}
      </section>

      {view.lexicon.length ? (
        <section className="record-section">
          <h2 className="eyebrow">Lexicon entries</h2>
          <ul className="mt-3 flex flex-wrap gap-x-4 gap-y-2 text-sm">
            {view.lexicon.map((entry) => (
              <li key={entry.id}><Link className="link-quiet" href={`/lexicon/${entry.id}`}>{entry.lemma}</Link> <span className="text-xs text-[var(--muted)]">({entry.class})</span></li>
            ))}
          </ul>
        </section>
      ) : null}
    </article>
  );
}

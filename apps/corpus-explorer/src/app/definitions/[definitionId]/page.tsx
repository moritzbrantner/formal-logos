import Link from "@/components/link";
import { notFound } from "next/navigation";

import { LeanDeclarationLink } from "@/components/lean-declaration-link";
import { StatementLink } from "@/components/statement-link";
import { disambiguationsForDefinition, findClaim, findDefinition, findSource, getCorpus, resultsForArgument, usesOfTerm, idOf, nameOf } from "@/lib/corpus";
import { leanIndex } from "@/lib/lean-source";
import { lexiconForDefinition, sensesOfDefinition } from "@/lib/terms";
import { getFrontierReport, sourceUrl } from "@/lib/site-state";

type DefinitionPageProps = {
  params: Promise<{ definitionId: string }>;
};

export function generateStaticParams() {
  return getCorpus().definitions.map((definition) => ({ definitionId: definition.id }));
}

export default async function DefinitionPage({ params }: DefinitionPageProps) {
  const { definitionId } = await params;
  const corpus = getCorpus();
  const definition = findDefinition(corpus, definitionId);
  if (!definition) {
    notFound();
  }
  const report = getFrontierReport();
  const lean = definition.lean_declaration ? leanIndex().get(definition.lean_declaration) : undefined;
  const disambiguations = disambiguationsForDefinition(corpus, definition.id);
  const uses = usesOfTerm(corpus, "definition_ids", definition.id);
  const senses = sensesOfDefinition(corpus, definition.id);
  const lexicon = lexiconForDefinition(corpus, definition.id);

  return (
    <article className="max-w-5xl">
      <Link className="link-quiet text-sm" href="/definitions">
        ← Definitions
      </Link>
      <div className="mt-10 flex flex-wrap items-center gap-3">
        <span className="eyebrow">{definition.basis === "sourced" ? "Sourced definition" : "Stipulative definition"}</span>
        <p className="font-mono text-xs break-all text-[var(--muted)]">{idOf(definition.id)}</p>
      </div>
      <h1 className="mt-5 font-serif text-4xl leading-[1.02] tracking-[-0.04em] sm:text-5xl">{definition.term}</h1>
      <p className="mt-6 text-lg leading-8">{definition.definition}</p>
      {definition.note ? <p className="mt-4 text-sm leading-6 text-[var(--muted)]">{definition.note}</p> : null}

      <section className="record-section">
        <p className="eyebrow">Source</p>
        {definition.claim_ids?.length ? (
          <div className="mt-4 divide-y divide-[var(--line)] border-y border-[var(--line)]">
            {definition.claim_ids.map((id) => {
              const claim = findClaim(corpus, id);
              const source = claim ? findSource(corpus, claim.source_id) : undefined;
              return (
                <Link className="block py-4 transition hover:text-[var(--accent)]" href={`/claims/${id}`} key={id}>
                  <span className="mt-1 block font-serif text-lg">
                    {source ? `${source.author}, ${source.work}` : claim?.source_id} · {claim?.locator}
                  </span>
                  <span className="mt-1 block text-sm leading-6 text-[var(--muted)]">{claim?.interpretation}</span>
                  <span className="mt-1 block font-mono text-xs text-[var(--muted)]">{id}</span>
                </Link>
              );
            })}
          </div>
        ) : (
          <p className="mt-3 text-sm text-[var(--muted)]">Stipulated; the note above says why and what would source it.</p>
        )}
      </section>

      <section className="record-section [overflow-wrap:anywhere]" aria-labelledby="sense-heading">
        <h2 className="eyebrow" id="sense-heading">Sense of a disambiguated term</h2>
        {senses.length ? (
          <ul className="mt-3 grid gap-4">
            {senses.map(({ disambiguation, sense }) => (
              <li data-sense-label={sense.label} key={`${disambiguation.id}:${sense.id}`}>
                <p>
                  <span className="font-mono">{sense.label}</span>
                  {sense.retired ? <span className="ml-2 eyebrow">retired · {sense.retired.category.replaceAll("_", " ")}</span> : null}{" "}
                  of{" "}
                  <Link className="font-serif text-lg hover:text-[var(--accent)]" href={`/disambiguations/${disambiguation.id}#${sense.id}`}>
                    {disambiguation.label ?? disambiguation.term}
                  </Link>
                </p>
                <p className="mt-1 font-mono text-xs break-all text-[var(--muted)]">sense {sense.id}</p>
                {sense.retired ? <p className="mt-1 text-sm leading-6">{sense.retired.reason}</p> : null}
                {sense.lean_declaration && sense.lean_declaration !== definition.lean_declaration ? (
                  <p className="mt-1 text-sm">Sense declaration: <LeanDeclarationLink name={sense.lean_declaration} /></p>
                ) : null}
                {sense.lean_parameters?.length ? (
                  <p className="mt-1 text-sm">
                    Parameter tags:{" "}
                    {sense.lean_parameters.map((tag, index) => (
                      <span key={`${tag.declaration}:${tag.parameter}`}>
                        {index ? " · " : ""}
                        <span className="font-mono text-xs">{tag.parameter}</span> in <LeanDeclarationLink name={tag.declaration} />
                      </span>
                    ))}
                  </p>
                ) : null}
                <p className="mt-1 text-xs text-[var(--muted)]">
                  Other senses:{" "}
                  {(disambiguation.senses ?? [])
                    .filter((other) => other.id !== sense.id && !other.retired)
                    .map((other, index) => (
                      <span key={other.id}>
                        {index ? " · " : ""}
                        <Link className="link-quiet" href={`/definitions/${other.definition_id}`}>{other.label}</Link>
                      </span>
                    ))}
                </p>
              </li>
            ))}
          </ul>
        ) : disambiguations.length ? (
          <ul className="mt-3 grid gap-2 text-sm">
            {disambiguations.map((disambiguation) => (
              <li key={disambiguation.id}>
                Listed by <Link className="link-quiet" href={`/disambiguations/${disambiguation.id}`}>{disambiguation.label ?? disambiguation.term}</Link>
              </li>
            ))}
          </ul>
        ) : (
          <p className="mt-3 text-sm text-[var(--muted)]">Not registered as a sense of an ambiguous term.</p>
        )}
        {lexicon.length ? (
          <p className="mt-4 text-sm">
            Lexicon:{" "}
            {lexicon.map((entry, index) => (
              <span key={entry.id}>
                {index ? " · " : ""}
                <Link className="link-quiet" href={`/lexicon/${entry.id}`}>{entry.lemma}</Link>
              </span>
            ))}
          </p>
        ) : null}
      </section>

      <section className="record-section">
        <p className="eyebrow">Used by</p>
        {uses.statements.length || uses.arguments.length || uses.claims.length ? (
          <>
            <ul className="premise-list mt-3">
              {uses.statements.map((statement) => (
                <StatementLink corpus={corpus} id={statement.id} key={statement.id} report={report} />
              ))}
            </ul>
            <ul className="mt-4 grid gap-2 text-sm">
              {uses.arguments.map((argument) => {
                const results = resultsForArgument(corpus, argument.id);
                return (
                  <li key={argument.id}>
                    <span className="eyebrow">argument</span>{" "}
                    {results.length ? (
                      <Link className="link-quiet font-mono text-xs" href={`/results/${results[0].id}`}>
                        {nameOf(argument.id)}
                      </Link>
                    ) : (
                      <span className="text-xs">{nameOf(argument.id)}</span>
                    )}
                  </li>
                );
              })}
              {uses.claims.map((claim) => (
                <li key={claim.id}>
                  <span className="eyebrow">claim</span>{" "}
                  <Link className="link-quiet font-mono text-xs" href={`/claims/${claim.id}`}>
                    {nameOf(claim.id)}
                  </Link>
                </li>
              ))}
            </ul>
          </>
        ) : (
          <p className="mt-3 text-sm text-[var(--muted)]">Linked only as a sense of a disambiguation.</p>
        )}
      </section>

      <section className="record-section">
        <p className="eyebrow">Lean declaration</p>
        {definition.lean_declaration ? (
          <>
            <p className="mt-3 font-mono text-sm break-all">{definition.lean_declaration}</p>
            {lean ? (
              <>
                <pre className="lean-snippet">{lean.snippet}</pre>
                <a className="link-quiet mt-2 inline-block text-sm" href={lean.sourceUrl ?? sourceUrl(lean.file, lean.line)} rel="noreferrer" target="_blank">
                  {lean.file}:{lean.line} ↗
                </a>
              </>
            ) : null}
          </>
        ) : (
          <p className="mt-3 text-sm text-[var(--muted)]">No Lean declaration is recorded for this sense.</p>
        )}
      </section>
    </article>
  );
}

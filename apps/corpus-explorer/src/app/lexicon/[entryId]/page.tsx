import Link from "@/components/link";
import { notFound } from "next/navigation";

import { findDefinition, getCorpus } from "@/lib/corpus";
import { findDisambiguation, findLexiconEntry, sensesOfDefinition, termIndex } from "@/lib/terms";

type LexiconEntryPageProps = {
  params: Promise<{ entryId: string }>;
};

export function generateStaticParams() {
  return termIndex(getCorpus()).lexicon.map((entry) => ({ entryId: entry.id }));
}

export default async function LexiconEntryPage({ params }: LexiconEntryPageProps) {
  const { entryId } = await params;
  const corpus = getCorpus();
  const entry = findLexiconEntry(corpus, entryId);
  if (!entry) {
    notFound();
  }

  return (
    <article className="max-w-4xl [overflow-wrap:anywhere]">
      <Link className="link-quiet text-sm" href="/lexicon">← Lexicon</Link>
      <div className="mt-10 flex flex-wrap items-center gap-3">
        <span className="eyebrow">Lexicon · {entry.class}{entry.category ? ` · ${entry.category}` : ""}</span>
        <p className="font-mono text-xs break-all text-[var(--muted)]">{entry.id}</p>
      </div>
      <h1 className="mt-5 font-serif text-5xl tracking-[-0.04em]">{entry.lemma}</h1>
      {entry.gloss ? <p className="mt-6 text-lg leading-8">{entry.gloss}</p> : null}
      {entry.note ? <p className="mt-4 text-sm leading-6 text-[var(--muted)]">{entry.note}</p> : null}

      <dl className="record-section grid gap-3 text-sm sm:grid-cols-[10rem_1fr]">
        <dt className="text-[var(--muted)]">Label</dt>
        <dd>{entry.label}</dd>
        <dt className="text-[var(--muted)]">Class</dt>
        <dd>{entry.class}</dd>
        <dt className="text-[var(--muted)]">Forms</dt>
        <dd>{entry.forms?.length ? entry.forms.join(", ") : <span className="text-[var(--muted)]">no other forms recorded</span>}</dd>
        {entry.technical_separation ? (
          <>
            <dt className="text-[var(--muted)]">Technical separation</dt>
            <dd>{entry.technical_separation}</dd>
          </>
        ) : null}
      </dl>

      <section className="record-section">
        <h2 className="eyebrow">Definitions and senses</h2>
        {entry.definition_ids?.length || entry.disambiguation_ids?.length ? (
          <ul className="mt-3 grid gap-3 text-sm">
            {(entry.disambiguation_ids ?? []).map((id) => {
              const disambiguation = findDisambiguation(corpus, id);
              return (
                <li key={id}>
                  <span className="eyebrow">disambiguation</span>{" "}
                  <Link className="link-quiet" href={`/disambiguations/${id}`}>{disambiguation?.label ?? id}</Link>
                  {disambiguation?.senses?.length ? (
                    <span className="ml-2 font-mono text-xs text-[var(--muted)]">
                      {disambiguation.senses.filter((sense) => !sense.retired).map((sense) => sense.label).join(" · ")}
                    </span>
                  ) : null}
                </li>
              );
            })}
            {(entry.definition_ids ?? []).map((id) => {
              const definition = findDefinition(corpus, id);
              const senses = sensesOfDefinition(corpus, id);
              return (
                <li key={id}>
                  <span className="eyebrow">definition</span>{" "}
                  <Link className="link-quiet" href={`/definitions/${id}`}>{definition?.term ?? id}</Link>
                  {senses.length ? <span className="ml-2 font-mono text-xs text-[var(--muted)]">{senses.map(({ sense }) => sense.label).join(" · ")}</span> : null}
                  {definition ? <p className="mt-1 leading-6 text-[var(--muted)]">{definition.definition}</p> : null}
                </li>
              );
            })}
          </ul>
        ) : (
          <p className="mt-3 text-sm text-[var(--muted)]">
            {entry.class === "technical" ? "No definition or sense is linked to this entry yet." : "An ordinary word, used in its everyday sense; no definition is linked."}
          </p>
        )}
      </section>
    </article>
  );
}

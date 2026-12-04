import Link from "@/components/link";

import { RecordFinder } from "@/components/record-finder";
import { getCorpus } from "@/lib/corpus";
import { getBuildInfo } from "@/lib/site-state";

export default function DefinitionsPage() {
  const corpus = getCorpus();
  const sourced = corpus.definitions.filter((definition) => definition.basis === "sourced").length;

  return (
    <section className="max-w-4xl">
      <p className="eyebrow">Terms</p>
      <h1 className="mt-4 font-serif text-5xl tracking-[-0.05em] sm:text-6xl">Definitions</h1>
      <p className="mt-6 max-w-3xl text-lg leading-8 text-[var(--muted)]">
        What the words in a statement or argument mean. A definition fixes one sense of a term and is either sourced from
        claims or marked stipulative. When a term has several senses, its{" "}
        <Link className="link-quiet" href="/disambiguations">disambiguation</Link> lists them as TERM_n senses and says which
        sense each use takes. The <Link className="link-quiet" href="/lexicon">lexicon</Link> records the plain words of the
        corpus prose.
      </p>
      <p className="mt-4 text-sm text-[var(--muted)]">
        {corpus.definitions.length} definitions ({sourced} sourced, {corpus.definitions.length - sourced} stipulative) ·{" "}
        {corpus.disambiguations.length} disambiguations
      </p>
      <RecordFinder
        facets={[
          { key: "basis", label: "Basis" },
          { key: "sense", label: "Sense" },
          { key: "lean", label: "Lean" },
        ]}
        file="definitions.json"
        hrefBase="/definitions"
        label="Find a definition"
        version={getBuildInfo().shortCommit}
      />
    </section>
  );
}

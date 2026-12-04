import Link from "@/components/link";

import { RecordFinder } from "@/components/record-finder";
import { getCorpus } from "@/lib/corpus";
import { getBuildInfo } from "@/lib/site-state";

export default function DisambiguationsPage() {
  const corpus = getCorpus();
  const senses = corpus.disambiguations.reduce((sum, entry) => sum + (entry.senses ?? []).length, 0);
  return (
    <section className="max-w-4xl">
      <p className="eyebrow">Terms</p>
      <h1 className="mt-4 font-serif text-5xl tracking-[-0.05em] sm:text-6xl">Disambiguations</h1>
      <p className="mt-6 max-w-3xl text-lg leading-8 text-[var(--muted)]">
        A disambiguation lists the senses of an ambiguous term. Each sense has a stable label (TERM_n), a uuid, a{" "}
        <Link className="link-quiet" href="/definitions">definition</Link> and, where one exists, a distinct Lean declaration,
        so that passing from one sense to another is a type error unless a bridge premise states it. Its page shows which
        arguments use each sense, the declared bridges, and the legacy allowlist entries that still mix senses of the term.
      </p>
      <p className="mt-4 text-sm text-[var(--muted)]">
        {corpus.disambiguations.length} disambiguations · {senses} registered sense entries, retired ones included
      </p>
      <RecordFinder
        facets={[
          { key: "retired", label: "Retired senses" },
          { key: "allowlist", label: "Allowlist" },
        ]}
        file="disambiguations.json"
        hrefBase="/disambiguations"
        label="Find a disambiguation"
        version={getBuildInfo().shortCommit}
      />
    </section>
  );
}

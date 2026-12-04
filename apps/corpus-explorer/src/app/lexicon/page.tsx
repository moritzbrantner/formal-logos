import Link from "@/components/link";

import { RecordFinder } from "@/components/record-finder";
import { getCorpus } from "@/lib/corpus";
import { getBuildInfo } from "@/lib/site-state";
import { termIndex } from "@/lib/terms";

export default function LexiconPage() {
  const lexicon = termIndex(getCorpus()).lexicon;
  const classes = new Map<string, number>();
  for (const entry of lexicon) classes.set(entry.class, (classes.get(entry.class) ?? 0) + 1);
  return (
    <section className="max-w-4xl">
      <p className="eyebrow">Terms</p>
      <h1 className="mt-4 font-serif text-5xl tracking-[-0.05em] sm:text-6xl">Lexicon</h1>
      <p className="mt-6 max-w-3xl text-lg leading-8 text-[var(--muted)]">
        The words of the corpus prose (#1652). Each entry gives a lemma, its word class, its inflected forms and a gloss.
        A technical entry links the <Link className="link-quiet" href="/definitions">definitions</Link> or{" "}
        <Link className="link-quiet" href="/disambiguations">disambiguations</Link> that fix its meaning; an ordinary word is
        used in its everyday sense.
      </p>
      <p className="mt-4 text-sm text-[var(--muted)]">
        {lexicon.length} entries · {[...classes.entries()].sort().map(([name, count]) => `${count} ${name}`).join(" · ")}
      </p>
      <RecordFinder
        facets={[
          { key: "class", label: "Class" },
          { key: "linked", label: "Links" },
        ]}
        file="lexicon.json"
        hrefBase="/lexicon"
        label="Find a word"
        version={getBuildInfo().shortCommit}
      />
    </section>
  );
}

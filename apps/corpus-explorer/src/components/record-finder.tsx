"use client";

import Link from "@/components/link";
import { useEffect, useMemo, useState } from "react";

import { filterFinderEntries, type FinderEntry, type FinderFacet } from "@/lib/record-finder";

const basePath = process.env.NEXT_PUBLIC_BASE_PATH ?? "";
const PAGE = 60;

/**
 * A searchable, filterable index of many small records (#2364). The entries come
 * from one static JSON file fetched once, so the index page itself stays small
 * however many definitions, senses or lexicon entries the corpus holds.
 */
export function RecordFinder({ file, version, facets, label, hrefBase }: {
  file: string; version: string; facets: FinderFacet[]; label: string; hrefBase: string;
}) {
  const [entries, setEntries] = useState<FinderEntry[] | null>(null);
  const [error, setError] = useState("");
  const [query, setQuery] = useState("");
  const [selected, setSelected] = useState<Record<string, string>>({});
  const [shown, setShown] = useState(PAGE);
  useEffect(() => {
    const initial = new URLSearchParams(window.location.search).get("q");
    // The query string is only known in the browser, after the static page loads.
    // eslint-disable-next-line react-hooks/set-state-in-effect
    if (initial) setQuery(initial);
    let live = true;
    fetch(`${basePath}/term-data/${file}?v=${encodeURIComponent(version)}`)
      .then((response) => {
        if (!response.ok) throw new Error(`${response.status} loading ${file}`);
        return response.json() as Promise<FinderEntry[]>;
      })
      .then((data) => live && setEntries(data), (cause: Error) => live && setError(cause.message));
    return () => { live = false; };
  }, [file, version]);
  const matches = useMemo(() => (entries ? filterFinderEntries(entries, query, selected) : []), [entries, query, selected]);
  const values = (facet: FinderFacet) => [...new Set((entries ?? []).map((entry) => entry.facets[facet.key]).filter(Boolean))].sort();

  return (
    <section className="record-section [overflow-wrap:anywhere]">
      <div className="grid gap-3 sm:grid-cols-[1fr_auto]">
        <label className="block text-sm">
          {label}
          <input
            className="mt-1 block w-full rounded border border-[var(--line)] bg-[var(--paper)] p-2"
            onChange={(event) => { setQuery(event.target.value); setShown(PAGE); }}
            placeholder="Search by word, label or text"
            type="search"
            value={query}
          />
        </label>
        <div className="flex flex-wrap gap-3">
          {facets.map((facet) => (
            <label className="block text-sm" key={facet.key}>
              {facet.label}
              <select
                className="mt-1 block rounded border border-[var(--line)] bg-[var(--paper)] p-2"
                onChange={(event) => { setSelected({ ...selected, [facet.key]: event.target.value }); setShown(PAGE); }}
                value={selected[facet.key] ?? ""}
              >
                <option value="">All</option>
                {values(facet).map((value) => <option key={value} value={value}>{value}</option>)}
              </select>
            </label>
          ))}
        </div>
      </div>
      {error ? <p className="mt-4 text-sm" role="alert">The index could not be loaded ({error}).</p> : null}
      {!entries && !error ? <p className="mt-4 text-sm text-[var(--muted)]" role="status">Loading the index…</p> : null}
      {entries ? (
        <>
          <p className="mt-4 text-sm text-[var(--muted)]" role="status">
            {matches.length} of {entries.length} {matches.length === 1 ? "entry" : "entries"}
          </p>
          <ul className="mt-3 divide-y divide-[var(--line)] border-y border-[var(--line)]" data-finder-results>
            {matches.slice(0, shown).map((entry) => (
              <li key={entry.id}>
                <Link className="block py-3 transition hover:text-[var(--accent)]" href={`${hrefBase}/${entry.id}`}>
                  <span className="font-serif text-lg">{entry.title}</span>
                  {entry.badges.length ? <span className="ml-2 eyebrow">{entry.badges.join(" · ")}</span> : null}
                  {entry.text ? <span className="mt-1 block text-sm leading-6 text-[var(--muted)]">{entry.text}</span> : null}
                </Link>
              </li>
            ))}
          </ul>
          {matches.length > shown ? (
            <button className="mt-4 text-sm link-quiet" onClick={() => setShown(shown + PAGE)} type="button">
              Show {Math.min(PAGE, matches.length - shown)} more
            </button>
          ) : null}
        </>
      ) : null}
    </section>
  );
}

/** One row of a searchable record index (#2364): what the row shows and what it can be filtered by. */
export type FinderEntry = {
  id: string;
  title: string;
  /** Short tags shown beside the title (basis, class, sense labels). */
  badges: string[];
  /** A one-line excerpt; the full text stays on the record's page. */
  text: string;
  /** Extra searchable words that are not shown (aliases, forms, uuids). */
  search: string;
  /** Facet key → value, for the filter menus. */
  facets: Record<string, string>;
};

export type FinderFacet = { key: string; label: string };

/** Entries matching every word of the query (in any field) and every selected facet value. */
export function filterFinderEntries(entries: FinderEntry[], query: string, selected: Record<string, string>) {
  const words = query.toLowerCase().split(/\s+/).filter(Boolean);
  const facets = Object.entries(selected).filter(([, value]) => value);
  return entries.filter((entry) => {
    if (facets.some(([key, value]) => entry.facets[key] !== value)) return false;
    if (!words.length) return true;
    const haystack = `${entry.title} ${entry.badges.join(" ")} ${entry.text} ${entry.search}`.toLowerCase();
    return words.every((word) => haystack.includes(word));
  });
}

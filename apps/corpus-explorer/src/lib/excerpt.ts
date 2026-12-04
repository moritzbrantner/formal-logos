/** A one-line excerpt for index rows and cross-links: the full text stays on the record's own page (#2364). */
export function excerpt(text: string | undefined, length = 220) {
  if (!text) return "";
  const flat = text.replace(/\s+/g, " ").trim();
  return flat.length > length ? `${flat.slice(0, length).trimEnd()}…` : flat;
}

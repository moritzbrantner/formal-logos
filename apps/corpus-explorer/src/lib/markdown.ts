/**
 * A reader for the small part of Markdown that `docs/method.md` uses:
 * headings, paragraphs, bullet and numbered lists, tables, and inline bold,
 * code and links. It exists so the method page shows the binding text itself
 * and not a copy of it.
 */

export type Inline =
  | { kind: "text"; text: string }
  | { kind: "bold"; children: Inline[] }
  | { kind: "code"; text: string }
  | { kind: "link"; href: string; children: Inline[] };

export type Block =
  | { kind: "heading"; level: number; id: string; children: Inline[] }
  | { kind: "paragraph"; children: Inline[] }
  | { kind: "list"; ordered: boolean; items: Inline[][] }
  | { kind: "table"; head: Inline[][]; rows: Inline[][][] };

export function parseInline(text: string): Inline[] {
  const out: Inline[] = [];
  const pattern = /\*\*(.+?)\*\*|`([^`]+)`|\[([^\]]+)\]\(([^)]+)\)/g;
  let last = 0;
  for (const match of text.matchAll(pattern)) {
    if (match.index > last) out.push({ kind: "text", text: text.slice(last, match.index) });
    if (match[1] !== undefined) out.push({ kind: "bold", children: parseInline(match[1]) });
    else if (match[2] !== undefined) out.push({ kind: "code", text: match[2] });
    else out.push({ kind: "link", href: match[4], children: parseInline(match[3]) });
    last = match.index + match[0].length;
  }
  if (last < text.length) out.push({ kind: "text", text: text.slice(last) });
  return out;
}

export function plainText(inline: Inline[]): string {
  return inline.map((node) => (node.kind === "text" || node.kind === "code" ? node.text : plainText(node.children))).join("");
}

export function slug(text: string) {
  return text.toLowerCase().replace(/[^a-z0-9]+/g, "-").replace(/^-|-$/g, "");
}

const cells = (line: string) => line.trim().replace(/^\||\|$/g, "").split("|").map((cell) => parseInline(cell.trim()));
const bullet = /^- (.*)$/;
const numbered = /^\d+\. (.*)$/;

export function parseMarkdown(source: string): Block[] {
  const lines = source.split("\n");
  const blocks: Block[] = [];
  let i = 0;
  while (i < lines.length) {
    const line = lines[i];
    if (!line.trim()) {
      i += 1;
      continue;
    }
    const heading = /^(#{1,6}) (.*)$/.exec(line);
    if (heading) {
      const children = parseInline(heading[2]);
      blocks.push({ kind: "heading", level: heading[1].length, id: slug(plainText(children)), children });
      i += 1;
    } else if (line.startsWith("|")) {
      const table: string[] = [];
      while (i < lines.length && lines[i].startsWith("|")) table.push(lines[i++]);
      blocks.push({ kind: "table", head: cells(table[0]), rows: table.slice(2).map(cells) });
    } else if (bullet.test(line) || numbered.test(line)) {
      const marker = bullet.test(line) ? bullet : numbered;
      const items: Inline[][] = [];
      while (i < lines.length && marker.test(lines[i])) items.push(parseInline(marker.exec(lines[i++])![1]));
      blocks.push({ kind: "list", ordered: marker === numbered, items });
    } else {
      const paragraph: string[] = [];
      while (i < lines.length && lines[i].trim() && !/^(#{1,6} |\||- |\d+\. )/.test(lines[i])) paragraph.push(lines[i++]);
      blocks.push({ kind: "paragraph", children: parseInline(paragraph.join(" ")) });
    }
  }
  return blocks;
}

/** The blocks under the heading with this id, up to the next heading of the same or a higher level. */
export function sectionOf(blocks: Block[], id: string): Block[] {
  const start = blocks.findIndex((block) => block.kind === "heading" && block.id === id);
  if (start < 0) return [];
  const level = (blocks[start] as Extract<Block, { kind: "heading" }>).level;
  const rest = blocks.slice(start + 1);
  const end = rest.findIndex((block) => block.kind === "heading" && block.level <= level);
  return end < 0 ? rest : rest.slice(0, end);
}

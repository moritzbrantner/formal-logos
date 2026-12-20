import { expect, test } from "bun:test";
import { parseMarkdown, plainText } from "./markdown";

test("reads the constructs the method document uses", () => {
  const blocks = parseMarkdown([
    "# Title", "", "A **bold** word, `code` and a [link](roadmap.md).", "",
    "- one", "- two", "", "1. first", "2. second", "",
    "| A | B |", "| --- | --- |", "| **x** | y |",
  ].join("\n"));
  expect(blocks.map((block) => block.kind)).toEqual(["heading", "paragraph", "list", "list", "table"]);
  const [heading, paragraph, bullets, numbers, table] = blocks;
  expect(heading.kind === "heading" && heading.id).toBe("title");
  expect(paragraph.kind === "paragraph" && paragraph.children.map((node) => node.kind)).toEqual(["text", "bold", "text", "code", "text", "link", "text"]);
  expect(bullets.kind === "list" && !bullets.ordered && bullets.items.length).toBe(2);
  expect(numbers.kind === "list" && numbers.ordered && plainText(numbers.items[1])).toBe("second");
  expect(table.kind === "table" && [table.head.length, table.rows.length, plainText(table.rows[0][0])]).toEqual([2, 1, "x"]);
});

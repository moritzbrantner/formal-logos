import type { ReactNode } from "react";

import { plainText, type Block, type Inline } from "@/lib/markdown";

/** Where a link in a repository document leads on the site. */
export type LinkResolver = (href: string) => string;

function InlineNodes({ nodes, resolve }: { nodes: Inline[]; resolve: LinkResolver }): ReactNode {
  return nodes.map((node, index) => {
    if (node.kind === "text") return node.text;
    if (node.kind === "code") return <code className="font-mono text-[0.9em]" key={index}>{node.text}</code>;
    if (node.kind === "bold") return <strong key={index}><InlineNodes nodes={node.children} resolve={resolve} /></strong>;
    return <a className="link-quiet" href={resolve(node.href)} key={index}><InlineNodes nodes={node.children} resolve={resolve} /></a>;
  });
}

export function Markdown({ blocks, resolve }: { blocks: Block[]; resolve: LinkResolver }) {
  return blocks.map((block, index) => {
    if (block.kind === "heading") {
      const children = <InlineNodes nodes={block.children} resolve={resolve} />;
      if (block.level === 1) return <h1 className="font-serif text-4xl" id={block.id} key={index}>{children}</h1>;
      if (block.level === 2) return <h2 className="mt-12 border-t border-[var(--line)] pt-6 font-serif text-2xl" id={block.id} key={index}>{children}</h2>;
      return <h3 className="mt-6 font-medium" id={block.id} key={index}>{children}</h3>;
    }
    if (block.kind === "paragraph") return <p className="mt-4 max-w-3xl" key={index}><InlineNodes nodes={block.children} resolve={resolve} /></p>;
    if (block.kind === "list") {
      const items = block.items.map((item, at) => <li className="mt-2" key={at}><InlineNodes nodes={item} resolve={resolve} /></li>);
      return block.ordered
        ? <ol className="ml-6 mt-4 max-w-3xl list-decimal" key={index}>{items}</ol>
        : <ul className="ml-6 mt-4 max-w-3xl list-disc" key={index}>{items}</ul>;
    }
    return <div className="mt-4 overflow-x-auto" key={index}><table className="w-full max-w-4xl text-left text-sm">
      <thead><tr>{block.head.map((cell, at) => <th className="whitespace-nowrap border-b border-[var(--line-strong)] py-2 pr-4 align-bottom font-medium" key={at}><InlineNodes nodes={cell} resolve={resolve} /></th>)}</tr></thead>
      <tbody>{block.rows.map((row, at) => <tr key={at}>{row.map((cell, cellAt) => <td className={`border-b border-[var(--line)] py-2 pr-4 align-top${plainText(cell).length < 20 ? " whitespace-nowrap" : ""}`} key={cellAt}><InlineNodes nodes={cell} resolve={resolve} /></td>)}</tr>)}</tbody>
    </table></div>;
  });
}

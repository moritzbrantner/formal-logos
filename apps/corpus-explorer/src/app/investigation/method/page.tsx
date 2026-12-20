import type { Metadata } from "next";

import { InvestigationNav } from "@/components/investigation";
import { Markdown } from "@/components/markdown";
import { getMethodText } from "@/lib/investigation-data";
import { parseMarkdown } from "@/lib/markdown";
import { sourceUrl } from "@/lib/site-state";

export const metadata: Metadata = { title: "Method of investigation — Formal Logos" };

/** Links inside the method point at repository files; send them to the source at the built commit. */
function resolve(href: string) {
  if (href.startsWith("#") || href.startsWith("http")) return href;
  return sourceUrl(`docs/${href}`);
}

export default function MethodPage() {
  const [title, ...body] = parseMarkdown(getMethodText());
  return <article className="[overflow-wrap:anywhere]">
    <Markdown blocks={[title]} resolve={resolve} />
    <p className="mt-4 max-w-3xl text-[var(--muted)]">
      This page shows the binding text itself, <a className="link-quiet" href={sourceUrl("docs/method.md")}>docs/method.md</a>, at the commit this site was built from.
    </p>
    <InvestigationNav current="/investigation/method" />
    <Markdown blocks={body} resolve={resolve} />
  </article>;
}

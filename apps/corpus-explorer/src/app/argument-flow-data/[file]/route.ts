import { getCorpus } from "@/lib/corpus";
import { fullProjectionCorpus } from "@/lib/result-projection";

/** The whole-corpus argument projection that large result pages share (#2364). */
export const dynamic = "force-static";
export const dynamicParams = false;

export function generateStaticParams() {
  return [{ file: "corpus.json" }];
}

export async function GET(_request: Request, { params }: { params: Promise<{ file: string }> }) {
  const { file } = await params;
  return file === "corpus.json" ? Response.json(fullProjectionCorpus(getCorpus())) : new Response("Not found", { status: 404 });
}

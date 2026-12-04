import { getCorpus } from "@/lib/corpus";
import { definitionFinderEntries, disambiguationFinderEntries, lexiconFinderEntries } from "@/lib/terms";

/** Static JSON indexes of the term pages (#2364), fetched once by their searchable index pages. */
export const dynamic = "force-static";
export const dynamicParams = false;

const files = {
  "definitions.json": definitionFinderEntries,
  "disambiguations.json": disambiguationFinderEntries,
  "lexicon.json": lexiconFinderEntries,
} as const;

export function generateStaticParams() {
  return Object.keys(files).map((file) => ({ file }));
}

export async function GET(_request: Request, { params }: { params: Promise<{ file: string }> }) {
  const { file } = await params;
  const build = files[file as keyof typeof files];
  return build ? Response.json(build(getCorpus())) : new Response("Not found", { status: 404 });
}

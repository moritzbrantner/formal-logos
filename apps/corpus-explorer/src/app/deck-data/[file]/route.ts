import { deckBucketCount, getDeckBucket } from "@/lib/worldview-deck-data";

/** Static JSON card details for the Worldview Explorer deck (#2220), one file per pool bucket. */
export const dynamic = "force-static";
export const dynamicParams = false;

export function generateStaticParams() {
  return Array.from({ length: deckBucketCount() }, (_, bucket) => ({ file: `cards-${bucket}.json` }));
}

export async function GET(_request: Request, { params }: { params: Promise<{ file: string }> }) {
  const { file } = await params;
  const match = /^cards-(\d+)\.json$/.exec(file);
  if (!match || Number(match[1]) >= deckBucketCount()) { return new Response("Not found", { status: 404 }); }
  return Response.json(getDeckBucket(Number(match[1])));
}

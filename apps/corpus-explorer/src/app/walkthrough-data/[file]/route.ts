import { getWalkthroughBucket, getWalkthroughCore, walkthroughBucketCount } from "@/lib/walkthrough-data";

/** Static JSON for the argument walkthrough (#2233): one shared catalogue file and premise-detail buckets. */
export const dynamic = "force-static";
export const dynamicParams = false;

export function generateStaticParams() {
  return [{ file: "arguments.json" },
    ...Array.from({ length: walkthroughBucketCount() }, (_, bucket) => ({ file: `details-${bucket}.json` }))];
}

export async function GET(_request: Request, { params }: { params: Promise<{ file: string }> }) {
  const { file } = await params;
  if (file === "arguments.json") { return Response.json(getWalkthroughCore()); }
  const match = /^details-(\d+)\.json$/.exec(file);
  if (!match || Number(match[1]) >= walkthroughBucketCount()) { return new Response("Not found", { status: 404 }); }
  return Response.json(getWalkthroughBucket(Number(match[1])));
}

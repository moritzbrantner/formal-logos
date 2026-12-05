import { getCorpus } from "@/lib/corpus";

/** Inference id → output statement id, for the 404 page's retired graph links (#2236). */
export const dynamic = "force-static";

export function GET() {
  return Response.json(Object.fromEntries(getCorpus().inferences.map((inference) => [inference.id, inference.output_statement_id])));
}

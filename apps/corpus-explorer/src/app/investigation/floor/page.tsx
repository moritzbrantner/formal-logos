import type { Metadata } from "next";

import { InvestigationNav, Mark, QuestionCard, Records } from "@/components/investigation";
import Link from "@/components/link";
import type { MeaningState } from "@/lib/investigation";
import { getInvestigation, getRecordIndex, resolveAll } from "@/lib/investigation-data";
import { sourceUrl } from "@/lib/site-state";

export const metadata: Metadata = { title: "The floor — Formal Logos" };

const MEANING_ORDER: MeaningState[] = ["sound", "repaired", "partly repaired", "open"];
const MEANING_COLOUR: Record<MeaningState, string> = {
  sound: "var(--status-defended)",
  repaired: "var(--status-proved)",
  "partly repaired": "var(--status-transcription)",
  open: "var(--status-open)",
};

export default function FloorPage() {
  const data = getInvestigation();
  const index = getRecordIndex();
  const resolve = (prefixes: string[]) => resolveAll(index, prefixes);
  const inGroup = (prefix: string) => data.questions.filter((question) => question.group.startsWith(prefix));
  const fixed = data.meaning.filter((row) => row.state === "sound" || row.state === "repaired").length;
  return <article className="[overflow-wrap:anywhere]">
    <h1 className="font-serif text-4xl">The floor</h1>
    <p className="mt-4 max-w-3xl text-xl">What the investigation stands on: terms whose meaning is fixed, and propositions accepted without relying on anything accepted before them.</p>
    <InvestigationNav current="/investigation/floor" />

    <section className="record-section">
      <h2 className="font-serif text-2xl">Floor of meaning</h2>
      <p className="mt-3 max-w-3xl">A question is ready for the checks only when every load-bearing term in its answers has one sense with a definition. Where a Lean theorem leaves a predicate open, the definition record is the only thing that fixes what the theorem is about.</p>
      <p className="mt-3 max-w-3xl"><span className="font-medium">{fixed} of {data.meaning.length}</span> basic terms have a fixed meaning today.</p>
      <div className="mt-4 overflow-x-auto"><table className="w-full max-w-4xl text-left text-sm">
        <thead><tr>
          <th className="border-b border-[var(--line-strong)] py-2 pr-4 font-medium">Term</th>
          <th className="border-b border-[var(--line-strong)] py-2 pr-4 font-medium">State</th>
          <th className="border-b border-[var(--line-strong)] py-2 pr-4 font-medium">What holds or is missing</th>
          <th className="border-b border-[var(--line-strong)] py-2 font-medium">Definition</th>
        </tr></thead>
        <tbody>{MEANING_ORDER.flatMap((state) => data.meaning.filter((row) => row.state === state)).map((row) => <tr key={row.term}>
          <td className="border-b border-[var(--line)] py-2 pr-4 align-top font-medium">{row.term}</td>
          <td className="border-b border-[var(--line)] py-2 pr-4 align-top">
            <span className="inline-flex items-center gap-2 whitespace-nowrap">
              <span aria-hidden className="inline-block h-2.5 w-2.5 rounded-full" style={{ background: MEANING_COLOUR[row.state] }} />{row.state}
            </span>
          </td>
          <td className="border-b border-[var(--line)] py-2 pr-4 align-top">{row.note}</td>
          <td className="border-b border-[var(--line)] py-2 align-top"><Records refs={resolve(row.records)} /></td>
        </tr>)}</tbody>
      </table></div>
      <p className="mt-4 max-w-3xl text-sm text-[var(--muted)]">Three rivals were found to deny a different sense from the proposition they oppose (on change, on contradiction, on excluded middle). Until each is stated in its own sense, it is not yet a rival of that proposition.</p>
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">Floor of acceptance</h2>
      <p className="mt-3 max-w-3xl">Nothing is accepted by declaration. A floor item is accepted because its denial contradicts itself, cannot be held, or removes its own support, using nothing accepted beforehand. It is something to hold; Lean still lists it as a premise.</p>
      {inGroup("floor").filter((question) => question.status !== "queued").map((question) => <QuestionCard key={question.id} question={question} resolve={resolve} />)}
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">Working assumptions</h2>
      <p className="mt-3 max-w-3xl">The floor is small, so work proceeds on propositions assumed for now. Each is at least as good as its recorded rivals on every check run so far, and its question is in the queue. A verdict that uses one names it as a condition. <Mark value="assumed" /> is never counted as accepted.</p>
      {inGroup("working assumption").map((question) => <QuestionCard key={question.id} question={question} resolve={resolve} />)}
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">Not yet evaluated</h2>
      {inGroup("floor").filter((question) => question.status === "queued").map((question) => <QuestionCard key={question.id} question={question} resolve={resolve} />)}
      <p className="mt-8 text-sm">Source: <a className="link-quiet" href={sourceUrl("docs/notes/edition-1-floor.md")}>edition 1</a>. The full list of questions is on the <Link className="link-quiet" href="/investigation/board">board</Link>.</p>
    </section>
  </article>;
}

import type { Metadata } from "next";

import { InvestigationNav, Mark, QuestionCard, Records } from "@/components/investigation";
import Link from "@/components/link";
import { meaningReport, vocabularyReport, vocabularyStanding, type MeaningState } from "@/lib/investigation";
import { getFacts, getInvestigation, getRecordIndex, resolveAll } from "@/lib/investigation-data";
import { sourceUrl } from "@/lib/site-state";

export const metadata: Metadata = { title: "The floor — Formal Logos" };

const MEANING_ORDER: MeaningState[] = ["in Lean", "by tag", "open"];
const MEANING_COLOUR: Record<MeaningState, string> = {
  "in Lean": "var(--status-proved)",
  "by tag": "var(--status-transcription)",
  open: "var(--status-open)",
};

export default function FloorPage() {
  const data = getInvestigation();
  const index = getRecordIndex();
  const resolve = (prefixes: string[]) => resolveAll(index, prefixes);
  const inGroup = (prefix: string) => data.questions.filter((question) => question.group.startsWith(prefix));
  const facts = getFacts();
  const terms = data.meaning.map((row) => ({ row, vocabulary: vocabularyReport(row, facts), ...meaningReport(row, facts) }));
  const count = (state: MeaningState) => terms.filter((term) => term.state === state).length;
  return <article className="[overflow-wrap:anywhere]">
    <h1 className="font-serif text-4xl">The floor</h1>
    <p className="mt-4 max-w-3xl text-xl">What the investigation stands on: terms whose meaning is fixed, and propositions accepted without relying on anything accepted before them.</p>
    <InvestigationNav current="/investigation/floor" />

    <section className="record-section">
      <h2 className="font-serif text-2xl">Floor of meaning</h2>
      <p className="mt-3 max-w-3xl">A question is ready for the checks only when every load-bearing term in its answers has one sense with a definition. Where a Lean theorem leaves a predicate open, the definition record is the only thing that fixes what the theorem is about.</p>
      <p className="mt-3 max-w-3xl">Of {data.meaning.length} basic terms, <span className="font-medium">{count("in Lean")}</span> are fixed in Lean, <span className="font-medium">{count("by tag")}</span> by tag only, and <span className="font-medium">{count("open")}</span> are open. The state is computed from the records and from Lean&apos;s report of what each statement uses; a hand-written caveat can lower it and never raise it.</p>
      <p className="mt-3 max-w-3xl">The <span className="font-medium">floor vocabulary</span> states the terms as Lean declarations of one structure. A statement counts as restated there when a recorded equivalence, naming its theorem, ties it to a statement of the vocabulary. The states below are about the statements each term lists. For most terms these are the older statements, because their verdicts still rest on those; no verdict rests on a restatement until its question is moved to it.</p>
      <ul className="mt-3 max-w-3xl list-disc pl-6 text-sm">
        <li><span className="font-medium">In Lean:</span> the term names one definition, and the Lean type of every listed statement uses that definition&apos;s declaration.</li>
        <li><span className="font-medium">By tag:</span> Lean leaves the predicate open in some statement, and an authored tag says which sense it has there.</li>
        <li><span className="font-medium">Open:</span> anything else. The reasons are listed.</li>
      </ul>
      <p className="mt-3 max-w-3xl text-sm text-[var(--muted)]">Lean can show that two statements use one declaration. It cannot show that the declaration means what its definition record says; that needs a reviewer.</p>
      <div className="mt-4 overflow-x-auto"><table className="w-full max-w-4xl text-left text-sm">
        <thead><tr>
          <th className="border-b border-[var(--line-strong)] py-2 pr-4 font-medium">Term</th>
          <th className="border-b border-[var(--line-strong)] py-2 pr-4 font-medium">State</th>
          <th className="border-b border-[var(--line-strong)] py-2 pr-4 font-medium">What holds or is missing</th>
          <th className="border-b border-[var(--line-strong)] py-2 font-medium">Definition</th>
        </tr></thead>
        <tbody>{MEANING_ORDER.flatMap((state) => terms.filter((term) => term.state === state)).map(({ row, missing, state, vocabulary }) => <tr key={row.term}>
          <td className="border-b border-[var(--line)] py-2 pr-4 align-top font-medium">{row.term}</td>
          <td className="border-b border-[var(--line)] py-2 pr-4 align-top">
            <span className="inline-flex items-center gap-2 whitespace-nowrap">
              <span aria-hidden className="inline-block h-2.5 w-2.5 rounded-full" style={{ background: MEANING_COLOUR[state] }} />{state}
            </span>
            <span className="block text-xs text-[var(--muted)]">{row.challenged ? "challenged" : "not yet challenged"}</span>
          </td>
          <td className="border-b border-[var(--line)] py-2 pr-4 align-top">
            {row.note}
            {missing.length ? <ul className="mt-1 list-disc pl-5">{missing.map((item) => <li key={item}>{item}</li>)}</ul> : null}
            {vocabulary ? <span className="mt-1 block text-xs text-[var(--muted)]">
              In the floor vocabulary: <span className="font-mono">{(row.vocabulary ?? []).map((name) => name.replace("TruthCore.Floor.", "")).join(", ")}</span>, used by <Records refs={resolve(vocabulary.statements)} />.{" "}
              {vocabulary.stated.length ? <>The term&apos;s statements are stated there: <Records refs={resolve(vocabulary.stated)} />. </> : null}
              {vocabulary.restated.length ? <>Restated there: <Records refs={resolve(vocabulary.restated)} />. </> : null}
              {vocabulary.notRestated.length ? <>Not restated: <Records refs={resolve(vocabulary.notRestated)} />; for these the vocabulary has new statements in a new sense. </> : null}
              {vocabulary.missing.join("; ")}
            </span> : null}
          </td>
          <td className="border-b border-[var(--line)] py-2 align-top">
            <Records refs={resolve(row.uses.map((use) => use.sense))} />
            <span className="mt-1 block text-xs text-[var(--muted)]">used in <Records refs={resolve(row.uses.flatMap((use) => use.statements))} /></span>
          </td>
        </tr>)}</tbody>
      </table></div>
      <p className="mt-4 max-w-3xl text-sm text-[var(--muted)]">Three rivals were found to deny a different sense from the proposition they oppose (on change, on contradiction, on excluded middle). Until each is stated in its own sense, it is not yet a rival of that proposition.</p>
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">Floor of acceptance</h2>
      <p className="mt-3 max-w-3xl">Nothing is accepted by declaration. A floor item is accepted because its denial contradicts itself, cannot be held, or removes its own support, using nothing accepted beforehand. It is something to hold; Lean still lists it as a premise.</p>
      {inGroup("floor").filter((question) => question.status !== "queued").map((question) => <QuestionCard key={question.id} moved={vocabularyStanding(question, facts).moved} question={question} resolve={resolve} />)}
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">Working assumptions</h2>
      <p className="mt-3 max-w-3xl">The floor is small, so work proceeds on propositions assumed for now. Each is at least as good as its recorded rivals on every check run so far, and its question is in the queue. A verdict that uses one names it as a condition. <Mark value="assumed" /> is never counted as accepted.</p>
      {inGroup("working assumption").map((question) => <QuestionCard key={question.id} moved={vocabularyStanding(question, facts).moved} question={question} resolve={resolve} />)}
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">Not yet evaluated</h2>
      {inGroup("floor").filter((question) => question.status === "queued").map((question) => <QuestionCard key={question.id} moved={vocabularyStanding(question, facts).moved} question={question} resolve={resolve} />)}
      <p className="mt-8 text-sm">Source: <a className="link-quiet" href={sourceUrl("docs/notes/edition-1-floor.md")}>edition 1</a>. The full list of questions is on the <Link className="link-quiet" href="/investigation/board">board</Link>.</p>
    </section>
  </article>;
}

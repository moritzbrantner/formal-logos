import type { Metadata } from "next";

import { InvestigationNav } from "@/components/investigation";
import Link from "@/components/link";
import { expected, runReport } from "@/lib/calibration";
import { getCalibration } from "@/lib/investigation-data";
import { CHECK_NAMES } from "@/lib/investigation";
import { sourceUrl } from "@/lib/site-state";

export const metadata: Metadata = { title: "Calibration — Formal Logos" };

export default function CalibrationPage() {
  const data = getCalibration();
  return <article className="[overflow-wrap:anywhere]">
    <h1 className="font-serif text-4xl">Calibration</h1>
    <p className="mt-4 max-w-3xl text-xl">Questions whose answers are known by proof, used to test the method and whoever applies it.</p>
    <InvestigationNav current="/investigation/calibration" />

    <section className="record-section">
      <h2 className="font-serif text-2xl">What this shows</h2>
      <p className="mt-3 max-w-3xl">Each question below is decided in <Link className="link-quiet" href={sourceUrl("TruthCore/Logic/Calibration.lean")}>Lean</Link>. The check results recorded for it are what a correct application of the method gives, and the test fails unless they yield the known answer. A run is one worker&apos;s answers to the same questions, given without the key; this page computes where the run departs.</p>
      <p className="mt-3 max-w-3xl">The set tests three things: whether a worker counts a known fallacy as a failure, whether a failure that needs further premises is reported with them as conditions, and whether a question the premises leave open is left undecided. Every item is decided at check 1. Checks 2 to 6 are not tested, and the puzzles are well known, so agreement here says little about a verdict on an open question.</p>
      <p className="mt-3 max-w-3xl">A run can also show that a key is wrong, or that the method does not settle what the checks give. Such an item is not counted for the runs it names, and the reason is given beside it.</p>
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">Runs</h2>
      {data.runs.length ? data.runs.map((run) => {
        const report = runReport(data, run);
        const shown = report.rows.filter((row) => row.departures.length || row.unscored !== undefined);
        return <div className="mt-4 max-w-3xl" key={run.id}>
          <p><span className="font-medium">{run.date}, {run.worker}.</span> Agrees on {report.agree} of the {report.of} questions counted{report.of < report.rows.length ? `; ${report.rows.length - report.of} not counted` : ""}. {run.sheet}</p>
          {shown.length ? <ul className="mt-2 list-disc pl-6 text-sm">
            {shown.map((row) => <li className="mt-2" key={row.item.id}>
              <span className="font-medium">{row.item.question}</span>{" "}
              {row.departures.length ? `${row.unscored === undefined ? "Departs" : "Differs from the recorded checks"}: ${row.departures.join("; ")}.` : "Gives what the recorded checks give."}
              {row.unscored !== undefined ? <span className="block"><span className="font-medium">Not counted.</span> {row.unscored}</span> : null}
              {row.given?.conditions.length ? <span className="block text-[var(--muted)]">Conditions the worker listed: {row.given.conditions.join(" ")}</span> : null}
              {row.given?.note ? <span className="block text-[var(--muted)]">The worker&apos;s note: {row.given.note}</span> : null}
            </li>)}
          </ul> : null}
        </div>;
      }) : <p className="mt-3 max-w-3xl">No run is recorded.</p>}
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">The questions</h2>
      {data.items.map((item) => {
        const want = expected(item);
        return <div className="mt-6 max-w-3xl border-t border-[var(--line)] pt-4" key={item.id}>
          <h3 className="font-serif text-xl">{item.question}</h3>
          <p className="mt-1 text-sm text-[var(--muted)]">{want.verdict === null
            ? "The recorded checks give no decision."
            : `Decided at check ${want.check}, ${CHECK_NAMES[(want.check ?? 1) - 1].toLowerCase()}${want.bridges.length ? ", on conditions" : ""}.`}</p>
          <p className="mt-2">{item.why}</p>
          {item.trap ? <p className="mt-2 text-sm"><span className="font-medium">The trap:</span> {item.trap}</p> : null}
          {(item.unscored ?? []).filter((entry) => entry.run === undefined).map((entry) => <p className="mt-2 text-sm" key={entry.reason}><span className="font-medium">No test of any run:</span> {entry.reason}</p>)}
          <ul className="mt-3 space-y-3">{item.answers.map((answer, at) => <li key={answer.text}>
            <p><span className="font-medium">{at === item.key ? "Known answer: " : item.key === null ? "Open: " : "Refuted: "}</span>{answer.text}</p>
            <ul className="mt-1 list-disc pl-6 text-sm">{answer.checks.map((check) => <li key={check.check}>
              <span className="font-medium">Check {check.check}: {check.result}{check.bridges?.length ? ", given the bridges below" : ""}.</span> {check.account}
              {check.bridges?.length ? <ul className="mt-1 list-[circle] pl-5">{check.bridges.map((bridge) => <li key={bridge}>{bridge}</li>)}</ul> : null}
            </li>)}</ul>
            <p className="mt-1 text-xs text-[var(--muted)]">{answer.theorems.map((theorem) => <code className="mr-3" key={theorem}>{theorem}</code>)}</p>
          </li>)}</ul>
        </div>;
      })}
    </section>
  </article>;
}

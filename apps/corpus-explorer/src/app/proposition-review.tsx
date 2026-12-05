"use client";

import Link from "@/components/link";
import { useCallback, useEffect, useRef, useState, type ReactNode } from "react";

import type { ForestTreeModel } from "@/lib/argument-forest";
import { exploreAssumptions, type AssumptionScenario } from "@/lib/argument-scenarios";
import { reviewNewBelief, type BeliefConflictReview, type CertifiedBeliefCore } from "@/lib/belief-conflicts";
import type { BeliefProfile } from "@/lib/belief-profile";
import { EMPTY_REVIEW, readReviewHistory, REVIEW_STORAGE_KEY, writeReviewHistory, type ReviewHistory } from "@/lib/walkthrough";
import { newCollisions, type Collision } from "@/lib/worldview-deck";
import type { DeckStatement } from "@/lib/worldview-deck-data";

import styles from "./worldview.module.css";

/**
 * The informed-decision proposition screen and the conflict review, shared by
 * the deck (#2220) and the argument walkthrough (#2233): one implementation of
 * what a visitor reads before answering and of how an answer that completes a
 * certified incompatibility or collides with a rejection is repaired.
 */

/** Conflicts the visitor chose to keep, shared by the deck and the walkthrough. */
export const RETAINED_KEY = "formal-logos:deck-retained-conflicts:v1";

/**
 * The device's review history (#2233), kept apart from the belief profile.
 * Each update re-reads storage first, so other tabs' reviews are kept.
 */
export function useReviewHistory() {
  const [history, setHistory] = useState<ReviewHistory>(EMPTY_REVIEW);
  useEffect(() => {
    const refresh = () => {
      try { setHistory(readReviewHistory(window.localStorage.getItem(REVIEW_STORAGE_KEY))); } catch { /* memory only */ }
    };
    refresh();
    const onStorage = (event: StorageEvent) => { if (event.key === REVIEW_STORAGE_KEY || event.key === null) { refresh(); } };
    window.addEventListener("storage", onStorage);
    return () => window.removeEventListener("storage", onStorage);
  }, []);
  const update = useCallback((change: (history: ReviewHistory) => ReviewHistory) => {
    let stored: ReviewHistory | null = null;
    try { stored = readReviewHistory(window.localStorage.getItem(REVIEW_STORAGE_KEY)); } catch { /* memory only */ }
    setHistory((current) => {
      const next = change(stored ?? current);
      try { window.localStorage.setItem(REVIEW_STORAGE_KEY, writeReviewHistory(next)); } catch { /* memory only */ }
      return next;
    });
  }, []);
  return [history, update] as const;
}

/** A proposed profile change that needs review before it is committed; every resolution is re-checked. */
export type Pending = { id: string; next: BeliefProfile; review: BeliefConflictReview | null; collisions: Collision[] };

/**
 * Check a proposed profile against certified cores and against the visitor's
 * own rejections, relative to the current profile. Returns the review to show,
 * or null when the change is clean.
 */
export function checkProposal({ id, next, current, foreignAccepted, model, scenario, certifiedCores }: {
  id: string;
  next: BeliefProfile;
  current: BeliefProfile;
  /** Saved accepts on statements the page does not load; they count for certified cores. */
  foreignAccepted: readonly string[];
  model: ForestTreeModel;
  scenario: AssumptionScenario;
  certifiedCores: readonly CertifiedBeliefCore[];
}): Pending | null {
  // Check the proposed accepted set itself, so a withdrawn answer no longer counts.
  const before = new Set([...current.accepted, ...foreignAccepted]);
  const proposedAccepted = new Set([...next.accepted, ...foreignAccepted]);
  const added = next.accepted.filter((entry) => !before.has(entry));
  let review: BeliefConflictReview | null = null;
  for (const entry of added) {
    const others = new Set([...proposedAccepted].filter((other) => other !== entry));
    const candidate = reviewNewBelief(others, entry, [...certifiedCores]);
    if (candidate.cores.length) { review = candidate; break; }
  }
  const collisions = newCollisions(model, scenario, exploreAssumptions(model, next.accepted, next.denied));
  return review || collisions.length ? { id, next, review, collisions } : null;
}

/** The upper, information region of a proposition screen. */
export function PropositionDetails({ card, eyebrow, headingId, why, status }: {
  card: DeckStatement;
  eyebrow: string;
  headingId: string;
  /** Why the screen shows this proposition (a navigation signal). */
  why?: ReactNode;
  /** Extra status lines (standing, personal state) shown under the heading. */
  status?: ReactNode;
}) {
  return (
    <>
      <p className={styles.eyebrow}>{eyebrow}</p>
      <h1 className={styles.proposition} id={headingId}>{card.paraphrase}</h1>
      {status}
      <p className={styles.commit}>
        Accepting means you hold this statement true in the senses listed below. It is a premise of{" "}
        {card.usedBy} checked {card.usedBy === 1 ? "derivation" : "derivations"} (transcriptions not counted); rejecting it records only your rejection, not a proof of its negation.
      </p>
      {card.terms.length ? (
        <ul className={styles.terms} aria-label="Linked senses">
          {card.terms.map((term) => (
            <li key={term.definitionId}>
              <details className={styles.term}>
                <summary>{term.term}</summary>
                <p>{term.definition}</p>
                {term.senseLabels.length ? <p className={styles.note}>Sense: {term.senseLabels.map((label) => <code key={label}>{label}</code>)}</p> : null}
                <Link href={`/definitions/${term.definitionId}`}>Full definition</Link>
              </details>
            </li>
          ))}
        </ul>
      ) : <p className={styles.note}>No linked definition is recorded for this statement yet.</p>}
      <div className={styles.disclose}>
        {why ? (
          <details>
            <summary>Why it is shown</summary>
            {why}
            <p>Research status: {card.statusLabel}.</p>
          </details>
        ) : null}
        <details>
          <summary>Support ({card.totalSupport} recorded)</summary>
          {card.support.length ? (
            <ul>{card.support.map((entry) => (
              <li key={entry.argumentId}>
                <span className={entry.checked ? styles.badgeChecked : styles.badgeOpen}>{entry.checked ? "Lean-checked derivation" : "proposed argument, no result"}</span>{" "}
                {entry.label} · {entry.premiseCount} {entry.premiseCount === 1 ? "premise" : "premises"}
              </li>))}
            </ul>
          ) : <p>No argument concluding it is recorded; it is held here as a premise. A derivation would not remove its direct option.</p>}
        </details>
        <details>
          <summary>Rivals and objections ({card.totalRivals})</summary>
          {card.rivals.length ? (
            <ul>{card.rivals.map((rival) => <li key={rival.id + rival.predicate}><em>{rival.predicate.replaceAll("_", " ")}</em> · {rival.paraphrase}</li>)}</ul>
          ) : <p>No rival or objection is recorded. That absence is not evidence that none exists.</p>}
          <p className={styles.note}>Recorded research links, not entailments.</p>
        </details>
        <details>
          <summary>Statement, dossier and Lean</summary>
          <ul>
            <li><Link href={`/statements/${card.id}`}>Statement page</Link></li>
            {card.hasDossier ? <li><Link href={`/dossiers/${card.id}`}>Premise dossier</Link></li> : null}
            {card.leanDeclaration ? <li><code>{card.leanDeclaration}</code></li> : null}
          </ul>
        </details>
      </div>
    </>
  );
}

/** The conflict review dialog; every repair goes back through `onPropose`, so it is re-checked before it is saved. */
export function ConflictDialog({ pending, name, onPropose, onCancel, onKeep }: {
  pending: Pending;
  name: (id: string) => string;
  onPropose: (id: string, next: BeliefProfile) => void;
  onCancel: () => void;
  onKeep: (pending: Pending) => void;
}) {
  const dialogRef = useRef<HTMLDivElement | null>(null);
  useEffect(() => {
    const dialog = dialogRef.current;
    dialog?.querySelector<HTMLElement>("button")?.focus();
    function onDialogKey(event: KeyboardEvent) {
      if (event.key === "Escape") { event.preventDefault(); onCancel(); return; }
      if (event.key !== "Tab" || !dialog) { return; }
      const focusable = [...dialog.querySelectorAll<HTMLElement>("button, a[href]")];
      if (!focusable.length) { return; }
      const first = focusable[0];
      const last = focusable[focusable.length - 1];
      if (event.shiftKey && document.activeElement === first) { event.preventDefault(); last.focus(); }
      else if (!event.shiftKey && document.activeElement === last) { event.preventDefault(); first.focus(); }
    }
    window.addEventListener("keydown", onDialogKey);
    return () => window.removeEventListener("keydown", onDialogKey);
  }, [onCancel, pending]);

  return (
    <div aria-labelledby="deck-conflict" aria-modal="true" className={styles.overlay} role="dialog">
      <div className={styles.dialog} ref={dialogRef}>
        <h2 id="deck-conflict">{pending.review ? "This answer completes a certified incompatibility" : "Something you rejected would now follow"}</h2>
        {pending.review ? (
          <>
            <p>
              With this change your accepted answers include every member of{" "}
              {pending.review.cores.length === 1 ? "a verified incompatible set" : `${pending.review.cores.length} verified incompatible sets`}.
              Certified sets are matched against your explicit accepts only, not against propositions that merely follow.
            </p>
            <ul>{pending.review.cores.map((core) => (
              <li key={core.key}>
                <p className={styles.note}>{core.profile}</p>
                <ul>{core.statementIds.map((id) => <li key={id}>{name(id)}{id === pending.id ? " (this answer)" : ""}</li>)}</ul>
                <p className={styles.note}>Certificate: {core.resultIds.map((id) => core.resultLabels?.[id] ?? id).join(", ")}</p>
              </li>))}
            </ul>
            {pending.review.cannotRepairByRejectingOldBeliefs
              ? <p className={styles.note}>No earlier answer can be withdrawn to resolve this; only this answer can.</p>
              : <p className={styles.note}>Withdrawing a listed answer resolves only these displayed sets; the result is checked again before it is saved.{pending.review.truncated ? " The list of repairs is truncated." : ""}</p>}
          </>
        ) : null}
        {pending.collisions.length ? (
          <>
            {pending.review ? <h3>It also collides with your rejections</h3> : null}
            <p>Recorded checked routes lead to statements you rejected. This is a collision between your answers, not a certified incompatible set.</p>
            <ul>{pending.collisions.map((collision) => (
              <li key={collision.denied}>
                <strong>{name(collision.denied)}</strong> (you rejected it), from your accepted premises:{" "}
                {collision.premises.length ? collision.premises.map((id) => `“${name(id).slice(0, 80)}”`).join("; ") : "none could be traced"}
                {collision.truncated ? " (trace incomplete)" : ""}
              </li>))}
            </ul>
          </>
        ) : null}
        <div className={styles.choices}>
          {(pending.review?.repairs ?? []).map((repair) => (
            <button className={styles.button} key={repair.join("|")} type="button"
              onClick={() => onPropose(pending.id, { accepted: pending.next.accepted.filter((id) => !repair.includes(id)), denied: pending.next.denied })}>
              Withdraw {repair.map((id) => `“${name(id).slice(0, 60)}”`).join(" and ")}
            </button>))}
          {pending.collisions.map((collision) => (
            <button className={styles.button} key={`clear-${collision.denied}`} type="button"
              onClick={() => onPropose(pending.id, { accepted: pending.next.accepted, denied: pending.next.denied.filter((id) => id !== collision.denied) })}>
              Clear my rejection of “{name(collision.denied).slice(0, 60)}”
            </button>))}
          {[...new Set(pending.collisions.flatMap((collision) => collision.premises))].filter((id) => id !== pending.id).map((id) => (
            <button className={styles.button} key={`withdraw-${id}`} type="button"
              onClick={() => onPropose(pending.id, { accepted: pending.next.accepted.filter((entry) => entry !== id), denied: pending.next.denied })}>
              Withdraw “{name(id).slice(0, 60)}”
            </button>))}
          <button className={styles.button} onClick={onCancel} type="button">Cancel this answer (Esc)</button>
          <button className={styles.button} onClick={() => onKeep(pending)} type="button">Keep it anyway (stays flagged)</button>
        </div>
      </div>
    </div>
  );
}

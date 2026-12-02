"use client";

import Link from "next/link";
import { useCallback, useEffect, useMemo, useRef, useState } from "react";

import { exploreAssumptions } from "@/lib/argument-scenarios";
import { reviewNewBelief, type BeliefConflictReview } from "@/lib/belief-conflicts";
import { BELIEF_STORAGE_KEY, EMPTY_BELIEFS, readBeliefProfile, writeBeliefProfile, type BeliefProfile } from "@/lib/belief-profile";
import type { ForestTreeModel } from "@/lib/argument-forest";
import type { DeckCore, DeckStatement } from "@/lib/worldview-deck-data";
import { consequenceDelta, consequencesOf, recommendNext, type Consequence } from "@/lib/worldview-deck";

import styles from "./worldview.module.css";

const SKIP_KEY = "formal-logos:deck-skipped:v1";
const HISTORY_KEY = "formal-logos:deck-history:v1";
const RETAINED_KEY = "formal-logos:deck-retained-conflicts:v1";
const SWIPE_THRESHOLD = 110;
const TOAST_LIMIT = 3;
const TOAST_MS = 9000;
const basePath = process.env.NEXT_PUBLIC_BASE_PATH ?? "";

/** Rebuild the scenario model from the compact payload; only the result count matters downstream. */
function modelFromCore(core: DeckCore): ForestTreeModel {
  return {
    defaultGoal: core.root,
    statements: Object.fromEntries(core.ids.map((id) => [id, {
      id, paraphrase: core.names[id] ?? "", status: "other" as const, statusLabel: "", argumentIds: [], totalArguments: 0,
    }])),
    arguments: Object.fromEntries(core.args.map(([id, conclusion, premises, transcriptionOnly]) => [id, {
      id, conclusion: core.ids[conclusion], premises: premises.map((premise) => core.ids[premise]),
      meaning: "", resultIds: ["checked"], transcriptionOnly,
    }])),
  };
}

const bucketRequests = new Map<number, Promise<Record<string, DeckStatement>>>();
function fetchBucket(bucket: number): Promise<Record<string, DeckStatement>> {
  let request = bucketRequests.get(bucket);
  if (!request) {
    request = fetch(`${basePath}/deck-data/cards-${bucket}.json`).then((response) => {
      if (!response.ok) { throw new Error(`${response.status} cards-${bucket}.json`); }
      return response.json() as Promise<Record<string, DeckStatement>>;
    });
    request.catch(() => bucketRequests.delete(bucket));
    bucketRequests.set(bucket, request);
  }
  return request;
}

type HistoryEntry = { id: string; kind: Consequence["kind"] | "retracted"; routes: string[]; at: number };
type Toast = { key: string; kind: Consequence["kind"] | "summary"; ids: string[]; routes: string[] };
type Pending =
  | { type: "certified"; id: string; review: BeliefConflictReview; next: BeliefProfile }
  | { type: "collision"; id: string; denied: string; premises: string[]; routes: string[]; next: BeliefProfile };

const checkedLabel = "Follows (checked)";
const candidateLabel = "Candidate — not checked";

function readJson<T>(storage: Storage | undefined, key: string, fallback: T): T {
  try {
    const raw = storage?.getItem(key);
    return raw ? JSON.parse(raw) as T : fallback;
  } catch { return fallback; }
}

function writeJson(storage: Storage | undefined, key: string, value: unknown) {
  try { storage?.setItem(key, JSON.stringify(value)); } catch { /* storage unavailable: state stays in memory */ }
}

function KindMark({ kind }: { kind: Consequence["kind"] }) {
  return kind === "checked"
    ? <span aria-hidden className={styles.markChecked}>✓</span>
    : <span aria-hidden className={styles.markCandidate}>?</span>;
}

export function WorldviewDeck({ core }: { core: DeckCore }) {
  const data = useMemo(() => ({
    model: modelFromCore(core),
    pool: core.pool.map((position) => core.ids[position]),
    deferred: new Set(core.deferred.map((position) => core.ids[position])),
    certifiedCores: core.certifiedCores,
  }), [core]);
  const known = useMemo(() => new Set(Object.keys(data.model.statements)), [data.model]);
  const [details, setDetails] = useState<Record<string, DeckStatement>>({});
  const [detailError, setDetailError] = useState<string | null>(null);
  const [profile, setProfile] = useState<BeliefProfile>(EMPTY_BELIEFS);
  const [skipped, setSkipped] = useState<string[]>([]);
  const [history, setHistory] = useState<HistoryEntry[]>([]);
  const [retained, setRetained] = useState<string[]>([]);
  const [hydrated, setHydrated] = useState(false);
  const [pending, setPending] = useState<Pending | null>(null);
  const [toasts, setToasts] = useState<Toast[]>([]);
  const [drag, setDrag] = useState(0);
  const gesture = useRef<{ x: number; y: number; id: number; locked: boolean } | null>(null);
  const committing = useRef<string | null>(null);

  useEffect(() => {
    // Hydrate from this device, and follow other tabs; restored state never replays toasts.
    function refresh() {
      let stored = EMPTY_BELIEFS;
      try { stored = readBeliefProfile(window.localStorage.getItem(BELIEF_STORAGE_KEY), known); } catch { /* memory only */ }
      setPending(null);
      setProfile(stored);
      setSkipped(readJson(window.sessionStorage, SKIP_KEY, [] as string[]).filter((id) => known.has(id)));
      setHistory(readJson(window.sessionStorage, HISTORY_KEY, [] as HistoryEntry[]));
      setRetained(readJson(window.localStorage, RETAINED_KEY, [] as string[]));
      setHydrated(true);
    }
    refresh();
    const onStorage = (event: StorageEvent) => {
      if (event.key === BELIEF_STORAGE_KEY || event.key === RETAINED_KEY || event.key === null) { refresh(); }
    };
    window.addEventListener("storage", onStorage);
    return () => window.removeEventListener("storage", onStorage);
  }, [known]);

  const scenario = useMemo(() => exploreAssumptions(data.model, profile.accepted, profile.denied), [data.model, profile]);
  const consequences = useMemo(() => consequencesOf(data.model, scenario), [data.model, scenario]);
  const recommendation = useMemo(
    () => (hydrated ? recommendNext(data.model, data.pool, scenario, skipped, data.deferred) : null),
    [data.model, data.pool, data.deferred, scenario, skipped, hydrated]);
  const card: DeckStatement | undefined = recommendation ? details[recommendation.id] : undefined;
  const loadingCard = Boolean(recommendation && !card);

  useEffect(() => {
    if (!recommendation || details[recommendation.id]) { return; }
    const bucket = core.bucket[recommendation.id];
    if (bucket === undefined) { return; }
    let live = true;
    fetchBucket(bucket).then((loaded) => { if (live) { setDetails((current) => ({ ...current, ...loaded })); setDetailError(null); } })
      .catch((error: unknown) => { if (live) { setDetailError(String(error)); } });
    return () => { live = false; };
  }, [core.bucket, details, recommendation]);

  const persistProfile = useCallback((next: BeliefProfile) => {
    try { window.localStorage.setItem(BELIEF_STORAGE_KEY, writeBeliefProfile(next)); } catch { /* memory only */ }
  }, []);

  const pushToasts = useCallback((added: Consequence[]) => {
    if (!added.length) { return; }
    const stamp = Date.now();
    const next: Toast[] = added.length > TOAST_LIMIT
      ? [{ key: `summary-${stamp}`, kind: "summary", ids: added.map((entry) => entry.id), routes: [] }]
      : added.map((entry) => ({ key: `${entry.id}-${entry.kind}-${stamp}`, kind: entry.kind, ids: [entry.id], routes: entry.routes }));
    setToasts((current) => [...next, ...current].slice(0, TOAST_LIMIT));
    for (const toast of next) {
      window.setTimeout(() => setToasts((current) => current.filter((entry) => entry.key !== toast.key)), TOAST_MS);
    }
  }, []);

  /** Commit one profile change atomically, then notify only the consequence delta. */
  const commit = useCallback((next: BeliefProfile, keepConflict?: string) => {
    const before = consequencesOf(data.model, exploreAssumptions(data.model, profile.accepted, profile.denied));
    const after = consequencesOf(data.model, exploreAssumptions(data.model, next.accepted, next.denied));
    const delta = consequenceDelta(before, after);
    setProfile(next);
    persistProfile(next);
    if (keepConflict) {
      const kept = [...new Set([...retained, keepConflict])];
      setRetained(kept);
      writeJson(window.localStorage, RETAINED_KEY, kept);
    }
    const at = Date.now();
    const entries: HistoryEntry[] = [
      ...delta.added.map((entry) => ({ id: entry.id, kind: entry.kind, routes: entry.routes, at })),
      ...delta.retracted.map((id) => ({ id, kind: "retracted" as const, routes: [], at })),
    ];
    if (entries.length) {
      const merged = [...entries, ...history].slice(0, 200);
      setHistory(merged);
      writeJson(window.sessionStorage, HISTORY_KEY, merged);
    }
    pushToasts(delta.added);
    setPending(null);
    setDrag(0);
  }, [data.model, history, persistProfile, profile, pushToasts, retained]);

  const answer = useCallback((value: "accept" | "reject" | "skip") => {
    // One gesture or key press answers a card at most once; the next card is free immediately.
    if (!card || pending || committing.current === card.id) { return; }
    const id = card.id;
    committing.current = id;
    if (value === "skip") {
      const next = [...skipped.filter((entry) => entry !== id), id];
      setSkipped(next);
      writeJson(window.sessionStorage, SKIP_KEY, next);
      setDrag(0);
      return;
    }
    const next: BeliefProfile = value === "accept"
      ? { accepted: [...profile.accepted.filter((entry) => entry !== id), id], denied: profile.denied.filter((entry) => entry !== id) }
      : { accepted: profile.accepted.filter((entry) => entry !== id), denied: [...profile.denied.filter((entry) => entry !== id), id] };
    if (value === "accept") {
      const review = reviewNewBelief(new Set(profile.accepted), id, data.certifiedCores);
      if (review.cores.length) { setPending({ type: "certified", id, review, next }); setDrag(0); return; }
    }
    const proposed = exploreAssumptions(data.model, next.accepted, next.denied);
    const fresh = [...proposed.conflicts.entries()].find(([denied]) => !scenario.conflicts.has(denied));
    if (fresh) {
      const [denied, routes] = fresh;
      const premises = [...new Set(routes.flatMap((routeId) => data.model.arguments[routeId]?.premises ?? []))]
        .filter((premise) => next.accepted.includes(premise));
      setPending({ type: "collision", id, denied, premises, routes: [...routes], next });
      setDrag(0);
      return;
    }
    commit(next);
  }, [card, commit, data.certifiedCores, data.model, pending, profile, scenario.conflicts, skipped]);

  // A new card, a cancelled review or a committed repair frees the next action.
  useEffect(() => { committing.current = null; }, [recommendation?.id, pending, profile]);

  useEffect(() => {
    function onKey(event: KeyboardEvent) {
      const target = event.target as HTMLElement | null;
      if (target?.closest("input, textarea, select, [contenteditable='true']") || event.altKey || event.ctrlKey || event.metaKey) { return; }
      if (event.key === "ArrowRight") { event.preventDefault(); answer("accept"); }
      else if (event.key === "ArrowLeft") { event.preventDefault(); answer("reject"); }
      else if (event.key === "s" || event.key === "S") { answer("skip"); }
    }
    window.addEventListener("keydown", onKey);
    return () => window.removeEventListener("keydown", onKey);
  }, [answer]);

  function onPointerDown(event: React.PointerEvent) {
    const target = event.target as HTMLElement;
    if (pending || target.closest("a, button, summary, details[open] > *:not(summary), input, select, textarea")) { return; }
    gesture.current = { x: event.clientX, y: event.clientY, id: event.pointerId, locked: false };
  }
  function onPointerMove(event: React.PointerEvent) {
    const state = gesture.current;
    if (!state || state.id !== event.pointerId) { return; }
    const dx = event.clientX - state.x;
    const dy = event.clientY - state.y;
    if (!state.locked) {
      if (Math.abs(dy) > 12 && Math.abs(dy) > Math.abs(dx)) { gesture.current = null; setDrag(0); return; }
      if (Math.abs(dx) > 12 && Math.abs(dx) > Math.abs(dy) * 1.5) {
        state.locked = true;
        (event.currentTarget as HTMLElement).setPointerCapture(event.pointerId);
      }
    }
    if (state.locked && !window.getSelection()?.toString()) { setDrag(dx); }
  }
  function onPointerUp(event: React.PointerEvent) {
    const state = gesture.current;
    gesture.current = null;
    if (!state || !state.locked) { setDrag(0); return; }
    const dx = event.clientX - state.x;
    if (dx > SWIPE_THRESHOLD) { answer("accept"); }
    else if (dx < -SWIPE_THRESHOLD) { answer("reject"); }
    else { setDrag(0); }
  }

  function resetProfile() {
    commit(EMPTY_BELIEFS);
    setSkipped([]);
    writeJson(window.sessionStorage, SKIP_KEY, []);
    setRetained([]);
    writeJson(window.localStorage, RETAINED_KEY, []);
  }

  const name = (id: string) => core.names[id] || details[id]?.paraphrase || id;
  const answered = profile.accepted.length + profile.denied.length;
  const checkedCount = [...consequences.values()].filter((entry) => entry.kind === "checked").length;
  const candidateCount = consequences.size - checkedCount;
  const intent = drag > SWIPE_THRESHOLD / 2 ? "accept" : drag < -SWIPE_THRESHOLD / 2 ? "reject" : null;

  return (
    <div className={styles.deck}>
      <div className={styles.top}>
        <span><b>Worldview Explorer</b> · one proposition at a time</span>
        <span>
          {answered} answered · {checkedCount} follow (checked) · {candidateCount} candidate · saved on this device ·{" "}
          <Link href="/forest/assumptions">Review answers</Link>{" "}
          · <button className={styles.textButton} onClick={resetProfile} type="button">Start over</button>
        </span>
      </div>

      {retained.length ? (
        <p className={styles.warning} role="note">
          You chose to keep {retained.length === 1 ? "a known conflict" : `${retained.length} known conflicts`} among your answers. Consistency is not certified.
        </p>
      ) : null}

      <div className={styles.layout}>
        {!hydrated ? (
          <article data-deck-card className={styles.card} aria-busy="true"><div className={styles.info}><p className={styles.eyebrow}>Loading your answers…</p></div></article>
        ) : loadingCard && recommendation ? (
          <article data-deck-card aria-busy="true" className={styles.card}>
            <div className={styles.info}>
              <p className={styles.eyebrow}>Proposition · loading its definitions and evidence</p>
              <h1 className={styles.proposition}>{name(recommendation.id)}</h1>
              {detailError ? <p className={styles.note} role="alert">The card details could not be loaded ({detailError}). Reload the page to try again; no answer is possible without them.</p> : null}
            </div>
            <div className={styles.decide}><div className={styles.why}>Answers become available once the card is fully shown.</div></div>
          </article>
        ) : card && recommendation ? (
          <article data-deck-card
            aria-labelledby="deck-proposition"
            className={`${styles.card} ${intent === "accept" ? styles.leanAccept : ""} ${intent === "reject" ? styles.leanReject : ""}`}
            onDragStart={(event) => event.preventDefault()}
            onPointerCancel={() => { gesture.current = null; setDrag(0); }}
            onPointerDown={onPointerDown}
            onPointerMove={onPointerMove}
            onPointerUp={onPointerUp}
            style={drag ? { transform: `translateX(${drag}px) rotate(${drag / 40}deg)` } : undefined}
          >
            <div className={styles.info}>
              <p className={styles.eyebrow}>Proposition · on a route to the main question · premise</p>
              <h1 className={styles.proposition} id="deck-proposition">{card.paraphrase}</h1>
              <p className={styles.commit}>
                Accepting means you hold this statement true in the senses listed below. It is a premise of{" "}
                {card.usedBy} checked {card.usedBy === 1 ? "route" : "routes"}; rejecting it records only your rejection, not a proof of its negation.
              </p>
              {card.terms.length ? (
                <ul className={styles.terms} aria-label="Linked senses">
                  {card.terms.map((term) => (
                    <li key={term.definitionId}>
                      <details className={styles.term}>
                        <summary>{term.term} {term.senseLabels.map((label) => <code key={label}>{label}</code>)}</summary>
                        <p>{term.definition}</p>
                        <Link href={`/definitions/${term.definitionId}`}>Full definition</Link>
                      </details>
                    </li>
                  ))}
                </ul>
              ) : <p className={styles.note}>No linked definition is recorded for this statement yet.</p>}
              <div className={styles.disclose}>
                <details>
                  <summary>Why it is shown</summary>
                  <p>{recommendation.reason} This is a navigation signal, not a judgment of truth.</p>
                  <p>Research status: {card.statusLabel}.</p>
                </details>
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
                    <li><Link href={`/dossiers/${card.id}`}>Premise dossier</Link></li>
                    {card.leanDeclaration ? <li><code>{card.leanDeclaration}</code></li> : null}
                  </ul>
                </details>
              </div>
            </div>
            <div className={styles.decide}>
              <div className={styles.why}>{recommendation.reason}</div>
              <div className={styles.buttons}>
                <button className={`${styles.button} ${styles.reject}`} onClick={() => answer("reject")} type="button">Reject <kbd>←</kbd></button>
                <button className={styles.button} onClick={() => answer("skip")} type="button">Skip <kbd>S</kbd></button>
                <button className={`${styles.button} ${styles.accept}`} onClick={() => answer("accept")} type="button">Accept <kbd>→</kbd></button>
              </div>
              <div className={styles.hint}>Swipe the card right to accept, left to reject. Scrolling, reading and links never decide.</div>
            </div>
          </article>
        ) : (
          <article data-deck-card className={styles.card}>
            <div className={styles.info}>
              <p className={styles.eyebrow}>Deck finished</p>
              <h1 className={styles.proposition}>No open proposition is left on the routes to the main question.</h1>
              <p className={styles.commit}>Every card is answered, follows from your answers, or conflicts with them. You can review and revise any answer in the <Link href="/forest/assumptions">assumption explorer</Link>, or start over.</p>
            </div>
          </article>
        )}

        <aside className={styles.side}>
          <div aria-live="polite" className={styles.toasts} role="status">
            {toasts.map((toast) => toast.kind === "summary" ? (
              <div className={`${styles.toast} ${styles.summary}`} key={toast.key}>
                <span className={styles.tag}>{toast.ids.length} new consequences</span>
                <span className={styles.toastTitle}>Several propositions now follow. See the history below.</span>
              </div>
            ) : (
              <div className={`${styles.toast} ${toast.kind === "checked" ? styles.checked : styles.candidate}`} key={toast.key}>
                <KindMark kind={toast.kind} />
                <span className={styles.tag}>{toast.kind === "checked" ? checkedLabel : candidateLabel}</span>
                <span className={styles.toastTitle}>{name(toast.ids[0])}</span>
                <span className={styles.meta}>
                  {toast.kind === "checked"
                    ? `A Lean-checked result from premises you accepted · ${toast.routes.length} ${toast.routes.length === 1 ? "route" : "routes"}`
                    : "Statement IDs line up across recorded arguments; no single checked proof covers the chain"}
                  {" · "}<Link href={`/statements/${toast.ids[0]}`}>details</Link>
                </span>
                <button aria-label="Dismiss" className={styles.dismiss} onClick={() => setToasts((current) => current.filter((entry) => entry.key !== toast.key))} type="button">×</button>
              </div>
            ))}
          </div>
          <section aria-labelledby="deck-history" className={styles.history}>
            <h2 id="deck-history">Consequence history</h2>
            {history.length ? (
              <ol>
                {history.map((entry, index) => (
                  <li className={entry.kind === "retracted" ? styles.hRetracted : entry.kind === "checked" ? styles.hChecked : styles.hCandidate} key={`${entry.id}-${entry.at}-${index}`}>
                    {entry.kind === "retracted" ? <span aria-hidden className={styles.markRetracted}>–</span> : <KindMark kind={entry.kind} />}
                    <span className={styles.tag}>{entry.kind === "retracted" ? "No longer follows" : entry.kind === "checked" ? checkedLabel : candidateLabel}</span>
                    <Link className={styles.hTitle} href={`/statements/${entry.id}`}>{name(entry.id)}</Link>
                    {entry.routes.length ? <span className={styles.meta}>{entry.routes.length} {entry.routes.length === 1 ? "route" : "routes"}</span> : null}
                  </li>
                ))}
              </ol>
            ) : <p className={styles.note}>Nothing follows yet. When accepted premises complete a recorded route, the consequence appears here.</p>}
          </section>
        </aside>
      </div>

      {pending ? (
        <div aria-labelledby="deck-conflict" aria-modal="true" className={styles.overlay} role="dialog">
          <div className={styles.dialog}>
            {pending.type === "certified" ? (
              <>
                <h2 id="deck-conflict">This answer completes a certified incompatibility</h2>
                <p>Accepting “{name(pending.id)}” together with answers you already gave matches {pending.review.cores.length === 1 ? "a verified incompatible set" : `${pending.review.cores.length} verified incompatible sets`}:</p>
                <ul>{pending.review.cores.map((core) => (
                  <li key={core.key}>
                    <p className={styles.note}>{core.profile}</p>
                    <ul>{core.statementIds.map((id) => <li key={id}>{name(id)}{id === pending.id ? " (this answer)" : ""}</li>)}</ul>
                    <p className={styles.note}>Certificate: {core.resultIds.map((id) => core.resultLabels?.[id] ?? id).join(", ")}</p>
                  </li>))}
                </ul>
                <p className={styles.note}>Withdrawing a listed answer resolves only these displayed sets, not every possible conflict.{pending.review.truncated ? " The repair list is truncated." : ""}</p>
                <div className={styles.choices}>
                  {pending.review.repairs.map((repair) => (
                    <button className={styles.button} key={repair.join("|")} type="button"
                      onClick={() => commit({ accepted: pending.next.accepted.filter((id) => !repair.includes(id)), denied: pending.next.denied })}>
                      Withdraw {repair.map((id) => `“${name(id).slice(0, 60)}”`).join(" and ")}
                    </button>))}
                  <button className={styles.button} onClick={() => { setPending(null); }} type="button">Don’t accept this card</button>
                  <button className={styles.button} onClick={() => commit(pending.next, pending.review.cores.map((core) => core.key).join("+"))} type="button">Keep the conflict (stays flagged)</button>
                </div>
              </>
            ) : (
              <>
                <h2 id="deck-conflict">Something you rejected would now follow</h2>
                <p>With this answer, recorded checked routes lead to “{name(pending.denied)}”, which you rejected. This is a collision between your answers, not a certified incompatible set.</p>
                <p>Accepted premises on those routes:</p>
                <ul>{pending.premises.map((id) => <li key={id}>{name(id)}</li>)}</ul>
                <div className={styles.choices}>
                  <button className={styles.button} type="button"
                    onClick={() => commit({ accepted: pending.next.accepted, denied: pending.next.denied.filter((id) => id !== pending.denied) })}>
                    Clear my rejection of that statement
                  </button>
                  {pending.premises.map((id) => (
                    <button className={styles.button} key={id} type="button"
                      onClick={() => commit({ accepted: pending.next.accepted.filter((entry) => entry !== id), denied: pending.next.denied })}>
                      Withdraw “{name(id).slice(0, 60)}”
                    </button>))}
                  <button className={styles.button} onClick={() => setPending(null)} type="button">Cancel this answer</button>
                  <button className={styles.button} onClick={() => commit(pending.next, `collision:${pending.denied}`)} type="button">Keep the collision (stays flagged)</button>
                </div>
              </>
            )}
          </div>
        </div>
      ) : null}
    </div>
  );
}

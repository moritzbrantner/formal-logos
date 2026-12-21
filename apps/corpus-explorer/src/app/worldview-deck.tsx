"use client";

import Link from "@/components/link";
import { useCallback, useEffect, useMemo, useRef, useState } from "react";

import { exploreAssumptions } from "@/lib/argument-scenarios";
import { activeCertifiedCores } from "@/lib/belief-conflicts";
import { BELIEF_STORAGE_KEY, EMPTY_BELIEFS, readBeliefProfile, writeBeliefProfile, type BeliefProfile } from "@/lib/belief-profile";
import type { ForestTreeModel } from "@/lib/argument-forest";
import type { DeckCore, DeckStatement } from "@/lib/worldview-deck-data";
import { consequenceDelta, consequencesOf, recommendNext, type Consequence } from "@/lib/worldview-deck";
import { markSkipped, markViewed } from "@/lib/walkthrough";

import { checkProposal, ConflictDialog, PropositionDetails, RETAINED_KEY, useReviewHistory, type Pending } from "./proposition-review";

import styles from "./worldview.module.css";

const SKIP_KEY = "formal-logos:deck-skipped:v1";
const HISTORY_KEY = "formal-logos:deck-history:v1";
const SWIPE_THRESHOLD = 110;
/** Toast queue (owner answers #2220.Q9, Q10): at most two visible, one new toast every ~1.7 s. */
const TOAST_VISIBLE = 2;
const TOAST_GAP_MS = 1700;
const CHECKED_TOAST_MS = 6000;
const CANDIDATE_TOAST_MS = 9000;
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

type HistoryEntry = { id: string; kind: Consequence["kind"] | "retracted" | "downgraded"; routes: string[]; substantive?: boolean; at: number };
type Toast = { key: string; kind: Consequence["kind"]; id: string; routes: string[]; substantive: boolean };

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

/** One toast: fades out on its own, pauses while hovered or focused (#2220.Q10). */
function ToastView({ toast, name, onDone }: { toast: Toast; name: string; onDone: (key: string) => void }) {
  const [paused, setPaused] = useState(false);
  const remaining = useRef(toast.kind === "checked" ? CHECKED_TOAST_MS : CANDIDATE_TOAST_MS);
  useEffect(() => {
    if (paused) { return; }
    const started = Date.now();
    const timer = window.setTimeout(() => onDone(toast.key), remaining.current);
    return () => { window.clearTimeout(timer); remaining.current -= Date.now() - started; };
  }, [onDone, paused, toast.key]);
  return (
    <div
      className={`${styles.toast} ${toast.kind === "checked" ? styles.checked : styles.candidate}`}
      onBlur={() => setPaused(false)} onFocus={() => setPaused(true)}
      onMouseEnter={() => setPaused(true)} onMouseLeave={() => setPaused(false)}
    >
      <KindMark kind={toast.kind} />
      <span className={styles.tag}>{toast.kind === "checked" ? checkedLabel : candidateLabel}</span>
      <span className={styles.toastTitle}>{name}</span>
      <span className={styles.meta}>
        {toast.kind === "checked"
          ? `A Lean-checked result from premises you accepted · ${toast.routes.length} ${toast.routes.length === 1 ? "route" : "routes"}${toast.substantive ? "" : " · transcription only"}`
          : "Statement IDs line up across recorded arguments; no single checked proof covers the chain"}
        {" · "}<Link href={`/statements/${toast.id}`}>details</Link>
      </span>
      <button aria-label="Dismiss" className={styles.dismiss} onClick={() => onDone(toast.key)} type="button">×</button>
    </div>
  );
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
  const [queue, setQueue] = useState<Toast[]>([]);
  const lastShown = useRef(0);
  const [drag, setDrag] = useState(0);
  const gesture = useRef<{ x: number; y: number; id: number; locked: boolean } | null>(null);
  const committing = useRef<string | null>(null);
  /** Saved answers on statements this page does not load (made in the assumption explorer); kept on every write. */
  const [foreign, setForeign] = useState<BeliefProfile>(EMPTY_BELIEFS);
  const timers = useRef<number[]>([]);
  const returnFocus = useRef<HTMLElement | null>(null);
  useEffect(() => () => { for (const timer of timers.current) { window.clearTimeout(timer); } }, []);

  useEffect(() => {
    // Hydrate from this device, and follow other tabs; restored state never replays toasts.
    function refresh() {
      let stored = EMPTY_BELIEFS;
      try {
        const raw = window.localStorage.getItem(BELIEF_STORAGE_KEY);
        stored = readBeliefProfile(raw, known);
        setForeign(readBeliefProfile(raw, { has: (id: string) => !known.has(id) } as ReadonlySet<string>));
      } catch { /* memory only */ }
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
  const [, recordReview] = useReviewHistory();
  // Showing a card's full screen counts as reviewing it (#2233); a loading placeholder does not.
  useEffect(() => { if (card) { recordReview((history) => markViewed(history, card.id)); } }, [card, recordReview]);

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
    const merged = { accepted: [...next.accepted, ...foreign.accepted], denied: [...next.denied, ...foreign.denied] };
    try { window.localStorage.setItem(BELIEF_STORAGE_KEY, writeBeliefProfile(merged)); } catch { /* memory only */ }
  }, [foreign]);

  const pushToasts = useCallback((added: Consequence[]) => {
    if (!added.length) { return; }
    const stamp = Date.now();
    setQueue((current) => [...current, ...added.map((entry) => ({
      key: `${entry.id}-${entry.kind}-${stamp}`, kind: entry.kind, id: entry.id, routes: entry.routes, substantive: entry.substantive,
    }))]);
  }, []);

  // Move queued toasts into view one at a time, never more than two at once.
  useEffect(() => {
    if (!queue.length || toasts.length >= TOAST_VISIBLE) { return; }
    const wait = Math.max(0, lastShown.current + TOAST_GAP_MS - Date.now());
    const timer = window.setTimeout(() => {
      lastShown.current = Date.now();
      setQueue((current) => current.slice(1));
      setToasts((current) => [...current, queue[0]]);
    }, wait);
    return () => window.clearTimeout(timer);
  }, [queue, toasts.length]);

  const dismissToast = useCallback((key: string) => setToasts((current) => current.filter((entry) => entry.key !== key)), []);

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
      ...delta.added.map((entry) => ({ id: entry.id, kind: entry.kind, routes: entry.routes, substantive: entry.substantive, at })),
      ...delta.downgraded.map((entry) => ({ id: entry.id, kind: "downgraded" as const, routes: entry.routes, at })),
      ...delta.retracted.map((id) => ({ id, kind: "retracted" as const, routes: [], at })),
    ];
    if (entries.length) {
      const merged = [...entries, ...history].slice(0, 200);
      setHistory(merged);
      writeJson(window.sessionStorage, HISTORY_KEY, merged);
    }
    // Notifications that no longer hold (withdrawn premises, downgrades, Start over) are dropped; history keeps the record.
    const holds = (toast: Toast) => after.get(toast.id)?.kind === toast.kind;
    setToasts((current) => current.filter(holds));
    setQueue((current) => current.filter(holds));
    pushToasts(delta.added);
    setPending(null);
    setDrag(0);
  }, [data.model, history, persistProfile, profile, pushToasts, retained]);

  /**
   * Check a proposed profile against certified cores and against the visitor's
   * own rejections, relative to the current profile; commit it only when clean.
   * Every repair choice comes back through here, so a repair is never assumed
   * sufficient before it is recomputed.
   */
  const propose = useCallback((id: string, next: BeliefProfile) => {
    const review = checkProposal({ id, next, current: profile, foreignAccepted: foreign.accepted,
      model: data.model, scenario, certifiedCores: data.certifiedCores });
    if (review) {
      returnFocus.current = document.activeElement instanceof HTMLElement ? document.activeElement : null;
      setPending(review);
      setDrag(0);
      return;
    }
    commit(next);
  }, [commit, data.certifiedCores, data.model, foreign.accepted, profile, scenario]);

  const answer = useCallback((value: "accept" | "reject" | "skip") => {
    // One gesture or key press answers a card at most once; the next card is free immediately.
    if (!card || pending || committing.current === card.id) { return; }
    const id = card.id;
    committing.current = id;
    if (value === "skip") {
      const next = [...skipped.filter((entry) => entry !== id), id];
      setSkipped(next);
      writeJson(window.sessionStorage, SKIP_KEY, next);
      recordReview((history) => markSkipped(history, id));
      setDrag(0);
      return;
    }
    const next: BeliefProfile = value === "accept"
      ? { accepted: [...profile.accepted.filter((entry) => entry !== id), id], denied: profile.denied.filter((entry) => entry !== id) }
      : { accepted: profile.accepted.filter((entry) => entry !== id), denied: [...profile.denied.filter((entry) => entry !== id), id] };
    propose(id, next);
  }, [card, pending, profile, propose, recordReview, skipped]);

  const keepConflicts = useCallback((current: Pending) => {
    const keys = [...(current.review?.cores ?? []).map((entry) => entry.key), ...current.collisions.map((entry) => `collision:${entry.denied}`)];
    commit(current.next, keys.join("+"));
  }, [commit]);

  const closeDialog = useCallback(() => {
    setPending(null);
    window.setTimeout(() => returnFocus.current?.focus(), 0);
  }, []);

  // A new card, a cancelled review or a committed repair frees the next action.
  useEffect(() => { committing.current = null; }, [recommendation?.id, pending, profile, skipped]);

  useEffect(() => {
    function onKey(event: KeyboardEvent) {
      const target = event.target as HTMLElement | null;
      if (event.repeat || pending || event.altKey || event.ctrlKey || event.metaKey || event.shiftKey) { return; }
      // Arrow keys adjust a text selection; they never answer while text is selected.
      if (window.getSelection()?.toString()) { return; }
      // Only on the page itself or inside the card, never on links, disclosures or form fields.
      const onPage = !target || target === document.body || Boolean(target.closest("[data-deck-card]"));
      if (!onPage || target?.closest("a, summary, input, textarea, select, [contenteditable='true']")) { return; }
      if (event.key === "ArrowRight") { event.preventDefault(); answer("accept"); }
      else if (event.key === "ArrowLeft") { event.preventDefault(); answer("reject"); }
      else if (event.key === "s" || event.key === "S") { answer("skip"); }
    }
    // A held Enter on a focused answer button repeats native clicks; only the first press may answer.
    function onRepeatActivation(event: KeyboardEvent) {
      if (event.repeat && (event.key === "Enter" || event.key === " ") &&
        (event.target as HTMLElement | null)?.closest("[data-deck-card] button")) { event.preventDefault(); }
    }
    window.addEventListener("keydown", onKey);
    window.addEventListener("keydown", onRepeatActivation, true);
    return () => {
      window.removeEventListener("keydown", onKey);
      window.removeEventListener("keydown", onRepeatActivation, true);
    };
  }, [answer, pending]);

  function onPointerDown(event: React.PointerEvent) {
    const target = event.target as HTMLElement;
    // Mouse drags select text; only touch and pen swipes can answer.
    if (event.pointerType === "mouse" || pending || target.closest("a, button, summary, details[open] > *:not(summary), input, select, textarea")) { return; }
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
        try { (event.currentTarget as HTMLElement).setPointerCapture(event.pointerId); } catch { /* synthetic or ended pointer */ }
      }
    }
    if (state.locked && !window.getSelection()?.toString()) { setDrag(dx); }
  }
  function onPointerUp(event: React.PointerEvent) {
    const state = gesture.current;
    gesture.current = null;
    if (!state || !state.locked) { setDrag(0); return; }
    const dx = event.clientX - state.x;
    if (window.getSelection()?.toString()) { setDrag(0); return; }
    if (dx > SWIPE_THRESHOLD) { answer("accept"); }
    else if (dx < -SWIPE_THRESHOLD) { answer("reject"); }
    else { setDrag(0); }
  }

  function resetProfile() {
    if (!window.confirm("Clear every saved answer on this device, including answers given in the assumption explorer?")) { return; }
    setForeign(EMPTY_BELIEFS);
    commit(EMPTY_BELIEFS);
    try { window.localStorage.setItem(BELIEF_STORAGE_KEY, writeBeliefProfile(EMPTY_BELIEFS)); } catch { /* memory only */ }
    setSkipped([]);
    writeJson(window.sessionStorage, SKIP_KEY, []);
    setRetained([]);
    writeJson(window.localStorage, RETAINED_KEY, []);
  }

  // Kept conflicts are shown only while they still hold (another tab or the explorer may have resolved them).
  const activeKeys = new Set([
    ...activeCertifiedCores(new Set([...profile.accepted, ...foreign.accepted]), data.certifiedCores).map((entry) => entry.key),
    ...[...scenario.conflicts.keys()].map((denied) => `collision:${denied}`),
  ]);
  const keptConflicts = retained.filter((key) => key.split("+").some((part) => activeKeys.has(part)));
  const name = (id: string) => core.names[id] || details[id]?.paraphrase || id;
  const answered = profile.accepted.length + profile.denied.length;
  const checkedCount = [...consequences.values()].filter((entry) => entry.kind === "checked").length;
  const candidateCount = consequences.size - checkedCount;
  const intent = drag > SWIPE_THRESHOLD / 2 ? "accept" : drag < -SWIPE_THRESHOLD / 2 ? "reject" : null;

  return (
    <div className={styles.deck}>
      <div className={styles.top}>
        <span><b>Worldview Explorer</b> · one proposition at a time · <Link href="/cruxes">Cruxes of the case</Link></span>
        <span>
          {answered} answered · {checkedCount} follow (checked) · {candidateCount} candidate · saved on this device ·{" "}
          <Link href="/answers">Review answers</Link>{" "}
          · <button className={styles.textButton} onClick={resetProfile} type="button">Start over</button>
        </span>
      </div>

      {keptConflicts.length ? (
        <p className={styles.warning} role="note">
          You chose to keep {keptConflicts.length === 1 ? "a known conflict" : `${keptConflicts.length} known conflicts`} among your answers. Consistency is not certified.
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
              <PropositionDetails card={card} eyebrow="Proposition · on a route to the main question · premise" headingId="deck-proposition"
                why={<p>{recommendation.reason} This is a navigation signal, not a judgment of truth.</p>} />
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
              <p className={styles.commit}>Every card shown here is answered, follows from your answers, or conflicts with them. Premises whose recorded text is still a research note are held back until they have visitor summaries (<a href="https://github.com/moritzbrantner/formal-logos/issues/2328">#2328</a>). You can review and revise any answer on the <Link href="/answers">answers page</Link>, or start over.</p>
            </div>
          </article>
        )}

        <aside className={styles.side}>
          <div aria-live="polite" className={styles.toasts} role="status">
            {toasts.map((toast) => (
              <ToastView key={toast.key} name={name(toast.id)} onDone={dismissToast} toast={toast} />
            ))}
            {queue.length ? (
              <button className={styles.queueButton} onClick={() => setQueue([])} type="button">
                Skip {queue.length} more {queue.length === 1 ? "notification" : "notifications"} (all are in the history)
              </button>
            ) : null}
          </div>
          <section aria-labelledby="deck-history" className={styles.history}>
            <h2 id="deck-history">Consequence history</h2>
            {history.length ? (
              <ol>
                {history.map((entry, index) => (
                  <li className={entry.kind === "retracted" ? styles.hRetracted : entry.kind === "checked" ? styles.hChecked : styles.hCandidate} key={`${entry.id}-${entry.at}-${index}`}>
                    {entry.kind === "retracted" ? <span aria-hidden className={styles.markRetracted}>–</span>
                      : <KindMark kind={entry.kind === "downgraded" ? "candidate" : entry.kind} />}
                    <span className={styles.tag}>{entry.kind === "retracted" ? "No longer follows" : entry.kind === "downgraded" ? `Now only ${candidateLabel.toLowerCase()}`
                      : entry.kind === "checked" ? checkedLabel : candidateLabel}</span>
                    <Link className={styles.hTitle} href={`/statements/${entry.id}`}>{name(entry.id)}</Link>
                    {entry.routes.length ? <span className={styles.meta}>
                      {entry.routes.length} {entry.routes.length === 1 ? "route" : "routes"}{entry.substantive === false ? " · transcription only: re-presents its premises, adds no independent warrant" : ""}
                    </span> : null}
                  </li>
                ))}
              </ol>
            ) : <p className={styles.note}>Nothing follows yet. When accepted premises complete a recorded route, the consequence appears here.</p>}
          </section>
        </aside>
      </div>

      {pending ? (
        <ConflictDialog name={name} onCancel={closeDialog} onKeep={keepConflicts} onPropose={propose} pending={pending} />
      ) : null}
    </div>
  );
}

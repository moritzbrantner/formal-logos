"use client";

import Link from "@/components/link";
import { useCallback, useEffect, useMemo, useRef, useState } from "react";

import type { ForestTreeModel } from "@/lib/argument-forest";
import { exploreAssumptions } from "@/lib/argument-scenarios";
import { BELIEF_STORAGE_KEY, EMPTY_BELIEFS, readBeliefProfile, writeBeliefProfile, type BeliefProfile } from "@/lib/belief-profile";
import {
  activeConflicts, alternativeRoutes, conclusionStatus, decodeTrail, encodeTrail, guidedQueue, markSkipped, markViewed, matchesQuery, nextPremise, personalLabel, personalState,
  reviewCoverage, routeStatus, sharedPremises, STANDING_EXPLANATIONS, STANDING_LABELS, supportingRoutes,
  type PersonalState, type StatementStanding, type TrailStop,
} from "@/lib/walkthrough";
import type { WalkthroughArgument, WalkthroughCore } from "@/lib/walkthrough-data";
import type { DeckStatement } from "@/lib/worldview-deck-data";
import { consequencesOf, type Consequence } from "@/lib/worldview-deck";

import { checkProposal, ConflictDialog, PropositionDetails, RETAINED_KEY, useReviewHistory, type Pending } from "../proposition-review";
import deck from "../worldview.module.css";
import styles from "./walkthrough.module.css";

const basePath = process.env.NEXT_PUBLIC_BASE_PATH ?? "";
const CATALOGUE_PAGE = 25;
const FILTER_KEY = "formal-logos:walk-catalogue-filters:v1";
type View = "guide" | "tree" | "summary";
/** URL state: the selected argument, view, premise, and the trail of arguments the visitor came from. */
type Place = { argument: string | null; view: View; premise: string | null; trail: TrailStop[] };

function readPlace(): Place {
  const params = new URLSearchParams(window.location.search);
  const view = params.get("view");
  return {
    argument: params.get("a"),
    view: view === "tree" || view === "summary" ? view : "guide",
    premise: params.get("p"),
    trail: decodeTrail(params.get("trail")),
  };
}

function placeUrl(place: Place): string {
  const params = new URLSearchParams();
  if (place.argument) { params.set("a", place.argument); }
  if (place.argument && place.view !== "guide") { params.set("view", place.view); }
  if (place.argument && place.premise) { params.set("p", place.premise); }
  if (place.argument && place.trail.length) { params.set("trail", encodeTrail(place.trail)); }
  const query = params.toString();
  return `${window.location.pathname}${query ? `?${query}` : ""}`;
}

/** The deck's consequence classification (checked vs candidate) of one scenario, computed once per scenario object. */
const consequenceCache = new WeakMap<object, ReadonlyMap<string, Consequence>>();
function consequencesFor(model: ForestTreeModel, scenario: ReturnType<typeof exploreAssumptions>): ReadonlyMap<string, Consequence> {
  let cached = consequenceCache.get(scenario);
  if (!cached) { cached = consequencesOf(model, scenario); consequenceCache.set(scenario, cached); }
  return cached;
}

let coreRequest: Promise<WalkthroughCore> | undefined;
function fetchCore(): Promise<WalkthroughCore> {
  coreRequest ??= fetch(`${basePath}/walkthrough-data/arguments.json`).then((response) => {
    if (!response.ok) { throw new Error(`${response.status} arguments.json`); }
    return response.json() as Promise<WalkthroughCore>;
  });
  coreRequest.catch(() => { coreRequest = undefined; });
  return coreRequest;
}

const bucketRequests = new Map<number, Promise<Record<string, DeckStatement>>>();
function fetchBucket(bucket: number): Promise<Record<string, DeckStatement>> {
  let request = bucketRequests.get(bucket);
  if (!request) {
    request = fetch(`${basePath}/walkthrough-data/details-${bucket}.json`).then((response) => {
      if (!response.ok) { throw new Error(`${response.status} details-${bucket}.json`); }
      return response.json() as Promise<Record<string, DeckStatement>>;
    });
    request.catch(() => bucketRequests.delete(bucket));
    bucketRequests.set(bucket, request);
  }
  return request;
}

function StandingBadge({ standing }: { standing: StatementStanding }) {
  return <span className={`${styles.standing} ${styles[`s_${standing}`]}`} title={STANDING_EXPLANATIONS[standing]}>{STANDING_LABELS[standing]}</span>;
}

function PersonalBadge({ state }: { state: PersonalState }) {
  const tone = state.conflict ? styles.pConflict : state.decision === "accepted" ? styles.pAccepted
    : state.decision === "rejected" ? styles.pRejected : state.implied ? (state.impliedKind === "checked" ? styles.pImplied : styles.pCandidate) : styles.pOpen;
  return <span className={`${styles.personal} ${tone}`}>{personalLabel(state)}</span>;
}

export function ArgumentWalkthrough() {
  const [core, setCore] = useState<WalkthroughCore | null>(null);
  const [loadError, setLoadError] = useState<string | null>(null);
  const [place, setPlace] = useState<Place>({ argument: null, view: "guide", premise: null, trail: [] });
  const [profile, setProfile] = useState<BeliefProfile>(EMPTY_BELIEFS);
  const [foreign, setForeign] = useState<BeliefProfile>(EMPTY_BELIEFS);
  const [hydrated, setHydrated] = useState(false);
  const [history, recordReview] = useReviewHistory();
  const [pending, setPending] = useState<Pending | null>(null);
  const [details, setDetails] = useState<Record<string, DeckStatement>>({});
  const [announcement, setAnnouncement] = useState("");
  /** Conflict keys the visitor chose to keep (shared with the deck). */
  const [retained, setRetained] = useState<string[]>([]);
  const returnFocus = useRef<HTMLElement | null>(null);

  useEffect(() => {
    let live = true;
    // The place is read from the URL once the catalogue is there to resolve it.
    fetchCore().then((loaded) => { if (live) { setPlace(readPlace()); setCore(loaded); } })
      .catch((error: unknown) => { if (live) { setLoadError(String(error)); } });
    const onPop = () => setPlace(readPlace());
    window.addEventListener("popstate", onPop);
    return () => { live = false; window.removeEventListener("popstate", onPop); };
  }, []);

  const model: ForestTreeModel | null = useMemo(() => core ? {
    defaultGoal: core.root,
    statements: Object.fromEntries(core.ids.map((id, index) => [id, {
      id, paraphrase: core.names[index], status: "other" as const, statusLabel: "", argumentIds: [], totalArguments: 0,
    }])),
    arguments: Object.fromEntries(core.arguments.map((argument) => [argument.id, {
      id: argument.id, conclusion: core.ids[argument.conclusion], premises: argument.premises.map((premise) => core.ids[premise]),
      meaning: argument.meaning, resultIds: argument.results.map(([id]) => id), transcriptionOnly: argument.transcriptionOnly,
    }])),
  } : null, [core]);
  const index = useMemo(() => new Map(core?.ids.map((id, position) => [id, position]) ?? []), [core]);
  const argumentsById = useMemo(() => new Map(core?.arguments.map((argument) => [argument.id, argument]) ?? []), [core]);
  const known = useMemo(() => new Set(core?.ids ?? []), [core]);

  useEffect(() => {
    if (!core) { return; }
    function refresh() {
      try {
        const raw = window.localStorage.getItem(BELIEF_STORAGE_KEY);
        setProfile(readBeliefProfile(raw, known));
        setForeign(readBeliefProfile(raw, { has: (id: string) => !known.has(id) } as ReadonlySet<string>));
      } catch { /* memory only */ }
      try {
        const kept: unknown = JSON.parse(window.localStorage.getItem(RETAINED_KEY) ?? "[]");
        setRetained(Array.isArray(kept) ? kept.filter((entry): entry is string => typeof entry === "string") : []);
      } catch { setRetained([]); }
      setPending(null);
      setHydrated(true);
    }
    refresh();
    const onStorage = (event: StorageEvent) => {
      if (event.key === BELIEF_STORAGE_KEY || event.key === RETAINED_KEY || event.key === null) { refresh(); }
    };
    window.addEventListener("storage", onStorage);
    return () => window.removeEventListener("storage", onStorage);
  }, [core, known]);

  const scenario = useMemo(() => model ? exploreAssumptions(model, profile.accepted, profile.denied) : null, [model, profile]);
  const conflicts = useMemo(() => core ? activeConflicts(new Set([...profile.accepted, ...foreign.accepted]), core.certifiedCores, retained) : [],
    [core, foreign.accepted, profile.accepted, retained]);
  const name = useCallback((id: string) => {
    const position = index.get(id);
    return (position === undefined ? undefined : core?.names[position]) ?? details[id]?.paraphrase ?? id;
  }, [core, details, index]);
  const standingOf = useCallback((id: string): StatementStanding => {
    const position = index.get(id);
    return position === undefined || !core ? "open" : core.standings[position];
  }, [core, index]);

  const placeRef = useRef(place);
  useEffect(() => { placeRef.current = place; }, [place]);
  const go = useCallback((next: Partial<Place>, mode: "push" | "replace" = "push") => {
    const merged = { ...placeRef.current, ...next };
    placeRef.current = merged;
    const url = placeUrl(merged);
    if (mode === "push") { window.history.pushState(null, "", url); window.scrollTo(0, 0); } else { window.history.replaceState(null, "", url); }
    setPlace(merged);
  }, []);

  const selected = place.argument ? argumentsById.get(place.argument) : undefined;
  const selectedPremises = useMemo(() => selected && core ? selected.premises.map((premise) => core.ids[premise]) : [], [core, selected]);
  const queue = useMemo(() => model && scenario && selected ? guidedQueue(model, selected.id, scenario, history) : [],
    [history, model, scenario, selected]);
  /** The guided screen's premise: the one in the URL, else the first unresolved one. */
  const current = place.premise && selectedPremises.includes(place.premise) ? place.premise : queue[0] ?? null;

  useEffect(() => {
    if (!core || !current) { return; }
    const bucket = core.buckets[index.get(current) ?? -1];
    if (bucket === undefined || bucket < 0 || details[current]) { return; }
    let live = true;
    fetchBucket(bucket).then((loaded) => { if (live) { setDetails((existing) => ({ ...existing, ...loaded })); } }).catch(() => { /* the screen says so */ });
    return () => { live = false; };
  }, [core, current, details, index]);

  // Opening a premise's review screen with its details shown counts as reviewing it; tree rows and lists do not.
  const card = current ? details[current] : undefined;
  useEffect(() => {
    if (place.view === "guide" && card) { recordReview((entry) => markViewed(entry, card.id)); }
  }, [card, place.view, recordReview]);

  const persist = useCallback((next: BeliefProfile) => {
    const merged = { accepted: [...next.accepted, ...foreign.accepted], denied: [...next.denied, ...foreign.denied] };
    try { window.localStorage.setItem(BELIEF_STORAGE_KEY, writeBeliefProfile(merged)); } catch { /* memory only */ }
  }, [foreign]);

  const commit = useCallback((next: BeliefProfile, keepConflict?: string) => {
    setProfile(next);
    persist(next);
    if (keepConflict) {
      try {
        const kept = JSON.parse(window.localStorage.getItem(RETAINED_KEY) ?? "[]") as string[];
        const next = [...new Set([...kept, keepConflict])];
        window.localStorage.setItem(RETAINED_KEY, JSON.stringify(next));
        setRetained(next);
      } catch { /* memory only */ }
    }
    setPending(null);
    if (model && selected) {
      const after = exploreAssumptions(model, next.accepted, next.denied);
      const route = routeStatus(model, selected.id, after).status;
      const conclusion = conclusionStatus(model, selected.id, after).kind;
      setAnnouncement(`Route: ${routeText(route)}; conclusion: ${conclusionText(conclusion)}.`);
    }
  }, [model, persist, selected]);

  /** Commits a clean change and returns true; a change that needs review opens the dialog and returns false. */
  const propose = useCallback((id: string, next: BeliefProfile): boolean => {
    if (!model || !scenario || !core) { return false; }
    const review = checkProposal({ id, next, current: profile, foreignAccepted: foreign.accepted, model, scenario, certifiedCores: core.certifiedCores });
    if (review) {
      returnFocus.current = document.activeElement instanceof HTMLElement ? document.activeElement : null;
      setPending(review);
      return false;
    }
    commit(next);
    return true;
  }, [commit, core, foreign.accepted, model, profile, scenario]);

  /** The profile with one answer changed; `decide` proposes it. */
  const withAnswer = useCallback((id: string, value: "accept" | "reject" | "clear"): BeliefProfile => {
    const accepted = profile.accepted.filter((entry) => entry !== id);
    const denied = profile.denied.filter((entry) => entry !== id);
    if (value === "accept") { accepted.push(id); }
    if (value === "reject") { denied.push(id); }
    return { accepted: accepted.sort(), denied: denied.sort() };
  }, [profile]);

  const decide = useCallback((id: string, value: "accept" | "reject" | "clear"): boolean =>
    propose(id, withAnswer(id, value)), [propose, withAnswer]);

  /** Move on from `from` using the state after the answer; the summary when no premise is left. */
  const advance = useCallback((from: string, after: BeliefProfile, reviewed: typeof history) => {
    if (!model || !selected) { return; }
    const next = nextPremise(model, selected.id, from, exploreAssumptions(model, after.accepted, after.denied), reviewed);
    go(next ? { premise: next, view: "guide" } : { premise: null, view: "summary" }, "replace");
  }, [go, model, selected]);

  const answer = useCallback((value: "accept" | "reject" | "skip") => {
    if (!current || !card || pending) { return; }
    if (value === "skip") {
      recordReview((entry) => markSkipped(entry, current));
      advance(current, profile, markSkipped(history, current));
      return;
    }
    // A change that needs review stays on this premise until the dialog resolves it.
    const next = withAnswer(current, value);
    if (propose(current, next)) { advance(current, next, history); }
  }, [advance, card, current, history, pending, profile, propose, recordReview, withAnswer]);

  useEffect(() => {
    if (place.view !== "guide") { return; }
    function onKey(event: KeyboardEvent) {
      const target = event.target as HTMLElement | null;
      if (event.repeat || pending || event.altKey || event.ctrlKey || event.metaKey || event.shiftKey) { return; }
      if (window.getSelection()?.toString()) { return; }
      const onCard = !target || target === document.body || Boolean(target.closest("[data-walk-card]"));
      if (!onCard || target?.closest("a, summary, input, textarea, select, [contenteditable='true']")) { return; }
      if (event.key === "ArrowRight") { event.preventDefault(); answer("accept"); }
      else if (event.key === "ArrowLeft") { event.preventDefault(); answer("reject"); }
      else if (event.key === "s" || event.key === "S") { answer("skip"); }
    }
    window.addEventListener("keydown", onKey);
    return () => window.removeEventListener("keydown", onKey);
  }, [answer, pending, place.view]);

  const closeDialog = useCallback(() => {
    setPending(null);
    window.setTimeout(() => returnFocus.current?.focus(), 0);
  }, []);
  /**
   * After the dialog commits a change that answers the guided screen's premise,
   * move on exactly as a clean answer would; other repairs stay in place.
   */
  const continueAfter = useCallback((id: string, next: BeliefProfile) => {
    if (placeRef.current.view === "guide" && id === current && (next.accepted.includes(id) || next.denied.includes(id))) {
      advance(id, next, history);
    }
  }, [advance, current, history]);
  const resolveDialog = useCallback((id: string, next: BeliefProfile) => {
    if (propose(id, next)) { continueAfter(id, next); }
  }, [continueAfter, propose]);
  const keepConflicts = useCallback((entry: Pending) => {
    const keys = [...(entry.review?.cores ?? []).map((core) => core.key), ...entry.collisions.map((collision) => `collision:${collision.denied}`)];
    commit(entry.next, keys.join("+"));
    continueAfter(entry.id, entry.next);
  }, [commit, continueAfter]);

  if (loadError) {
    return <div className={deck.deck}><p className={styles.wrap} role="alert">The argument catalogue could not be loaded ({loadError}). Reload the page to try again.</p></div>;
  }
  if (!core || !model || !scenario || !hydrated) {
    return <div className={deck.deck}><p className={styles.wrap} aria-busy="true">Loading the recorded arguments…</p></div>;
  }

  const openArgument = (id: string, trail: TrailStop[] = []) => go({ argument: id, view: "guide", premise: null, trail });

  return (
    <div className={deck.deck}>
      <div className={styles.wrap}>
        <div aria-live="polite" className={styles.live} role="status">{announcement}</div>
        {conflicts.length ? (
          <section aria-label="Certified conflicts among your answers" className={deck.warning} role="note">
            <p>
              Your accepted answers include every member of {conflicts.length === 1 ? "a verified incompatible set" : `${conflicts.length} verified incompatible sets`}
              {conflicts.every((entry) => entry.kept) ? ", which you chose to keep" : ""}. Consistency is not certified while it stays.
            </p>
            <ul className={styles.plain}>{conflicts.map((entry) => (
              <li key={entry.key}>
                <span className={deck.note}>{entry.profile} · certificate {entry.resultIds.map((id) => entry.resultLabels?.[id] ?? id).join(", ")}{entry.kept ? " · kept" : ""}</span>
                <ul>{entry.statementIds.map((id) => (
                  <li key={id}>{name(id)} <button className={deck.textButton} onClick={() => decide(id, "clear")} type="button">Withdraw</button></li>))}
                </ul>
              </li>))}
            </ul>
          </section>
        ) : null}
        {!selected ? (
          <Catalogue core={core} model={model} onOpen={(id) => openArgument(id)} scenario={scenario} history={history} name={name} />
        ) : (
          <ArgumentView
            argument={selected} card={card} core={core} current={current} decide={decide} go={go} history={history}
            model={model} name={name} onAnswer={answer} onOpen={openArgument} place={place} premises={selectedPremises}
            queue={queue} scenario={scenario} standingOf={standingOf} argumentsById={argumentsById}
          />
        )}
      </div>
      {pending ? <ConflictDialog name={name} onCancel={closeDialog} onKeep={keepConflicts} onPropose={resolveDialog} pending={pending} /> : null}
    </div>
  );
}

function routeText(status: ReturnType<typeof routeStatus>["status"]): string {
  switch (status) {
    case "supported": return "every premise accepted by you: its checked result applies";
    case "candidate": return "candidate — not checked: some premises are only reached through other routes";
    case "blocked": return "blocked by a rejected premise";
    default: return "open";
  }
}

function conclusionText(kind: ReturnType<typeof conclusionStatus>["kind"]): string {
  switch (kind) {
    case "accepted": return "you accepted it";
    case "rejected": return "you rejected it";
    case "checked-here": return "follows (checked) from premises you accepted, by this route's Lean-checked result: conditional on those answers";
    case "checked-elsewhere": return "follows (checked) from premises you accepted, by another route's Lean-checked result";
    case "candidate": return "candidate — not checked: reached only by chaining recorded routes, which no single checked proof covers";
    case "conflict": return "you rejected it, yet your accepted answers reach it";
    default: return "open: not reached by your answers";
  }
}

type Scenario = ReturnType<typeof exploreAssumptions>;
type History = ReturnType<typeof useReviewHistory>[0];

function Catalogue({ core, model, scenario, history, name, onOpen }: {
  core: WalkthroughCore; model: ForestTreeModel; scenario: Scenario; history: History; name: (id: string) => string; onOpen: (id: string) => void;
}) {
  // Filters survive opening a route and coming back (kept for the session).
  const saved = useMemo(() => {
    try { return JSON.parse(window.sessionStorage.getItem(FILTER_KEY) ?? "{}") as { query?: string; topic?: string; focusOnly?: boolean }; } catch { return {}; }
  }, []);
  const [query, setQuery] = useState(saved.query ?? "");
  const [topic, setTopic] = useState(saved.topic ?? "");
  const [focusOnly, setFocusOnly] = useState(saved.focusOnly ?? true);
  useEffect(() => {
    try { window.sessionStorage.setItem(FILTER_KEY, JSON.stringify({ query, topic, focusOnly })); } catch { /* memory only */ }
  }, [focusOnly, query, topic]);
  const [shown, setShown] = useState(CATALOGUE_PAGE);
  const topics = useMemo(() => [...new Set(core.arguments.map((argument) => argument.topic))].sort(), [core]);
  const groups = useMemo(() => {
    const byConclusion = new Map<string, WalkthroughArgument[]>();
    for (const argument of core.arguments) {
      const conclusion = core.ids[argument.conclusion];
      if (focusOnly && conclusion !== core.focus) { continue; }
      if (topic && argument.topic !== topic) { continue; }
      if (!matchesQuery(query, [argument.id, argument.label, argument.meaning, core.names[argument.conclusion], conclusion])) { continue; }
      byConclusion.set(conclusion, [...(byConclusion.get(conclusion) ?? []), argument]);
    }
    return [...byConclusion.entries()].sort(([a, left], [b, right]) =>
      Number(b === core.focus) - Number(a === core.focus) || Number(b === core.root) - Number(a === core.root) ||
      right.length - left.length || a.localeCompare(b));
  }, [core, focusOnly, query, topic]);
  const routeCount = groups.reduce((total, [, routes]) => total + routes.length, 0);

  return (
    <section aria-labelledby="catalogue-title">
      <p className={deck.eyebrow}>Arguments · guided walkthrough and premise tree</p>
      <h1 className={styles.title} id="catalogue-title">Walk through a recorded argument</h1>
      <p className={styles.lead}>
        Choose an argument to review its premises one at a time, or open its premise tree. Each argument here has a
        Lean-checked result: if its premises are true, its conclusion follows (routes marked “transcription only” re-present their premises and add no independent warrant). A checked result does not establish its
        premises; rejecting a premise blocks that route, not the conclusion. Your answers are the ones the{" "}
        <Link href="/">proposition deck</Link> and <Link href="/answers">your answers</Link> page use, saved on this device.
      </p>
      <div className={styles.filters}>
        <label>Search <input onChange={(event) => { setQuery(event.target.value); setShown(CATALOGUE_PAGE); }} placeholder="label, conclusion or id" type="search" value={query} /></label>
        <label>Topic{" "}
          <select onChange={(event) => { setTopic(event.target.value); setShown(CATALOGUE_PAGE); }} value={topic}>
            <option value="">All topics</option>
            {topics.map((entry) => <option key={entry} value={entry}>{entry}</option>)}
          </select>
        </label>
        <label className={styles.check}>
          <input checked={focusOnly} onChange={(event) => { setFocusOnly(event.target.checked); setShown(CATALOGUE_PAGE); }} type="checkbox" />
          Only routes to God’s existence (current research focus)
        </label>
      </div>
      <p className={deck.note}>{routeCount} {routeCount === 1 ? "route" : "routes"} to {groups.length} {groups.length === 1 ? "conclusion" : "conclusions"} match. Topics are the Lean module areas of the results. Order groups routes by conclusion; it ranks nothing.</p>
      <ol className={styles.groups}>
        {groups.slice(0, shown).map(([conclusion, routes]) => (
          <li key={conclusion}>
            <h2 className={styles.groupTitle}>{name(conclusion)}</h2>
            <p className={deck.note}><StandingBadge standing={core.standings[core.ids.indexOf(conclusion)]} /> · {routes.length} recorded checked {routes.length === 1 ? "route" : "routes"} · <PersonalBadge state={personalState(conclusion, scenario, history, consequencesFor(model, scenario))} /></p>
            <ul className={styles.routes}>
              {routes.map((argument) => {
                const coverage = reviewCoverage(model, argument.id, scenario, history);
                const route = routeStatus(model, argument.id, scenario).status;
                return (
                  <li key={argument.id}>
                    <button className={styles.routeButton} onClick={() => onOpen(argument.id)} type="button">
                      <span className={styles.routeLabel}>{argument.label}</span>
                      <span className={styles.routeMeta}>
                        {argument.premises.length} {argument.premises.length === 1 ? "premise" : "premises"} · {STANDING_LABELS[argument.standing]}
                        {argument.transcriptionOnly ? " · transcription only" : ""} · {argument.topic} · reviewed {coverage.reviewed} of {coverage.total}
                        {route === "open" ? "" : ` · ${routeText(route)}`}
                      </span>
                    </button>
                  </li>
                );
              })}
            </ul>
          </li>
        ))}
      </ol>
      {groups.length > shown ? <button className={deck.button} onClick={() => setShown(shown + CATALOGUE_PAGE)} type="button">Show more conclusions</button> : null}
    </section>
  );
}

function ArgumentView(props: {
  argument: WalkthroughArgument; card: DeckStatement | undefined; core: WalkthroughCore; current: string | null;
  decide: (id: string, value: "accept" | "reject" | "clear") => boolean; go: (next: Partial<Place>, mode?: "push" | "replace") => void;
  history: History; model: ForestTreeModel; name: (id: string) => string; onAnswer: (value: "accept" | "reject" | "skip") => void;
  onOpen: (id: string, trail?: TrailStop[]) => void; place: Place; premises: string[]; queue: string[]; scenario: Scenario;
  standingOf: (id: string) => StatementStanding; argumentsById: Map<string, WalkthroughArgument>;
}) {
  const { argument, core, go, history, model, name, place, premises, scenario, standingOf, argumentsById } = props;
  const conclusion = core.ids[argument.conclusion];
  const route = routeStatus(model, argument.id, scenario);
  const coverage = reviewCoverage(model, argument.id, scenario, history);
  const views: Array<[View, string]> = [["guide", "Guided walkthrough"], ["tree", "Premise tree"], ["summary", "Where you stand"]];
  const trailBack = place.trail.length ? place.trail[place.trail.length - 1] : null;
  /** This place, pushed onto the trail when the visitor opens another route, so returning restores it. */
  const here: TrailStop = { argument: argument.id, view: place.view, premise: place.view === "guide" ? props.current : place.premise };
  const back = (position: number) => {
    const stop = place.trail[position];
    go({ argument: stop.argument, premise: stop.premise, view: stop.view, trail: place.trail.slice(0, position) });
  };

  return (
    <article aria-labelledby="argument-title">
      <nav aria-label="Breadcrumb" className={styles.breadcrumb}>
        <button className={deck.textButton} onClick={() => go({ argument: null, premise: null, trail: [] })} type="button">Arguments</button>
        {place.trail.map((stop, position) => (
          <span key={`${stop.argument}-${position}`}> › <button className={deck.textButton} type="button"
            onClick={() => back(position)}>{argumentsById.get(stop.argument)?.label ?? stop.argument}</button></span>
        ))}
        <span aria-current="page"> › {argument.label}</span>
      </nav>
      <header className={styles.header}>
        <p className={deck.eyebrow}>Recorded argument · {argument.topic}</p>
        <h1 className={styles.title} id="argument-title">{argument.label}</h1>
        <p className={styles.conclusion}><span className={styles.label}>Conclusion</span> <Link href={`/statements/${conclusion}`}>{name(conclusion)}</Link></p>
        <p className={deck.note}>
          <StandingBadge standing={argument.standing} />{argument.transcriptionOnly ? " · transcription only: Lean checks it, but it re-presents its premises" : ""}
          {" "}· Lean results: {argument.results.map(([id], position) => <span key={id}>{position ? ", " : ""}<Link href={`/results/${id}`}>{argument.results.length === 1 ? "result" : `result ${position + 1}`}</Link></span>)}
          {" "}· <code title="argument id">{argument.id}</code>
        </p>
        <details className={styles.meaning}><summary>Recorded explanation</summary><p>{argument.meaning}</p></details>
        <p className={styles.progress}>
          Direct premises: {coverage.total} · reviewed {coverage.reviewed} · decided {coverage.decided} · reached from your accepts {coverage.implied}.
          {" "}Route: <strong>{routeText(route.status)}</strong>.
          {" "}Conclusion: {conclusionText(conclusionStatus(model, argument.id, scenario).kind)}.
          <span className={deck.note}> Counts measure your review coverage, never truth or strength.</span>
        </p>
        {conclusion === core.focus ? <p className={deck.note}>The research view of this route, with provisional judgments and withheld-premise comparisons: <Link href="/case/god-exists">God’s existence: current case</Link>.</p> : null}
        {trailBack ? <p><button className={deck.textButton} onClick={() => back(place.trail.length - 1)} type="button">← Return to {argumentsById.get(trailBack.argument)?.label ?? "the previous argument"}</button></p> : null}
      </header>

      <div aria-label="Views" className={styles.tabs} role="tablist">
        {views.map(([view, label]) => (
          <button aria-controls="argument-panel" aria-selected={place.view === view} className={styles.tab} key={view} role="tab"
            onClick={() => go({ view }, "replace")} type="button">{label}</button>
        ))}
      </div>

      <ol aria-label="Direct premises (all required together)" className={styles.chips}>
        {premises.map((id, position) => {
          const state = personalState(id, scenario, history, consequencesFor(model, scenario));
          const status = route.premises.find((entry) => entry.id === id)?.status;
          return (
            <li key={id}>
              <button aria-current={place.view === "guide" && props.current === id ? "step" : undefined}
                className={`${styles.chip} ${status ? styles[`c_${status}`] : ""}`} onClick={() => go({ premise: id, view: "guide" }, "replace")} type="button">
                <span className={styles.chipNumber}>{position + 1}</span> {personalLabel(state)}
              </button>
            </li>
          );
        })}
      </ol>

      <div id="argument-panel" role="tabpanel">
        {place.view === "guide" ? <Guided {...props} /> : null}
        {place.view === "tree" ? <PremiseTree argument={argument} core={core} history={history} model={model} name={name}
          onOpenArgument={(id) => props.onOpen(id, [...place.trail, here])}
          onReview={(id, route) => route && route !== argument.id
            ? go({ argument: route, premise: id, view: "guide", trail: [...place.trail, here] })
            : go({ premise: id, view: "guide" }, "replace")}
          scenario={scenario} standingOf={standingOf} /> : null}
        {place.view === "summary" ? <Summary {...props} conclusion={conclusion} route={route} /> : null}
      </div>
    </article>
  );
}

function Guided({ argument, card, current, decide, go, history, model, name, onAnswer, onOpen, place, premises, queue, scenario, standingOf, argumentsById }: Parameters<typeof ArgumentView>[0]) {
  if (!current) {
    return (
      <div className={styles.panel}>
        <p>No premise of this route is left undecided: each is answered by you or reached from your accepts (marked checked or candidate). Revisit any premise above, or see <button className={deck.textButton} onClick={() => go({ view: "summary" }, "replace")} type="button">where you stand</button>.</p>
      </div>
    );
  }
  const state = personalState(current, scenario, history, consequencesFor(model, scenario));
  const position = premises.indexOf(current);
  const supports = supportingRoutes(model, current).filter((id) => argumentsById.has(id));
  return (
    <article aria-labelledby="walk-proposition" className={`${deck.card} ${styles.walkCard}`} data-walk-card>
      <div className={deck.info}>
        {card ? (
          <PropositionDetails card={card} eyebrow={`Premise ${position + 1} of ${premises.length} · all premises are required together`} headingId="walk-proposition"
            status={<p className={styles.statusLine}><StandingBadge standing={standingOf(current)} /> <PersonalBadge state={state} /></p>}
            why={<p>{queue.includes(current) ? "The next premise of this route you have not decided and that is not reached from your accepts." : "You chose to revisit it."} This is navigation, not a judgment of truth.</p>} />
        ) : (
          <>
            <p className={deck.eyebrow}>Premise {position + 1} of {premises.length}</p>
            <h1 className={deck.proposition} id="walk-proposition">{name(current)}</h1>
            <p className={styles.statusLine}><StandingBadge standing={standingOf(current)} /> <PersonalBadge state={state} /></p>
            <p className={deck.note} aria-busy="true">Loading its definitions and evidence… Answers become available once they are shown.</p>
          </>
        )}
        {supports.length ? (
          <div className={styles.supports}>
            <p className={deck.note}>Before answering you can explore {supports.length === 1 ? "the recorded checked route" : `the ${supports.length} recorded checked routes`} to this premise; you return here afterwards.</p>
            <ul>{supports.slice(0, 6).map((id) => (
              <li key={id}><button className={deck.textButton} onClick={() => onOpen(id, [...place.trail, { argument: argument.id, view: "guide", premise: current }])} type="button">{argumentsById.get(id)?.label ?? id}</button>
                {" "}<span className={deck.note}>({STANDING_LABELS[argumentsById.get(id)!.standing]}{argumentsById.get(id)!.transcriptionOnly ? " · transcription only" : ""})</span></li>))}
            </ul>
          </div>
        ) : null}
      </div>
      <div className={deck.decide}>
        <div className={deck.buttons}>
          <button className={`${deck.button} ${deck.reject}`} disabled={!card} onClick={() => onAnswer("reject")} type="button">Reject <kbd>←</kbd></button>
          <button className={deck.button} disabled={!card} onClick={() => onAnswer("skip")} type="button">Skip <kbd>S</kbd></button>
          <button className={`${deck.button} ${deck.accept}`} disabled={!card} onClick={() => onAnswer("accept")} type="button">Accept <kbd>→</kbd></button>
        </div>
        <div className={deck.hint}>
          {state.decision !== "none" ? <><button className={deck.textButton} onClick={() => decide(current, "clear")} type="button">Withdraw my answer</button> · </> : null}
          Skip leaves it undecided and available later. A decided premise is not asked again unless you open it.
        </div>
      </div>
    </article>
  );
}

function PremiseTree({ argument, core, history, model, name, onOpenArgument, onReview, scenario, standingOf }: {
  argument: WalkthroughArgument; core: WalkthroughCore; history: History; model: ForestTreeModel; name: (id: string) => string;
  onOpenArgument: (id: string) => void; onReview: (id: string, route?: string) => void; scenario: Scenario; standingOf: (id: string) => StatementStanding;
}) {
  const storageKey = `formal-logos:walk-tree:${argument.id}`;
  const [open, setOpen] = useState<Set<string>>(() => {
    try { return new Set(JSON.parse(window.sessionStorage.getItem(storageKey) ?? "[]") as string[]); } catch { return new Set(); }
  });
  const shared = useMemo(() => sharedPremises(model), [model]);
  const toggle = (key: string) => setOpen((current) => {
    const next = new Set(current);
    if (next.has(key)) { next.delete(key); } else { next.add(key); }
    try { window.sessionStorage.setItem(storageKey, JSON.stringify([...next])); } catch { /* memory only */ }
    return next;
  });
  const premises = argument.premises.map((premise) => core.ids[premise]);
  const context: TreeContext = { core, history, model, name, onOpenArgument, onReview, open, scenario, shared, standingOf, toggle };

  return (
    <section aria-labelledby="tree-title" className={styles.panel}>
      <h2 className={styles.panelTitle} id="tree-title">Premise tree</h2>
      <p className={deck.note}>All direct premises are required together (AND). Expanding a premise lists the recorded checked routes to it; any one of them suffices (OR). Shared premises and cycles are marked, and a cycle is not expanded again. Choosing a premise opens its review screen.</p>
      <ul aria-label="Direct premises (all required together)" className={styles.tree}>
        {premises.map((id) => <TreeNode ancestors={new Set([core.ids[argument.conclusion]])} context={context} id={id} key={id} path={id} />)}
      </ul>
    </section>
  );
}

function Summary({ argument, conclusion, decide, go, history, model, name, onOpen, place, premises, route, scenario, argumentsById }:
  Parameters<typeof ArgumentView>[0] & { conclusion: string; route: ReturnType<typeof routeStatus> }) {
  const groups: Array<[string, string[]]> = [
    ["Accepted by you", route.premises.filter((entry) => entry.status === "accepted").map((entry) => entry.id)],
    ["Not accepted, but reached from your accepts (each is marked checked or candidate)", route.premises.filter((entry) => entry.status === "follows").map((entry) => entry.id)],
    ["Rejected by you: this route is blocked", route.premises.filter((entry) => entry.status === "rejected").map((entry) => entry.id)],
    ["In conflict: you rejected them, yet your accepted answers reach them", route.premises.filter((entry) => entry.status === "conflict").map((entry) => entry.id)],
    ["Unresolved: what this route still needs from you", route.premises.filter((entry) => entry.status === "missing").map((entry) => entry.id)],
  ];
  const alternatives = alternativeRoutes(model, argument.id, scenario);
  const conclusionState = personalState(conclusion, scenario, history, consequencesFor(model, scenario));
  const status = conclusionStatus(model, argument.id, scenario).kind;
  return (
    <section aria-labelledby="summary-title" className={styles.panel}>
      <h2 className={styles.panelTitle} id="summary-title">Where you stand on this route</h2>
      <p>
        Route status: <strong>{routeText(route.status)}</strong>.
        {" "}Conclusion: <strong>{conclusionText(status)}</strong>.
      </p>
      <p className={deck.note}>
        {route.status === "supported"
          ? "Under your answers this route's Lean-checked result applies: the conclusion follows if the premises you accepted are true. That does not establish those premises, is not an endorsement, and you may still accept or reject the conclusion yourself."
          : route.status === "blocked"
            ? "A rejected premise blocks this route only. It does not refute the conclusion, and the theorem stays valid; another recorded route may avoid the rejected premise."
            : route.status === "candidate"
              ? "Every premise is accepted or reached from your accepts, but some only through other recorded routes. Chaining matching statement ids is a candidate: no single checked proof covers the chain. Accepting those premises explicitly would make this route's checked result apply."
              : "The conclusion does not follow from your answers by this route: some premises are still undecided."}
      </p>
      {groups.map(([title, ids]) => ids.length ? (
        <div key={title}>
          <h3 className={styles.subTitle}>{title}</h3>
          <ul className={styles.plain}>{ids.map((id) => (
            <li key={id}><button className={deck.textButton} onClick={() => go({ premise: id, view: "guide" }, "replace")} type="button">{name(id)}</button>
              {" "}<span className={deck.note}>({personalLabel(personalState(id, scenario, history, consequencesFor(model, scenario)))})</span></li>))}
          </ul>
        </div>
      ) : null)}
      <h3 className={styles.subTitle}>Your own answer on the conclusion</h3>
      <p className={deck.note}>You may accept or reject the conclusion independently of any route; nothing here records it for you. Currently: {personalLabel(conclusionState)}.</p>
      <div className={styles.inline}>
        <button className={deck.button} onClick={() => decide(conclusion, "accept")} type="button">Accept the conclusion</button>
        <button className={deck.button} onClick={() => decide(conclusion, "reject")} type="button">Reject the conclusion</button>
        {conclusionState.decision !== "none" ? <button className={deck.button} onClick={() => decide(conclusion, "clear")} type="button">Withdraw my answer</button> : null}
      </div>
      <h3 className={styles.subTitle}>Other recorded routes to the same conclusion</h3>
      {alternatives.length ? (
        <>
          <p className={deck.note}>Recorded alternatives, not claimed to be independent, exhaustive or better supported. “Does not list” is a direct omission only; whether a route depends on a rejected premise through the support of its own premises is not determined here.</p>
          <ul aria-label="Other recorded routes" className={styles.plain}>{alternatives.slice(0, 12).map((entry) => (
            <li key={entry.id} className={styles.alternative}>
              <button className={deck.textButton} onClick={() => onOpen(entry.id, [...place.trail, { argument: argument.id, view: "summary", premise: null }])} type="button">{argumentsById.get(entry.id)?.label ?? entry.id}</button>
              <span className={deck.note}>
                {" "}· {routeText(entry.status)}
                {entry.rejected.length ? ` · blocked by your rejection of ${entry.rejected.length === 1 ? "one of its premises" : `${entry.rejected.length} of its premises`}` : ""}
                {entry.omits.length ? ` · does not list ${entry.omits.length === 1 ? "your rejected premise" : `${entry.omits.length} of your rejected premises`}` : ""}
                {entry.shares.length ? ` · also lists ${entry.shares.length === 1 ? "a premise you rejected" : `${entry.shares.length} premises you rejected`}` : ""}
                {entry.additional.length ? ` · needs ${entry.additional.length} more ${entry.additional.length === 1 ? "assumption" : "assumptions"}` : ""}
                {entry.status === "supported" ? " · every premise is one you accepted" : ""}
              </span>
              {entry.rejected.length ? <details><summary>Premises you rejected that it needs</summary><ul>{entry.rejected.map((id) => <li key={id}>{name(id)}</li>)}</ul></details> : null}
              {entry.additional.length ? <details><summary>Its additional assumptions</summary><ul>{entry.additional.map((id) => <li key={id}>{name(id)}</li>)}</ul></details> : null}
            </li>))}
          </ul>
          {alternatives.length > 12 ? <p className={deck.note}>{alternatives.length - 12} more routes to this conclusion are in the catalogue.</p> : null}
        </>
      ) : <p className={deck.note}>No other checked route to this conclusion is recorded.</p>}
      <h3 className={styles.subTitle}>Next</h3>
      <ul className={styles.plain}>
        <li><button className={deck.textButton} onClick={() => go({ view: "guide", premise: null }, "replace")} type="button">Continue the guided walkthrough</button></li>
        <li><button className={deck.textButton} onClick={() => go({ view: "tree" }, "replace")} type="button">Investigate supporting routes in the premise tree</button></li>
        <li><Link href={`/statements/${conclusion}`}>Inspect the conclusion, its objections and rivals</Link></li>
        <li><button className={deck.textButton} onClick={() => go({ argument: null, premise: null, trail: [] })} type="button">Return to the catalogue</button></li>
      </ul>
    </section>
  );
}

type TreeContext = {
  core: WalkthroughCore; history: History; model: ForestTreeModel; name: (id: string) => string; onOpenArgument: (id: string) => void;
  /** Opens a premise's review screen; `route` is the supporting route a nested premise belongs to. */
  onReview: (id: string, route?: string) => void; open: ReadonlySet<string>; scenario: Scenario; shared: ReadonlyMap<string, number>;
  standingOf: (id: string) => StatementStanding; toggle: (key: string) => void;
};

/** One statement of the premise tree; its supporting routes (OR) and their premises (AND) expand on request. */
function TreeNode({ id, path, ancestors, context, route }: {
  id: string; path: string; ancestors: ReadonlySet<string>; context: TreeContext; route?: string;
}) {
  const { core, history, model, name, onOpenArgument, onReview, open, scenario, shared, standingOf, toggle } = context;
  const routes = supportingRoutes(model, id);
  const cycle = ancestors.has(id);
  const expanded = open.has(path) && !cycle;
  const uses = shared.get(id) ?? 1;
  return (
    <li className={styles.node}>
      <div className={styles.nodeRow}>
        {routes.length && !cycle ? (
          <button aria-expanded={expanded} aria-label={`${expanded ? "Collapse" : "Expand"} the ${routes.length} supporting ${routes.length === 1 ? "route" : "routes"}`}
            className={styles.toggle} onClick={() => toggle(path)} type="button">{expanded ? "−" : "+"}</button>
        ) : <span aria-hidden className={styles.leaf}>·</span>}
        <span className={styles.nodeText}>
          <button className={styles.nodeName} onClick={() => onReview(id, route)} type="button">{name(id)}</button>
          <span className={styles.nodeMeta}>
            <StandingBadge standing={standingOf(id)} /> <PersonalBadge state={personalState(id, scenario, history, consequencesFor(model, scenario))} />
            {uses > 1 ? <span className={styles.shared}> shared: premise of {uses} catalogued routes</span> : null}
            {cycle ? <span className={styles.cycle}> cycle: already above on this branch, not expanded again</span> : null}
            {!routes.length ? <span className={deck.note}> no checked route concludes it</span> : null}
          </span>
        </span>
      </div>
      {expanded ? (
        <ul aria-label="Alternative supporting routes (any one suffices)" className={styles.or}>
          {routes.map((routeId) => {
            const route = model.arguments[routeId];
            const next = new Set([...ancestors, id]);
            return (
              <li key={routeId}>
                <p className={styles.orLabel}>
                  <span className={styles.label}>Route</span>{" "}
                  <button className={deck.textButton} onClick={() => onOpenArgument(routeId)} type="button">{core.arguments.find((entry) => entry.id === routeId)?.label ?? routeId}</button>
                  {route.transcriptionOnly ? <span className={deck.note}> · transcription only</span> : null}
                  {!route.premises.length ? <span className={deck.note}> · no ordinary premises recorded</span> : null}
                </p>
                <ul aria-label="Premises (all required together)" className={styles.and}>
                  {[...new Set(route.premises)].map((premise) => <TreeNode ancestors={next} context={context} id={premise} key={premise} path={`${path}/${routeId}/${premise}`} route={routeId} />)}
                </ul>
              </li>
            );
          })}
        </ul>
      ) : null}
    </li>
  );
}

"use client";

import Link from "@/components/link";
import { TREE_MEANING_LIMIT, type ForestArgument, type ForestTreeModel } from "@/lib/argument-forest";
import { sortAssumptionArguments, type AssumptionRelevance, type RouteReadiness } from "@/lib/assumption-relevance";
import type { AssumptionScenario } from "@/lib/argument-scenarios";
import styles from "./answers.module.css";

export type TreeProps = {
  model: ForestTreeModel;
  id: string;
  selected: string;
  expanded: ReadonlySet<string>;
  onSelect: (id: string) => void;
  onToggle: (id: string) => void;
  depth?: number;
  ancestors?: readonly string[];
  path?: string;
  scenario?: AssumptionScenario;
  relevance?: AssumptionRelevance;
  onAssume?: (id: string, value: "true" | "false" | "clear") => void;
};

function excerpt(value: string, limit = 115) {
  if (value.length <= limit) { return value; }
  return value.slice(0, limit - 1).trimEnd() + "…";
}

function RouteSummary({ readiness }: { readiness?: RouteReadiness }) {
  if (!readiness) { return null; }
  const state = readiness.contradicted ? "contradicted" :
    !readiness.applicable ? "informational" : readiness.unresolved ? "unresolved" : "satisfied";
  return <p className={styles.routeReadiness} data-readiness={state}>
    <strong>{state === "contradicted" ? "Blocked by a denied premise" :
      state === "informational" ? "Not an applicable result route" :
        state === "unresolved" ? "More premises needed" : "Ready in this what-if"}</strong>
    <span>{readiness.satisfied} satisfied · {readiness.unresolved} unresolved · {readiness.contradicted} denied</span>
  </p>;
}

export function StatementBranch({
  model, id, selected, expanded, onSelect, onToggle, depth = 0, ancestors = [],
  path = "root", scenario, relevance, onAssume,
}: TreeProps) {
  const statement = model.statements[id];
  if (!statement) {
    return <p className={styles.missing}>This premise is outside the bounded map. Inspect its corpus record.</p>;
  }
  const repeated = ancestors.includes(id);
  const argumentIds = relevance ? sortAssumptionArguments(statement.argumentIds, relevance) : statement.argumentIds;
  const availableArguments = argumentIds
    .map((argumentId) => model.arguments[argumentId])
    .filter((argument): argument is ForestArgument => Boolean(argument));
  const argumentsShown = availableArguments;
  const canExpand = !repeated && argumentsShown.length > 0;
  const isExpanded = canExpand && expanded.has(path);
  const assumedTrue = scenario?.accepted.has(id) ?? false;
  const assumedFalse = scenario?.denied.has(id) ?? false;
  const implied = scenario?.derived.has(id) ?? false;
  const conflicted = scenario?.conflicts.has(id) ?? false;

  return <div className={styles.branch}>
    <div className={styles.statement} data-status={statement.status} data-selected={selected === id}
      data-assumption={assumedTrue ? "true" : assumedFalse ? "false" : implied ? "implied" : undefined}
      data-premise-state={scenario ? assumedFalse ? "contradicted" : assumedTrue || implied ? "satisfied" : "unresolved" : undefined}>
      <button type="button" aria-pressed={selected === id} onClick={() => onSelect(id)}
        className={styles.statementSelect}
        aria-label={"Focus proposition: " + statement.paraphrase}>
        <span className={styles.statementMarker} aria-hidden="true" />
        <span className={styles.statementText}>
          <span className={styles.statementTitle}>{statement.paraphrase}</span>
          <span className={styles.statementMeta}>{statement.statusLabel}</span>
          {scenario ? <span className={styles.scenarioFlag}>
            {assumedTrue ? "What-if · assumed true" : assumedFalse ?
              conflicted ? "What-if · denied, but also derived" : "What-if · assumed false" :
              implied ? "What-if · follows from selected premises" : "What-if · unresolved"}
          </span> : null}
        </span>
      </button>
      {canExpand ? <button type="button" className={styles.expand}
        aria-label={(isExpanded ? "Collapse arguments for " : "Expand all arguments for ") + statement.paraphrase}
        aria-expanded={isExpanded} onClick={() => onToggle(path)}>
        {isExpanded ? "−" : "+"}
      </button> : null}
    </div>
    {scenario && onAssume ? <div className={styles.assumptionButtons} role="group"
      aria-label={"Hypothetical truth of " + statement.paraphrase}>
      <button type="button" aria-pressed={assumedTrue}
        onClick={() => onAssume(id, assumedTrue ? "clear" : "true")}>True</button>
      <button type="button" aria-pressed={assumedFalse}
        onClick={() => onAssume(id, assumedFalse ? "clear" : "false")}>False</button>
    </div> : null}
    {repeated ? <p className={styles.hint}>
      Cycle in this path · the proposition can be explored from a different branch
    </p> : null}
    {!repeated && statement.totalArguments > 0 && !argumentsShown.length ?
      <p className={styles.hint}>Further arguments are outside this overview. Focus this proposition to inspect its records.</p> : null}
    {isExpanded ? <div className={styles.supports}>
      <p className={styles.junction}>OR · {statement.totalArguments} recorded argument{statement.totalArguments === 1 ? "" : "s"} supporting this conclusion</p>
      <div className={styles.argumentColumns}>
        {argumentsShown.map((argument) => <section key={argument.id} className={styles.argument}
          aria-label={"Argument " + argument.id}>
          <div className={styles.argumentHeading}>
            <span>AND · {argument.premises.length} ordinary premise{argument.premises.length === 1 ? "" : "s"}</span>
            <span>{argument.resultIds.length ? (argument.transcriptionOnly ? "Transcription result" : "Result recorded") : "No result recorded"}</span>
          </div>
          {scenario ? <RouteSummary readiness={relevance?.routeReadiness.get(argument.id)} /> : null}
          <p className={styles.argumentMeaning}>{excerpt(argument.meaning, TREE_MEANING_LIMIT)}</p>
          {argument.premises.length ? <div className={styles.premises}>
            {argument.premises.map((premise, index) =>
              <StatementBranch key={premise + ":" + index} model={model} id={premise} selected={selected}
                expanded={expanded} onSelect={onSelect} onToggle={onToggle}
                path={path + "/" + argument.id + ":" + index}
                scenario={scenario} relevance={relevance} onAssume={onAssume}
                depth={depth + 1} ancestors={[...ancestors, id]} />)}
          </div> : <p className={styles.hint}>No ordinary premises listed. Consult the result for any commitments or conditions.</p>}
          <div className={styles.argumentFooter}>
            <span className={styles.mono}>{excerpt(argument.id, 37)}</span>
            {argument.resultIds[0] ? <Link href={"/results/" + argument.resultIds[0]}>Inspect result</Link> : null}
          </div>
        </section>)}
      </div>
      {statement.totalArguments > argumentsShown.length ? <p className={styles.hint}>
        +{statement.totalArguments - argumentsShown.length} additional argument routes are collapsed in this overview.
      </p> : null}
    </div> : null}
  </div>;
}

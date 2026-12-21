import type { Corpus, CorpusResult } from "./corpus";
import type { FrontierReport } from "./site-state";

/** Exact declared case-split applications and their input/result bindings.
 * No semantics or verification status is inferred from prose or identifiers. */
export function forkUses(corpus: Pick<Corpus, "inferences" | "results">, result: CorpusResult) {
  return corpus.inferences
    .filter((step) => result.argument.inference_ids.includes(step.id) && step.rule === "disjunction_elimination")
    .map((step) => ({
      step,
      evidence: corpus.results.filter((producer) =>
        producer.id !== result.id && step.input_statement_ids.includes(producer.argument.conclusion_statement_id)),
    }))
    .filter((use) => use.evidence.length > 0)
    .sort((a, b) => a.step.id.localeCompare(b.step.id));
}

/** The converse of `forkUses`: every declared disjunction-elimination step that
 * takes this result's conclusion as an exact input, with the verified
 * (non-superseded) results whose arguments bind that step. A step that no
 * verified result binds is a declared use with no verified use yet. A result
 * whose conclusion no such step consumes is not shown as a fork at all: the
 * explorer does not classify forks from prose, labels or theorem names. */
export function forkConsumers(corpus: Pick<Corpus, "inferences" | "results">, result: CorpusResult) {
  const conclusion = result.argument.conclusion_statement_id;
  return corpus.inferences
    .filter((step) => step.rule === "disjunction_elimination" && step.input_statement_ids.includes(conclusion))
    .map((step) => ({
      step,
      consumers: corpus.results
        .filter((consumer) => consumer.id !== result.id && consumer.argument.inference_ids.includes(step.id))
        .sort((a, b) => a.id.localeCompare(b.id)),
    }))
    .sort((a, b) => a.step.id.localeCompare(b.step.id));
}

export type ForkContinuation = {
  /** The consequence's upward argument walk reaches the root (`reaching_root_statements`). */
  reachesRoot: boolean;
  /** Root-skeleton stages whose conclusion rests on the consequence (`statement_stages`). */
  stages: number[];
  /** Statements reached by the route-aware upward walk from the consequence as a premise (`premise_dependents`). */
  dependentStatements: string[];
};

/** Where a fork's branch consequence continues, read from the computed frontier
 * projection only. Reaching the root is placement, not support or closure. */
export function forkContinuation(
  report: Pick<FrontierReport, "reaching_root_statements" | "statement_stages" | "premise_dependents">,
  statementId: string,
): ForkContinuation {
  return {
    reachesRoot: report.reaching_root_statements.includes(statementId),
    stages: [...(report.statement_stages[statementId] ?? [])].sort((a, b) => a - b),
    dependentStatements: [...(report.premise_dependents[statementId]?.statements ?? [])].sort(),
  };
}

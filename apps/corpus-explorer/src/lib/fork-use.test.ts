import { expect, test } from "bun:test";
import { getCorpus } from "./corpus";
import { forkConsumers, forkContinuation, forkUses } from "./fork-use";
import { legacyUuid } from "./corpus-ids";

test("fork use follows exact inference inputs and producing result, not prose", () => {
  const corpus = getCorpus();
  const result = corpus.results.find((entry) => entry.id === legacyUuid("result", "RECIPROCAL-EVENT-RESPECT-CONSTRAINT"))!;
  const uses = forkUses(corpus, result);
  expect(uses.map((use) => use.step.id)).toEqual([legacyUuid("inference", "INF-TEMPORAL-RECIPROCAL-FORK-USE")]);
  expect(uses[0].evidence.map((entry) => entry.id)).toEqual([legacyUuid("result", "TEMPORAL-DIRECTION-FRAMEWORK")]);
  expect(uses[0].evidence[0].argument.premise_statement_ids).toEqual([]);
  expect(uses[0].step.output_statement_id).toBe(result.argument.conclusion_statement_id);
  const unrelated = structuredClone(result);
  unrelated.argument.inference_ids = [];
  unrelated.meaning = `Fork applied here: TEMPORAL-DIRECTION-FRAMEWORK ${legacyUuid("result", "TEMPORAL-DIRECTION-FRAMEWORK")}`;
  expect(forkUses(corpus, unrelated)).toEqual([]);
  const noRule = { ...corpus, inferences: corpus.inferences.map((step) => ({ ...step, rule: "exploratory" })) };
  expect(forkUses(noRule, result)).toEqual([]);
});

test("converse fork use lists only verified results binding a declared case split of the conclusion", () => {
  const corpus = getCorpus();
  const fork = corpus.results.find((entry) => entry.id === legacyUuid("result", "TEMPORAL-DIRECTION-FRAMEWORK"))!;
  const uses = forkConsumers(corpus, fork);
  expect(uses.map((use) => use.step.id).sort()).toEqual(
    [legacyUuid("inference", "INF-FIRST-WAY-SLICE-FORK-USE"), legacyUuid("inference", "INF-TEMPORAL-RECIPROCAL-FORK-USE")].sort(),
  );
  const consumers = Object.fromEntries(uses.map((use) => [use.step.id, use.consumers.map((entry) => entry.id)]));
  expect(consumers[legacyUuid("inference", "INF-TEMPORAL-RECIPROCAL-FORK-USE")]).toEqual([legacyUuid("result", "RECIPROCAL-EVENT-RESPECT-CONSTRAINT")]);
  expect(consumers[legacyUuid("inference", "INF-FIRST-WAY-SLICE-FORK-USE")]).toEqual([legacyUuid("result", "FIRST-WAY-SLICE-ROUTE")]);
  for (const use of uses) expect(use.step.input_statement_ids).toContain(fork.argument.conclusion_statement_id);

  // A declared step that no verified result binds is a use with no verified use yet.
  const unbound = { ...corpus, results: corpus.results.map((entry) => ({ ...entry, argument: { ...entry.argument, inference_ids: [] } })) };
  expect(forkConsumers(unbound, fork).every((use) => use.consumers.length === 0)).toBe(true);
  // Neither another rule nor a prose mention of the fork makes a use.
  const noRule = { ...corpus, inferences: corpus.inferences.map((step) => ({ ...step, rule: "exploratory" })) };
  expect(forkConsumers(noRule, fork)).toEqual([]);
  const proseOnly = {
    ...corpus,
    inferences: corpus.inferences.map((step) => ({
      ...step,
      input_statement_ids: step.input_statement_ids.filter((id) => id !== fork.argument.conclusion_statement_id),
    })),
  };
  expect(forkConsumers(proseOnly, fork)).toEqual([]);
});

test("fork continuation reads only the computed frontier projection", () => {
  const report = {
    reaching_root_statements: ["B"],
    statement_stages: { B: [2, 1] },
    premise_dependents: { B: { arguments: ["X"], statements: ["D", "C"] } },
  };
  expect(forkContinuation(report, "B")).toEqual({ reachesRoot: true, stages: [1, 2], dependentStatements: ["C", "D"] });
  expect(forkContinuation(report, "A")).toEqual({ reachesRoot: false, stages: [], dependentStatements: [] });
});

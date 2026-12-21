import { readdirSync, readFileSync } from "node:fs";
import path from "node:path";

import { getCorpus } from "./corpus";
import { CRUX_STAGES, cruxMap, parseAttempt, parseBottlenecks, parseStandings, type AttemptRecord, type CruxMap } from "./cruxes";
import { repositoryRoot, truthJson } from "./truth-cli";

/** The attempt records as stored: the dossier transport drops their assessment history and revisions. */
export function readAttempts(): AttemptRecord[] {
  const directory = path.join(repositoryRoot, "corpus", "attempts");
  return readdirSync(directory).filter((file) => file.endsWith(".json")).sort()
    .map((file) => parseAttempt(JSON.parse(readFileSync(path.join(directory, file), "utf8"))));
}

let cached: CruxMap | undefined;

/**
 * One `truth bottlenecks` run over the followed stages and one standings
 * report, both at the default root, whose stages 1 and 2 are the conclusions
 * in `CRUX_STAGES`.
 */
export function getCruxMap(): CruxMap {
  if (!cached) {
    const stages = CRUX_STAGES.flatMap(({ stage }) => ["--stage", String(stage)]);
    cached = cruxMap({
      corpus: getCorpus(),
      attempts: readAttempts(),
      bottlenecks: parseBottlenecks(truthJson(["bottlenecks", ...stages, "--min-arguments", "1"])),
      standings: parseStandings(truthJson(["orphans", "--standings"])),
    });
  }
  return cached;
}

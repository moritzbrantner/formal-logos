import { describe, expect, test } from "bun:test";

import { getCorpus } from "./corpus";
import { excerpt } from "./excerpt";
import { filterFinderEntries, type FinderEntry } from "./record-finder";
import {
  definitionFinderEntries,
  disambiguationFinderEntries,
  disambiguationView,
  lexiconFinderEntries,
  sensesOfDefinition,
  termIndex,
} from "./terms";

const corpus = getCorpus();

describe("term pages (#2364)", () => {
  test("every registered sense resolves to its disambiguation and definition", () => {
    const index = termIndex(corpus);
    for (const disambiguation of corpus.disambiguations) {
      for (const sense of disambiguation.senses ?? []) {
        expect(index.senses.get(sense.id)?.disambiguation.id).toBeDefined();
        expect(sensesOfDefinition(corpus, sense.definition_id).some((entry) => entry.sense.id === sense.id)).toBe(true);
      }
    }
  });

  test("a disambiguation view keeps retired entries apart, with their reasons", () => {
    const withRetired = corpus.disambiguations.find((entry) => entry.senses?.some((sense) => sense.retired));
    expect(withRetired).toBeDefined();
    const view = disambiguationView(corpus, withRetired!);
    const retired = view.senses.filter((entry) => entry.retired);
    expect(retired.length).toBeGreaterThan(0);
    for (const entry of retired) expect(entry.sense.retired?.reason.length).toBeGreaterThan(0);
  });

  test("selections, bridges and allowlist entries name senses of the record they are shown on", () => {
    for (const disambiguation of corpus.disambiguations) {
      const view = disambiguationView(corpus, disambiguation);
      const own = new Set(view.senses.map((entry) => entry.sense.id));
      for (const bridge of view.bridges) expect(own.has(bridge.from) || own.has(bridge.to)).toBe(true);
      for (const entry of view.allowlist) expect(entry.senseIds.some((id) => own.has(id))).toBe(true);
      for (const sense of view.senses) {
        for (const argument of sense.selectedBy) expect(argument.term_senses?.[disambiguation.term_label!]).toBe(sense.sense.id);
      }
    }
    const bridged = corpus.arguments.find((argument) => argument.sense_bridges?.length);
    const bridge = bridged!.sense_bridges![0];
    const owner = corpus.disambiguations.find((entry) => entry.senses?.some((sense) => sense.id === bridge.from));
    expect(disambiguationView(corpus, owner!).bridges.some((entry) => entry.argumentId === bridged!.id)).toBe(true);
  });

  test("index files cover every record with short rows", () => {
    expect(definitionFinderEntries(corpus).length).toBe(corpus.definitions.length);
    expect(disambiguationFinderEntries(corpus).length).toBe(corpus.disambiguations.length);
    const lexicon = lexiconFinderEntries(corpus);
    expect(lexicon.length).toBe(termIndex(corpus).lexicon.length);
    expect(lexicon.length).toBeGreaterThan(0);
    for (const entry of [...definitionFinderEntries(corpus), ...lexicon]) expect(entry.text.length).toBeLessThanOrEqual(221);
  });

  test("the finder filter matches every query word and every selected facet", () => {
    const entries: FinderEntry[] = [
      { id: "a", title: "act", badges: ["technical"], text: "Being in actuality.", search: "acts", facets: { class: "technical" } },
      { id: "b", title: "potency", badges: ["technical"], text: "Capacity for act.", search: "", facets: { class: "technical" } },
      { id: "c", title: "actor", badges: ["ordinary"], text: "One who acts.", search: "", facets: { class: "ordinary" } },
    ];
    expect(filterFinderEntries(entries, "", {}).map((entry) => entry.id)).toEqual(["a", "b", "c"]);
    expect(filterFinderEntries(entries, "ACT", { class: "technical" }).map((entry) => entry.id)).toEqual(["a", "b"]);
    expect(filterFinderEntries(entries, "capacity act", {}).map((entry) => entry.id)).toEqual(["b"]);
    expect(filterFinderEntries(entries, "act", { class: "ordinary" }).map((entry) => entry.id)).toEqual(["c"]);
  });

  test("excerpts shorten long text on a word-neutral boundary marker", () => {
    expect(excerpt("short")).toBe("short");
    expect(excerpt("x".repeat(300), 10)).toBe(`${"x".repeat(10)}…`);
  });
});

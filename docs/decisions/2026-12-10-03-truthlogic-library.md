---
date: 2026-12-10
where: "owner decision, 2026-12-10 (lane C; [logic library audit](docs/notes/logic-library-audit-2026-12-10.md)); points 1–10 proposed, owner approval in PR review"
---
**The TruthLogic Library.** The owner decided that the general logic modules
are a library treated like Mathlib: built, tested and reviewed separately,
inside this repository. A separate Lake package cannot keep the `TruthCore.*`
module names that frozen Challenges import (audit §4.1), so TruthLogic is a
second `lean_lib` in `lakefile.toml`, declared after `TruthCore`, with
`roots = []` and an explicit module list; no file moves and no renames. The
first wave is `Modal.FrameBoxCore`, `Modal.Kripke`, `Modal.Cube`,
`Modal.GraphBridge`, `Modal.Convergence`, with `Modal.Examples` as its test
module. `lake build TruthLogic` builds it alone; TruthCore still builds the
same files, unchanged. Gates: `scripts/logic_library.py check` (purity and
Mathlib-free tier, offline; blocking in `scripts/preflight.sh` and CI) and
`scripts/logic_library.py axioms` (axiom tiers of the built declarations; CI
job `logic-library` and the `corpus-and-lean` tests).

**Status of points 1–10: proposed, owner approval in PR review.** Each point
settles a question of audit §7. Until approved, the current rules govern.

1. **Standing under "Connect every library to the case".** Library
   declarations are mathematics, not corpus results: they are not registered
   as results, and the orphans, placement and connectivity gates, which judge
   results and statements, do not apply to them. The library grows only on
   case demand: each addition names the consumer that needs it (a brief, a
   result, or a root-route node), or completes the API of a notion a consumer
   already uses. This amends the 2026-11-07 decision
   (`2026-11-07-02-connect-libraries-to-the-case.md`); it does not repeal it.
   Every result built on the library stays under every gate.
2. **Existing pure results.** StandardCorrespondence, GraphBridge,
   Convergence, DeonticFutureBoundary, the Fitch and PLG results and the
   others keep their records and current standing; this decision re-places
   none of them. When a general theorem moves into the library, it gets a new
   library name; the Solution keeps its theorem name and becomes
   `exact Lib.lemma …`. The Challenge, result record and Comparator config
   stay unchanged.
3. **A Solution that applies a library theorem.** Invariant 16 asks whether
   the proof only applies a *premise* (a hypothesis of the theorem) whose
   consequent is the conclusion, or whether its atoms are opaque `Prop`s that
   nothing constrains. A library theorem is neither: it is a proved statement
   over typed vocabulary, and the kernel checks its proof. So
   `exact Lib.lemma …` is classified exactly as the same proof written
   inline would be. Moving a proof into the library therefore changes no
   provenance. The `truth orphans` heuristic already agrees: it flags a
   single application only when the head is a hypothesis name. The
   `transcription` and `restates_conclusion` markers still apply by their own
   tests.
4. **Senses and definitions.** A corpus `lean_declaration` and a sense's
   `lean_parameters` may name library declarations (NECESSARY_17 already
   names `FrameNecessaryAt`). Sense tags are authored in the corpus.
   Library docstrings are neutral: new or changed ones carry no sense
   labels, issue numbers, source navigation or analyst caveats; existing ones
   are cleaned on touch. Binding a consequential sense to a library
   definition is a corpus act, and it gets the independent semantic challenge
   as any consequential definition does.
5. **Stability.** The library has no separate versioning. A declaration that
   a frozen Challenge, corpus record, spec or generated cache names is frozen
   in name and type. Changes add new names; nothing such a reference uses is
   renamed, retyped or deprecated away, and deprecation is additive only.
   Module files stay in place. A physical package with a new prefix and shims
   (audit option C) is deferred until a consumer outside this repository
   exists.
6. **Axiom tiers.**
   * The Mathlib-free tier is FrameBoxCore, Kripke and Cube. A tier member
     imports only Init, Std and other tier members. Results whose closure is
     Mathlib-free must stay zero-axiom (`docs/axiom-policy.md`); about 257
     such results depend on this tier (audit §0).
   * Every member whose import closure has no Mathlib or Duper must be
     axiom-free. The constructor equality lemmas Lean generates (`…injEq`,
     which use `propext`) are exempt.
   * Every other member, and the test module, may use at most `propext`,
     `Classical.choice` and `Quot.sound`.
   * Duper is never a library dependency.
   * Classical reasoning without Mathlib, such as the `Classical.byContradiction`
     in `Logic.Doxastic`, cannot enter a Mathlib-free member. A core that needs
     it either finds a constructive proof or imports Mathlib and joins the
     classical tier.
7. **Dependency direction and the purity gate.** A member imports only
   Mathlib, Init, Std, Batteries and other members. It never imports TruthCore
   application modules, Results, Solutions, Challenges or aggregators, and no
   member imports the test module. Lane C maintains the gate. It runs in
   `scripts/preflight.sh` and in CI (`corpus-and-lean`, a required check, and
   the `logic-library` job). The owner may add `logic-library` to the
   required checks.
8. **Lane and review.** The library stays in lane C, which already owns
   `Modal/`, `Logic/` and tooling; it has no new lane. Library PRs get a
   Mathlib-style API review. The checklist:
   * generality: `Type u` carriers, no fixed `Fin n` or `Bool` controls, no
     `Certificate` Prop bundles;
   * a docstring on every module and public definition, neutral as in point 4;
   * Mathlib naming and simp normal forms;
   * Mathlib reuse, with stated reasons for hand-rolled notions (point 9).
   The owner approves a new library notion. A lemma about an existing notion
   may merge on the automated review and the gates.
9. **Scope and later waves.** The library holds logic families. The next
   wave is pure additions with no split: `Modal.CounterfactualSelection`,
   `Logic.FirstOrderFamily` and `Modal.DesignatedValidity`.
   * MIXED modules (STIT, DyadicDeontic, Doxastic, JustificationLogic,
     ResearchFinite, the GoedelGod shallow embedding, Kant's `Ontic`) split on
     touch, using the FrameBoxCore pattern. The general core goes to a new
     `…Core` module that the old module `public import`s. Declaration names
     stay; before each split, check that every Challenge importing the old
     module still sees what it uses.
   * Structural causal models, probability and order mathematics stay out of
     this library until a decision admits them.
   * Source-attributed calculi, such as Fine's PLG, stay in the source
     hierarchy.
10. **Mathlib reuse and duplicates.** A hand-rolled substitute for a Mathlib
   notion states its reason in its docstring (invariant 16). Kripke's frame
   conditions are hand-rolled to keep the Mathlib-free tier, and Mathlib has
   no Euclidean or serial relation class. Bridge lemmas to Mathlib's relation
   classes go into a Mathlib-tier member when a consumer needs them.
   New families use `FrameNecessaryAt` and its dual for box and diamond,
   `W → Prop` for shallow propositions and `Formula` for deep syntax.
   The duplicates listed in audit §5 migrate only on touch, through new
   names and adapters:
   * the restated box clauses (`DeonticFutureBoundary.Ought`, Kant's
     `NecessaryAt`, `STIT.Cstit`);
   * the diamond clauses;
   * the `Set W` and `UpperSet` encodings;
   * the separate object languages and truth-value encodings.
   Frozen Challenges fix the existing names and types, so nothing is renamed.

Lean, Comparator, NanoDa, binding and closure rules are unchanged. No
Challenge, import line, aggregator or Comparator config changes.

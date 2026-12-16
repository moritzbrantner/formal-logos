---
date: 2026-12-16
where: "owner decision, 2026-12-16 (`docs/method.md`, Verdict; `TruthCore/Logic/MethodCoherence.lean`, `bridge_free_failure_decides`)"
---
**A failure without bridges makes the verdict hold without the bridges of earlier failures.** A failure that needs bridges separates the answers only for a reader who grants them. If the rejected answer also fails a later check with no bridge, and the preferred answer passes that check and every check before it, the verdict holds for a reader who grants none, and the bridges are no conditions of it; the row names both checks. Reason: such a reader, applying the method, finds the answers alike up to the later check and different there, so the outcome is the same and only the deciding check differs. Lean proves this and shows that the proviso is needed. Before this the method listed the bridges of the first failure as conditions in every case, and every later verdict inherited them.

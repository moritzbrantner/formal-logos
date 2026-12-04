---
date: 2026-12-03
where: "owner decision on #2350, 2026-12-03 (relayed by the coordinator)"
---
**Successor Placement Standing.** The placement gate (owner decision
2026-11-27) fails every new verified result that is unplaced and treats
results unplaced at the base as backlog. A superseding argument (decision
2026-12-03-01) has a new result, so the gate judged it as new even when the
result it replaces was backlog: superseding an unplaced result created
placement debt that did not exist before. Issue #2350 met this with the
successor of an unplaced CausesIn incompatibility certificate (`b4f8b7d3`,
succeeded by `22e46fcd`). **The owner decided that a successor inherits its
predecessor's placement standing: backlog stays backlog, placed stays
placed. Supersession never creates new placement debt and never hides old
debt.** `truth orphans --base --gate` reports a new result of a superseding
argument as backlog (with `inherited_from`) when every argument it supersedes
had verified results at the base, all unplaced; a predecessor that is itself
new and supersedes others within the same diff is followed back to the base. A successor of a result
placed at the base must itself be placed or reach the root; a successor of a
result new since the base (itself gated), or with any such predecessor, is
judged like any new result.

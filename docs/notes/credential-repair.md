# Which credential lacks prior support?

[Attempt](../../corpus/attempts/a5d617ae-efe5-4f50-8c8e-696f6b049e48.json) ·
[Argument](../../specs/credential-priority.toml) ·
[Terms](../../TruthCore/Logic/CredentialPriority.lean) ·
[Proofs](../../TruthCore/Results/Logic/CredentialPriority/Solution.lean) ·
[Return to concrete existence](inquiry-presence.md#does-losing-belief-reasons-cost-the-argument-its-first-witness)

Analyst formulations with attribution deferred. The old conflict
`97736a08` leaves a choice. Given a reason to believe something,
presentation by attributed considerations, a warranted credential
for each active reason and well-founded priority, we must drop prior
transfer. That rule asks for **one** reason for each such credential
prior to the certified instance. Does it fail because the credential
lacks any reason at all?

**Under the warrant argument's assumptions, no.** Use the same
belief and warrant data in both arguments (`joint`). Require each
warranted acceptance to have a surviving basis (`0e2bbd59`) and
each surviving supporting basis to give its subject a belief reason
(`6b4e3331`). Then every believed, warranted credential already has
a reason. Presentation (`1b74e22c`) supplies a consideration for it.
No identity between that consideration and the supporting basis is
assumed.

## What changes in the combined argument

* `5945b928` retains those three assumptions, a warranted acceptance
  (`6280fbf0`), universal credentialing (`ffb08b22`) and well-founded
  priority (`89607c0b`). If no credential of an active instance had
  reasons with none prior to that instance, induction would rule out
  every active instance. In the induction step all earlier active
  instances are already excluded. The warranted acceptance supplies
  a reason by `b3ddb7c4`, a contradiction.
* That gives the double negation (`irrefutable`). With excluded middle
  (`ee4ab504`), already an input of the parent `fc46b7f9`, `located`
  applies `e2d8d9a4` and obtains the credential. Only the instance of
  double negation elimination at this existential claim is used.
  The proof does not establish that the general principle is needed.
  The credential's reason may be the very instance it certifies.
  Nothing here establishes independence.
* `withPopulation` applies `b50727e1` to the same reason relation.
  The subject's presence (`ada25623`) and classification (`0436de86`)
  give concrete population with the three warrant premises alone.
  Neither excluded middle nor credentialing does the work of providing
  that witness.
* `cb9fe0e9` tests whether the omission model survives both basis rules. The flat example in `1583ce3d` grants
  warrant to a belief about rain without giving it any reason. It
  cannot meet both support requirements. Its original omission test
  stands. A replacement with empty priority satisfies all six epistemic
  premises and exhibits the credential. It grants every content
  warrant and lets one credential certify even the reason for itself.
  This proves compatibility. It supplies no evidence for trusting that
  practice, no temporal ordering and no content designated as the
  credential rule.

## What to retain

I retain the [earlier judgment about direct support](actual-inquiry-presuppositions.md#7-assessment-downstream-and-next-discriminating-question).
A competent check that every item but one is paired bears directly
on oddness. A credible warning that part of the list was omitted
would give a positive reason to check access first. I see no ground
in that example for demanding a further prior credential at every
step. Reconsider if the recognition itself presupposes a separately
warranted assessment of its bearing. A reliable process might also
confer warrant without an available basis. That objection targets
`0e2bbd59` and needs an account of reliability in the case at hand.
The model supplies none.

## Scope of the trial

Two Claude Opus 5.5 workers at high effort tested separate parts of
the same question. Their exploratory Lean proofs compiled. The first
found the mismatch in the flat example and supplied the replacement.
The second mostly recombined the known occurrence route. We retained
its question about changing witnesses in the worked comparison.
Neither establishes the other inputs to the parent argument.

The [challenge](../../TruthCore/Results/Logic/CredentialPriority/Challenge.lean)
distinguishes irrefutability from existence. Both forms have their own
proof. The diagnostic targets the warrant argument `2c352e1f`.
It confers no additional warrant on F6.

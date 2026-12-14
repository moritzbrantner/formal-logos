# Does causing an episode to exist explain what the subject does?

Analyst comparison for #143. Attribution deferred.
[Conditions](../../TruthCore/Causality/ResponseVariation.lean) ·
[Proofs](../../TruthCore/Results/Causality/ResponseVariation/Solution.lean) ·
[Applications](../../TruthCore/Results/Causality/ResponseVariation/Applications.lean) ·
[Records](../../specs/response-variation.toml).

## The question that survived the earlier comparison

The [earlier test](direct-root-supply.md#grounding-an-episode-and-causing-its-exercise)
assigned a common index to a token's existence and a subject's exercise.
Both causal verdicts survived. I asked what would happen if the signal
changed while power remained available. The answer depends on which
event we are trying to explain.

Take a device registering a signal. It can register yes, register no,
or have no reading. The last two outcomes differ. In the worked
example `device`, power and signal are separate inputs. In a powered
device the signal alone distinguishes the two values. Across all
trials signal alone cannot determine whether a positive registration
occurs. Compare a live negative reading with a loss of power.

| Power | Signal | Any reading | A positive reading |
| --- | --- | --- | --- |
| On | Positive | Yes | Yes |
| On | Negative | Yes | No |
| Off | Either | No | No |

If the token is this positive registration, its existence and the
positive response agree on every row. If it is the operation of
registering a value, their agreement breaks on the second row. The
first interpretation is apt for a question about this content. The
second is apt when following one operating device through a change in
its output. Agreement on the rows alone cannot identify two effects.
Two separate indicators can follow the same input. Here it is the
specified individuation of the reading that gives the correspondence
its meaning. The device is a stipulated model, with no empirical claim
that existence itself can be switched like a power input.

## What must an adequate attribution include?

`67be9255` supplies a conditional route to credit `879803d9`. Use the
actual respect, cause, token and bearer of that rule throughout. The
tests keep or withhold one designated exercise per bearer. They hold
other circumstances fixed. Each assignment must have a meaningful
report. With excluded middle, apply three open assumptions.

* **Token requirement** (`c4daa577`). Whenever the response occurs
  in a test, the report for its indexed token at esse holds in that test.
* **Individual loss** (`93971abf`). For every relevant distinct cause
  at esse, removing its input alone removes the token. Redundant
  production can defeat this. In the loose reading even removing the
  signal input leaves the device registering a value.
* **Sufficiency of the producer list** (`ae220eb1`). The actual response
  occurs with all inputs retained. Assignments agreeing on all the
  causes' inputs agree on the response for each actual non-esse
  respect. This is a strong constraint on a deterministic account of
  the particular response.

The report for the token fails on removal, so the response fails too. If
the input were outside the list, the response would persist. The proof
uses the existing mask lemma `BearerEvidence.present` from the module
of `301437b2`, encoding set membership as the sole inventory field
it queries. No metaphysical existence conclusion follows from that
encoding. With those three open premises, excluded middle
and coverage `ae24fe9a`, result `1a018c5c` conditionally supplies the
transfer premise `b26c10a0` of the description argument.

The stronger rival counts the source as an enabler and the stimulus
as the sole producer of the response. If power can vary, a list of
producers may omit a necessary enabling condition. It makes sense
to distinguish these roles when the same power input allows either
value and the signal decides which. This challenges producer
sufficiency across all trials. It leaves open joint production of
the positive registration. What discriminates the values does not
exhaust what brings about a reading.

The companion `causeOrBackground` lets the report depend on additional
inputs. **Every account satisfying this expanded condition must either
credit the relevant token cause for the response or include it among
the additional inputs**, given loss, the token requirement and excluded
middle. `a46ba0fd` verifies that the rival meets this demand with the
source as an additional input. The test itself does not classify the
input as a mere enabler. Allowing extra inputs indiscriminately would
make agreement easy. The substantive result is which input cannot be
omitted.

This test differs from [productive deletion](actuality-esse-research.md#what-selective-loss-establishes-2026-11-25-1934).
Deleting records already classified as productive gives ancestry
under its assumptions (`63dccec0`). Repeating that proof would leave the classification
in dispute. Here both sides get the same input changes and reports.
For the source and stimulus pair, `restriction` shows that assuming
producer sufficiency with no extra inputs selects exactly the transfer
cases. The earlier [`EpisodeGround.selection`](../../TruthCore/Results/Causality/EpisodeGround/Applications.lean)
did this by requiring source credit outright. That worked application
of `3e67ec08` and `f962ea85` at `c1b52dabe` has no separate result ID. This time the criterion
is whether agreement on the producer inputs fixes the report. I give
this selection no independent weight for transfer.

## When does a different response rule out a necessary act?

Now use a separate modal assumption `a34cc00d`. An actual concrete
subject gives the selected response, and it exists without that
response at some accessible world. A test assignment alone supplies
no such world. This assumption rules out full collapse `65d98476`
by `b41a96d9` because the response is one truth that fails to persist.
Someone denying the modal alternative can still grant the trial table.

For **concrete contingency** the relevant implication runs the
other way. If the actual concrete token (`adb5020c`) exists at an
accessible world, that response occurs there (`1121aacf`). Hence
the token is absent where the response fails (`053c5e28`, concluding
`c94b5446`). The earlier `4fa5cf30` then excludes an act performed at
every accessible world strictly guaranteeing every actual concrete
individual. This concerns the strict guarantee of existence. It
does not exclude a necessary source with variable effects.

The two rosters in `a46ba0fd` take the two powered rows as accessible
possibilities. Both retain the subject, stimulus and source.
The content-specific roster loses the positive registration. In
the flexible roster all individuals persist and the value varies.
The latter even admits the formal strict guarantee. Its witness
is an always performed act in a model with all individuals always
present. The guarantee alone says nothing about a productive
mechanism. The evidence about the value defeats full collapse on
both readings. It defeats necessity of all actual individuals only
with the further identification. This parallels the distinction in
[the earlier power comparison](simplicity-collapse-555.md#powers-for-a-cpt-outcome-description-2026-12-05-2145-lane-m)
without inferring an accessible alternative from a symmetry.

## Return to the investigator and the parent

The worked applications `investigation` and `sourceInBoth` use `f962ea85`. Avoid error
and answer correctly. Reject a response strictly dominated across
the admitted cases under those two aims.

| Cases admitted | Only assent survives | Assent, denial and suspension each survive |
| --- | --- | --- |
| Stimulus credited, source credit allowed or denied, any additional inputs meeting the expanded condition for the content-specific report | The source is credited or listed as an additional input | Universal transfer and, separately, sufficiency of the full naming rule |
| Both rosters with the stated accessible alternative | Full modal collapse fails | Some actual concrete individual is contingent and, separately, the strict guarantee is impossible |

The requirement to include the source also survives the loose reading
(`sourceInBoth`). The two reports of the non-esse response agree on
every trial, so exactly the same input lists qualify. This leaves the
failed individual loss test for the stimulus on that reading intact.

`parentInBoth` applies `867097e2` with both sources credited in both
rosters. The actual episode and the separately verified transfer
assignment of `3e67ec08` suffice in both. The specific case illustrates
alternative proofs using the test for credit and the contingent token.
The loose case shows that even necessary existence of every actual
individual is compatible with this parent application. Both applications still require the
full naming rule for a given predicate. The question is whether
every predicate satisfying it has a bearer. This does not decide
rational assent to GOD_4.

I favor including the source in the explanation of whether the
registration occurred, given the controlled loss. For which value
was registered conditional on power, the signal suffices in this
model. I withhold the inference from the first verdict to universal
productive credit. Varying an existential giver's contribution while
holding the secondary exercise fixed needs its own justification.
Neither operating condition nor combination of inputs alone warrants
the extension to every standing feature. For the modal inference I
favor content fixation when the individual is explicitly this positive
registration. The case does not establish that the concrete inventory
must contain such a separately individuated item.

**Reopen** for a way of distinguishing productive contribution from
an enabling condition independently of the observed loss, or for a
reason that the actual concrete inventory must include determinate
responses with their contents fixed. A further switch table with
the same two roles will not decide either question.

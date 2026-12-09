# Layers of the threshold tower

`FTQCLean/FT/Tower/` proves the threshold theorem for a tower of circuits
`k ↦ pauliModel (compile^[k] C₀)` from hypotheses on the gadget fragments of one block
(`Gadgets.toleratesRate_iterate`, for gadgets fault tolerant for `t` errors of a code of
distance at least `2 t + 1`). This file fixes the layers through which a code and its
gadgets discharge those hypotheses. The rule: everything that does not mention a particular
code is proved once, for every code and every fragment; a code instance consists of
definitions and of finite checks, and of nothing else.

## Layer 0: circuits and their semantics (done)

`Circuit`, `Propagation`, `ZInput`, `Reduction`, `Compile`, `CompileWellFormed`, `Tower`.
Fragments `Frag Q`, circuits `Circ Out`, the noisy model `pauliModel`, the record law
`recLaw`, the branch operator `locOp`, the frame calculus (`Op.act`, `Op.bit`, `outFrame`,
`flipIn`, all `F₂`-linear), the compiler and its extended rectangles.

## Layer 1: the two reductions (done)

* Frame side (`Rectangles` … `FrameReduction`): `IsFT t`, `DistGE V (2 t + 1)`,
  `IsFrameLogical`, `IsTracked R Rec` and `RecordsIdeal` give frame covariance on truncated
  extended rectangles (`Gadgets.hframe_of_isFT`, any `t`; the fault count of a good truncated
  exRec is `Gadgets.count_le`, and the logical frame of a block within `t` errors is
  `Gadgets.lfr V t`). The distance is a separate hypothesis, not a field of `IsFrameLogical`.
* Quantum side (`Noiseless/*`): `IsLogical` gives the simulation relation, hence the
  noiseless simulation, and `IsLogical.SupportedIn R Rec` gives `RecordsIdeal`;
  `Noiseless/OutBlock.lean` gives the state of a block that is acted on and never measured at the
  end of the encoded circuit, the encoder with the tracked frame
  (`IsLogical.placeAlong_blockAt_mulVec_compile_eq_zero`).
* `Threshold`: the theorem, with the hypotheses `IsWellFormed`, `IsFT t`,
  `DistGE V (2 t + 1)`, `IsFrameLogical`, `IsTracked`, `IsLogical`, `SupportedIn`, below the
  threshold `exRecBound.choose (t + 1) * p ^ t < 1`, with accuracy
  `|C₀| p (c p ^ t) ^ (∑ j < l, (t + 1) ^ j)` at level `l`; the `_one` forms are the case
  `t = 1`. `Overhead`: the doubly exponential form `|C₀| p_th (p / p_th) ^ ((t + 1) ^ l)` and the
  polylogarithmic overhead with exponent `log rectBound / log (t + 1)` (AGP Theorem 4).

## Layer 2: generic discharge of the hypotheses (to build)

Each item is a theorem about an arbitrary fragment or an arbitrary stabilizer code.

### 2a. Single-fault reduction

The output frame and the record flip of a fragment are additive in the input frame and in
the fault labels. Hence, for `t = 1`, every property of `IsFT` (ECRP, ECCP, block GPP and
GCP, PPP, PCP, MCP) follows from its instances with

* no fault and an arbitrary input passing the filter, and
* one faulty location carrying one Pauli on the qubits of that location, and the trivial
  input,

and the input may be taken modulo the stabilizer group (one representative per syndrome and
logical class). Statement: `Frag`-level lemmas `eq_zero_or_single_of_nFaults_le_one`,
`outFrame_add`, `flipIn_add`, and for each property a theorem
`IsX_of_single` whose hypotheses quantify over `Loc × (Pauli labels of one location)` and
over coset representatives only. Lives in `FT/Tower/SingleFault.lean` (frames, GPP/GCP,
PPP/PCP); ECRP and ECCP of an error-correction fragment with a rule `T` reduce to syndrome
representatives and single faults in `FT/Tower/ErrorCorrection.lean`
(`Frag.isFTEC_of_single`). Status: done for `t = 1`. For general `t`
(`FT/Tower/FaultSets.lean`): the branches with at most `t` faults are the fault sets of at most `t`
locations (`Frag.forall_nFaults_le_iff`), with induction on faults (`Frag.induction_faults`);
filters and decoding are subadditive, so additive parts reduce to single faults at every `t`
(`Frag.additive_of_single`, `Gadgets.isBlockGPP_GCP_of_additive`, `Gadgets.meas_of_decoder`);
nonlinear parts are checked over fault sets (`Frag.isFTEC_of_faultSets`,
`Gadgets.isPPP_PCP_of_faultSets`), of which the `_of_single` forms are the case `t = 1`.
Syndrome-linear error correction (`FT/Tower/SynLinear.lean`, `Frag.IsSynLinear`) reduces ECRP
and ECCP to input-free checks, and those to checks on Minkowski sums of the signatures of single
faults and of input errors of weight one (`Frag.isFTEC_of_sigs`). `Frag.IsSynShift`
(`FT/Tower/SigCheck.lean`) weakens it to rules whose fault syndrome `σ F` need not be a syndrome
(flags), and reduces the signature checks to a Boolean enumeration of XOR sums of encoded single
signatures (`IsSynShift.isFTEC_of_check`, `Frag.faultSets_of_check` for preparations).

### 2b. Transversal gadgets

For a stabilizer space `V` on a block `B` and a kind `k`, the fragment
`Frag.transversal k π` applies the elementary operation on every qubit (for `CNOT`,
qubit by qubit between two blocks; `π` an optional permutation of the block, an optional
exponent for `S`). Theorems, for every such fragment:

* block GPP holds outright (a transversal operation maps weight per block to weight per
  block);
* block GCP with logical action `w` holds as soon as the elementary symplectic action maps
  `V` into `V` blockwise and induces `w` on logical frames;
* MCP for a transversal measurement of a CSS code whose readout is a parity of the decoded
  outcome string;
* the corresponding `IsLogical` field: the product unitary maps the encoder to the encoder
  composed with the logical gate, with no junk;
* well-formedness, `IsTracked` (the tracked frame is the propagated frame, there is no
  record) and `SupportedIn` (trivially).

A code instance then supplies, per transversal gate, one finite check on generators.
`FT/Tower/Transversal.lean` (block GPP and GCP, done). MCP for a measurement read by a
decoder correcting one error, with single faults flipping at most one outcome:
`FT/Tower/Measurement.lean` (`Gadgets.meas_of_decoder`, done for `t = 1` and one block); the
encoders of measured blocks: `FT/Tower/Tableau/MeasEnc.lean` (done). Well-formedness:
`FT/Tower/WellFormedTransversal.lean` (`Gadgets.isWellFormed_of_transversal`, done) reduces
`IsWellFormed` to the preparation and error-correction fragments (`Frag.PrepWF`,
`Frag.ECWF`, checked through the short lists of kinds on each qubit,
`Frag.qubitWF_iff_touching`) plus transversality and kind checks on the other gate
fragments; for columnwise fragments these hold outright (`FT/Tower/CSS/Columnwise.lean`).
Not yet generic: the `IsLogical` field.

### 2c. Stabilizer semantics of fragments

A fragment of preparations, Clifford gates and Pauli measurements, applied to an input in
the joint eigenspace of commuting Paulis, is described by a tableau update. To prove, for
the full gate set of `Kind` (including `H` and `S`, signs and phases included, not only CSS
masks):

* `tableau_sound`: if the tableau run from a list `I` of signed Paulis returns `F`, then
  for every record `τ` the vector `locOp τ * A` satisfies `F` (signs affine in `τ`)
  whenever `A` satisfies `I`;
* determinism: a measurement whose Pauli lies in the tracked group up to sign contributes a
  *detector*, an affine function of the record that vanishes on every record of nonzero
  amplitude;
* uniqueness: two vectors satisfying the same maximal tableau are proportional;
* norm: `∑ τ, (locOp τ)ᴴ * locOp τ = 1`.

From these, one theorem
`isLogical_of_tableau`: given an encoding isometry `enc` with its stabilizer and logical
generators, and a tableau run of the fragment on (generators of `enc`) ∪ (fresh qubits)
whose result is (generators of the output encoder, with the frame predicted by `track`) ∪
(ancilla and measured-qubit operators), the fragment satisfies its field of `IsLogical`,
with junk defined generically from the ancilla part, and `SupportedIn` holds for
`R :=` the records on which all detectors vanish. So `R` and `Rec` are not chosen per code:
they are the detector-consistent records of the fragment.
`FT/Tower/Tableau/{Signed,Run,Sound,Unique,Logical}.lean`; the present
`LogicalCheck/{Cov,Engine,EngineSound,Unique}.lean` are the CSS prototype of this layer.

### 2d. Tracking rules

`IsTracked R Rec` for the detector-consistent `R`, `Rec` of 2c, for every gadget whose
classical rules have the form "propagated frame plus a correction that is a function of
the syndromes (the detector values and decoded parities) of the record": covariance under
the input frame is the frame calculus, additivity on `R` holds because the syndromes of a
record in `R` vanish. `FT/Tower/Tracking.lean`.

### 2e. Reflection

The abstract functions (`outFrame`, `flipIn`, the tableau run, filters, decoders) are
stated over `Symp` and finite types; kernel evaluation needs lists and bit masks. One
generic bridge: a numbering `Num` of the qubits of a fragment, computable mirrors of the
functions above, and equalities between the mirrors and the abstract functions, proved once.
A check is then a `decide` on a closed term. Long fragments are checked in chunks composed
by the soundness theorems. `FT/Tower/Reflect/*.lean`; `Reflect/Num.lean` is the frame part.
`Reflect.Num.mem_sigList` (`FT/Tower/SigCheck.lean`) lists the encoded single-fault signatures of
a numbered fragment; `Steane/SigCheck.lean` uses it to re-derive the `t = 1` error correction of
the Steane instance (`Steane.ec_isFTEC_sigCheck`). `FT/Tower/SigSweep.lean` computes the same
signatures by one backward sweep of the fragment (`Reflect.sweepSigs`,
`Reflect.Num.mem_sweepSigs`): the signature is read through functionals (a Pauli mask paired with
the final frame plus a parity of the record), propagated backwards through the instructions. The
Steane instances `Steane.ec_isFTEC_sweep` (`Steane/SweepCheck.lean`) and
`Steane.prepZero_faultSets_sweep` (`Steane/PrepSweep.lean`, an instance of
`Frag.faultSets_of_check`) use it. `FT/Tower/CosetTable.lean` reads `PassesFilter` and `Decodes`
off two coset-leader tables of masks indexed by syndromes, with the test of each lookup in the
check (`Reflect.Num.passesFilter_of_lookOK`, `Reflect.Num.decodes_of_lookOK`).

## Layer 3: constructions for families of codes (to build, after layer 2)

* CSS codes: transversal `CNOT` and transversal measurements from 2b with no code-specific
  check; Steane error correction and verified preparation of `|0̄⟩`, `|+̄⟩` as functions of
  the two classical codes and of an encoding circuit, non-adaptive (verification outcomes
  enter the frame), with their fault tolerance reduced by 2a to a finite check per code.
* A certificate: `structure Gadgets.Certificate` bundling the definitions and the
  reduced checks of layers 2a to 2e, with
  `Gadgets.Certificate.toleratesRate : … → ToleratesRate I (fun k => pauliModel (G.compile^[k] C₀)) p`
  and `Gadgets.Certificate.totalVariationDistance_out_ideal_le`. Status: done
  (`FT/Tower/Certificate.lean`, `t = 1`; it produces `IsFT 1` and the distance field
  `dist : DistGE V 3`, and feeds the general-`t` theorem at `t = 1` through the `_one` forms).
  For general `t`: `Gadgets.CertificateT t` (`FT/Tower/CertificateT.lean`), with
  `DistGE V (2 t + 1)`, error correction and preparations as their `t`-properties (proved through
  2a), and `CertificateT.toleratesRate` under `C(A, t + 1) p ^ t < 1`; `Certificate` is its
  front end for `t = 1` (`Certificate.toCertificateT`).
  Its fields `prep`, `frameLogical`, `tracked` are still the `IsFT.prep`, `IsFrameLogical`,
  `IsTracked` statements (an instance proves them through 2a and 2d).
* Postselected preparations (`FT/Tower/Post/`; Gottesman §14.5.2, AGP §6 and §8.3; deviation
  recorded in `docs/paper-gaps/agp_postselected_preparation.tex`). Frame level
  (`Post/Prep.lean`): PPP and PCP on accepted branches (`PrepGadget.IsPPPPost`,
  `IsPCPPost`), repeat until acceptance with `m + 1` attempts (`PrepGadget.attempts`), which has
  PPP and PCP at `t ≤ m` when every rejected branch has a fault (`isPPP_attempts`,
  `isPCP_attempts`), and Steane EC with such ancillas (`PauliFrame.steaneEC_attempts_isFTEC`).
  Abstract level reduction (`Post/Attempts.lean`, `Post/Threshold.lean`): if the malignant sets
  lie in the selection family `postFamily`, the reduction holds with the constant
  `postConst r m t a b p = C(a, t + 1) (1 − b p)^{-r} + r b^{m+1}` (`levelReduces_of_postFamily`,
  `toleratesRate_of_postFamily`), and `r = 0` gives `C(a, t + 1)` back. Certificate
  (`Post/Certificate.lean`): `Gadgets.CertificateP t`, `CertificateT` with an acceptance
  predicate in place of `prep`; it feeds `CertificateT.toleratesRate` only when every branch
  with at most `t` faults accepts (`CertificateP.toCertificateT`), since fragments are
  non-adaptive and cannot select an attempt. Verification with rejection for CSS codes
  (`Post/Verified.lean`): coset-ball bounds after accepted checks, by pigeonhole over `k`
  verifiers (`inCosetBall_of_accept`, `verifiedZero_inCosetBall`). One level of encoding with a
  selection operation on top of the fragments (`Post/Select.lean`, with `Gadgets.hframe_of_isFTPost` in `FrameReduction.lean`):
  `Gadgets.selModel` (spare attempts at every preparation, output of `G.compile C` with the faults
  of the used attempt) reduces to `pauliModel C` with rate `C(exRecBound + m * gateBound, t + 1)
  q ^ (t + 1)` (`CertificateP.levelReduces_selModel`, from `hframe_of_isFTPost`). Status: one
  level only (a tower needs `compile` on circuits with selection); the finer constant `postConst`
  is not reached for compiled circuits. Design of the tower with selection at every level, the
  obstruction to iterating the one-level theorem as a black box, and conditioning on acceptance
  for adversarial noise (`condModel`, `AdvNoise.cond`, `one_sub_sum_rate_le_acceptMass`,
  `levelReduces_cond`, `condAccept_condAccept`): `Post/SelTower.lean`. The compiled attempts of
  a preparation, one by one (`Post/AttemptFrame.lean`): frame covariance of `selModelE` for every
  well-formed circuit (`CertificatePE.frame_selModelE`), applied to the preparation fragment as a
  circuit of its own (`Frag.circ`, `IsWellFormed.wellFormed_gate`), simulates every attempt, used
  or discarded, from its own rectangles (`CertificatePE.frame_attempt`); for a rule on records
  reading parities that vanish on the fault-free records, the acceptance of the decoded record is
  the acceptance of the simulated fault (`CertificatePE.accRec_decode_attempt`,
  `accRec_decode_attempt_of_good`, `select_decode_attempts`). The attempts inside error
  correction (`Post/AttemptFrameEC.lean`): over the extension `Gadgets.ECSelRec` (the selected
  locations as a well-formed fragment `Frag.restrict`, `Frag.restrict_wellFormed`, and `ecAcc` as
  a rule on their record flip), `CertificatePE.frame_ecAttempt` and
  `CertificatePE.accRec_decode_ecAttempt`; for `[[17, 1, 5]]`, `D5.ecSelRec`
  (`D5/ECSelAttempt.lean`). The level `k` model `Gadgets.selLevel` (`Post/SelLevel.lean`): locations
  of `compile^[k] C` with one attempt index per level, acceptance at depth `j` read from the record
  decoded through `j` levels, and at level `1` equivalent to `selModelE`
  (`Gadgets.levelReduces_selLevel_one_selModelE`). Blocks on fresh qubits (`Frag.Block`):
  fault-free records, flips and decoded records restrict to the standalone block
  (`Post/RecordMarginal.lean`, `Post/BlockLocality.lean`, `Post/DecodeLocality.lean`), also after
  encoding any number of times (`Post/BlockCompile.lean`); attempts of preparations and of error
  correction are blocks (`Post/AttemptBlock.lean`, `Post/AttemptBlockEC.lean`); acceptance in
  place equals deterministic standalone acceptance (`Post/SelLevelSite.lean`). Acceptance at
  depth `d + 1` is acceptance at depth `0` of the simulated fault, from hypotheses on the record
  rules at the base level (`Post/SelLevelAcc.lean`: `CertificatePE.decN_add_flip`,
  `CertificatePE.exists_siteAcc_succ_iff`, `Gadgets.ecAccRec_add_flip`), and the step from level
  `1` to level `0` is the one-level theorem (`CertificatePE.levelReduces_selLevel_one_zero`); for
  `[[17, 1, 5]]` the verified ancillas act on ancillas only and come first (`D5/SelAncEC.lean`).
  For `[[17, 1, 5]]` the base hypotheses on the record rules are discharged: the parities of the
  verifications are detectors of the tableau run of the fresh fragments, one kernel decision per
  preparation, so they vanish on the fault-free records (`D5/PrepDetectors.lean`:
  `D5.detOK_zero`, `D5.detOK_plus`, `D5.acc_add_of_recLaw_ne_zero`; about 6.4 GB to build); the two
  verified preparations are blocks of the verified ancillas (`D5/SelAncDetectors.lean`:
  `D5.zeroBlock`, `D5.plusBlock`, `D5.ecAccFlip_add_of_recLaw_ne_zero`), giving
  `D5.exists_siteAcc_succ_iff` without hypotheses and the step from level `1` to level `0` of the
  model `selLevel` with selection data `D5.selRules` at rate `92231275465 q ^ 3`
  (`D5.levelReduces_selLevel_one_zero`). Frame covariance with an arbitrary bad set whose good
  locations satisfy the count of a good truncated exRec (`Post/FrameBad.lean`:
  `Gadgets.CountGood`, `Gadgets.hframe_of_isFTPostE_bad`), for bad sets computed on a circuit with
  copies of some locations. For `k ≥ 1`: the bad set of copies, a truncation along the extended
  rectangles of copies agreeing below common selected slots that depends on the fault path only
  (`Post/SelLevelCount.lean`: `Gadgets.selCopyExRec`, `Gadgets.selCopyBad`,
  `Gadgets.exists_disjoint_witness_selCopyBad`, `Gadgets.card_selCopyExRec_le`, size
  `(m + 1) ^ (k + 1) * exRecBound`), the reduction `LevelReduces I M_{k+1} M_k` at rate
  `C((m + 1) ^ (k + 1) * exRecBound, t + 1) q ^ (t + 1)` from the simulation of the bad copies as
  a hypothesis (`Gadgets.SimSelBad`, `Gadgets.levelReduces_selLevel_succ_of_simSel`), the count
  for the used attempts (`Gadgets.countGood_usedBad`; `Post/SelLevelPrev.lean`:
  `Gadgets.countGood_usedBad_of_wellFormed`), the transport to the level `1` model over the
  `k`-fold encoding (`Post/SelLevelPlace.lean`: `Gadgets.placeK`, `Gadgets.out_effT_placeK`) and
  acceptance of the used innermost attempts at good sites (`Post/SelLevelGoodAcc.lean`:
  `Gadgets.slotAcc_used_of_notMem_usedBad`, `Gadgets.ecSlotAcc_used_of_nextGood`). The selection
  consistency: acceptance reads only the selected slots of a site (`Post/SelLevelSiteLocal.lean`:
  `Gadgets.siteAcc_congr`), the effective fault below a set of locations reads only the faults
  placed there (`Post/SelLevelEffLocal.lean`: `Gadgets.effT_congr`), the hypotheses of the
  induction and their pullback (`Post/SelLevelSimHyp.lean`: `Gadgets.SimHyp`,
  `Gadgets.SimHyp.pullback`), the induction (`Post/SelLevelSim.lean`:
  `CertificatePE.innerSim`), the simulation of the bad copies and the reduction at rate
  `C((m + 1) ^ (k + 1) * exRecBound, t + 1) q ^ (t + 1)` (`Post/SelLevelSimBad.lean`:
  `CertificatePE.simSelBad`, `CertificatePE.levelReduces_selLevel_succ`). The uniform size
  `(m + 1) ^ 2 * exRecBound` under `hcov` (error correction acts on every data qubit of its
  block; `Post/SelLevelExRecSize.lean`: `Gadgets.card_selCopyExRec_le_sq`) and the reduction at
  the rate `C((m + 1) ^ 2 * exRecBound, t + 1) q ^ (t + 1)` for every `k`
  (`Post/SelLevelUniform.lean`: `CertificatePE.levelReduces_selLevel_succ_uniform`). For
  `[[17, 1, 5]]` (`D5/SelLevelTower.lean`: `D5.ec_cover`, `D5.levelReduces_selLevel_succ`,
  `D5.levelReduces_selLevel_succ_uniform` at `2490851156556 q ^ 3`) the threshold theorem for
  every well-formed circuit (`D5/Threshold.lean`: `D5.one_div_lt_thresholdRate_sel`, threshold
  `2490851156556^{-1/2} > 1/1580000`; `D5.tvDist_selLevel_le`,
  `D5.tvDist_selLevel_le_thresholdRate`, `D5.toleratesRate_selLevel`). Fault-set check of a postselected preparation
  (`Post/PairCheck.lean`: `Frag.faultSetsPost_of_check2`, `Post.postCheck2`,
  `Gadgets.isPPPPost_PCPPost_of_faultSets`, `Reflect.lookAny`, `Reflect.lookW`) and the
  postselected certificate from wide checks (`Post/CertificatePW.lean`: `CSS.ChecksPW`,
  `CSS.certificatePW`). Instance `[[17, 1, 5]]` (`D5/PostPrep.lean`, `D5/PostCheck.lean`,
  `D5/Certificate.lean`): the postselected PPP and PCP conditions of the verified preparations
  at `t = 2` are kernel checks (`D5.zero_faultSetsPost`, `D5.plus_faultSetsPost`);
  `D5.certificateP` and `D5.levelReduces` take the wide checks `CSS.ChecksCoreW` of the data and
  fault tolerance of the error-correction fragment as hypotheses. Postselected error correction
  (`Post/FrameEC.lean`, `Post/CertificatePE.lean`, `Post/SelectEC.lean`): `Gadgets.IsFTPostE`
  (ECRP and ECCP only on the branches whose verified ancillas inside error correction are
  accepted) with `Gadgets.hframe_of_isFTPostE`; `Gadgets.CertificatePE t`, `CSS.ChecksPWE`,
  `CSS.certificatePWE`; the selection model `Gadgets.selModelE` (spare attempts at every
  preparation and at the selected locations of every error correction), which reduces to
  `pauliModel C` at rate `C((m + 1) exRecBound, t + 1) q ^ (t + 1)`
  (`CertificatePE.levelReduces_selModelE`). For `[[17, 1, 5]]`, `D5/CertificateE.lean`
  (`D5.certificatePE`, `D5.levelReducesE`) takes the wide checks and the postselected fault
  tolerance of the error-correction fragment as hypotheses. The concrete error-correction
  fragment `D5.ecFrag` (Steane error correction with the two verified preparations embedded,
  `D5/ECFrag.lean`, `D5/ECSim.lean`) has postselected fault tolerance by simulation to
  `PauliFrame.steaneEC` (`D5.ec_isFTEC`, `D5/ECFT.lean`); `D5/CertificateEC.lean` computes
  `exRecBound = 2737` and gives `D5.levelReducesEC` with the wide checks `core` as the only
  hypothesis (rate `92231275465 q ^ 3` with three attempts, below `q` for
  `0 < q ≤ 1 / 350000`).
* The CSS-family constructor: `FT/Tower/CSS/` (`CSS.Data`, `CSS.gadgets`, `CSS.Checks`,
  `CSS.certificate`; for `t` errors `CSS.ChecksT` and `CSS.certificateT` in
  `CSS/CertificateT.lean`, sharing the `t`-independent checks `CSS.ChecksCore`). Status: done for self-dual CSS codes and `t = 1`. Wide fragments (any number of qubits): `CSS.WNumbering`, `CSS.ChecksCoreW`, `CSS.ChecksTW`, `CSS.certificateTW` (`CSS/NumCertW.lean`, `CSS/CertificateW.lean`), the same checks with searches that have no 64-qubit bound. Steane error correction with the code's own preparation gadgets is FTEC at `t` once the preparations have PPP and PCP at `t` (`CSS.ChecksT.steaneEC_isFTEC`, `CSS.ChecksTW.steaneEC_isFTEC` in `D5/SteaneEC.lean`, from `PauliFrame.steaneEC_isFTEC`). For `t = 2`, the code-level fields for the `[[17, 1, 5]]` color code (`dist`, the decoder fields, `IsWordDecoder`) are in `FT/Tower/D5/`, with the generic check-and-correct transfer lemmas for ancilla verification in decoding form (`D5/Verification.lean`); the postselected preparations are done (`D5/PostCheck.lean`), the error-correction fragment and its postselected fault tolerance are done (`D5/ECFT.lean`), the wide checks are open (AGP coverage, unit 15). Proved once
  (`CSS/Gadgets.lean`, `CSS/Logical.lean`, `CSS/Certificate.lean`): the transversal gate and
  measurement fields of the certificate (`gate_transversal`, `gate_track`, `gate_action`,
  `w_V`, `w_dual`, `meas_read`, `meas_flip`, `part_le`, `dec_V`, `dec_dual`, `meas_single`),
  well-formedness from that of the preparation and error-correction fragments, the logical
  action `frameLogical` (`CSS.isFrameLogical`, which no longer takes the distance: logical
  operators `X^L`, `Z^L`, targets
  `CSS.prepT`, the `|0̄⟩` and `|+̄⟩` spaces `CSS.zeroSpace`, `CSS.plusSpace`), tracking
  (`CSS.Checks.tracked`, through `Gadgets.isTracked_synRecords` with the rules of the
  transversal fragments `0`), and PPP and PCP of the preparations (`CSS.Checks.prep`, through
  `Gadgets.isPPP_PCP_of_single`). The Steane instance is
  `CSS.certificate Steane713.isSelfDual steaneChecks`. Its kernel checks run on numbered copies
  of the transversal fragments (`Reflect.Num.frag`), carried to the columnwise fragments by a
  fragment isomorphism (`Frag.Iso`, `Reflect/Iso.lean`) built from a decided equality of the
  lists of kinds and qubits (`Frag.Iso.ofCodes`). The masks, the descriptions of the outputs
  and the checks are generic (`CSS.Numbering.kindOK`, `CSS.Numbering.ecOK`); the Steane
  instance supplies the numbering `Steane.steaneNum` and the listed parities
  (`Steane/Cert.lean`).

### Checklist for a new self-dual CSS instance

An instance provides a `CSSCode B` `C` with `C.IsSelfDual`, data `D : CSS.Data` and
`X : CSS.Checks D C`; the certificate is `CSS.certificate hC X`, and the threshold theorem is
`(CSS.certificate hC X).toleratesRate` with the constant `C((gadgets D).exRecBound, 2)`.

1. Data (`CSS.Data`): the block `B` with its positions `bs` in order (`nodup`, `mem`); the
   ancilla types `GAnc` (gate fragments) and `EAnc` (error correction); the exponent `sPow` of
   the transversal phase gate; the preparation fragments `prepZero`, `prepPlus` and their rules
   `trackZero`, `trackPlus`; the error-correction fragment `ec` and its rule `ecTrack`; the
   decoders `decZ`, `decX` of the string of outcomes.
2. Well-formedness: `prepZeroWF`, `prepPlusWF` (`Frag.PrepWF`), `ecWF` (`Frag.ECWF`).
3. The code: a vector `L ∈ C_X^⊥` (`L_mem`) of the logical operators `X^L`, `Z^L`, the
   distance `dist : C.toStabCode.DistGE 3`, and `sPow_odd : (sPow : F₂) = 1`.
4. The decoders: `decZ_V`, `decX_V` (they ignore the stabilizers), `decZ_dual`, `decX_dual`
   (they correct one error on a logical string), `decZ_logical`, `decX_logical` (they read
   `l ⬝ L` on the normalizer).
5. Syndrome rules (`SynRule`): the syndrome groups `SZero`, `SPlus`, `SEC`, `SDecZ`, `SDecX`,
   the rules `ruleZero`, `rulePlus`, `ruleEC`, `ruleDecZ`, `ruleDecX`, and the equations
   `trackZero_eq`, `trackPlus_eq`, `ecTrack_eq` (the rule is the propagated frame plus the rule
   evaluated at the record plus the flips) and `decZ_eq`, `decX_eq`.
6. Error correction: `ec_in`, `ec_shift`, the syndrome representatives `S`, `rep`, `rep_spec`,
   and `ec_rp0`, `ec_rp1`, `ec_cp0`, `ec_cp1` (ECRP and ECCP on the representatives and single
   faults).
7. Preparations: `prepZero_single`, `prepPlus_single` (a single fault leaves an output that
   passes the `1`-filter and decodes with one error to `CSS.zeroSpace C`, `CSS.plusSpace C`).
8. The fault-free fragments, as data and two Boolean checks; the certificate
   `CSS.Checks.cert hC : (gadgets D).TableauCert0` and the vanishing of the syndromes on its
   detector-consistent records (`CSS.Checks.cert_R`, `CSS.Checks.cert_Rec`) are proved once
   (`CSS/Encoder.lean`, `CSS/NumData.lean`, `CSS/NumCert.lean`, `CSS/Certificate.lean`), with
   the CSS encoder `CSS.enc C L` (`|x̄⟩ ↦ |C_X|^{-1/2} Σ_{c ∈ C_X} |c + xL⟩`, its isometry,
   frame law and stabilizers proved generically). The instance supplies:
   * `L_dot : L ⬝ᵥ L = 1` (decidable);
   * `checks`, `lg` (data: parity checks of `C_X` and the support of the logical parity) and
     `enc_checks` (`y + wL ∈ C_X` iff the checks and the logical parity vanish; decidable once
     membership in `C_X` is);
   * `N : CSS.Numbering D` (data: numberings, instruction lists, isomorphisms to the
     fragments, ancilla lists; its covering fields are decidable);
   * `dZero`, `dPlus`, `dEC` (data: the parities of the records read by the rules) and
     `zero_syn`, `zero_lin`, `plus_syn`, `plus_lin`, `ec_syn`, `ec_lin` (the rule's syndrome
     and additive part vanish when those parities do; statements about the instance's rules,
     not decidable as stated since they quantify over all records, but a rewriting of the
     syndrome into the listed parities);
   * `decZ_syn`, `decX_syn` (the decoder syndrome vanishes on words passing `checks`;
     decidable);
   * `chk : ∀ k, N.kindOK checks lg dZero dPlus k = true` and
     `chk_ec : N.ecOK checks lg dEC = true` (kernel decisions: the initial tableaus fix the
     inputs, the listed parities are detectors, and every factorization).

Items 2, 5 to 7 and the checks of 8 are finite checks on the instance (kernel decisions in the
Steane instance); items 3 and 4 are finite checks on the code. `ec_in` and `ec_shift` (item 6)
remain instance statements.

## Layer 4: instances

One directory per code (`FT/Tower/Steane/`): the fragments, the certificate, the numerical
threshold. The Steane instance is complete: `Steane.steaneCertificate : steane.Certificate`,
and `steane_toleratesRate` is `steaneCertificate.toleratesRate` (no hypothesis), with
`steaneCertificate = CSS.certificate Steane713.isSelfDual steaneChecks`. No lemma in an instance
directory is about anything but the instance; a lemma
that would apply to another code belongs to layer 2 or 3.

## Registers of several logical qubits (U7, restricted)

`FT/Tower/Register/` carries the tower to blocks of `K` logical qubits (Yamasaki–Koashi,
arXiv:2207.08826v3, eq. `k_Q_l`). It adds to the core and changes nothing in it.

- `Register/Circuit.lean`: a register circuit `RCirc κ Out` is a fragment with lanes `κ`; its
  output is the product over lanes of the fragment law, with faults indexed by register locations
  (`out`, `regModel`). The frame reduction `levelReduces_of_frame` is the lane form of the core
  one; `ofCirc` embeds a one-lane circuit with the same model.
- `Register/Compile.lean`: register gadgets `RGadgets μ` add a lane readout to `Gadgets`; their
  compile map sends lanes `μ × κ` to `κ`. `IsLaneFT t` collects the three hypotheses (well-formed
  compilation, simulation of the product law, lane-wise frame covariance), and
  `IsLaneFT.levelReduces` gives the level reduction. For `μ = Unit` a certificate gives
  `IsLaneFT` (`CertificateT.isLaneFT_toReg`).
- `Register/Tower.lean`: interleaved lanes `Lanes μ`, the tower `regLevelCompile`, accuracy and
  threshold for `t = 1`, polynomial exRec sizes, and the data qubits `dataEmb` with the Hamming
  space bound.

- `Register/Lanes.lean`: the gadgets of one lane `G.lane a` (the readout of the logical qubit
  `a`) agree with the register gadgets on every fragment, and `frame_of_lanes`
  (`frame_of_lanes_of_recordsIdeal`) derives the frame half of `IsLaneFT` from the core frame
  reduction `hframe_of_isFT` applied to every lane.
- `Register/Certificate.lean`: the register certificate `RCertificateT` (code-level checks shared
  by the lanes, logical data per logical qubit, the noiseless register law and the records
  condition as fields) gives `IsLaneFT` (`RCertificateT.isLaneFT`), the level reduction and the
  tower accuracy; `isLaneFT_of_certificateT` gives `IsLaneFT` from a `CertificateT` of every lane
  and the noiseless register law alone.
- `Register/Noiseless{Encoder,Logical,Sim,Support,Certificate}.lean`: the noiseless simulation
  for an encoder of `μ` logical qubits. `regEnc` encodes a register state `(Q → Λ) → ℂ` blockwise;
  `RGadgets.IsLogical` asks, for every gadget, that its fault-free action be the logical one on
  every lane (`Kind.laneMat`, the Kronecker product over lanes) up to ancilla junk of total squared
  norm one, with the readout of measurements equal to the per-lane outcome. From it
  `RGadgets.IsLogical.law` proves the noiseless register law (the noiseless decoded record law is
  the product of the lane laws), and `IsLogical.SupportedIn.recordsIdeal` the records condition.
  `RLogicalCertT` is `RCertificateT` with these two fields replaced by `IsLogical` and
  `SupportedIn`; `RLogicalCertT.toRCertificateT`, `isLaneFT`, `exists_level`.
- `Register/NoiselessTableau.lean`: the per-gadget logical data from stabilizer tableaus, for
  every number `μ` of logical qubits. `RGadgets.RTableauCert0` (the register form of the
  one-qubit `TableauCert0`: an isometric encoder fixed by the stabilizers, and for every gadget a
  frame-0 tableau whose reference qubits are `Fin k.arity × μ`, with the logical Paulis of every
  lane) gives `RGadgets.IsLogical` (`RTableauCert0.isLogical`, under the frame laws
  `RGadgets.FrameLaws`, which follow from tracking on every lane, `frameLaws_of_tracked`) and
  `IsLogical.SupportedIn` for any records containing the detector-consistent ones
  (`RTableauCert0.supportedIn_of`).
- `Register/TableauCertificate.lean`: `RTableauCertT` is `RLogicalCertT` with the logical and
  support fields replaced by `RTableauCert0` and two inclusions of records;
  `RTableauCertT.toRLogicalCertT`, `isLaneFT`, `RTableauCertT.exists_level`.
- `Register/CSS.lean`: register gadgets of a self-dual CSS code with several logical qubits
  (`CSS.rgadgets`, the gadgets `CSS.gadgets` with one decoder pair per logical qubit). Every
  frame field of `RTableauCertT` is proved generically from the code-specific checks
  `CSS.RChecks` (well-formedness, logical vectors `L a`, decoders read through one shared
  syndrome, rules and single-fault checks of preparation and error correction) and a fault-free
  certificate `RTableauCert0` (`CSS.rcertificate`, `CSS.exists_level_reg`). The exRec bound
  `CSS.exRecBound_le` (`≤ |B| max(m,1) + |prep0| + |prep+| + 4 |EC|`) and
  `CSS.exRecBound_le_mul_two_pow` (`≤ (s + 1 + 6 c) 2^{b r}`).
- `Register/LaneRef.lean`, `Register/RNumData.lean`, `Register/RNumCert.lean`: the fault-free
  certificate `RTableauCert0` of register CSS gadgets from Boolean checks on a wide numbering,
  the register analog of `WNumbering.tableauCert0` (`CSS.WNumbering.tableauCert0R`, with
  `tableauCert0R_R`, `tableauCert0R_Rec` for the record inclusions). The encoder is `CSS.renc`
  of orthonormal logical vectors `L a` in `C_X^⊥` of a self-dual code; the readout of lane `a` is
  `LaneRef.measEncR`. The hypotheses are the Boolean checks `kindOKR` (every kind) and `ecOKR`,
  the coset description `hc` by checks and logical parities, decoders reading `L a ⬝ u` on
  `C_X^⊥`, and rules vanishing when the listed parities vanish. The checks are evaluated for no
  code with `K > 1`.
- `Register/REncoder.lean`: the encoder of a CSS code with logical vectors `L a`,
  `|x̄⟩ ↦ |C_X|^{-1/2} ∑_{c ∈ C_X} |c + ∑_a x_a L_a⟩` (`CSS.rencV`, `CSS.renc` with a frame), an
  isometry when no nonzero logical word is a stabilizer (`CSS.renc_isometry`); the coset
  description by checks and logical parities from a dual basis (`CSS.renc_checks_of_dualBasis`).
- `Hamming/Q15Code.lean`, `Hamming/Q15Decoders.lean`: `Q_4` on `Fin 15` (`Q15.code`, distance
  `3`) with the logical masks `428, 689, 794, 2198, 2339, 2573, 3008` (orthonormal, in the
  normalizer, weights `1 mod 4`: `Q15.hammingNorm_lvec`), its encoder (`Q15.add_lword_mem_iff`,
  `Q15.renc_isometry`), and the decoders of the seven logical qubits read through the shared
  Hamming syndrome (`Q15.ruleDec`, `Q15.dec_add_mem`, `Q15.dec_logical`, `Q15.dec_add_of_le_one`,
  `Q15.distGE_code`): the code-specific decoder fields of `CSS.RChecks`.
- `Hamming/Gadgets.lean`: instruction lists, for every `r`, of the verified preparations of
  `|0̄⟩^{⊗K_r}`, `|+̄⟩^{⊗K_r}` and of Steane error correction of `Q_r`, with sizes
  `≤ (3r + 7)(2^r − 1) ≤ 10 · 4^r` and `≤ (6r + 18)(2^r − 1) ≤ 24 · 4^r` and the qubits they use.
  Their single-fault checks are proved for `r = 4` only (`Q15.singleFault`), not uniformly in
  `r`.
- `Hamming/CSSData.lean`: these lists as fragments on numbered qubits (`Hamming.prepNum`,
  `Hamming.ecNum`, validity from `Hamming.Shaped` and the `Within` bounds), assembled uniformly in
  `r` into `Hamming.cssData r hn R : CSS.Data` with the rules and decoders `R : Hamming.Rules`
  as parameters. Fragment sizes `≤ 10 · 4^r`, `≤ 10 · 4^r`, `≤ 24 · 4^r`
  (`Hamming.card_prepZero_loc_le`, `card_prepPlus_loc_le`, `card_ec_loc_le`; `189, 189, 438` for
  `r = 4`: `Hamming.card_loc_four`), which discharge the size hypotheses of
  `Hamming.exists_level_of_css` with `b = 2`, `c = 24` (`Hamming.exists_level_of_cssData`,
  threshold `2^{-2 α(148, 2)}`).
- `Hamming/TableauTower.lean`, `Hamming/CSSTower.lean`: the Hamming threshold from tableau
  certificates (`Hamming.exists_level_of_tableau`) and from register CSS gadgets with
  `a = 4 + 6 c` (`Hamming.exists_level_of_css`, `Hamming.exRecBound_le_of_css`).
- `Hamming/Q15Rules.lean`, `Hamming/Q15Num.lean`: the rules and decoders of `Q_4`
  (`Q15.rules : Hamming.Rules 4`, `sPow = 1`; `Q15.ruleZero`, `Q15.rulePlus` read the classes of
  the two check blocks, `Q15.ruleEC` the syndromes and the classes of the four verification
  blocks; `Q15.data`), and the wide numbering of the fragments of all kinds (`Q15.wnum`).
- `Hamming/Q15Lists.lean`, `Hamming/Q15ECRun.lean`, `Hamming/Q15ECInput.lean`,
  `Hamming/Q15ECCheck.lean`, `Hamming/Q15Checks.lean`: the checks, logical operators and
  parities (`Q15.chk`, `Q15.lgl`, `Q15.dZero`, `Q15.dEC`), and the kernel evaluation of the
  Boolean checks of `CSS.WNumbering.tableauCert0R` (`Q15.kindOKR_q15`, one `decide +kernel` per
  kind; `Q15.ecOKR_q15`, from the mirrored run of error correction cut at literal intermediate
  tableaus (`Q15.runER_eq`), the encoded input decided against a literal echelon form of the
  checks (`Q15.indOK_ec`), and the detectors and the factorization (`Q15.detOK_ec`,
  `Q15.certOK_ec`).
- `Hamming/Q15Parities.lean`: the facts connecting the lists to the code and the rules
  (`Q15.hc`, `Q15.htr`, `Q15.hecT`, `Q15.hLL`, `Q15.hdec`, `Q15.ecSyn_eq_zero`).
- `Hamming/Q15Register.lean`: the instance for `Q_4` on its seven logical qubits:
  `Q15.cert0 : RTableauCert0`, `Q15.rchecks : CSS.RChecks` (logical operators, decoders, rules,
  distance and syndrome representatives `Q15.repS` proved), `Q15.rcert : RTableauCertT 1`,
  `Q15.isLaneFT`, `Q15.exRecBound_le` (`≤ 2145`) and the one-level register statement
  `Q15.levelReduces` (rate `q` to `2299440 q²`), with no hypothesis: the single-fault checks
  of the preparation and error-correction fragments are proved (`Q15.singleFault`); the
  well-formedness of these fragments is checked by the kernel (`Hamming/Q15WellFormed.lean`: `Q15.prepWF_zero`, `Q15.prepWF_plus`, `Q15.ecWF`).
- `Hamming/LogicalTower.lean`: the Hamming accuracy and threshold from `RLogicalCertT` of the
  levels (`Hamming.totalVariationDistance_out_ideal_le_of_logical`,
  `Hamming.exists_level_of_logical`).
- `Hamming/Tower.lean`: the Hamming tower `r_l = l + 2` with logical qubits `Fin K_{l+2}`:
  accuracy, threshold `2^{-2 α}` with `α = 6 (log₂ a + b)` from exRec sizes `≤ a 2^{b r_l}`, and
  constant data-qubit overhead, from register certificates of the levels.
- `LevelTower/Register.lean`: the register tower with bounded constants `c_l ≤ c`, accuracy
  `|C₀| (c p)^{2^L} / c` and threshold `1 / c`, uniformly in logical circuits of bounded size
  (`exists_level_reg_of_le_const`) and as `ToleratesRate` for one logical computation presented at
  every level (`toleratesRate_regLevelCompile_of_le_const`); the compile map changes the lane type,
  so the tower is `regLevelCompile`, not an iterate.
- `LevelTower/Q15Register.lean`: the register tower of `Q_4` at every level, with no hypothesis:
  `Q15.levelReduces_regLevelCompile`, accuracy `|C₀| (2299440 p)^{2^L} / 2299440`
  (`Q15.regLevelCompile_totalVariationDistance_out_ideal_le`), threshold `1 / 2299440`
  (`Q15.exists_level_regLevelCompile`, `Q15.regLevelCompile_toleratesRate`); counts `7^L` lanes on
  `15^L` data qubits (`Q15.card_lanes_eq_rate_mul`), `15 |Q| + 210 |Loc|` qubits after one level
  (`Q15.card_compile_q`), the largest rectangle `891` (`CSS.rectBound_le`, `Q15.rectBound_le`),
  and at most `15^L |Q| + 210 L 891^L |Loc|` qubits after `L` levels.

The scope is in `docs/paper-gaps/yamasaki_koashi_registers.tex`: product lane semantics, uniform
lanes, the noiseless register law derived from per-gadget logical data (`RGadgets.IsLogical`),
derived in turn from tableau certificates (`RGadgets.RTableauCert0`), and no gadget set of `Q_r`
constructed (its code-specific checks, fault-free certificates, rules and decoders are hypotheses
of `Hamming.exists_level_of_cssData`; the fragment sizes are proved from the instruction lists for
every `r`; for `Q_4` alone, one level, `RTableauCert0` is instantiated from kernel checks and
`CSS.RChecks` from the kernel sweeps of the single faults, `Hamming.Q15.singleFault`).

## Unencoding a block (U15 of the constant-overhead coverage, partial)

`FT/Tower/Unencode*.lean` decodes the level-`n` blocks of designated output qubits of a compiled
circuit to physical qubits, level by level from the top (Gottesman arXiv:1310.2984v3 §6; FGL
arXiv:1808.03821 Lemma 5; AGP quant-ph/0504218, decoding to the physical level). It adds to the
core and changes nothing in it.

- `Unencode.lean`: `Frag.glue` (a fragment followed by one whose input qubits are identified with
  qubits of the first, `Frag.glueMap`), `Frag.par` (copies on disjoint qubits), circuits with
  designated output qubits (`OutCirc`). The extension `Gadgets.Unenc` (a decoding gadget for one
  block, `frag : Frag (B ⊕ UAnc)` with output ancilla `out`) gives one step of unencoding
  `Gadgets.Unenc.step X` (`G.compile X.circ` followed by one copy of the gadget on the block of
  every output qubit) and the circuit of level `n`, `Gadgets.Unenc.lev X n` (`n` steps from the
  logical circuit; the recursion peels from the bottom, so every step is a circuit to which one
  level reduction applies).
- `UnencodeBad.lean`: the reduced fault path of one step `Gadgets.Unenc.down` (`FT.truncBad`, the
  bad sets of `levelReduces_compile_of_frame`), the failure event `fail` and the bad region
  `region` at level `n`; their bad families `failFam` (a location replaced at every level by
  `t + 1` locations of its exRec with pairwise disjoint witnesses, `BadFamily.compDisj`) and
  `regFam` (the locations of the copies of the gadget, lifted level by level);
  `enum_p (failFam n L) ≤ p a^(2^n − 1)` for `t ≥ 1`, `a = C(exRecBound, t + 1) p^t ≤ 1`
  (`Gadgets.levelRatio`), and `enum_p (regFam n o) ≤ 2 |U| p` for `a ≤ 1/2`, uniformly in `n`;
  the families of distinct output qubits are on disjoint locations (`own`, `locO`), which gives
  `Gadgets.Unenc.unencodeGadget : CircuitMemory.UnencodeGadget` (`region_subset`).
- `UnencodeOutput.lean`: the logical failure probability `Gadgets.Unenc.prob_fail_le`
  (`≤ |C₀| p a^(2^n − 1)`, local stochastic faults, no independence); the `residual` relative to
  a tracking rule and the residual `stabTerm` of an input error; soundness `IsUnencodingSound`
  (outside the failure event the sector of the residual is supported in the bad region modulo
  `S`: a good preparation may leave `Z̄` on `|0̄⟩`); from it `unencode_output_of_sound` and
  `AncillaQuality` modulo the subspace `Sp` of the pair for which unencoding is sound
  (`ancillaQuality_of_sound`).
- `UnencodeSoundState.lean`: a Pauli operator with the final error of a `Z`-type input error maps
  the branch state of the shifted record to that of the record, and stabilizes every branch state
  when no measurement is flipped (`Frag.toMatrix_cliffordAut_conj_branch`).
- `UnencodeSoundEnd.lean`: the blocks at the end of an encoded circuit,
  `Gadgets.exists_decodes_effAfter_end`: for a qubit no measurement acts on and whose locations
  are good, the effective frame of its block decodes within `t` errors to a logical frame whose
  coordinates are the final error of `C` from the `Z`-type input error `vIn` of the frame
  covariance (`count_le_final` counts the last exRec, which has no trailing EC on the qubit).
- `ZInputFault.lean`: the `Z` error on one qubit (`zAt`); a `Z`-type error is the sum of those on
  its support (`eq_sum_zAt`); on a well-formed qubit that is acted on, the `Z` error on the input
  gives the same final error and flips as one fault at its preparation
  (`Frag.QubitWF.exists_prep_fault`), and on an untouched qubit it stays and flips nothing.
- `UnencodeSound.lean`: the certificate of a decoding gadget, `Gadgets.Unenc.IsDecoding`
  (fault-free correctness of the corrected output on frames within `t` of a logical frame,
  additive rules, and a `Z` error on the input of an ancilla undone by the rules: `ancX`,
  `ancZ`), and one step of unencoding with a frame-aware rule
  (`IsDecoding.unencode_step`).
- `UnencodeSoundOne.lean`: frames and flips of a fragment that is a segment of a larger one
  (`Frag.flipIn_segment`, `Frag.comap_outFrame_segment`); the reduction of one step
  `Gadgets.Unenc.exists_step_frame` (a reduced fault `F₀` and a `Z`-type input error `v` one
  level down, the decoded records covariant, and the output corrected by the step rule `frStep`
  equal to the final error one level down at good output qubits).
- `UnencodeWellFormed.lean`: well-formedness on one qubit of a list of operations (`KindListWF`);
  a well-formed decoding gadget (`Gadgets.Unenc.IsWellFormed`: well-formed ancillas, no
  preparation on the input block, operations on a block qubit that may follow each other, output
  ancilla acted on and never measured); one step of unencoding is well formed (`wellFormed_step`).
- `UnencodeRecState.lean`: the state left by a record of locations (`Frag.recState`) and the
  state corrected by a tracking rule (`Frag.corrState`, `OutCirc.outState`); the final error of a
  `Z`-type input error maps the state of the record shifted by its flip to the state of the record
  (`Frag.conj_recState_add_flipIn`), and the Pauli operator `OutCirc.stabPauli`, equal to
  `stabTerm` on the outputs, does the same for corrected states (`OutCirc.conj_outState_add_flipIn`).
  Not formalized: the partial trace onto the outputs and record independence of the corrected
  output. With `C_Z × C_Z` the stabilizer hypothesis failed for ancillas with a logical `Z`-type
  stabilizer; the gate stages now take a pair subspace `Sp` (`CircuitMemory.AncillaQuality`,
  `CircuitMemory.IsPairStab`); the stabilizer hypothesis is reduced to level `0` in
  `UnencodeStab.lean` (`docs/paper-gaps/gottesman_unencoding.tex`).
- `UnencodeMarginal.lean`: the partial trace onto the output qubits (`outTrace`) and its Pauli
  conjugation rule (`outTrace_conj`); the stabilizer of a state (`stateStab`); if the corrected output traced onto the outputs is, at every record of
  positive probability, the probability of the record times one state `ρ`, the residual of every
  `Z`-type input error stabilizes `ρ` (`OutCirc.stabTerm_mem_stateStab`); a `Z`-type input error
  that flips no record (no measurements, `Frag.flipIn_eq_zero_of_not_isMeas`) has its final error
  on the outputs in the stabilizer of the output at every record
  (`OutCirc.comap_outFrame_mem_stateStab`), the hypothesis at level `0` of `UnencodeStab.lean`
  for a measurement-free logical circuit.
- `UnencodeSoundLevel.lean`: the encoded circuit as a block on fresh qubits of the step
  (`stepBlock`, record marginals); well-formedness at every level (`wellFormed_lev`) from the
  gadgets, the decoding gadget and the logical circuit; the induction step
  `IsUnencodingSound.step`; soundness at level `n` for the tracking rule `frLev`
  (`isUnencodingSound_lev`), with the record and stabilizer hypotheses needed only below `n`;
  `AncillaQuality` modulo the pair subspace `Sp` at every level (`ancillaQuality_lev`), with the
  noiseless simulation and code-space records of the threshold theorem as hypotheses.
- `UnencodeStab.lean`: the stabilizer hypothesis at every level from its instance at level `0`,
  for `t ≥ 1` (`Gadgets.Unenc.sec_stabTerm_mem_lev`): the residual is additive up to a shift of
  the record (`OutCirc.stabTerm_add`); a `Z` error on an ancilla of a copy of the decoding gadget
  has residual zero (`stabTerm_step_anc`, from `IsDecoding.ancX`, `ancZ`); on another qubit it is
  one fault at a preparation of the encoded circuit, which leaves the bad region empty, so
  soundness at the same level applies (`sec_stabTerm_succ_of_not_anc`). Hence
  `isUnencodingSound_lev_of_base`, `ancillaQuality_lev_of_base`, and
  `ancillaQuality_lev_graphStab` (`Sp = graphStab H S L`, with `IsPairStab`), whose record
  hypotheses (noiseless simulation, code-space records, and the records of the copies) are
  discharged by `IsLogical`, `IsLogical.SupportedIn` and `Gadgets.Unenc.SupportedIn`.
- `UnencodeRecords.lean`: the record hypothesis of the copies (`hRU`) at every level
  (`Gadgets.Unenc.SupportedIn.mem_lev`) from logical gadgets and the certificate
  `Gadgets.Unenc.SupportedIn` (a record of the decoding gadget at which its branch operator does
  not annihilate the encoded input `H.enc f`, with fresh ancillas, lies in `RU` after the
  correction by the flip of `f`): the branch operator of one step factors as the copy on the
  output block after the encoded circuit, the other copies acting on disjoint qubits
  (`locOp_step_mulVec_eq_zero`). An instance of a logical circuit with the hypothesis at level
  `0` is the ancilla `cssGate H S L` of every linear correction `L`, which for `L = id` is at
  frame level the encoded Bell pair of every CSS code (`CSSGateState.lean`).
- `UnencodeCriteria.lean`: the certificates of a decoding gadget from finite checks:
  `Gadgets.Unenc.SupportedIn.of_detRecords` (a tableau fixing the encoded input whose
  detector-consistent records lie in `RU`), `Gadgets.Unenc.IsDecoding.of_checks` (the
  fault-free gadget on the normalizer and on the errors of weight at most `t`, by additivity),
  `forall_mem_of_le_span` (the logical clauses on a spanning set), `rule_add_of_eq_zero`
  (a rule read off a syndrome is additive at zero syndrome); the hypothesis at level `0` from the
  single-qubit `Z` errors (`OutCirc.comap_outFrame_mem_of_zAt`).
- The Steane instance of the tower (`Steane/Unencode.lean`, `Steane/UnencodeDecoding.lean`,
  `Steane/UnencodeTower.lean`): the decoding gadget `Steane.steaneUnenc` (the inverse of an
  encoder with logical input on qubit `4`, the transfer to a fresh ancilla, and the measurement
  of the two syndromes; the circuit is our choice, Gottesman fixes only `E⁻¹`), well formed
  (`steaneUnenc_isWellFormed`), with `IsDecoding` for `t = 1` and the majority rules
  (`steaneUnenc_isDecoding`) and `SupportedIn` for the records of zero syndrome
  (`steaneUnenc_supportedIn`); `Steane.steane_ancillaQuality_lev` is
  `ancillaQuality_lev_of_base` with every certificate discharged, leaving the hypotheses on the
  logical circuit (including `h0`) and the probabilistic ones.
- `UnencodeBell.lean`: criteria for `h0` that an instance checks: for `graphStab H S L` from the
  propagated single-qubit `Z` errors (`OutCirc.h0_graphStab_of_zAt`), and from the stabilizer of
  the output state of a measurement-free circuit (`OutCirc.h0_of_stateStab`); the `Z` sector
  `zSector`; the stabilizer group of the encoded Bell pair of a CSS code, `CSSCode.bellStab`
  (isotropic, `form_eq_zero_of_mem_bellStab`; generated by `P̄ ⊗ P̄` for `P̄` in the normalizer
  and `1 ⊗ s` for stabilizers `s`, `pairDiag_mem_bellStab_iff`, `onSnd_mem_bellStab_iff`,
  `eq_pairDiag_add_onSnd`), whose `Z` sector lies in `graphStab H C_Z id` for every `H` vanishing
  on `C_X^⊥` (`zSector_mem_graphStab_of_mem_bellStab`); hence `h0` for a Bell-pair preparation
  whose single-qubit `Z` errors propagate into `bellStab` (`OutCirc.h0_bellStab_of_zAt`).
- `FT/ConstantOverheadAncillaTower.lean`: the general statements feeding the Steane tower into
  the chain, for an arbitrary chain and arbitrary preparations:
  `GateChain.ancillaQuality_of_steaneTower`,
  and `IsSSFSector.gateChain_fails_le_of_steaneTower`,
  with the ancilla residual, its region and the correction of the gate identified with those of
  the tower by equations, the circuit hypotheses and `h0` on each preparation, and the tower
  fault laws as hypotheses (all discharged for the ancillas `cssGate` in `CSSGateTower.lean` and
  `FT/ConstantOverheadJointNoise.lean`).
- `CSSBellPrep.lean`: pivot bases of binary codes (`PivotBasis`: coordinates `P` and `g_p ∈ V`
  equal to `δ_p` on `P` with `v = ∑_{p ∈ P} v_p g_p` on `V`; `PivotBasis.nonempty` for every
  `V`), the encoding network `|+⟩` on `P`, `|0⟩` elsewhere, `CNOT p → j` for `(g_p)_j = 1`, which
  sends a `Z`-type error into `V` on the `X` part and into `V^⊥` on the `Z` part
  (`PivotBasis.encX_mem`, `PivotBasis.encZ_mem`); fragments of lists of operations
  (`Frag.ofOps`, `Frag.outFrame_ofOps`, `Frag.wellFormed_ofOps`), and the propagation through
  preparations and through `CNOT` gates whose controls are never targets
  (`CSSBell.foldl_prepAt`, `CSSBell.foldl_net`), and on one block through the network of a pivot
  basis (`CSSBell.propagate_net_blockPairs`).
- `CSSGateState.lean`: the preparation `cssState V` of the CSS state of any binary code `V`
  (our choice of circuit, no measurement: the encoding network of a pivot basis of `V`); every
  `Z`-type input error propagates to `X` part in `V` and `Z` part in `V^⊥` (`cssState_mem`,
  proved for all codes at once, no finite computation), with the circuit hypotheses
  `cssState_wellFormed`, `cssState_out_mem`, `cssState_not_isMeas`. The ancilla of the teleported
  gate with linear correction `L` is `cssGate H S L = cssState (graphStab H S L)^⊥`; for every
  frame pair `(Lx, Lz)` it discharges `h0` for the joint graph subspace of `cssFrame Lx Lz`
  (`cssGate_h0_symp`, `SympGateState.lean`). For `L = id`, `S = C_Z` and
  `ker H = C_X^⊥` it agrees at frame level with the encoded Bell pair: every `Z`-type input error
  propagates into `bellStab` (`cssGate_id_mem_bellStab`); that `cssGate H C_Z L` prepares
  `(I ⊗ Ū)|Φ̄⟩` is a state-level statement, not proved. The logical controlled-`NOT` within one
  block acts on `Z`-type operators by `logicalCnotZ xt zc`, preserves `C_Z` for `xt ∈ C_Z^⊥`
  (`logicalCnotZ_mem`) and is not the identity for `xt, zc ≠ 0` (`logicalCnotZ_ne_id`).
- `CSSGateTower.lean`: `sympGateChain`, the chain on both sectors whose gate of stage `k` uses
  the ancilla prepared by `X k` and unencoded by the Steane tower and the Pauli-frame correction
  `Λ k`, with the ancilla residual, ancilla region and correction those of the tower by
  definition; the kernels of the check matrices of `hgp H₁ H₂`
  (`CSSCode.hgpHX_mulVec_eq_zero_iff`, `CSSCode.hgpHZ_mulVec_eq_zero_iff`); and
  `CSSCode.hgp_cssGate_id_mem_bellStab`, the frame-level Bell pair for `hgp H₁ H₂`.
- `FT/ConstantOverheadJointNoise.lean`: one adversarial local stochastic noise law on all
  locations, the extraction locations of the `N` memory stages together with the locations of
  the `N` Steane unencoding towers (`JointLoc`): tower fault paths are restrictions of the global
  path, tower faults are the adversary's Pauli choices, admissible by construction, and ideal
  tower records are sampled independently with the product of the ideal record laws, as in
  `Circ.out_eq`. The endpoint `CSSCode.hgp_sympGateChain_outcome_tv_le_of_jointNoise`: for any
  Pauli-frame corrections `Λ k` preserving the stabilizers, the law of the logical outcome of
  `sympGateChain` on both sectors of `hgp H₁ H₂` (one small-set-flip decoder on their direct sum,
  the residual handed on along the witnessed regions `CSSCode.hgpSympWitRule`), read out
  transversally after `N` stages, is within total variation `∑ stages + ε` of the law of the
  ideal logical outcome, for `p ≤ hgpSympWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L`, a constant independent
  of the decoding radius that contains the memory rates, `levelRatio 1 p ≤ 1/2` and
  `√(40 p) ≤ memResRate`; the readout flips are the readout bits of the last stage
  (`jointReadout`), so no hypothesis on the towers or on the readout flips is left.
  `hgp_cssGateChain_outcome_tv_le_of_jointNoise` and
  `hgp_logicalCnotChain_outcome_tv_le_of_jointNoise` are its instances with logical CSS gates and
  with the logical controlled-`NOT` at every gate stage;
  `CSSCode.hgp_family_sympGateChain_outcome_tv_le` (`FT/ConstantOverheadGateFamily.lean`) is its `ε`, `k₀` form along a family of codes, and
  `CSSCode.exists_hgp_family_sympGateChain_outcome_tv_le` (`FT/ConstantOverheadExistence.lean`)
  states that form for the random-lift family. Scope: one joint decoder for both sectors, frame
  level with ideal outcome strings as data, a perfect initial block, an adversary choosing as a
  function of the fault path only (not record-adaptive), Pauli faults on tower locations, and no
  separate locations for the teleportation circuit and the final readout.

## Circuit types: one semantics, canonical middle layers

The library has several circuit front ends (`CliffordCircuit` and the adaptive `StabCircuit`,
`FlatCircuit` with a `FaultModel`, `MomentCircuit` and machine schedules, `Frag` and `Circ`,
the Steane wiring schedules, `LocCircuit`, `Chain`). They share one quantum semantics: every
one is interpreted in QICLean's `Circuit` (Kraus family and outcome law), through
`Semantics/CircuitBridge.lean` or `Machine/Schedule.lean`. They do not share syntax, and they
need not: locations as a type, as list positions or as moments serve different statements.
What must not be repeated is a theorem. Two middle layers are canonical:

* non-adaptive stabilizer circuits with located Pauli faults: `FlatCircuit` with
  `FaultModel` (`Circuit/Dem.lean`). Statements about stabilizer evolution (the tableau run
  of layer 2c and its soundness, detectors, back-propagation of Paulis) are proved for
  `FlatCircuit`; `Frag` inherits them along `Op.instr`, by which it is defined.
* adaptive circuits and general noise: QICLean's `Circuit`.

A front end supplies its map to one of the two and the transport of statements along it; it
does not develop a semantics of its own.

## Relation to the rest of the library

* `FT/ExRec/*`, `FT/GenericThreshold.lean`: the one-block, frame-level level reduction for
  abstract gadgets with a fault count; levels of a tower are hypotheses there. Layer 1
  replaces that hypothesis for gadgets that are fragments.
* `FT/FrameGadgets.lean`, `FT/FTProtocol.lean`: the gadget properties in the frame model;
  `IsFT` is stated in that vocabulary, with block filters for two-block gates.
* `Clifford/Circuit.lean`, `Clifford/StandardEncoder.lean`, `Semantics/CircuitBridge.lean`:
  stabilizer circuits and their semantics for the flat circuit type. Layer 2c is stated for
  `Frag`, and uses these where a statement already exists there (Clifford action on Paulis,
  encoders of stabilizer codes), instead of a second copy.

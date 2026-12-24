/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.OneBlockExRecs

/-!
# The one-block exRecs of AGP's gadgets with a switch location

In the simulation of Aliferis, Gottesman and Preskill (AGP, arXiv:quant-ph/0504218, §§7–8) an
ancilla is verified and kept only if it passes. Here the selection is a location of its own: a
**switch** reads the attempts of a verified ancilla and their decoded records and puts the first
accepted one on its output. Like every location it is followed by an EC gadget when the circuit is
simulated one level down, so from level one on a switch location fails with the rate of its exRec.
In the Pauli-frame model of `AGP.OneBlock.Spec` its fault is a Pauli error on its output qubit:
the steps of a rest (`AGP.switchOp`).

* **EC gadget with switch** (`AGP.ecS`, `156` locations): the EC gadget `AGP.ec` with a switch
  location on every qubit of the two verified ancillas, after their verification.
* **Rest** (`AGP.OneBlock.restSSpec`, `319` locations): its frame circuit is also the path of
  one attempt through the switch exRec (`AGP.Switch.IsMalignant`).
* **Measurement** (`AGP.OneBlock.measSSpec`, `163` locations).
* **Preparation** (`AGP.OneBlock.prepSSpec`, `220` locations): the preparation gadget, a switch
  location on every qubit of the verified block, and the trailing EC.

The features and decisions are those of the exRecs without switch (`AGP.OneBlock.restSpec`,
`AGP.OneBlock.measSpec`, `AGP.OneBlock.prepSpec`), so the decoded meaning of `Fails` and
`Accepts` carries over (`AGP.OneBlock.restSSpec_fails`, …). A switch location has the effect of the
rest just before it, so the signature lists of those exRecs serve again.

**Scope restriction (switch location):** these are AGP's gadgets with a switch location after
every verification, not AGP's circuit: AGP keep the accepted ancilla without a location of its own.

## Main statements

* `AGP.OneBlock.restSSpec_fails`, `AGP.OneBlock.restSSpec_accepts` and the same for the other
  exRecs: the decisions are those of the exRecs without switch.
* `AGP.OneBlock.Spec.sum_deg_eq_headCount`: the number of malignant pairs whose first location is
  below `m`, from the certificate and the head count `MaskCount.headCount` of the masks.
* `AGP.OneBlock.struct_restS`, `AGP.OneBlock.struct_measS`, `AGP.OneBlock.struct_prepS`: the
  structural facts. The counts of malignant pairs are in `AGP/SwitchRestCert`,
  `AGP/SwitchMeasCert` and `AGP/SwitchPrepCert`.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§6.2, 7.2.2, 8.1–8.3,
Figs. 7, 11, 12; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.7, §14.7.4.
-/

namespace AGP

open Finset FrameCircuit MaskCount

/-- **A switch location** on the qubit `q`: it puts the qubit `q` of the selected attempt on its
output. In the Pauli-frame model its fault is a Pauli error on that qubit, the steps of a rest. -/
def switchOp (q : ℕ) : Op :=
  Op.restG q

/-- **The EC gadget with switch locations** on the data block from qubit `D`, with ancilla blocks
of index `k`: the EC gadget `AGP.ec` in which the two verified ancillas pass through a switch
location on each qubit after their verification. -/
def ecS (D k : ℕ) (zFirst : Bool) : List Op :=
  let A0 := ancA0 k
  let V0 := A0 + 7
  let AP := A0 + 14
  let VP := A0 + 21
  let c0 := tr fun i => Op.cnot (A0 + i) (D + i)
  let cP := tr fun i => Op.cnot (D + i) (AP + i)
  encoder A0 false ++ encoder V0 false ++ encoder AP true ++ encoder VP true ++
    tr (fun i => Op.cnot (A0 + i) (V0 + i)) ++ tr (fun i => Op.cnot (VP + i) (AP + i)) ++
    tr (fun i => Op.measZ (V0 + i)) ++ tr (fun i => Op.measX (VP + i)) ++
    tr (fun i => Op.restM (A0 + i)) ++ tr (fun i => Op.restM (AP + i)) ++
    tr (fun i => switchOp (A0 + i)) ++ tr (fun i => switchOp (AP + i)) ++
    (if zFirst then c0 ++ cP else cP ++ c0) ++
    tr (fun i => Op.measX (A0 + i)) ++ tr (fun i => Op.measZ (AP + i))

/-- The EC gadget with switch locations has `156` locations. -/
theorem length_ecS (D k : ℕ) (zFirst : Bool) : (ecS D k zFirst).length = 156 := by
  cases zFirst <;> simp [ecS, encoder, tr]

namespace OneBlock

/-! ### The exRecs -/

/-- **The rest exRec with switch locations**: leading EC, seven rests, trailing EC, both EC
gadgets with switch locations; the features are those of `AGP.OneBlock.restSpec`. Since a switch
location has the steps of a rest, this is also the path of one attempt through a switch exRec:
its leading EC, the seven switch locations and the trailing EC. -/
def restSSpec : Spec :=
  { restSpec with pre := ecS 0 0 true, post := tr Op.restG ++ ecS 0 1 true }

/-- **The measurement exRec with switch locations**; the features are those of
`AGP.OneBlock.measSpec`. -/
def measSSpec (x : Bool) : Spec :=
  { measSpec x with pre := ecS 0 0 true }

/-- **The preparation exRec with switch locations**: the preparation gadget, a switch location on
every qubit of the verified block, and the trailing EC with switch locations; the features are
those of `AGP.OneBlock.prepSpec`. -/
def prepSSpec (plus : Bool) : Spec :=
  { prepSpec plus with pre := prepGadget plus ++ tr switchOp, post := ecS 0 0 true }

/-- The switch locations of the selected path are the seven middle locations of the rest exRec. -/
theorem tr_switchOp : tr switchOp = tr Op.restG :=
  rfl

/-- The rest exRec with switch locations decides incorrectness as the rest exRec does. -/
theorem restSSpec_fails : restSSpec.Fails = restSpec.Fails :=
  rfl

/-- The rest exRec with switch locations decides acceptance as the rest exRec does. -/
theorem restSSpec_accepts : restSSpec.Accepts = restSpec.Accepts :=
  rfl

/-- The measurement exRec with switch locations decides incorrectness as the measurement exRec
does. -/
theorem measSSpec_fails (x : Bool) : (measSSpec x).Fails = (measSpec x).Fails :=
  rfl

/-- The measurement exRec with switch locations decides acceptance as the measurement exRec
does. -/
theorem measSSpec_accepts (x : Bool) : (measSSpec x).Accepts = (measSpec x).Accepts :=
  rfl

/-- The preparation exRec with switch locations decides incorrectness as the preparation exRec
does. -/
theorem prepSSpec_fails (plus : Bool) : (prepSSpec plus).Fails = (prepSpec plus).Fails :=
  rfl

/-- The preparation exRec with switch locations decides acceptance as the preparation exRec
does. -/
theorem prepSSpec_accepts (plus : Bool) : (prepSSpec plus).Accepts = (prepSpec plus).Accepts :=
  rfl

/-- The rest exRec with switch locations has `319` locations, `156` of them in the leading EC. -/
theorem n_restSSpec : restSSpec.n = 319 ∧ restSSpec.pre.length = 156 := by
  decide +kernel

/-- A measurement exRec with switch locations has `163` locations. -/
theorem n_measSSpec (x : Bool) : (measSSpec x).n = 163 := by
  cases x <;> decide +kernel

/-- A preparation exRec with switch locations has `220` locations. -/
theorem n_prepSSpec (plus : Bool) : (prepSSpec plus).n = 220 := by
  cases plus <;> decide +kernel

namespace Spec

variable {D : Spec} {KX KZ : List ℕ} {K : ℕ}

open scoped Classical in
/-- The **upper degree** of the location `a`: the number of later locations `b` with which it
forms a malignant pair. -/
noncomputable def deg (D : Spec) (a : ℕ) : ℕ :=
  ((range D.n).filter fun b => a < b ∧ D.IsMalignant {a, b}).card

open scoped Classical in
/-- The number of malignant pairs whose first location is below `m` is the sum of the upper
degrees below `m`. -/
theorem sum_deg_eq_card (D : Spec) {m : ℕ} (hm : m ≤ D.n) :
    ∑ a ∈ range m, D.deg a = ((range D.n ×ˢ range D.n).filter
      fun q => q.1 < m ∧ q.1 < q.2 ∧ D.IsMalignant {q.1, q.2}).card := by
  rw [Finset.card_filter, Finset.sum_product]
  have hsplit : range D.n = range m ∪ (range D.n \ range m) := by
    rw [Finset.union_sdiff_of_subset (Finset.range_subset_range.mpr hm)]
  rw [hsplit, Finset.sum_union Finset.disjoint_sdiff, ← hsplit]
  have h0 : ∑ a ∈ range D.n \ range m, ∑ b ∈ range D.n,
      (if a < m ∧ a < b ∧ D.IsMalignant {a, b} then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at ha
    rw [ite_eq_right_iff]
    exact fun h => absurd h.1 ha.2
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [deg, Finset.card_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mem_range] at ha
  simp only [ha, true_and]

open scoped Classical in
/-- **The number of malignant pairs with their first location below `m`** is the head count of the
mask list. -/
theorem sum_deg_eq_headCount (hs : D.Struct) (hc : D.check KX KZ K = true) {m : ℕ}
    (hm : m ≤ D.n) :
    ∑ a ∈ range m, D.deg a = headCount maskTest m (D.maskList KX KZ) := by
  rw [sum_deg_eq_card D hm, headCount_eq_card maskTest (0, 0), length_maskList hs]
  refine card_filter_range_product_congr fun a b ha hb => and_congr_right fun _ =>
    and_congr_right fun hlt => ?_
  rw [isMalignant_pair_iff hs (inputs_of_check hc) (Nat.ne_of_lt hlt), maskTest_iff hs hc ha hb]

open scoped Classical in
/-- The sum of all upper degrees is the number of malignant pairs. -/
theorem sum_deg_eq_K (hs : D.Struct) (hc : D.check KX KZ K = true) :
    ∑ a ∈ range D.n, D.deg a = K := by
  rw [sum_deg_eq_card D le_rfl, ← card_malignantPairs hs hc]
  refine congrArg Finset.card (Finset.filter_congr fun q hq => ?_)
  rw [Finset.mem_product, Finset.mem_range] at hq
  simp only [hq.1, true_and]

end Spec

/-! ### Structural certificates -/

/-- The structural facts of the rest exRec with switch locations (kernel computation). -/
theorem struct_restS : restSSpec.Struct := by
  decide +kernel

/-- The structural facts of the measurement exRecs with switch locations (kernel computation). -/
theorem struct_measS (x : Bool) : (measSSpec x).Struct := by
  cases x <;> decide +kernel

/-- The structural facts of the preparation exRecs with switch locations (kernel computation). -/
theorem struct_prepS (plus : Bool) : (prepSSpec plus).Struct := by
  cases plus <;> decide +kernel

end OneBlock

end AGP

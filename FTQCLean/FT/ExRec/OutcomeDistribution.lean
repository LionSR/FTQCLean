/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.MultiBlockSimulation

/-!
# Level reduction for full outcome distributions

The level reduction of `FTQCLean.FT.ExRec.MultiBlockSimulation` compares the *outcome flips* of
the measured blocks of `FT(C)` with those of the noisy logical circuit `C`, and needs the ideal
outcomes of `C` to be deterministic (`MBProtocol.IsDeterministic`): a flip is a faithful
description of the outcome only when the ideal outcome is fixed. This file removes that
restriction. It compares the **full outcome distributions** of the `m` measured bits, for every
circuit of one- and two-block gates, whether its ideal outcomes are deterministic or not
(Gottesman, Theorem 14.2 and Lemma 14.5 for arbitrary circuits).

## The model

* **The ideal outcome distribution.** In the Pauli-frame model the state of `C` is not tracked,
  only the frame relative to it. What the frame model knows about the ideal outcome distribution
  `D` of the `m` measured bits is its symmetry: a prepared block is stabilized by the target
  stabilizer space `T = prepTarget`, so applying a tuple `τ ∈ Tᵐ` of prepared logical frames to
  the ideal input does not change the state; pushed through the gates of `C` it shifts the
  measured bits by `idealShift τ = (form (compAct τ b) measOp)_b`. Hence `D` is invariant under
  these shifts (`MBProtocol.IsIdealDist`). This holds for the true ideal distribution of every
  stabilizer circuit, and it is the only property used.
* **Noisy `FT(C)`** (`MBProtocol.ftCircuitDist`): a realization confined to a fault path is a
  branch of all gadgets confined to it, as in `MBProtocol.ftCircuit`; its outcome distribution is
  the ideal distribution shifted by the outcome flips of the branch: the measured bits are the
  ideal ones (with the ideal randomness, independent of the faults) plus the flips, the frame-model
  convention.
* **Noisy `C`** (`MBProtocol.logCircuitDist`): logical faults as in `MBProtocol.logCircuit`, and
  the outcome distribution is `D` shifted by the logical outcome flips.

The key point (`MBProtocol.exists_logFlip_eq_add`) is that the invariant of Lemma 14.5 identifies
the flips of `FT(C)` and of the noisy `C` up to `idealShift τ` for a tuple `τ` of prepared
logical frames, which `D` does not see. When the ideal outcomes are deterministic every shift
vanishes and the point distributions are invariant: `MBProtocol.isIdealDist_pointDistOn_iff`
shows that the flip comparison of `MultiBlockSimulation` is exactly this special case, and
`MBProtocol.ftCircuitDist_pointDistOn_out` that its outcomes are the point distributions at the
flips.

## Main definitions

* `PauliFrame.shiftDist`: a distribution shifted by a vector.
* `PauliFrame.MBProtocol.idealShift`, `PauliFrame.MBProtocol.IsIdealDist`: the shifts of the
  ideal outcomes by prepared logical frames, and the distributions invariant under them.
* `PauliFrame.MBProtocol.shiftGroup`, `PauliFrame.MBProtocol.uniformDist`: the group of these
  shifts and the uniform distribution on a coset of it, an ideal distribution for every circuit.
* `PauliFrame.MBProtocol.ftCircuitDist`, `PauliFrame.MBProtocol.logCircuitDist`: the noisy
  `FT(C)` and the noisy `C` with full outcome distributions.
* `PauliFrame.MBProtocol.levelReductionDistOf`: the level reduction for any criterion of
  badness whose good exRecs are correct; `PauliFrame.MBProtocol.levelReductionDist` for the
  criterion of Definition 14.4.
* `PauliFrame.idealMBProtocolOn`: the ideal multi-block protocol preparing an arbitrary logical
  stabilizer state `T`, so that the ideal outcomes need not be deterministic.

## Main statements

* `PauliFrame.MBProtocol.exists_logFlip_eq_add` (**Lemma 14.5 without determinism**).
* `PauliFrame.MBProtocol.exists_flip_eq_idealShift` (**Theorem 14.2 without determinism**): if
  every exRec is good, the flips are a shift by prepared logical frames, and
  `PauliFrame.MBProtocol.ftCircuitDist_out_eq_of_good`: the outcome distribution is the ideal one.
* `PauliFrame.MBProtocol.statDist_out_le_dist` and its threshold form
  `PauliFrame.MBProtocol.statDist_out_le_dist_thresholdRate`: one level of fault tolerance
  for the full outcome distribution (eqs. (14.49), (14.50), (14.59)).
* `PauliFrame.MBProtocol.isIdealDist_pointDistOn_iff`: point distributions are ideal exactly for
  deterministic circuits.
* `PauliFrame.MBProtocol.isIdealDist_uniformDist`: the uniform distribution on a coset of the
  shift group is ideal for every circuit.
* `PauliFrame.MBProtocol.isDeterministic_iff_of_opAct_eq_id`, and
  `PauliFrame.idealMBProtocolOn_statDist_out_le`: one level of fault tolerance for every
  stabilizer code, every prepared logical stabilizer state and every circuit, including those
  whose ideal outcomes are random.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.6, Theorem 14.2, Lemma 14.5, Theorem 14.6 and eqs. (14.42),
(14.49), (14.50), (14.59).
-/

open Finset DagExRec

namespace PauliFrame

open MBCircuit

/-! ### Shifted distributions -/

section Shift

variable {α : Type*}

/-- The distribution `D` shifted by `f`: the law of `X + f` when `X` has law `D`, in a group of
exponent two. -/
def shiftDist [Add α] (D : α → ℝ) (f : α) (x : α) : ℝ :=
  D (x + f)

theorem isProbDist_shiftDist [Fintype α] [AddGroup α] {D : α → ℝ} (hD : IsProbDist D) (f : α) :
    IsProbDist (shiftDist D f) where
  nonneg _ := hD.nonneg _
  sum_eq_one := by
    rw [← hD.sum_eq_one]
    exact Fintype.sum_equiv (Equiv.addRight f) _ _ fun _ => rfl

@[simp]
theorem shiftDist_zero [AddZeroClass α] (D : α → ℝ) : shiftDist D 0 = D := by
  funext x
  simp [shiftDist]

end Shift

namespace MBProtocol

variable {ι : Type} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {t : ℕ}
  {G₁ G₂ Le Lp Lm : Type} {Lg₁ : G₁ → Type} {Lg₂ : G₂ → Type}
  (P : MBProtocol ι V t G₁ G₂ Le Lp Lm Lg₁ Lg₂) {m n : ℕ} (op : Fin n → MBGate m G₁ G₂)

/-! ### The ideal outcome distribution -/

/-- The shift of the ideal outcomes of `C` by the tuple `τ` of logical frames of the prepared
blocks: applying `τ` to the prepared state and pushing it through the gates of `C` flips the
measured bit of the block `b` by `form (compAct τ b) measOp`. -/
def idealShift (τ : Fin m → Symp ι F2) (b : Fin m) : F2 :=
  Symp.form (P.compAct op n τ b) P.measOp

theorem idealShift_add (τ τ' : Fin m → Symp ι F2) :
    P.idealShift op (τ + τ') = P.idealShift op τ + P.idealShift op τ' := by
  funext b
  simp [idealShift, map_add]

theorem idealShift_zero : P.idealShift op 0 = 0 := by
  funext b
  simp [idealShift]

/-- **An ideal outcome distribution of `C`** in the Pauli-frame model: a probability distribution
of the `m` measured bits that does not change when the prepared blocks are acted on by logical
frames of the target stabilizer space (which fix the prepared state). The outcome distribution of
the ideal circuit has this property. -/
structure IsIdealDist (D : (Fin m → F2) → ℝ) : Prop where
  isProbDist : IsProbDist D
  shift_eq : ∀ τ : Fin m → Symp ι F2, (∀ b, τ b ∈ P.prepTarget) →
    ∀ x, D (x + P.idealShift op τ) = D x

/-- **Determinism is invariance of a point distribution**: a point distribution is an ideal
outcome distribution exactly when the ideal outcomes of `C` are deterministic. The flip
comparison of `MBProtocol.ftCircuit` is therefore the special case of `MBProtocol.ftCircuitDist`
for deterministic circuits. -/
theorem isIdealDist_pointDistOn_iff (a : Fin m → F2) :
    P.IsIdealDist op (pointDistOn a) ↔ P.IsDeterministic op := by
  constructor
  · intro h τ hτ b
    have h1 := h.shift_eq τ hτ a
    have h2 : a + P.idealShift op τ = a := by
      by_contra hne
      simp [pointDistOn, hne] at h1
    have h3 : P.idealShift op τ = 0 := by simpa using h2
    exact congrFun h3 b
  · intro h
    refine ⟨isProbDist_pointDistOn a, fun τ hτ x => ?_⟩
    have : P.idealShift op τ = 0 := funext fun b => h τ hτ b
    rw [this, add_zero]

/-- The shifts of the ideal outcomes as an additive map. -/
def idealShiftHom : (Fin m → Symp ι F2) →+ (Fin m → F2) where
  toFun := P.idealShift op
  map_zero' := P.idealShift_zero op
  map_add' := P.idealShift_add op

/-- **The shift group** of `C`: the shifts of the ideal outcomes by all tuples of logical frames
of the target stabilizer space. -/
def shiftGroup : AddSubgroup (Fin m → F2) :=
  (AddSubgroup.pi Set.univ fun _ => P.prepTarget.toAddSubgroup).map (P.idealShiftHom op)

theorem idealShift_mem_shiftGroup {τ : Fin m → Symp ι F2} (hτ : ∀ b, τ b ∈ P.prepTarget) :
    P.idealShift op τ ∈ P.shiftGroup op :=
  AddSubgroup.mem_map.mpr ⟨τ, (AddSubgroup.mem_pi _).mpr fun b _ => hτ b, rfl⟩

open scoped Classical in
/-- **The uniform distribution on a coset of the shift group**, the coset of `x₀`. For a circuit
preparing pure logical stabilizer states and measuring logical Paulis, the ideal outcome
distribution is of this form (the outcomes are uniform on an affine space whose direction is the
shift group); it is an ideal outcome distribution in the sense of `IsIdealDist` for every
circuit (`isIdealDist_uniformDist`). -/
noncomputable def uniformDist (x₀ x : Fin m → F2) : ℝ :=
  if x + x₀ ∈ P.shiftGroup op then 1 / Nat.card (P.shiftGroup op) else 0

theorem isIdealDist_uniformDist (x₀ : Fin m → F2) : P.IsIdealDist op (P.uniformDist op x₀) := by
  classical
  set W := P.shiftGroup op with hW
  have hpos : (0 : ℝ) < Nat.card W := by exact_mod_cast Nat.card_pos
  refine ⟨⟨fun x => ?_, ?_⟩, fun τ hτ x => ?_⟩
  · unfold uniformDist
    split_ifs <;> positivity
  · have hsum : ∑ x, P.uniformDist op x₀ x = ∑ x, if x ∈ W then (1 / Nat.card W : ℝ) else 0 :=
      Fintype.sum_equiv (Equiv.addRight x₀) _ _ fun x => by
        simp only [uniformDist, Equiv.coe_addRight, ← hW]
        congr 1
    rw [hsum, ← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : ((univ.filter fun x => x ∈ W).card : ℝ) = Nat.card W := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard]
    field_simp
  · have hs := P.idealShift_mem_shiftGroup op hτ
    have hiff : x + P.idealShift op τ + x₀ ∈ W ↔ x + x₀ ∈ W := by
      rw [add_right_comm]
      exact W.add_mem_cancel_right hs
    unfold uniformDist
    by_cases h : x + x₀ ∈ W
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

/-- When every gate of `C` acts trivially on logical frames (for instance a circuit of waits),
the ideal outcomes are deterministic exactly when the measured operator commutes with the target
stabilizer space. -/
theorem isDeterministic_iff_of_opAct_eq_id [NeZero m]
    (hop : ∀ i, P.opAct (op i) = AddMonoidHom.id _) :
    P.IsDeterministic op ↔ ∀ τ ∈ P.prepTarget, Symp.form τ P.measOp = 0 := by
  refine ⟨fun h τ hτ => ?_, P.isDeterministic_of_opAct_eq_id op hop⟩
  have hcomp : ∀ r, P.compAct op r = AddMonoidHom.id _ := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      by_cases hr : r < n
      · refine AddMonoidHom.ext fun v => ?_
        rw [compAct_succ P op hr, ih, hop]
        rfl
      · rw [compAct, dite_eq_right hr, ih]
  have := h (fun _ => τ) (fun _ => hτ) 0
  rwa [hcomp] at this

/-! ### Lemma 14.5 and Theorem 14.2 for outcome distributions -/

section Lemma145

variable {P op}

/-- The logical frames of the noisy logical circuit depend only on the logical errors, not on
the flips of faulty measurements. -/
theorem logFrame_congr {B : Finset (MBLoc m n)} {o o' : LogicalFaults V op}
    (h : o.frame = o'.frame) : ∀ r, P.logFrame op B o r = P.logFrame op B o' r := by
  intro r
  induction r with
  | zero =>
    funext b
    simp [logFrame, h]
  | succ r ih =>
    funext b
    simp only [logFrame, ih, h]

variable {Bad : MBLoc m n → (Link op → Bool) → Finset (Sites op Le Lp Lm Lg₁ Lg₂) → Prop}
  [∀ j c S, Decidable (Bad j c S)]

/-- The faults of the logical circuit read off a branch of `FT(C)` for the comparison of outcome
distributions: the logical errors of `logicalFaultsBy`, and at a bad measurement the actual flip
shifted by the prepared logical frames `tauBy`. -/
noncomputable def logicalFaultsDist (Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂))
    (br : P.Branches op) : LogicalFaults V op where
  frame := (logicalFaultsBy Bad Φ br).frame
  frame_mem := (logicalFaultsBy Bad Φ br).frame_mem
  bit := br.flip + P.idealShift op (tauBy Bad Φ br)

/-- **Lemma 14.5** (Gottesman, p. 266) for multi-block circuits **without determinism**: for
Procedure 14.1 with any criterion whose good exRecs are correct, every branch of `FT(C)` has the
outcome flips of the noisy logical circuit `C` (bad exRecs replaced by noisy locations) up to the
shift `idealShift τ` by a tuple `τ` of logical frames of the target stabilizer space, which does
not change the ideal outcome distribution. -/
theorem exists_logFlip_eq_add {Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)} {br : P.Branches op}
    (hok : GoodCorrect Bad Φ br) :
    ∃ o : LogicalFaults V op, P.logFlip op ((wiring op).badBy Bad Φ) o =
      br.flip + P.idealShift op (tauBy Bad Φ br) := by
  refine ⟨logicalFaultsDist (Bad := Bad) Φ br, funext fun b => ?_⟩
  unfold logFlip
  split_ifs with hm
  · rfl
  · have hinv := invariantBy hok n le_rfl b
    have hL : logL Bad Φ br n b = vDec V (br.st n b) := by
      rw [logL, logical_of_notMem Bad (by rw [cons_lastLink_meas op b]; exact hm), ← br.st_eq]
    rw [logFrame_congr (o := logicalFaultsDist (Bad := Bad) Φ br)
      (o' := logicalFaultsBy Bad Φ br) rfl,
      Pi.add_apply, hok.meas b hm, ← hL]
    set x := logL Bad Φ br n b
    set y := P.logFrame op ((wiring op).badBy Bad Φ) (logicalFaultsBy Bad Φ br) n b
    set z := P.compAct op n (tauBy Bad Φ br) b
    have h1 : y + (x + z) ∈ V := by
      have : y + (x + z) = x + y + z := by abel
      rw [this]
      exact hinv
    rw [form_eq_of_add_mem P.measOp_mem h1, map_add, LinearMap.add_apply]
    rfl

/-- **Theorem 14.2** (Gottesman, p. 253) for multi-block circuits **without determinism**: if
every exRec contains at most `t` faults of the fault path, the outcome flips are the shift of the
ideal outcomes by a tuple of logical frames of the target stabilizer space. -/
theorem exists_flip_eq_idealShift {Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)} {br : P.Branches op}
    (hb : br.Confined Φ) (hgood : ∀ j, ((wiring op).faultsIn Φ j fun _ => false).card ≤ t) :
    ∃ τ : Fin m → Symp ι F2, (∀ b, τ b ∈ P.prepTarget) ∧ br.flip = P.idealShift op τ := by
  obtain ⟨o, ho⟩ := exists_logFlip_eq_add (goodCorrect_count hb)
  refine ⟨tauBy (Wiring.countBad t) Φ br, tauBy_mem (goodCorrect_count hb), ?_⟩
  have hbad : (wiring op).badBy (Wiring.countBad t) Φ = ∅ :=
    (wiring op).bad_eq_empty_of_faultsIn hgood
  rw [hbad, logFlip_empty] at ho
  rw [← sub_eq_zero, f2_sub]
  exact ho.symm

end Lemma145

/-! ### The noisy circuits with outcome distributions -/

section Circuits

variable (D : (Fin m → F2) → ℝ) (hD : P.IsIdealDist op D)

/-- **The noisy fault-tolerant simulation `FT(C)` with outcome distributions** (Definition 10.6):
a realization confined to the fault path `Φ` is a branch of `FT(C)` confined to `Φ`, and its
outcome distribution is the ideal distribution `D` shifted by the outcome flips of the branch.
A realization without faults has the ideal distribution by Theorem 14.2. -/
noncomputable def ftCircuitDist : NoisyCircuit (Sites op Le Lp Lm Lg₁ Lg₂) (Fin m → F2) where
  Real Φ := {br : P.Branches op // br.Confined Φ}
  out br := shiftDist D br.val.flip
  ideal := D
  isProbDist_out _ := isProbDist_shiftDist hD.isProbDist _
  isProbDist_ideal := hD.isProbDist
  out_empty br := by
    obtain ⟨τ, hτ, h⟩ := exists_flip_eq_idealShift br.property fun j => by simp [Wiring.faultsIn]
    funext x
    change D (x + br.val.flip) = D x
    rw [h, hD.shift_eq τ hτ]

/-- **The noisy logical circuit `C` with outcome distributions**: a realization confined to `B` is
a choice of logical faults at the locations of `B`, and its outcome distribution is `D` shifted
by the logical outcome flips. -/
def logCircuitDist : NoisyCircuit (MBLoc m n) (Fin m → F2) where
  Real _ := LogicalFaults V op
  out {B} o := shiftDist D (P.logFlip op B o)
  ideal := D
  isProbDist_out _ := isProbDist_shiftDist hD.isProbDist _
  isProbDist_ideal := hD.isProbDist
  out_empty o := by
    change shiftDist D (P.logFlip op ∅ o) = D
    rw [logFlip_empty, shiftDist_zero]

/-- **Theorem 14.2 for outcome distributions**: a realization of `FT(C)` whose exRecs all contain
at most `t` faults has the ideal outcome distribution. -/
theorem ftCircuitDist_out_eq_of_good {Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)}
    (r : (P.ftCircuitDist op D hD).Real Φ)
    (hgood : ∀ j, ((wiring op).faultsIn Φ j fun _ => false).card ≤ t) :
    (P.ftCircuitDist op D hD).out r = D := by
  obtain ⟨τ, hτ, h⟩ := exists_flip_eq_idealShift r.property hgood
  funext x
  change D (x + r.val.flip) = D x
  rw [h, hD.shift_eq τ hτ]

/-- For a deterministic circuit and the point distribution at `0`, the outcome distribution of a
realization of `FT(C)` is the point distribution at its flips, the outcome of
`MBProtocol.ftCircuit`. -/
theorem ftCircuitDist_pointDistOn_out (hdet : P.IsDeterministic op)
    {Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)}
    (r : (P.ftCircuitDist op (pointDistOn 0) ((P.isIdealDist_pointDistOn_iff op 0).mpr hdet)).Real
      Φ) :
    (P.ftCircuitDist op (pointDistOn 0) ((P.isIdealDist_pointDistOn_iff op 0).mpr hdet)).out r =
      pointDistOn r.val.flip := by
  funext x
  change pointDistOn 0 (x + r.val.flip) = pointDistOn r.val.flip x
  unfold pointDistOn
  have : x + r.val.flip = 0 ↔ x = r.val.flip := by
    rw [← sub_eq_zero (a := x), f2_sub]
  simp only [this]

/-- **Level reduction for outcome distributions, for any criterion of badness** (Gottesman,
Lemma 14.5 and Theorem 14.6): if the exRecs that Procedure 14.1 with the criterion `Bad` does not
mark bad are correct, and the bad locations of every fault path have pairwise disjoint witnesses
in the family `fam` inside the fault path, the noisy `FT(C)` is simulated by the noisy `C`, for
the full outcome distributions. -/
noncomputable def levelReductionDistOf
    (Bad : MBLoc m n → (Link op → Bool) → Finset (Sites op Le Lp Lm Lg₁ Lg₂) → Prop)
    [∀ j c S, Decidable (Bad j c S)]
    (hok : ∀ (Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)) (br : P.Branches op), br.Confined Φ →
      GoodCorrect Bad Φ br)
    (fam : MBLoc m n → Finset (Finset (Sites op Le Lp Lm Lg₁ Lg₂)))
    (hwit : ∀ Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂), ∃ g : MBLoc m n → Finset (Sites op Le Lp Lm
      Lg₁ Lg₂), (∀ j ∈ (wiring op).badBy Bad Φ, g j ∈ fam j ∧ g j ⊆ Φ) ∧
      ∀ j ∈ (wiring op).badBy Bad Φ, ∀ j' ∈ (wiring op).badBy Bad Φ, j ≠ j' →
        Disjoint (g j) (g j')) :
    LevelReduction (P.ftCircuitDist op D hD) (P.logCircuitDist op D hD) where
  bad := (wiring op).badBy Bad
  malignant := fam
  sim r := by
    obtain ⟨o, ho⟩ := exists_logFlip_eq_add (hok _ _ r.property)
    refine ⟨o, funext fun x => ?_⟩
    change D (x + P.logFlip op _ o) = D (x + r.val.flip)
    rw [ho, ← add_assoc, hD.shift_eq _ (tauBy_mem (hok _ _ r.property))]
  exists_disjoint_witness := hwit

/-- Disjoint witnesses from a family containing a subset of every set of faults that satisfies
the criterion (`DagExRec.Wiring.exists_disjoint_witnessBy`, with the witnesses in the fault
path). -/
theorem exists_disjoint_witness_of_family
    {Bad : MBLoc m n → (Link op → Bool) → Finset (Sites op Le Lp Lm Lg₁ Lg₂) → Prop}
    [∀ j c S, Decidable (Bad j c S)] {fam : MBLoc m n → Finset (Finset (Sites op Le Lp Lm Lg₁ Lg₂))}
    (hfam : ∀ j c S, Bad j c S → ∃ U ∈ fam j, U ⊆ S) (Φ : Finset (Sites op Le Lp Lm Lg₁ Lg₂)) :
    ∃ g : MBLoc m n → Finset (Sites op Le Lp Lm Lg₁ Lg₂),
      (∀ j ∈ (wiring op).badBy Bad Φ, g j ∈ fam j ∧ g j ⊆ Φ) ∧
      ∀ j ∈ (wiring op).badBy Bad Φ, ∀ j' ∈ (wiring op).badBy Bad Φ, j ≠ j' →
        Disjoint (g j) (g j') := by
  obtain ⟨g, hg, hd⟩ := (wiring op).exists_disjoint_witnessBy hfam Φ
  exact ⟨g, fun j hj => ⟨(hg j hj).1, (hg j hj).2.trans ((wiring op).faultsIn_subset _ _ _)⟩, hd⟩

variable [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg₁ g)] [∀ g, Fintype (Lg₂ g)]

/-- **Level reduction for outcome distributions** (Gottesman, Lemma 14.5 and Theorem 14.6, with
the malignant sets of the location `j` all sets of `t + 1` locations of its exRec), for every
multi-block circuit, deterministic or not. -/
noncomputable def levelReductionDist :
    LevelReduction (P.ftCircuitDist op D hD) (P.logCircuitDist op D hD) :=
  P.levelReductionDistOf op D hD (Wiring.countBad t) (fun _ _ hb => goodCorrect_count hb)
    (fun j => ((wiring op).exRec j fun _ => false).powersetCard (t + 1))
    (wiring op).exists_disjoint_witness_full

variable [DecidableEq Le] [DecidableEq Lp] [DecidableEq Lm] [∀ g, DecidableEq (Lg₁ g)]
  [∀ g, DecidableEq (Lg₂ g)]

/-- **Theorem 14.6 for outcome distributions** (eq. (14.42) with the malignant sets of `t + 1`
locations): noise `ν` on `FT(C)` is simulated by noise on `C` with the same outcome distribution
and rate `∑_{S ⊆ exRec j, #S = t + 1} ∏_{l ∈ S} p_l` at the location `j`. -/
theorem reduce_rate_dist {I : Type*} [Fintype I] (ν : AdvNoise (P.ftCircuitDist op D hD) I)
    (j : MBLoc m n) :
    ((P.levelReductionDist op D hD).reduce ν).out = ν.out ∧
      ((P.levelReductionDist op D hD).reduce ν).rate j =
        ∑ S ∈ ((wiring op).exRec (Le := Le) (Lg := locTy op Lp Lm Lg₁ Lg₂) j
          fun _ => false).powersetCard (t + 1), ∏ l ∈ S, ν.rate l :=
  ⟨(P.levelReductionDist op D hD).reduce_out ν, rfl⟩

/-- **Level reduction with uniform rates for outcome distributions** (eq. (14.49)). -/
theorem levelReduces_dist (I : Type*) [Fintype I] {A : ℕ} (hA : ExRecSizeLE Le Lp Lm Lg₁ Lg₂ A)
    {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (P.ftCircuitDist op D hD) (P.logCircuitDist op D hD) q
      (A.choose (t + 1) * q ^ (t + 1)) :=
  (P.levelReductionDist op D hD).levelReduces_choose
    (fun j => (wiring op).exRec j fun _ => false) (fun _ => subset_rfl)
    (fun j => card_exRec_le op hA j _) hq

/-- **One level of fault tolerance for the full outcome distribution** (Gottesman,
Section 14.6.2, eqs. (14.49) and (14.59) for one level): under adversarial local stochastic noise
of rate at most `q` on `FT(C)`, the outcome distribution of the `m` measured bits is within
statistical distance `(2 m + n) * A.choose (t + 1) * q ^ (t + 1)` of the ideal distribution `D`,
for every circuit of one- and two-block gates, deterministic or not. -/
theorem statDist_out_le_dist {I : Type*} [Fintype I] {A : ℕ}
    (hA : ExRecSizeLE Le Lp Lm Lg₁ Lg₂ A) {q : ℝ} (hq : 0 ≤ q)
    (ν : AdvNoise (P.ftCircuitDist op D hD) I) (hν : ∀ l, ν.rate l ≤ q) :
    totalVariationDistance ν.out D ≤ (2 * m + n) * (A.choose (t + 1) * q ^ (t + 1)) := by
  obtain ⟨ν', hout, hrate⟩ := P.levelReduces_dist op D hD I hA hq ν hν
  rw [← hout]
  have h := ν'.totalVariationDistance_out_ideal_le_card_mul hrate
  rw [MBLoc.card_eq] at h
  exact_mod_cast h

/-- **One level of fault tolerance for the full outcome distribution, in threshold form**
(eqs. (14.49), (14.50)): with `c = A.choose (t + 1)` and `p_th = c ^ (-1 / t)`, the outcome
distribution of `FT(C)` under noise of rate `p` is within `(2 m + n) * p_th * (p / p_th) ^ (t + 1)`
of the ideal one. -/
theorem statDist_out_le_dist_thresholdRate {I : Type*} [Fintype I] {A : ℕ}
    (hA : ExRecSizeLE Le Lp Lm Lg₁ Lg₂ A) (ht : t ≠ 0) (hAt : t + 1 ≤ A) {p : ℝ} (hp : 0 ≤ p)
    (ν : AdvNoise (P.ftCircuitDist op D hD) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out D ≤ (2 * m + n) * (thresholdRate (A.choose (t + 1)) t *
      (p / thresholdRate (A.choose (t + 1)) t) ^ (t + 1)) := by
  have hc : (0 : ℝ) < A.choose (t + 1) := by exact_mod_cast Nat.choose_pos hAt
  have h := P.statDist_out_le_dist op D hD hA hp ν hν
  have hform := mul_pow_sum_eq_thresholdRate hc ht p 1
  simp only [range_one, sum_singleton, pow_zero, pow_one] at hform
  rwa [show (A.choose (t + 1) : ℝ) * p ^ (t + 1) = p * ((A.choose (t + 1) : ℝ) * p ^ t) by ring,
    hform] at h

end Circuits

end MBProtocol

/-! ### Protocols preparing arbitrary logical stabilizer states -/

section IdealOn

variable {ι : Type} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {t : ℕ}

/-- **The ideal multi-block protocol preparing the logical stabilizer state `T`**: `idealMBProtocol`
whose preparation gadget prepares the logical state with stabilizer space `T` (`V ≤ T ≤ N(V)`),
followed by a Pauli error. For instance `T = V ⊔ span {X̄}` prepares the logical `|+⟩`, whose
measurement in the `Z̄` basis has a uniformly random outcome. -/
noncomputable def idealMBProtocolOn (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    (T : Submodule F2 (Symp ι F2)) (hVT : V ≤ T) (hT : T ≤ Symp.dual V) {G₁ G₂ : Type}
    (act : G₁ → (Symp ι F2 →+ Symp ι F2)) (hact : ∀ g, IsFrameAction V (act g))
    (act₂ : G₂ → (Symp ι F2 × Symp ι F2 →+ Symp ι F2 × Symp ι F2))
    (hact₂ : ∀ g, IsPairFrameAction V (act₂ g)) {P : Symp ι F2} (hP : P ∈ Symp.dual V) :
    MBProtocol ι V t G₁ G₂ ι ι (Fin (2 * t + 1)) (fun _ => ι) (fun _ => ι ⊕ ι) :=
  { idealMBProtocol hV hd act hact act₂ hact₂ hP with
    prepTarget := T
    hat_le_prepTarget := hVT
    prepTarget_le_dual := hT
    prep_pcp := PrepGadget.idealWithError_isPCP T t }

theorem idealMBProtocolOn_prepTarget (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    (T : Submodule F2 (Symp ι F2)) (hVT : V ≤ T) (hT : T ≤ Symp.dual V) {G₁ G₂ : Type}
    (act : G₁ → (Symp ι F2 →+ Symp ι F2)) (hact : ∀ g, IsFrameAction V (act g))
    (act₂ : G₂ → (Symp ι F2 × Symp ι F2 →+ Symp ι F2 × Symp ι F2))
    (hact₂ : ∀ g, IsPairFrameAction V (act₂ g)) {P : Symp ι F2} (hP : P ∈ Symp.dual V) :
    (idealMBProtocolOn hV hd T hVT hT act hact act₂ hact₂ hP).prepTarget = T :=
  rfl

/-- **One level of fault tolerance for every stabilizer code, every prepared logical stabilizer
state and every circuit**, for the full outcome distribution: under adversarial local stochastic
noise of rate `q`, the outcome distribution of `FT(C)` is within
`(2 m + n) * A.choose (t + 1) * q ^ (t + 1)` of the ideal distribution `D` (any ideal outcome
distribution, for instance `uniformDist`), `A = max (6 |ι|) (|ι| + 2 t + 1)`. No determinism is
assumed: preparing `|+⟩` and measuring `Z̄` is covered. -/
theorem idealMBProtocolOn_statDist_out_le [DecidableEq ι] (hV : V ≤ Symp.dual V)
    (hd : DistGE V (2 * t + 1)) (T : Submodule F2 (Symp ι F2)) (hVT : V ≤ T)
    (hT : T ≤ Symp.dual V) {G₁ G₂ : Type} (act : G₁ → (Symp ι F2 →+ Symp ι F2))
    (hact : ∀ g, IsFrameAction V (act g))
    (act₂ : G₂ → (Symp ι F2 × Symp ι F2 →+ Symp ι F2 × Symp ι F2))
    (hact₂ : ∀ g, IsPairFrameAction V (act₂ g)) {P : Symp ι F2} (hP : P ∈ Symp.dual V)
    {m n : ℕ} (op : Fin n → MBGate m G₁ G₂) (D : (Fin m → F2) → ℝ)
    (hD : (idealMBProtocolOn hV hd T hVT hT act hact act₂ hact₂ hP).IsIdealDist op D)
    {I : Type*} [Fintype I] {q : ℝ} (hq : 0 ≤ q)
    (ν : AdvNoise ((idealMBProtocolOn hV hd T hVT hT act hact act₂ hact₂ hP).ftCircuitDist op D
      hD) I)
    (hν : ∀ l, ν.rate l ≤ q) :
    totalVariationDistance ν.out D ≤ (2 * m + n) *
      ((max (6 * Fintype.card ι) (Fintype.card ι + (2 * t + 1))).choose (t + 1) *
        q ^ (t + 1)) :=
  (idealMBProtocolOn hV hd T hVT hT act hact act₂ hact₂ hP).statDist_out_le_dist op D hD
    (exRecSizeLE_idealMBProtocol t) hq ν hν

end IdealOn

end PauliFrame

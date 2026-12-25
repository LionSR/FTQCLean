/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadgets

/-!
# Fault-tolerance properties of gadgets in the Pauli-frame model

Gottesman states the fault-tolerance properties of gadgets (Definitions 10.10–10.18) as
equations between CP maps built from noisy gadgets, `r`-filters and the ideal decoder. By
Theorem 10.1 and Corollary 10.2 these equations are linear in the faulty operators, so it is
enough to check them when every fault and every input error is a Pauli operator. This file
sets up that reduced setting, the *Pauli-frame model*, for an arbitrary stabilizer code, and
states the properties of preparation, measurement and error-correction gadgets in it.

## The fault model

A code block on the qubits `ι` is described by the symplectic stabilizer space
`V = S.hat ⊆ Symp ι F2` of a stabilizer code `S`. A state of the block in one branch of a noisy
circuit is an ideal encoded state acted on by a Pauli error, recorded by its symplectic vector
`e : Symp ι F2` (the *Pauli frame*; phases are irrelevant for all properties below). Faults are
Pauli operators placed at the locations of a fault path; a branch with `s` faults has nontrivial
Pauli operators at `s` locations. Classical outcomes are recorded relative to the outcomes of
the ideal circuit on the same branch, so a fault or an error shows up as a flip of the recorded
bits. Classical processing is perfect.

In this model:

* the state `e` passes the `r`-filter (Definition 10.7) when `e` is a Pauli of weight at most `r`
  times an element of the normalizer `N(S)`: `PauliFrame.PassesFilter V r e`;
* the ideal decoder (Definition 10.8) returns the logical frame `l ∈ N(S)` when
  `e = f + l` modulo `V` with `wt f ≤ t`; this decomposition is written
  `PauliFrame.Decodes V r e l` (at most `r` errors away from the logical frame `l`), and the
  logical frame is unique modulo `V` when the distance is at least `2 t + 1`
  (`PauliFrame.Decodes.add_mem_of_decodes`).

`PauliFrame.passesFilter_toMatrix_mulVec_mem_errorSpace` shows that the frame filter is the
Hilbert-space `r`-filter `S.errorSpace r` on Pauli branches, and
`PauliFrame.isPrep_of_decodes` shows that a frame preparation satisfying PPP and PCP is a
Hilbert-space preparation gadget in the sense of `Gadget.IsPrep`, with an ideal-decoder output
equal to the target logical state on every syndrome branch.

## Main definitions

* `PauliFrame.DistGE`, `PauliFrame.Decodes`, `PauliFrame.PassesFilter`: distance, decoding and
  filters in the Pauli-frame model.
* `Gadget.IsPrep`: the Hilbert-space preparation properties PPP and PCP (Definitions 10.13 and
  10.14) for one branch of a preparation gadget, in the style of `Gadget.IsEC`.
* `PauliFrame.PrepGadget` with `IsPPP` and `IsPCP` (Definitions 10.12–10.14).
* `PauliFrame.MeasGadget` with `IsMCP` (Definitions 10.12 and 10.15).
* `PauliFrame.NDMeasGadget` with `IsNDMCP` and `IsMPP` (non-destructive measurement, eqs.
  (12.30) and (12.31)).
* `PauliFrame.ECGadget` with `IsECRP`, `IsECCP` and `IsFTEC` (Definitions 10.16–10.18).
* `PauliFrame.PrepGadget.idealWithError`: an ideal preparation followed by an arbitrary Pauli
  error, which satisfies PPP and PCP for every target.
* `PauliFrame.syn`, `PauliFrame.IsSympDecoder`, `PauliFrame.minWeightSympDecoder`: syndromes and
  bounded syndrome decoders of stabilizer codes.

## Main statements

* `PauliFrame.Decodes.add_mem_of_decodes`: uniqueness of the decoded logical frame.
* `PauliFrame.Decodes.sharpen`: a state that passes an `s`-filter and decodes to `l` within the
  correction radius is `s` errors away from `l`.
* `PauliFrame.PrepGadget.decodes_of_isPPP_of_isPCP`, `PauliFrame.ECGadget.IsFTEC.decodes`:
  PPP + PCP and ECRP + ECCP combine to an exact error count.
* `PauliFrame.passesFilter_toMatrix_mulVec_mem_errorSpace`, `PauliFrame.isPrep_of_decodes`:
  the bridge to the Hilbert-space filters and ideal decoder of `FTQCLean.FT.Gadgets`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 10.2 (Definitions 10.7, 10.8, 10.12–10.18, Theorem 10.1,
Corollary 10.2) and Section 12.3.2 (eqs. (12.30), (12.31)).
-/

open Finset Matrix

namespace PauliFrame

/-! ### Arithmetic in characteristic two -/

section CharTwo

variable {α : Type*} [AddCommGroup α] [Module F2 α]

/-- Every element of an `F2`-module is its own negative's double: `v + v = 0`. -/
theorem f2_add_self (v : α) : v + v = 0 := by
  rw [← two_smul F2 v, show (2 : F2) = 0 from rfl, zero_smul]

theorem f2_add_self_left (v w : α) : v + (v + w) = w := by
  rw [← add_assoc, f2_add_self, zero_add]

theorem f2_neg (v : α) : -v = v := by
  rw [← neg_one_smul F2 v, show (-1 : F2) = 1 from rfl, one_smul]

theorem f2_sub (v w : α) : v - w = v + w := by
  rw [sub_eq_add_neg, f2_neg]

end CharTwo

theorem f2_zsmul {α : Type*} [AddCommGroup α] [Module F2 α] (n : ℤ) (v : α) :
    n • v = (n : F2) • v := by
  rw [Int.cast_smul_eq_zsmul]

theorem f2_nsmul {α : Type*} [AddCommGroup α] [Module F2 α] (n : ℕ) (v : α) :
    n • v = (n : F2) • v := by
  rw [Nat.cast_smul_eq_nsmul]

theorem f2_two : (2 : F2) = 0 := rfl
theorem f2_three : (3 : F2) = 1 := rfl
theorem f2_four : (4 : F2) = 0 := rfl
theorem f2_five : (5 : F2) = 1 := rfl
theorem f2_six : (6 : F2) = 0 := rfl
theorem f2_seven : (7 : F2) = 1 := rfl
theorem f2_eight : (8 : F2) = 0 := rfl

/-- Normalize sums in an `F2`-module: `abel_nf` collects the multiplicity of every summand and
the multiplicities are then reduced modulo two. -/
macro "f2_abel" : tactic =>
  `(tactic| ((try simp only [f2_sub, f2_neg]); abel_nf at ⊢;
             (try simp only [f2_zsmul, f2_nsmul, Int.cast_ofNat, Nat.cast_ofNat, f2_two,
               f2_three, f2_four, f2_five, f2_six, f2_seven, f2_eight, zero_smul, one_smul,
               add_zero, zero_add]); done))

variable {ι : Type*} [Fintype ι]

/-! ### Weights -/

section Weight

/-- A symplectic vector vanishing outside a finite set `U` has weight at most `#U`. -/
theorem weight_le_card_of_forall {v : Symp ι F2} (U : Finset ι)
    (h : ∀ i ∉ U, v (Sum.inl i) = 0 ∧ v (Sum.inr i) = 0) : Symp.weight v ≤ U.card := by
  refine Finset.card_le_card fun i hi => ?_
  by_contra hU
  exact (Symp.notMem_support.2 (h i hU)) hi

/-- The weight of a symplectic vector `mk a b` is at most `#U` when `a` and `b` vanish outside
`U`. -/
theorem weight_mk_le_card {a b : ι → F2} (U : Finset ι) (h : ∀ i ∉ U, a i = 0 ∧ b i = 0) :
    Symp.weight (Symp.mk a b) ≤ U.card :=
  weight_le_card_of_forall U fun i hi => h i hi

/-- A site outside the support of `v` carries neither an `x` nor a `z` component. -/
theorem x_z_eq_zero_of_notMem {v : Symp ι F2} {i : ι} (h : i ∉ Symp.support v) :
    Symp.x v i = 0 ∧ Symp.z v i = 0 :=
  Symp.notMem_support.1 h

end Weight

/-! ### Distance, decoding and filters -/

section Filters

variable (V : Submodule F2 (Symp ι F2))

/-- The stabilizer space `V` has distance at least `d`: every element of its dual (the
normalizer) of weight less than `d` lies in `V` (Gottesman, Theorem 3.4, in symplectic form). -/
def DistGE (d : ℕ) : Prop :=
  ∀ v ∈ Symp.dual V, Symp.weight v < d → v ∈ V

/-- The frame `e` is at most `r` errors away from the logical frame `l`: `e = f + l` modulo the
stabilizer space `V`, with `wt f ≤ r`. When `l` lies in the normalizer and `r` is within the
correction radius, the ideal decoder (Gottesman, Definition 10.8) applied to the state with
frame `e` returns the logical state acted on by `l`. -/
def Decodes (r : ℕ) (e l : Symp ι F2) : Prop :=
  ∃ f : Symp ι F2, Symp.weight f ≤ r ∧ e + f + l ∈ V

/-- The frame `e` passes the `r`-filter (Gottesman, Definition 10.7): it is a Pauli error of
weight at most `r` times an element of the normalizer `N(S) = dual V`. -/
def PassesFilter (r : ℕ) (e : Symp ι F2) : Prop :=
  ∃ f : Symp ι F2, Symp.weight f ≤ r ∧ e + f ∈ Symp.dual V

variable {V}

theorem _root_.StabCode.distGE_iff_frame {S : StabCode ι} {d : ℕ} :
    S.DistGE d ↔ DistGE S.hat d :=
  StabCode.distGE_iff_symp

theorem DistGE.anti {d d' : ℕ} (h : DistGE V d) (hd : d' ≤ d) : DistGE V d' :=
  fun v hv hw => h v hv (lt_of_lt_of_le hw hd)

theorem Decodes.mono {r r' : ℕ} {e l : Symp ι F2} (h : Decodes V r e l) (hr : r ≤ r') :
    Decodes V r' e l := by
  obtain ⟨f, hf, hm⟩ := h
  exact ⟨f, hf.trans hr, hm⟩

/-- A further Pauli error of weight at most `w` adds at most `w` errors. -/
theorem Decodes.add_weight {r w : ℕ} {e l g : Symp ι F2} (h : Decodes V r e l)
    (hg : Symp.weight g ≤ w) : Decodes V (r + w) (e + g) l := by
  obtain ⟨f, hf, hm⟩ := h
  refine ⟨f + g, (Symp.weight_add_le f g).trans (Nat.add_le_add hf hg), ?_⟩
  have : e + g + (f + g) + l = e + f + l := by f2_abel
  rw [this]
  exact hm

/-- Stabilizer elements do not change the decoded state. -/
theorem Decodes.add_mem {r : ℕ} {e l v : Symp ι F2} (h : Decodes V r e l) (hv : v ∈ V) :
    Decodes V r (e + v) l := by
  obtain ⟨f, hf, hm⟩ := h
  refine ⟨f, hf, ?_⟩
  have : e + v + f + l = (e + f + l) + v := by f2_abel
  rw [this]
  exact V.add_mem hm hv

/-- The logical frame is only defined modulo `V`. -/
theorem Decodes.congr_logical {r : ℕ} {e l l' : Symp ι F2} (h : Decodes V r e l)
    (hl : l + l' ∈ V) : Decodes V r e l' := by
  obtain ⟨f, hf, hm⟩ := h
  refine ⟨f, hf, ?_⟩
  have : e + f + l' = (e + f + l) + (l + l') := by f2_abel
  rw [this]
  exact V.add_mem hm hl

theorem decodes_zero_iff {e l : Symp ι F2} : Decodes V 0 e l ↔ e + l ∈ V := by
  constructor
  · rintro ⟨f, hf, hm⟩
    rwa [Symp.weight_eq_zero.1 (Nat.le_zero.1 hf), add_zero] at hm
  · intro h
    exact ⟨0, by simp, by rwa [add_zero]⟩

/-- Every frame decodes to itself with no errors. -/
theorem decodes_self (e : Symp ι F2) : Decodes V 0 e e :=
  decodes_zero_iff.2 (by rw [f2_add_self]; exact V.zero_mem)

/-- A Pauli error of weight at most `r` on the ideal state decodes to the trivial frame. -/
theorem decodes_of_weight_le {r : ℕ} {e : Symp ι F2} (he : Symp.weight e ≤ r) :
    Decodes V r e 0 :=
  ⟨e, he, by rw [f2_add_self, add_zero]; exact V.zero_mem⟩

/-- A frame that decodes to a logical frame in the normalizer passes the filter. -/
theorem Decodes.passesFilter (hV : V ≤ Symp.dual V) {r : ℕ} {e l : Symp ι F2}
    (h : Decodes V r e l) (hl : l ∈ Symp.dual V) : PassesFilter V r e := by
  obtain ⟨f, hf, hm⟩ := h
  refine ⟨f, hf, ?_⟩
  have : e + f = (e + f + l) + l := by f2_abel
  rw [this]
  exact (Symp.dual V).add_mem (hV hm) hl

/-- A frame that passes the `r`-filter decodes, with `r` errors, to some logical frame in the
normalizer. -/
theorem PassesFilter.exists_decodes {r : ℕ} {e : Symp ι F2} (h : PassesFilter V r e) :
    ∃ l ∈ Symp.dual V, Decodes V r e l := by
  obtain ⟨f, hf, hm⟩ := h
  exact ⟨e + f, hm, f, hf, by rw [f2_add_self]; exact V.zero_mem⟩

theorem PassesFilter.mono {r r' : ℕ} {e : Symp ι F2} (h : PassesFilter V r e) (hr : r ≤ r') :
    PassesFilter V r' e := by
  obtain ⟨f, hf, hm⟩ := h
  exact ⟨f, hf.trans hr, hm⟩

theorem PassesFilter.add_weight {r w : ℕ} {e g : Symp ι F2} (h : PassesFilter V r e)
    (hg : Symp.weight g ≤ w) : PassesFilter V (r + w) (e + g) := by
  obtain ⟨f, hf, hm⟩ := h
  refine ⟨f + g, (Symp.weight_add_le f g).trans (Nat.add_le_add hf hg), ?_⟩
  have : e + g + (f + g) = e + f := by f2_abel
  rw [this]
  exact hm

theorem PassesFilter.add_mem_dual {r : ℕ} {e n : Symp ι F2} (h : PassesFilter V r e)
    (hn : n ∈ Symp.dual V) : PassesFilter V r (e + n) := by
  obtain ⟨f, hf, hm⟩ := h
  refine ⟨f, hf, ?_⟩
  have : e + n + f = (e + f) + n := by f2_abel
  rw [this]
  exact (Symp.dual V).add_mem hm hn

/-- **Uniqueness of the decoded logical frame.** Two decompositions of the same frame with at
most `r₁` and `r₂` errors, `r₁ + r₂` below the distance, have logical frames that agree modulo
the stabilizer. This is why the ideal decoder recovers the logical state from every state that
passes a `t`-filter on a code of distance `2 t + 1`. -/
theorem Decodes.add_mem_of_decodes (hV : V ≤ Symp.dual V) {d r₁ r₂ : ℕ} (hd : DistGE V d)
    {e l₁ l₂ : Symp ι F2} (h₁ : Decodes V r₁ e l₁) (h₂ : Decodes V r₂ e l₂)
    (hl₁ : l₁ ∈ Symp.dual V) (hl₂ : l₂ ∈ Symp.dual V) (hr : r₁ + r₂ < d) : l₁ + l₂ ∈ V := by
  obtain ⟨f₁, hf₁, hm₁⟩ := h₁
  obtain ⟨f₂, hf₂, hm₂⟩ := h₂
  have hsum : f₁ + f₂ + (l₁ + l₂) ∈ V := by
    have : f₁ + f₂ + (l₁ + l₂) = (e + f₁ + l₁) + (e + f₂ + l₂) := by f2_abel
    rw [this]
    exact V.add_mem hm₁ hm₂
  have hdual : f₁ + f₂ ∈ Symp.dual V := by
    have : f₁ + f₂ = (f₁ + f₂ + (l₁ + l₂)) + (l₁ + l₂) := by f2_abel
    rw [this]
    exact (Symp.dual V).add_mem (hV hsum) ((Symp.dual V).add_mem hl₁ hl₂)
  have hf : f₁ + f₂ ∈ V :=
    hd _ hdual (lt_of_le_of_lt ((Symp.weight_add_le _ _).trans (Nat.add_le_add hf₁ hf₂)) hr)
  have : l₁ + l₂ = (f₁ + f₂ + (l₁ + l₂)) + (f₁ + f₂) := by f2_abel
  rw [this]
  exact V.add_mem hsum hf

/-- Logical frames that agree modulo `V` give the same commutation bit with every element of
the normalizer. -/
theorem form_eq_of_add_mem {l l' P : Symp ι F2} (hP : P ∈ Symp.dual V) (h : l + l' ∈ V) :
    Symp.form l P = Symp.form l' P := by
  have h1 : Symp.form (l + l') P = 0 := hP _ h
  rw [map_add, LinearMap.add_apply] at h1
  rw [← sub_eq_zero, f2_sub]
  exact h1

/-- A frame that decodes to `l` passes a filter only through `l`: combined with an `s`-filter
bound, a decomposition within the correction radius `t` sharpens to `s` errors. -/
theorem Decodes.sharpen (hV : V ≤ Symp.dual V) {t s : ℕ} (hd : DistGE V (2 * t + 1))
    {e l : Symp ι F2} (h : Decodes V t e l) (hl : l ∈ Symp.dual V) (hs : s ≤ t)
    (hf : PassesFilter V s e) : Decodes V s e l := by
  obtain ⟨l', hl', h'⟩ := hf.exists_decodes
  have hll' := Decodes.add_mem_of_decodes hV hd h' h hl' hl (by omega)
  exact h'.congr_logical hll'

end Filters

/-! ### Stabilizer codes -/

section StabCode

variable {S : StabCode ι}

theorem hat_le_dual_hat (S : StabCode ι) : S.hat ≤ Symp.dual S.hat :=
  S.hat_le_dual

/-- A Pauli error that passes the frame `r`-filter maps the code space into the Hilbert-space
`r`-filter `S.errorSpace r` (Gottesman, Definition 10.7). -/
theorem passesFilter_toMatrix_mulVec_mem_errorSpace [DecidableEq ι] {r : ℕ} {P : Pauli ι}
    (h : PassesFilter S.hat r P.toSymp) {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace) :
    Pauli.toMatrix P *ᵥ ψ ∈ S.errorSpace r := by
  obtain ⟨f, hf, hm⟩ := h
  set F : Pauli ι := GenPauli.ofSymp f
  have hN : F * P ∈ S.normalizer := by
    rw [StabCode.mem_normalizer_iff_toSymp, GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp,
      add_comm]
    exact hm
  have hP : P = F⁻¹ * (F * P) := by group
  have hw : (F⁻¹).weight ≤ r := by
    rw [GenPauli.weight_def, GenPauli.toSymp_inv, Symp.weight_neg, GenPauli.toSymp_ofSymp]
    exact hf
  rw [hP, map_mul, ← Matrix.mulVec_mulVec]
  exact StabCode.toMatrix_mulVec_mem_errorSpace hw
    (StabCode.toMatrix_mulVec_mem_codeSpace hN hψ)

/-- A Pauli error that decodes to the trivial frame of a larger stabilizer `T ≥ S` acts on every
state of `T.codeSpace` as a Pauli of weight at most `r` up to a phase. -/
theorem exists_toMatrix_mulVec_eq_of_decodes [DecidableEq ι] {T : StabCode ι} {r : ℕ}
    {P : Pauli ι} (h : Decodes T.hat r P.toSymp 0) :
    ∃ (F : Pauli ι) (c : ℂ), F.weight ≤ r ∧
      ∀ ψ ∈ T.codeSpace, Pauli.toMatrix P *ᵥ ψ = c • (Pauli.toMatrix F *ᵥ ψ) := by
  obtain ⟨f, hf, hm⟩ := h
  rw [add_zero] at hm
  set F : Pauli ι := GenPauli.ofSymp f
  have hQ : (F * P).toSymp ∈ T.hat := by
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp, add_comm]
    exact hm
  obtain ⟨a, ha⟩ := StabCode.toSymp_mem_hat_iff.1 hQ
  refine ⟨F⁻¹, Complex.I ^ (-a).val, ?_, fun ψ hψ => ?_⟩
  · rw [GenPauli.weight_def, GenPauli.toSymp_inv, Symp.weight_neg, GenPauli.toSymp_ofSymp]
    exact hf
  · have hfix : Pauli.toMatrix (GenPauli.scalar a * (F * P)) *ᵥ ψ = ψ :=
      StabCode.mem_codeSpace.1 hψ _ ha
    have hP : P = F⁻¹ * (GenPauli.scalar (-a) * (GenPauli.scalar a * (F * P))) := by
      rw [← mul_assoc (GenPauli.scalar (-a)), ← GenPauli.scalar_add, neg_add_cancel,
        GenPauli.scalar_zero, one_mul]
      group
    conv_lhs => rw [hP]
    rw [map_mul, map_mul, Pauli.toMatrix_scalar, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hfix, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]

end StabCode

/-! ### Fault-tolerance properties of gadgets -/

section Gadgets

variable (V : Submodule F2 (Symp ι F2))

/-- A preparation gadget for one code block in the Pauli-frame model (Gottesman,
Definition 10.12). A branch `φ : Φ` is a fault path together with the Pauli operators at its
faulty locations; `out φ` is the Pauli frame of the prepared block relative to the ideal output
and `faults φ` is the number of faulty locations of the branch. -/
structure PrepGadget (ι Φ : Type*) [Fintype ι] where
  /-- The Pauli frame of the output block. -/
  out : Φ → Symp ι F2
  /-- The number of faulty locations. -/
  faults : Φ → ℕ

/-- A measurement gadget for one code block in the Pauli-frame model (Gottesman,
Definition 10.12). The type `R` records the randomness of the ideal measurement (for example the
ideal measured codeword of a transversal measurement); `outcome ρ e φ` is the classical output of
the gadget on the input frame `e` in branch `φ`. -/
structure MeasGadget (ι R Φ O : Type*) [Fintype ι] where
  /-- The classical output of the gadget. -/
  outcome : R → Symp ι F2 → Φ → O
  /-- The number of faulty locations. -/
  faults : Φ → ℕ

/-- A non-destructive measurement gadget: it also returns the Pauli frame of the measured
block. -/
structure NDMeasGadget (ι R Φ O : Type*) [Fintype ι] extends MeasGadget ι R Φ O where
  /-- The Pauli frame of the block after the measurement. -/
  out : R → Symp ι F2 → Φ → Symp ι F2

/-- An error-correction gadget for one code block (Gottesman, Definition 10.16). The branch
`φ : Φ` contains the faults of the gadget and the randomness of its ideal measurements; the
syndrome information is processed classically and discarded. -/
structure ECGadget (ι Φ : Type*) [Fintype ι] where
  /-- The Pauli frame of the output block as a function of the input frame. -/
  out : Symp ι F2 → Φ → Symp ι F2
  /-- The number of faulty locations. -/
  faults : Φ → ℕ

variable {V} {Φ R O : Type*}

/-- **FT Preparation Error Propagation Property** (PPP, Gottesman, Definition 10.13): with
`s ≤ t` faults the output passes the `s`-filter. -/
def PrepGadget.IsPPP (G : PrepGadget ι Φ) (V : Submodule F2 (Symp ι F2)) (t : ℕ) : Prop :=
  ∀ φ, G.faults φ ≤ t → PassesFilter V (G.faults φ) (G.out φ)

/-- **FT Preparation Correctness Property** (PCP, Gottesman, Definition 10.14): with `s ≤ t`
faults the ideal decoder returns the target state. The target is the logical stabilizer state
whose stabilizer space is `T ⊇ V`: the output decodes within the correction radius `t` to a
logical frame in `T`, which acts trivially on the target. -/
def PrepGadget.IsPCP (G : PrepGadget ι Φ) (T : Submodule F2 (Symp ι F2)) (t : ℕ) : Prop :=
  ∀ φ, G.faults φ ≤ t → Decodes T t (G.out φ) 0

/-- **FT Measurement Correctness Property** (MCP, Gottesman, Definition 10.15): when the input
is at most `r` errors away from the logical frame `l` and the gadget has `s` faults with
`r + s ≤ t`, the classical outcome is the one of the ideal measurement of the decoded state,
`ideal ρ l`. -/
def MeasGadget.IsMCP (G : MeasGadget ι R Φ O) (V : Submodule F2 (Symp ι F2)) (t : ℕ)
    (ideal : R → Symp ι F2 → O) : Prop :=
  ∀ (ρ : R) (r : ℕ) (e l : Symp ι F2) (φ : Φ), l ∈ Symp.dual V → Decodes V r e l →
    r + G.faults φ ≤ t → G.outcome ρ e φ = ideal ρ l

/-- **Non-destructive MCP** (Gottesman, eq. (12.30)): the outcome is the ideal one, and the
output block decodes to the logical frame of the input modified only by an element of the
post-measurement stabilizer `W` (the stabilizer of the measured logical operators). -/
def NDMeasGadget.IsNDMCP (G : NDMeasGadget ι R Φ O) (V W : Submodule F2 (Symp ι F2)) (t : ℕ)
    (ideal : R → Symp ι F2 → O) : Prop :=
  ∀ (ρ : R) (r : ℕ) (e l : Symp ι F2) (φ : Φ), l ∈ Symp.dual V → Decodes V r e l →
    r + G.faults φ ≤ t → G.outcome ρ e φ = ideal ρ l ∧
      ∃ l', l + l' ∈ W ∧ Decodes V (r + G.faults φ) (G.out ρ e φ) l'

/-- **Measurement Propagation Property** (MPP, Gottesman, eq. (12.31)): an input passing the
`r`-filter leaves the gadget passing the `(r + s)`-filter. -/
def NDMeasGadget.IsMPP (G : NDMeasGadget ι R Φ O) (V : Submodule F2 (Symp ι F2)) (t : ℕ) :
    Prop :=
  ∀ (ρ : R) (r : ℕ) (e : Symp ι F2) (φ : Φ), PassesFilter V r e → r + G.faults φ ≤ t →
    PassesFilter V (r + G.faults φ) (G.out ρ e φ)

/-- **FT Error Correction Recovery Property** (ECRP, Gottesman, Definition 10.17): with `s ≤ t`
faults the output passes the `s`-filter, whatever the input. -/
def ECGadget.IsECRP (G : ECGadget ι Φ) (V : Submodule F2 (Symp ι F2)) (t : ℕ) : Prop :=
  ∀ (e : Symp ι F2) (φ : Φ), G.faults φ ≤ t → PassesFilter V (G.faults φ) (G.out e φ)

/-- **FT Error Correction Correctness Property** (ECCP, Gottesman, Definition 10.18): when the
input is at most `r` errors away from the logical frame `l` and `r + s ≤ t`, the ideal decoder
returns the same logical state after the gadget: the output decodes to `l` within the
correction radius. -/
def ECGadget.IsECCP (G : ECGadget ι Φ) (V : Submodule F2 (Symp ι F2)) (t : ℕ) : Prop :=
  ∀ (r : ℕ) (e l : Symp ι F2) (φ : Φ), l ∈ Symp.dual V → Decodes V r e l →
    r + G.faults φ ≤ t → Decodes V t (G.out e φ) l

/-- A fault-tolerant error-correction gadget: ECRP and ECCP (Gottesman, Definitions 10.16–10.18;
the Hilbert-space analogue is `Gadget.IsEC`). -/
structure ECGadget.IsFTEC (G : ECGadget ι Φ) (V : Submodule F2 (Symp ι F2)) (t : ℕ) :
    Prop where
  ecrp : G.IsECRP V t
  eccp : G.IsECCP V t

/-- PPP and PCP together: with `s ≤ t` faults the output is at most `s` errors away from the
target state. -/
theorem PrepGadget.decodes_of_isPPP_of_isPCP {G : PrepGadget ι Φ} {T : Submodule F2 (Symp ι F2)}
    {t : ℕ} (hV : V ≤ Symp.dual V) (hVT : V ≤ T) (hT : T ≤ Symp.dual V)
    (hd : DistGE V (2 * t + 1)) (hP : G.IsPPP V t) (hC : G.IsPCP T t) (φ : Φ)
    (hφ : G.faults φ ≤ t) : Decodes T (G.faults φ) (G.out φ) 0 := by
  obtain ⟨f, hf, hm⟩ := hC φ hφ
  rw [add_zero] at hm
  have hT' : Decodes V t (G.out φ) (G.out φ + f) :=
    ⟨f, hf, by rw [show G.out φ + f + (G.out φ + f) = 0 by f2_abel]; exact V.zero_mem⟩
  have hs := hT'.sharpen hV hd (hT hm) hφ (hP φ hφ)
  obtain ⟨g, hg, hgm⟩ := hs
  refine ⟨g, hg, ?_⟩
  have : G.out φ + g + 0 = (G.out φ + g + (G.out φ + f)) + (G.out φ + f) := by f2_abel
  rw [this]
  exact T.add_mem (hVT hgm) hm

/-- ECRP and ECCP together: with `s` faults and `r + s ≤ t`, the output is at most `s` errors
away from the logical frame of the input. -/
theorem ECGadget.IsFTEC.decodes {G : ECGadget ι Φ} {t : ℕ} (hG : G.IsFTEC V t)
    (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1)) {r : ℕ} {e l : Symp ι F2} {φ : Φ}
    (hl : l ∈ Symp.dual V) (h : Decodes V r e l) (hrs : r + G.faults φ ≤ t) :
    Decodes V (G.faults φ) (G.out e φ) l :=
  (hG.eccp r e l φ hl h hrs).sharpen hV hd hl (by omega) (hG.ecrp e φ (by omega))

/-- The ideal preparation of a target stabilizer state followed by an arbitrary Pauli error: the
branch is the error, and its faults are the qubits it acts on. It satisfies PPP and PCP for
every target (`idealWithError_isPPP`, `idealWithError_isPCP`), so the hypotheses on ancilla
preparations in the EC and measurement theorems can be met. -/
def PrepGadget.idealWithError (ι : Type*) [Fintype ι] : PrepGadget ι (Symp ι F2) where
  out φ := φ
  faults φ := Symp.weight φ

theorem PrepGadget.idealWithError_isPPP (t : ℕ) : (PrepGadget.idealWithError ι).IsPPP V t :=
  fun φ _ => ⟨φ, le_rfl, by
    change φ + φ ∈ Symp.dual V
    rw [f2_add_self]
    exact (Symp.dual V).zero_mem⟩

theorem PrepGadget.idealWithError_isPCP (T : Submodule F2 (Symp ι F2)) (t : ℕ) :
    (PrepGadget.idealWithError ι).IsPCP T t :=
  fun _ hφ => decodes_of_weight_le hφ

/-- The ideal preparation followed by an error is at most as many errors away from the target as
it has faults. -/
theorem PrepGadget.idealWithError_decodes (T : Submodule F2 (Symp ι F2)) (φ : Symp ι F2) :
    Decodes T ((PrepGadget.idealWithError ι).faults φ) ((PrepGadget.idealWithError ι).out φ) 0 :=
  decodes_of_weight_le le_rfl

end Gadgets

end PauliFrame

/-! ### Hilbert-space preparation gadgets -/

namespace Gadget

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- **Preparation gadget properties in Hilbert space** (Gottesman, Definitions 10.12–10.14), in the
style of `Gadget.IsEC`: the output vector `ψ` of one branch of a preparation gadget with `s`
faults satisfies PPP (`ψ` lies in the `s`-filter space `S.errorSpace s`) and PCP (every syndrome
branch of the ideal decoder returns a multiple of the target logical state `v`) when `s ≤ t`. -/
structure IsPrep {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (t : ℕ)
    (v : (lam → F2) → ℂ) (ψ : (ι → F2) → ℂ) (s : ℕ) : Prop where
  /-- Preparation Error Propagation Property. -/
  ppp : s ≤ t → ψ ∈ S.errorSpace s
  /-- Preparation Correctness Property. -/
  pcp : s ≤ t → ∀ s_out : κ → F2, ∃ c : ℂ, F.decodeKraus z s_out *ᵥ ψ = c • v

/-- The ideal preparation of an encoded state satisfies `IsPrep` with no faults. -/
theorem isPrep_encoderMatrix [Finite κ] {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (v : (lam → F2) → ℂ) : IsPrep F z t v (F.encoderMatrix z *ᵥ v) 0 := by
  refine ⟨fun _ => ?_, fun _ s_out => ?_⟩
  · have hmem : F.encoderMatrix z *ᵥ v ∈ S.codeSpace :=
      F.range_encoderMatrix z ▸ LinearMap.mem_range_self (F.encoderMatrix z).mulVecLin _
    simpa using StabCode.toMatrix_mulVec_mem_errorSpace (E := 1) (r := 0) (by simp) hmem
  · obtain ⟨c, hc⟩ := exists_scalar_decodeKraus_mul_of_mem_siteErrors z hMin hd
      (Pauli.toMatrix_mem_siteErrors (P := 1) (by simp)) s_out
    refine ⟨c, ?_⟩
    rw [map_one, Matrix.mul_one] at hc
    rw [Matrix.mulVec_mulVec, hc, Matrix.smul_mulVec, Matrix.one_mulVec]

end Gadget

namespace PauliFrame

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- **Frame PPP + PCP give the Hilbert-space preparation properties.** Let `T ≥ S` be the
stabilizer of an encoded logical stabilizer state with logical vector `v`. A preparation branch
whose output is the target acted on by a Pauli `P` that is at most `s` errors away from the
trivial frame of `T` (frame PPP + PCP with `s` faults) satisfies `Gadget.IsPrep`: the output lies
in the `s`-filter space and every syndrome branch of the ideal decoder returns `v` up to a
scalar. -/
theorem isPrep_of_decodes [Finite κ] {S T : StabCode ι} (hST : S ≤ T) (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t s : ℕ}
    (hd : S.DistGE (2 * t + 1)) {v : (lam → F2) → ℂ} (hv : F.encoderMatrix z *ᵥ v ∈ T.codeSpace)
    {P : Pauli ι} (hP : Decodes T.hat s P.toSymp 0) :
    Gadget.IsPrep F z t v (Pauli.toMatrix P *ᵥ (F.encoderMatrix z *ᵥ v)) s := by
  obtain ⟨E, c, hE, hPE⟩ := exists_toMatrix_mulVec_eq_of_decodes hP
  have hvS : F.encoderMatrix z *ᵥ v ∈ S.codeSpace := StabCode.codeSpace_anti hST hv
  refine ⟨fun _ => ?_, fun hst s_out => ?_⟩
  · rw [hPE _ hv]
    exact Submodule.smul_mem _ _ (StabCode.toMatrix_mulVec_mem_errorSpace hE hvS)
  · obtain ⟨c', hc'⟩ := Gadget.exists_scalar_decodeKraus_mul_of_mem_siteErrors z hMin hd
      (Pauli.toMatrix_mem_siteErrors (hE.trans hst)) s_out
    refine ⟨c * c', ?_⟩
    rw [hPE _ hv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hc', Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]

end PauliFrame

namespace PauliFrame

/-! ### Syndromes and bounded decoders -/

section Syndrome

variable {ι κ : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)}

/-- A classical word vanishing outside `U` has Hamming weight at most `#U`. -/
theorem hammingNorm_le_card_of_forall {w : ι → F2} (U : Finset ι) (h : ∀ i ∉ U, w i = 0) :
    hammingNorm w ≤ U.card := by
  refine Finset.card_le_card fun i hi => ?_
  by_contra hU
  exact (Finset.mem_filter.1 hi).2 (h i hU)

/-- The `x` part of a symplectic vector vanishes outside its support. -/
theorem hammingNorm_x_le_weight (v : Symp ι F2) : hammingNorm (Symp.x v) ≤ Symp.weight v :=
  hammingNorm_le_card_of_forall _ fun _ hi => (x_z_eq_zero_of_notMem hi).1

/-- The `z` part of a symplectic vector vanishes outside its support. -/
theorem hammingNorm_z_le_weight (v : Symp ι F2) : hammingNorm (Symp.z v) ≤ Symp.weight v :=
  hammingNorm_le_card_of_forall _ fun _ hi => (x_z_eq_zero_of_notMem hi).2

/-- A classical word is zero off its support. -/
theorem eq_zero_of_notMem_support {w : ι → F2} {i : ι}
    (h : i ∉ Finset.univ.filter fun j => w j ≠ 0) : w i = 0 := by
  by_contra hw
  exact h (Finset.mem_filter.2 ⟨Finset.mem_univ i, hw⟩)

/-- The syndrome of the frame `e` for the stabilizer generators `M`: the commutation bits of `e`
with every generator (Gottesman, Definition 3.6 in symplectic form). -/
def syn (M : κ → Symp ι F2) (e : Symp ι F2) : κ → F2 := fun j => Symp.form e (M j)

@[simp] theorem syn_apply (M : κ → Symp ι F2) (e : Symp ι F2) (j : κ) :
    syn M e j = Symp.form e (M j) := rfl

theorem syn_add (M : κ → Symp ι F2) (e e' : Symp ι F2) : syn M (e + e') = syn M e + syn M e' := by
  funext j
  simp only [syn_apply, map_add, LinearMap.add_apply, Pi.add_apply]

@[simp] theorem syn_zero (M : κ → Symp ι F2) : syn M 0 = 0 := by
  funext j
  simp only [syn_apply, map_zero, LinearMap.zero_apply, Pi.zero_apply]

/-- Elements of the normalizer have trivial syndrome. -/
theorem syn_eq_zero_of_mem_dual {M : κ → Symp ι F2} (hM : ∀ j, M j ∈ V) {e : Symp ι F2}
    (he : e ∈ Symp.dual V) : syn M e = 0 := by
  funext j
  exact (Symp.mem_dual'.1 he) _ (hM j)

/-- The generators span `V`: a frame with trivial syndrome lies in the normalizer. -/
theorem mem_dual_of_syn_eq_zero {M : κ → Symp ι F2} (hM : Submodule.span F2 (Set.range M) = V)
    {e : Symp ι F2} (h : syn M e = 0) : e ∈ Symp.dual V := by
  rw [Symp.mem_dual', ← hM]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j, rfl⟩ := hv
    exact congrFun h j
  | zero => exact map_zero _
  | add v w _ _ hv hw => rw [map_add, hv, hw, add_zero]
  | smul c v _ hv => rw [map_smul, hv, smul_zero]

omit [Fintype ι] in
theorem generators_mem {M : κ → Symp ι F2} (hM : Submodule.span F2 (Set.range M) = V) (j : κ) :
    M j ∈ V :=
  hM ▸ Submodule.subset_span ⟨j, rfl⟩

/-- Two frames have the same syndrome exactly when they differ by an element of the normalizer
(Gottesman, Theorem 3.12, in symplectic form). -/
theorem syn_eq_syn_iff {M : κ → Symp ι F2} (hM : Submodule.span F2 (Set.range M) = V)
    {e e' : Symp ι F2} : syn M e = syn M e' ↔ e + e' ∈ Symp.dual V := by
  constructor
  · intro h
    refine mem_dual_of_syn_eq_zero hM ?_
    rw [syn_add, h, f2_add_self]
  · intro h
    have h0 := syn_eq_zero_of_mem_dual (generators_mem hM) h
    rw [syn_add] at h0
    calc syn M e = syn M e + (syn M e + syn M e') := by rw [h0, add_zero]
      _ = syn M e' := f2_add_self_left _ _

/-- A syndrome decoder for the generators `M`: it returns, for every syndrome of a frame, a
frame with that syndrome (matching), and for the syndrome of a frame of weight at most `t` a
frame of weight at most `t` (bounded). The minimum-weight decoder `minWeightSympDecoder` is
one. -/
structure IsSympDecoder (M : κ → Symp ι F2) (t : ℕ) (δ : (κ → F2) → Symp ι F2) : Prop where
  matching : ∀ e, syn M (δ (syn M e)) = syn M e
  bounded : ∀ e, Symp.weight e ≤ t → Symp.weight (δ (syn M e)) ≤ t

open Classical in
/-- The minimum-weight syndrome decoder: a frame of least weight with the given syndrome
(Gottesman, Section 3.4 and Section 10.2.1, the coset representatives of the ideal decoder). -/
noncomputable def minWeightSympDecoder (M : κ → Symp ι F2) (σ : κ → F2) : Symp ι F2 :=
  if hs : ∃ e, syn M e = σ then Function.argminOn Symp.weight {e | syn M e = σ} hs else 0

theorem syn_minWeightSympDecoder (M : κ → Symp ι F2) (e : Symp ι F2) :
    syn M (minWeightSympDecoder M (syn M e)) = syn M e := by
  rw [minWeightSympDecoder, dite_eq_left ⟨e, rfl⟩]
  exact Function.argminOn_mem Symp.weight {e' | syn M e' = syn M e} _

theorem weight_minWeightSympDecoder_le (M : κ → Symp ι F2) (e : Symp ι F2) :
    Symp.weight (minWeightSympDecoder M (syn M e)) ≤ Symp.weight e := by
  rw [minWeightSympDecoder, dite_eq_left ⟨e, rfl⟩]
  exact Function.argminOn_le Symp.weight {e' | syn M e' = syn M e} (show syn M e = syn M e from rfl)

/-- The minimum-weight decoder is a syndrome decoder for every `t`. -/
theorem isSympDecoder_minWeightSympDecoder (M : κ → Symp ι F2) (t : ℕ) :
    IsSympDecoder M t (minWeightSympDecoder M) :=
  ⟨syn_minWeightSympDecoder M, fun e he => (weight_minWeightSympDecoder_le M e).trans he⟩

/-- **Bounded-distance decoding.** On a code of distance at least `2 t + 1`, a syndrome decoder
recovers every frame of weight at most `t` up to a stabilizer element. -/
theorem IsSympDecoder.add_mem {M : κ → Symp ι F2} {t : ℕ} {δ : (κ → F2) → Symp ι F2}
    (hδ : IsSympDecoder M t δ) (hM : Submodule.span F2 (Set.range M) = V)
    (hd : DistGE V (2 * t + 1)) {w : Symp ι F2} (hw : Symp.weight w ≤ t) :
    w + δ (syn M w) ∈ V := by
  refine hd _ ((syn_eq_syn_iff hM).1 (hδ.matching w).symm) ?_
  exact lt_of_le_of_lt ((Symp.weight_add_le _ _).trans (Nat.add_le_add hw (hδ.bounded w hw)))
    (by omega)

/-- A syndrome decoder corrects the trivial syndrome to a stabilizer element. -/
theorem IsSympDecoder.zero_mem {M : κ → Symp ι F2} {t : ℕ} {δ : (κ → F2) → Symp ι F2}
    (hδ : IsSympDecoder M t δ) (hM : Submodule.span F2 (Set.range M) = V)
    (hd : DistGE V (2 * t + 1)) : δ 0 ∈ V := by
  have h := hδ.add_mem hM hd (w := 0) (by simp)
  rwa [syn_zero, zero_add] at h

/-- A matching decoder turns every frame into an element of the normalizer. -/
theorem IsSympDecoder.add_mem_dual {M : κ → Symp ι F2} {t : ℕ} {δ : (κ → F2) → Symp ι F2}
    (hδ : IsSympDecoder M t δ) (hM : Submodule.span F2 (Set.range M) = V) (e : Symp ι F2) :
    e + δ (syn M e) ∈ Symp.dual V :=
  (syn_eq_syn_iff hM).1 (hδ.matching e).symm

end Syndrome

end PauliFrame

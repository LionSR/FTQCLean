/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Register.NoiselessTableau
import FTQCLean.FT.Tower.Certificates.Tableau.MeasEnc
import FTQCLean.FT.Tower.Register.REncoder

/-!
# Operations on every logical qubit as products over the reference lanes

In the Choi picture of a register gadget the reference qubits of a fragment of arity `n` with
`K` logical qubits per block are `Fin n × Fin K`: the lane `a` carries the reference qubits
`(j, a)`. The logical operation of a gadget on every logical qubit (`Kind.laneMat`) is then the
product over the lanes of the operation placed on the lane (`LaneRef.prod_placeAlong_lanes`):
a product of placements on disjoint lanes is the product over the lanes of the entries
(`LaneRef.laneT`). This is what a tableau run of one instruction per lane computes, so the
one-lane certificates of `FTQCLean.FT.Tower.Certificates.Reflect.Cert` describe the outputs of the
register gadgets.

This file also gives the encoder of a measured block of `K` logical qubits
(`LaneRef.measEncR`, the register form of `Tableau.measEnc`) and the facts about matrices with
the logical columns read as reference qubits (`Noiseless.colCurry`) used by the certificates.

Source: Yamasaki–Koashi, arXiv:2207.08826v3, the gadgets of `Q_{r_l}` acting on all `K_{r_l}`
logical qubits of a block at once (`CNOT^{⊗K}`, `H^{⊗K}`, `measZ^{⊗K}`); Gottesman, *Surviving
as a Quantum Computer in a Classical World*, Section 13.1.

## Main definitions

* `FTQCLean.Tower.LaneRef.laneEmb`, `FTQCLean.Tower.LaneRef.laneT`, `FTQCLean.Tower.LaneRef.cur`.
* `FTQCLean.Tower.LaneRef.measEncR`: the encoder of a measured block.

## Main statements

* `FTQCLean.Tower.LaneRef.prod_placeAlong_lanes`: the product over the lanes.
* `FTQCLean.Tower.LaneRef.laneMat_submatrix`: `Kind.laneMat` as a product over the lanes.
* `FTQCLean.Tower.LaneRef.measEncR_proj`: the encoder of a measured block fixes the outcomes.
-/

open Finset Matrix FTQCLean.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower

namespace LaneRef

open Noiseless _root_.FTQCLean.Tower.Tableau

variable {n K : ℕ}

/-- **The reference qubits of the lane `a`**: the qubit `(j, a)` for the block `j`
(Yamasaki–Koashi, arXiv:2207.08826v3, the `a`-th logical qubits of the blocks of a gadget). -/
def laneEmb (a : Fin K) : Fin n ↪ Fin n × Fin K := ⟨fun j => (j, a), fun _ _ h => (Prod.mk.inj h).1⟩

@[simp] theorem laneEmb_apply (a : Fin K) (j : Fin n) : laneEmb a j = (j, a) := rfl

/-- **A product over the lanes**: the matrix on the reference qubits `Fin n × Fin K` whose entry
is the product over the lanes `a` of the entries of `M a` on the lane (the Kronecker product over
the lanes). -/
noncomputable def laneT (M : Fin K → Matrix (Fin n → F2) (Fin n → F2) ℂ) :
    Matrix (Fin n × Fin K → F2) (Fin n × Fin K → F2) ℂ :=
  fun x y => ∏ a, M a (fun j => x (j, a)) (fun j => y (j, a))

/-- The product of placements on the distinct lanes of a list. -/
theorem prod_placeAlong_list (M : Fin K → Matrix (Fin n → F2) (Fin n → F2) ℂ) (l : List (Fin K))
    (hl : l.Nodup) (x y : Fin n × Fin K → F2) :
    (l.map fun a => ManyBody.placeAlong (X := fun _ : Fin n × Fin K => F2) (laneEmb a) (M a)).prod
        x y =
      (if ∀ q : Fin n × Fin K, q.2 ∉ l → x q = y q then 1 else 0) *
        (l.map fun a => M a (fun j => x (j, a)) (fun j => y (j, a))).prod := by
  induction l generalizing x with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.not_mem_nil, not_false_eq_true, forall_const,
      mul_one, Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp
    · rw [ite_eq_right fun h' => h (funext h'), ite_eq_right h]
  | cons a l ih =>
    obtain ⟨hal, hl⟩ := List.nodup_cons.1 hl
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    set z : Fin n × Fin K → F2 := fun q => if q.2 = a then y q else x q with hz
    rw [Finset.sum_eq_single z]
    · rw [ManyBody.placeAlong_apply, ih hl z, ite_eq_left]
      · have hzl : (l.map fun b => M b (fun j => z (j, b)) (fun j => y (j, b))) =
            l.map fun b => M b (fun j => x (j, b)) (fun j => y (j, b)) := by
          refine List.map_congr_left fun b hb => ?_
          have hba : b ≠ a := fun h => hal (h ▸ hb)
          congr 1
          funext j
          simp [hz, hba]
        have hza : (fun u : Fin n => z (laneEmb a u)) = fun j => y (j, a) := by
          funext j; simp [hz]
        rw [hzl, hza, List.map_cons, List.prod_cons]
        have hc : (∀ q : Fin n × Fin K, q.2 ∉ l → z q = y q) ↔
            ∀ q : Fin n × Fin K, q.2 ∉ a :: l → x q = y q := by
          refine forall_congr' fun q => ?_
          by_cases hq : q.2 = a
          · simp [hz, hq, hal]
          · simp [hz, hq, List.mem_cons]
        rw [if_congr hc rfl rfl]
        simp only [laneEmb_apply]
        split_ifs <;> ring
      · intro v hv
        have hva : v.2 ≠ a := fun h => hv v.1 (by rw [laneEmb_apply, ← h])
        simp [hz, hva]
    · intro w _ hw
      rw [ManyBody.placeAlong_apply, ih hl w]
      split_ifs with h1 h2
      · exfalso
        apply hw
        funext q
        by_cases hq : q.2 = a
        · rw [hz]; simp only [hq, ↓reduceIte]
          exact h2 q (by rw [hq]; exact hal)
        · rw [hz]; simp only [hq, ↓reduceIte]
          exact (h1 q fun u h => hq (by rw [← h]; rfl)).symm
      · ring
      · ring
      · ring
    · simp

/-- **Placements on all the lanes multiply to the product over the lanes** (the operation on
every logical qubit of the blocks of a gadget is one operation per lane; Yamasaki–Koashi,
arXiv:2207.08826v3). -/
theorem prod_placeAlong_lanes (M : Fin K → Matrix (Fin n → F2) (Fin n → F2) ℂ) :
    ((List.finRange K).map fun a =>
      ManyBody.placeAlong (X := fun _ : Fin n × Fin K => F2) (laneEmb a) (M a)).prod = laneT M := by
  ext x y
  rw [prod_placeAlong_list M _ (List.nodup_finRange K), ite_eq_left (fun q hq =>
    absurd (List.mem_finRange q.2) hq), one_mul, laneT, Fin.prod_univ_def]

/-- The currying of configurations of the reference qubits `Fin n × Fin K`. -/
abbrev cur (n K : ℕ) : (Fin n × Fin K → F2) ≃ (Fin n → Fin K → F2) := Equiv.curry _ _ _

/-- The logical columns read as reference qubits are the columns reindexed by currying. -/
theorem colCurry_eq {T : Type} [Fintype T] [DecidableEq T]
    (A : Matrix (T → F2) (Fin n → Fin K → F2) ℂ) :
    colCurry A = A.submatrix id (cur n K) := rfl

/-- **A product read with the logical columns as reference qubits.** -/
theorem colCurry_mul {T : Type} [Fintype T] [DecidableEq T]
    (A : Matrix (T → F2) (Fin n → Fin K → F2) ℂ)
    (M : Matrix (Fin n → Fin K → F2) (Fin n → Fin K → F2) ℂ) :
    colCurry (A * M) = colCurry A * M.submatrix (cur n K) (cur n K) := by
  rw [colCurry_eq, colCurry_eq, submatrix_mul_equiv]

/-- Reading the logical columns as reference qubits is injective. -/
theorem colCurry_injective {T : Type} [Fintype T] [DecidableEq T] :
    Function.Injective (colCurry : Matrix (T → F2) (Fin n → Fin K → F2) ℂ → _) := by
  intro A B h
  ext z w
  have := congrFun (congrFun h z) ((cur n K).symm w)
  simpa [colCurry_eq] using this

/-- Reading the logical columns as reference qubits commutes with junk states. -/
theorem colCurry_junkMat {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]
    (a : J ↪ T) (χ : (J → F2) → ℂ) (M : Matrix (T → F2) (Fin n → Fin K → F2) ℂ) :
    colCurry (junkMat a χ M) = junkMat a χ (colCurry M) := rfl

/-- **`Kind.laneMat` is the product over the lanes** of the one-qubit operation. -/
theorem laneMat_submatrix (k : Kind) (b : Fin K → F2) :
    (k.laneMat b).submatrix (cur k.arity K) (cur k.arity K) =
      laneT fun a => (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat (b a) := rfl

/-- The product of two products over the lanes is the product over the lanes of the products. -/
theorem laneT_mul (A B : Fin K → Matrix (Fin n → F2) (Fin n → F2) ℂ) :
    laneT A * laneT B = laneT fun a => A a * B a := by
  ext x y
  simp only [Matrix.mul_apply, laneT, ← prod_mul_distrib]
  rw [← (cur n K).symm.sum_comp]
  have h := Kind.sum_prod_lanes (μ := Fin K) (n := n)
    (fun a z => A a (fun j => x (j, a)) z * B a z (fun j => y (j, a)))
  rw [← h]
  rfl

/-- The projection `|0…0⟩⟨0…0|` of the logical system of one block, read on the lanes. -/
theorem placeAt_regFreshProj_submatrix :
    (ManyBody.placeAt (X := fun _ : Fin 1 => Fin K → F2) 0 (regFreshProj (Fin K → F2))).submatrix
        (cur 1 K) (cur 1 K) =
      laneT fun _ => ManyBody.placeAt (X := fun _ : Fin 1 => F2) 0 freshProj := by
  ext x y
  have h0 : ∀ u : Fin 1, u = 0 := fun u => Subsingleton.elim u 0
  simp only [submatrix_apply, laneT, ManyBody.placeAt_apply, regFreshProj, freshProj]
  rw [ite_eq_left fun u hu => absurd (h0 u) hu]
  have hc : ∀ a : Fin K, ∀ u : Fin 1, u ≠ 0 → x (u, a) = y (u, a) := fun a u hu =>
    absurd (h0 u) hu
  by_cases h : (cur 1 K) x 0 = 0 ∧ (cur 1 K) y 0 = 0
  · rw [ite_eq_left h]
    refine (Finset.prod_eq_one fun a _ => ?_).symm
    rw [ite_eq_left (hc a), ite_eq_left ⟨congrFun h.1 a, congrFun h.2 a⟩]
  · rw [ite_eq_right h]
    obtain ⟨a, ha⟩ : ∃ a, ¬(x (0, a) = 0 ∧ y (0, a) = 0) := by
      by_contra hn
      push Not at hn
      exact h ⟨funext fun a => (hn a).1, funext fun a => (hn a).2⟩
    refine (Finset.prod_eq_zero (mem_univ a) ?_).symm
    rw [ite_eq_left (hc a), ite_eq_right ha]

/-! ### Encoders of measured blocks -/

variable (B : Type) [Fintype B] [DecidableEq B]

/-- **The encoder of a measured block of `K` logical qubits**: `|0…0⟩ ⊗_a ⟨ψ_{m_a}|`, the
register form of `Tableau.measEnc` (Gottesman, Section 13.1: a transversal measurement reads
every logical qubit of the block). -/
noncomputable def measEncR (k : Kind) (m : Fin K → F2) : Matrix (B → F2) (Fin K → F2) ℂ :=
  fun z w => if z = 0 then ∏ a, star (measPsi k (m a) (w a)) else 0

omit [DecidableEq B] in
/-- A measured block is in `|0…0⟩`. -/
theorem measEncR_ne_zero {k : Kind} {m : Fin K → F2} {z : B → F2} {w : Fin K → F2}
    (h : measEncR B k m z w ≠ 0) : z = 0 := by
  by_contra hz
  exact h (by simp [measEncR, hz])

/-- The product over the lanes of the projections of a measurement. -/
noncomputable def measPR (k : Kind) (m : Fin K → F2) : Matrix (Fin K → F2) (Fin K → F2) ℂ :=
  fun w w' => ∏ a, measP k (m a) (w a) (w' a)

/-- The Gram matrix of the encoder of a measured block is the product of the projections of
the measurement over the lanes. -/
theorem conjTranspose_measEncR_mul (k : Kind) (m : Fin K → F2) :
    (measEncR B k m)ᴴ * measEncR B k m = measPR k m := by
  ext w w'
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp only [conjTranspose_apply, measEncR, ↓reduceIte, star_prod, star_star, measPR, measP,
      ← prod_mul_distrib]
  · intro z _ hz
    simp [measEncR, hz]
  · simp

/-- The operation of a measurement kind on every logical qubit, entrywise. -/
theorem laneMat_meas_apply {k : Kind} (hk : k.IsMeas) (m : Fin K → F2)
    (x y : Fin k.arity → Fin K → F2) :
    k.laneMat m x y = ∏ a, measP k (m a) (x ⟨0, k.arity_pos⟩ a) (y ⟨0, k.arity_pos⟩ a) := by
  have h1 : ∀ j : Fin k.arity, j = ⟨0, k.arity_pos⟩ := fun j => by
    cases k <;> first | exact absurd hk id |
      exact Fin.ext (by have := j.isLt; change j.val < 1 at this; change j.val = 0; omega)
  simp only [Kind.laneMat, locMat_meas k hk, ManyBody.placeAt_apply]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [ite_eq_left fun u hu => absurd (h1 u) hu]

/-- **The encoder of a measured block fixes the outcomes of the measurement** on every lane. -/
theorem measEncR_proj (k : Kind) (hk : k.IsMeas) (m : Fin K → F2) (j : Fin k.arity) :
    ManyBody.placeAt (X := fun _ : Fin k.arity => Fin K → F2) j
        ((measEncR B k m)ᴴ * measEncR B k m) * k.laneMat m = k.laneMat m := by
  have h1 : ∀ i : Fin k.arity, i = ⟨0, k.arity_pos⟩ := fun i => by
    cases k <;> first | exact absurd hk id |
      exact Fin.ext (by have := i.isLt; change i.val < 1 at this; change i.val = 0; omega)
  obtain rfl := h1 j
  rw [conjTranspose_measEncR_mul]
  ext x y
  rw [Matrix.mul_apply, laneMat_meas_apply hk]
  have hs : ∀ z : Fin k.arity → Fin K → F2,
      ManyBody.placeAt (X := fun _ : Fin k.arity => Fin K → F2) ⟨0, k.arity_pos⟩ (measPR k m) x z *
        k.laneMat m z y = ∏ a, (measP k (m a) (x ⟨0, k.arity_pos⟩ a) (z ⟨0, k.arity_pos⟩ a) *
          measP k (m a) (z ⟨0, k.arity_pos⟩ a) (y ⟨0, k.arity_pos⟩ a)) := fun z => by
    rw [ManyBody.placeAt_apply, ite_eq_left (fun u hu => absurd (h1 u) hu), laneMat_meas_apply hk,
      measPR, ← prod_mul_distrib]
  rw [Finset.sum_congr rfl fun z _ => hs z]
  rw [Kind.sum_prod_lanes (μ := Fin K) (n := k.arity) (fun a z => measP k (m a)
    (x ⟨0, k.arity_pos⟩ a) (z ⟨0, k.arity_pos⟩) * measP k (m a) (z ⟨0, k.arity_pos⟩)
      (y ⟨0, k.arity_pos⟩ a))]
  refine Finset.prod_congr rfl fun a _ => ?_
  have h := congrFun (congrFun (measP_mul_self k (m a)) (x ⟨0, k.arity_pos⟩ a))
    (y ⟨0, k.arity_pos⟩ a)
  rw [Matrix.mul_apply] at h
  rw [← h]
  let _ : Unique (Fin k.arity) := ⟨⟨⟨0, k.arity_pos⟩⟩, h1⟩
  exact (Equiv.funUnique (Fin k.arity) F2).sum_comp fun w => measP k (m a)
    (x ⟨0, k.arity_pos⟩ a) w * measP k (m a) w (y ⟨0, k.arity_pos⟩ a)

end LaneRef

end FTQCLean.Tower

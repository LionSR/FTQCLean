/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Execution

/-!
# Physical atoms and data qubits

Fixing the computational-basis outcomes of the other atoms selects a submatrix at each cut.
This permits arbitrary ancillary space, different input and output data registers, and
discard at the end. For a coarse-grained operation we will refine discard into these
individual outcomes.
-/

open Finset Matrix ManyBody

namespace AtomArray.Transport

variable {ι δ : Type*} [Fintype ι] [DecidableEq ι] [Fintype δ] [DecidableEq δ]
  {p q : ι → Point} {E : List Link} {K : Matrix (ι → F2) (ι → F2) ℂ}
  {ψ : (ι → F2) → ℂ} {Q : QCode (δ → F2)} {k d N H : ℕ}

/-- Embed a data string on carriers `f`, fixing the remaining bits to `a`. Values of `a`
on the range of `f` are ignored. -/
noncomputable def fill (f : δ ↪ ι) (a : ι → F2) (x : δ → F2) : ι → F2 :=
  Function.extend f x a

/-- Project all non-data atoms onto a fixed computational basis outcome, without
normalizing the resulting data vector. -/
noncomputable def postselect (f : δ ↪ ι) (a : ι → F2) (ψ : (ι → F2) → ℂ) :
    (δ → F2) → ℂ := ψ ∘ fill f a

/-- Fixing the ancilla indices can only reduce a cut rank. -/
theorem cutRank_postselect (p : ι → Point) (f : δ ↪ ι) (a : ι → F2) (ψ : (ι → F2) → ℂ)
    (U : Finset Point) :
    cutRank (sites (p ∘ f) U) (postselect f a ψ) ≤ cutRank (sites p U) ψ := by
  let S := sites (p ∘ f) U
  let T := sites p U
  let e := Register.cut (fun _ : δ ↦ F2) S
  let e' := Register.cut (fun _ : ι ↦ F2) T
  let row := fun x ↦ (e' (fill f a (e.symm (x, 0)))).1
  let col := fun y ↦ (e' (fill f a (e.symm (0, y)))).2
  have he : cutMatrix S (postselect f a ψ) = (cutMatrix T ψ).submatrix row col := by
    ext x y
    change ψ (fill f a (e.symm (x, y))) = ψ (e'.symm (row x, col y))
    congr 1
    funext i
    have hf (j : δ) : j ∈ S ↔ f j ∈ T := by simp [S, T]
    by_cases hi : ∃ j, f j = i
    · obtain ⟨j, rfl⟩ := hi
      by_cases hj : j ∈ S
      · simp only [row, e', e, fill, Register.cut_symm_apply_of_mem _ _ ((hf j).mp hj),
          Register.cut_apply_fst, f.injective.extend_apply, Register.cut_symm_apply_of_mem _ _ hj]
      · simp only [col, e', e, fill, Register.cut_symm_apply_of_notMem _ _ ((hf j).not.mp hj),
          Register.cut_apply_snd, f.injective.extend_apply,
          Register.cut_symm_apply_of_notMem _ _ hj]
    · by_cases ht : i ∈ T
      · simp only [row, e', fill, Register.cut_symm_apply_of_mem _ _ ht, Register.cut_apply_fst,
          Function.extend_apply' _ _ i hi]
      · simp only [col, e', fill, Register.cut_symm_apply_of_notMem _ _ ht, Register.cut_apply_snd,
          Function.extend_apply' _ _ i hi]
  change (cutMatrix S _).rank ≤ _
  rw [he]
  exact rank_submatrix_le ..

/-- A postselected data vector satisfies the same crossing budget. -/
theorem Pays.project (h : Pays p E ψ) (f : δ ↪ ι) (a : ι → F2) :
    Pays (p ∘ f) E (postselect f a ψ) :=
  fun U => (cutRank_postselect p f a ψ U).trans (h U)

/-- An individual data Kraus operator. Fix the input ancillas, the full measurement record
(in `K`) and the final ancilla basis outcome. The data carriers may change. -/
noncomputable def dataOp (K : Matrix (ι → F2) (ι → F2) ℂ) (g f : δ ↪ ι) (a b : ι → F2) :
    Matrix (δ → F2) (δ → F2) ℂ :=
  K.submatrix (fill f b) (fill g a)

/-- Every column of a data Kraus operator comes from a product input. -/
theorem Acts.dataColumn (h : Acts p q E K) (g f : δ ↪ ι) (a b : ι → F2) (x : δ → F2) :
    Pays (q ∘ f) E ((dataOp K g f a b).col x) := by
  have h0 : Pays p [] (Pi.single (fill g a x) 1) := by
    rw [← QuantumCircuit.productVector_single (X := fun _ : ι ↦ F2)]
    exact pays_product p _
  have h1 := (h.pays h0).project f b
  rw [mulVec_single_one] at h1
  exact h1

/-- Any demand on the partitions of the output data register gives a
space versus parallel transport tradeoff. -/
theorem Capacity.cut_budget (h : Capacity E N H) {pos : δ → Point}
    (hc : CutDemand pos E d k) (hd : 2 ≤ d) (hp : Function.Injective pos) :
    k ^ 2 * d ≤ 108 * Fintype.card δ * N * H ^ 2 := by
  refine (hc.work_bound hd hp h.boundaryBound).trans ?_
  refine (Nat.mul_le_mul_left _ h.work_le).trans ?_
  exact le_of_eq (by ring)

/-- **The displacement budget of a codeword.** Here `δ` is the data register, `N` counts all
physical atoms, and `H` measures parallel transport. This bound uses neither CSS structure
nor a bound on the degree or weight of checks. -/
theorem Capacity.budget_bound (h : Capacity E N H) {pos : δ → Point} {φ : (δ → F2) → ℂ}
    (hφ : Pays pos E φ) (hc : φ ∈ Q) (hne : φ ≠ 0) (hk : 2 ^ k ≤ Module.finrank ℂ Q)
    (hd : Q.DistGE d) (hd' : 2 ≤ d) (hp : Function.Injective pos) :
    k ^ 2 * d ≤ 108 * Fintype.card δ * N * H ^ 2 :=
  h.cut_budget (hφ.cutDemand hc hne hk hd) hd' hp

section Run

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params}
  {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}

/-- **Code-state preparation on a moving array.** One measurement record and one final
basis outcome of the non-data atoms suffice. The input is any product vector. -/
theorem preparation_bound (hp : Function.Injective c.pos) (hs : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (v : A → F2 → ℂ) (r : Fin tr.moments.flatten.numMeas → F2) (f : δ ↪ A) (b : A → F2)
    (hc : postselect f b (tr.moments.flatten.branchOp r *ᵥ QuantumCircuit.productVector v) ∈ Q)
    (hne : postselect f b (tr.moments.flatten.branchOp r *ᵥ QuantumCircuit.productVector v) ≠ 0)
    (hk : 2 ^ k ≤ Module.finrank ℂ Q) (hd : Q.DistGE d) (hd' : 2 ≤ d) :
    k ^ 2 * d ≤ 108 * Fintype.card δ * Fintype.card A * budget params c σ ^ 2 := by
  obtain ⟨hf, hb, hm⟩ := run_spec hp hs hr
  have hw := ((hm r).pays (pays_product c.pos v)).project f b
  exact hb.budget_bound hw hc hne hk hd hd' (hf.comp f.injective)

end Run

end AtomArray.Transport

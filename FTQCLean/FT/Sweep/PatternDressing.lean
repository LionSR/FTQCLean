/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Sweep.DephasingWords
import FTQCLean.FT.Sweep.InsertedNoise
import FTQCLean.FT.SignExpansion

/-!
# The coupling of a period to a realized bath is a fault of its slots

The bath of a noise period `k` acts on the environment by an operator `φ τ` that depends on the
basis state of the qubits only through the signs `τ` of `Z` at the slots of the period
(`patBits`). The operator of the period on the qubits and the environment, `∑_b |b⟩⟨b| ⊗
φ(patBits k b)` (`dressing`), lies in the span of the faults at the slots of the period
(`dressing_mem`): it is a sum of products of `Z` at these slots with operators on the
environment (`SignExpansion.expand`). If every `φ τ` is unitary, so is the dressing
(`docs/research/noncommuting_bath_proof.md`, Lemma 5).

* `zmono_layerOp`: the product of `Z` at a set of slots of the period is a fault at these slots.
* `dressing_mem`: **the dressing is a fault of the slots of the period.**
-/

open Finset Matrix LocalFamilies BathFamilies BathAmplitudes PeriodAmplitudes PeriodHamiltonian
open scoped Kronecker

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot)

variable {L : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- The labels of `Z` at the slots of `C`. -/
noncomputable def zmono (C : Finset (Slot L)) : Slot L → Label :=
  fun s => if s ∈ C then zLabel else 0

theorem list_prod_diagonal {n : Type*} [Fintype n] [DecidableEq n] {β : Type*} (l : List β)
    (d : β → n → ℂ) :
    (l.map fun s => diagonal (d s)).prod = diagonal fun b => (l.map fun s => d s b).prod := by
  induction l with
  | nil => simp
  | cons s l ih => rw [List.map_cons, List.prod_cons, ih, diagonal_mul_diagonal]; simp

/-- **The product of `Z` at the slots `C` of the period `k`.** -/
theorem zmono_layerOp {k : ℕ} {C : Finset (Slot L)} (hC : ∀ s ∈ C, stepOf s = k) :
    layerOp k (basis (zmono C)) = diagonal fun b => ∏ s ∈ C, (zsign s b : ℂ) := by
  change listOp wirePauli (fun s => stepOf s = k) (slots L) _ = _
  rw [listOp_basis, listPauli, map_list_prod, List.map_map]
  have e : ∀ s : Slot L, (Pauli.toMatrix ∘ fun s => if stepOf s = k then wirePauli s (zmono C s)
      else 1) s = diagonal fun b => if s ∈ C then (zsign s b : ℂ) else 1 := by
    intro s
    simp only [Function.comp_apply, zmono]
    by_cases hs : s ∈ C
    · rw [ite_eq_left (hC s hs), ite_eq_left hs, toMatrix_zLabel]
      simp [hs]
    · simp only [hs, ↓reduceIte]
      split_ifs
      · rw [isLabelling_wirePauli.zero, map_one]; exact diagonal_one.symm
      · rw [map_one]; exact diagonal_one.symm
  rw [List.map_congr_left fun s _ => e s, list_prod_diagonal]
  congr 1
  funext b
  rw [← List.prod_toFinset _ slots_nodup, slots_toFinset, prod_ite_mem, univ_inter]

/-- **The operator of a period with a bath that sees only the signs of `Z` at its slots.** -/
noncomputable def dressing (k : ℕ) (φτ : (Slot L → Bool) → Matrix E E ℂ) :
    Matrix (Bits L × E) (Bits L × E) ℂ :=
  fun p p' => if p.1 = p'.1 then φτ (patBits k p.1) p.2 p'.2 else 0

theorem sgn_zsign (s : Slot L) (b : Bits L) :
    SignExpansion.sgn (decide (zsign s b < 0)) = (zsign s b : ℂ) := by
  have h := abs_zsign s b
  rcases abs_eq (zero_le_one) |>.1 h with h1 | h1
  · rw [h1]; simp [SignExpansion.sgn]
  · rw [h1]; simp [SignExpansion.sgn]

omit [Fintype E] [DecidableEq E] in
/-- **The dressing is a fault of the slots of the period.** -/
theorem dressing_mem (k : ℕ) (φτ : (Slot L → Bool) → Matrix E E ℂ) :
    dressing k φτ ∈ faultSpan E (layerOp k) (stepSet L k) := by
  classical
  set V := {s // s ∈ stepSet L k}
  let emb : V ↪ Slot L := Function.Embedding.subtype _
  let ext : (V → Bool) → Slot L → Bool := fun σ s => if h : s ∈ stepSet L k then σ ⟨s, h⟩ else false
  let sig : Bits L → V → Bool := fun b s => decide (zsign s.val b < 0)
  have hpat : ∀ b, patBits k b = ext (sig b) := by
    intro b
    funext s
    by_cases h : s ∈ stepSet L k
    · have hs : stepOf s = k := (mem_filter.1 h).2
      simp [ext, sig, h, patBits, hs]
    · have hs : ¬ stepOf s = k := fun hs => h (mem_filter.2 ⟨by
        rw [slots_toFinset]; exact mem_univ _, hs⟩)
      simp [ext, h, patBits, hs]
  let F : (V → Bool) → Matrix E E ℂ := fun σ => φτ (ext σ)
  let B : Finset V → Matrix E E ℂ := fun C => Matrix.of fun e e' =>
    SignExpansion.coef (fun σ => F σ e e') C
  have hz : ∀ C : Finset V, layerOp k (basis (zmono (C.map emb))) =
      diagonal fun b => ∏ s ∈ C.map emb, (zsign s b : ℂ) := fun C =>
    zmono_layerOp fun s hs => by
      obtain ⟨t, -, rfl⟩ := mem_map.1 hs
      exact (mem_filter.1 t.property).2
  have hchi : ∀ (C : Finset V) b, SignExpansion.chi C (sig b) =
      ∏ s ∈ C.map emb, (zsign s b : ℂ) := by
    intro C b
    rw [SignExpansion.chi, prod_map]
    exact prod_congr rfl fun s _ => sgn_zsign s.val b
  have hD : dressing k φτ = ∑ C : Finset V, layerOp k (basis (zmono (C.map emb))) ⊗ₖ B C := by
    ext ⟨b, e⟩ ⟨b', e'⟩
    rw [Matrix.sum_apply]
    have hterm : ∀ C : Finset V, (layerOp k (basis (zmono (C.map emb))) ⊗ₖ B C) (b, e) (b', e') =
        (diagonal fun b => ∏ s ∈ C.map emb, (zsign s b : ℂ)) b b' * B C e e' := by
      intro C
      rw [hz]
      rfl
    simp only [hterm]
    change (if b = b' then φτ (patBits k b) e e' else 0) = _
    by_cases hb : b = b'
    · subst hb
      simp only [↓reduceIte, diagonal_apply_eq]
      rw [hpat]
      change F (sig b) e e' = _
      rw [SignExpansion.expand (fun σ => F σ e e') (sig b)]
      exact sum_congr rfl fun C _ => by rw [hchi]; simp only [B, of_apply]; ring
    · simp [hb]
  rw [hD]
  refine Submodule.sum_mem _ fun C _ => ?_
  refine faultSpan_mono (E := E) (f := layerOp k) (Φ := C.map emb) ?_
    (mem_faultSpan (fun s hs => ?_) (B C))
  · intro s hs
    obtain ⟨t, -, rfl⟩ := mem_map.1 hs
    exact t.property
  · simp [zmono, hs]

end LocalDecoder.Sweep.Circuit

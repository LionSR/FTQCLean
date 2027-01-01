/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.DephasingWords
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.InsertedNoise
import FTQCLean.FT.Hamiltonian.BosonicBath.SignMonomials

/-!
# The coupling of a period to a realized bath is a fault of its slots

The bath of a noise period `k` acts on the environment by an operator `φ τ` that depends on the
basis state of the qubits only through the signs `τ` of `Z` at the slots of the period
(`patBits`). The operator of the period on the qubits and the environment, `∑_b |b⟩⟨b| ⊗
φ(patBits k b)` (`dressing`), lies in the span of the faults at the slots of the period
(`dressing_mem`): it is a sum of products of `Z` at these slots with operators on the
environment (`SignExpansion.expand`). If every `φ τ` is unitary, so is the dressing
(`docs/research/baths/noncommuting_bath_proof.md`, Lemma 5).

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
    F2.boolSign ℂ (decide (zsign s b < 0)) = (zsign s b : ℂ) := by
  have h := abs_zsign s b
  rcases abs_eq (zero_le_one) |>.1 h with h1 | h1
  · rw [h1]; simp [F2.boolSign]
  · rw [h1]; simp [F2.boolSign]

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

omit [DecidableEq E] in
/-- **Multiplying a period by a unitary in the span of the faults of `C`** keeps the amplitudes,
with `C` added to the forced faults of the span and the same index set. -/
theorem ForcedAmplitudes.mul_unitary {k : ℕ} {A F C : Finset (Slot L)} {p : ℝ}
    {K : Finset (Slot L) → Matrix (Bits L × E) (Bits L × E) ℂ}
    {W : Matrix (Bits L × E) (Bits L × E) ℂ}
    (h : ForcedAmplitudes (X := Label) (R := Unit) A F p (fun Φ _ => K Φ) (fun _ => W)
      fun _ => layerOp k)
    {M : Matrix (Bits L × E) (Bits L × E) ℂ} (hM : M ∈ faultSpan E (layerOp k) C)
    (hP : ∀ x, (star (M *ᵥ x) ⬝ᵥ (M *ᵥ x)).re = (star x ⬝ᵥ x).re) :
    ForcedAmplitudes (X := Label) (R := Unit) A (F ∪ C) p (fun Φ _ => K Φ * M) (fun _ => W * M)
      fun _ => layerOp k := by
  classical
  refine ⟨fun r v v' hv => h.depends r v v' fun s' hs' =>
      hv s' (union_subset_union_right subset_union_left hs'),
    fun Φ => funext fun _ => by rw [congrFun (h.inter Φ) ()], fun Φ r => ?_,
    fun Q hQ => ⟨(h.bounded Q hQ).1, fun x => ?_⟩, fun r => ?_, fun x => ?_⟩
  · have h1 := faultSpan_mono (E := E) (f := layerOp k)
      (show Φ ∩ A ∪ F ⊆ Φ ∩ A ∪ (F ∪ C) from union_subset_union_right subset_union_left)
      (h.mem Φ r)
    have h2 := faultSpan_mono (E := E) (f := layerOp k)
      (show C ⊆ Φ ∩ A ∪ (F ∪ C) from subset_union_right.trans subset_union_right) hM
    exact (mem_spanAlgebra (hP := isLabelling_wirePauli) (q := fun s => stepOf s = k)
      (ls := slots L)).1 (Subalgebra.mul_mem _ h1 h2)
  · have h1 := (h.bounded Q hQ).2 (M *ᵥ x)
    rw [hP x] at h1
    simpa only [← sum_mul, ← mulVec_mulVec] using h1
  · rw [← sum_mul, h.total r]
  · have h1 := h.preserves (M *ᵥ x)
    rw [hP x] at h1
    simpa only [← mulVec_mulVec] using h1

/-- **A dressing by unitaries preserves the norm.** -/
theorem dressing_preserves (k : ℕ) {φτ : (Slot L → Bool) → Matrix E E ℂ}
    (hφ : ∀ τ, φτ τ ∈ unitary (Matrix E E ℂ)) (x : Bits L × E → ℂ) :
    (star (dressing k φτ *ᵥ x) ⬝ᵥ (dressing k φτ *ᵥ x)).re = (star x ⬝ᵥ x).re := by
  have hrow : ∀ b, (fun e => (dressing k φτ *ᵥ x) (b, e)) =
      φτ (patBits k b) *ᵥ fun e => x (b, e) := by
    intro b
    funext e
    change ∑ p, dressing k φτ (b, e) p * x p = ∑ e', φτ (patBits k b) e e' * x (b, e')
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
    · refine sum_congr rfl fun e' _ => ?_
      change (if b = b then φτ (patBits k b) e e' else 0) * x (b, e') = _
      rw [ite_eq_left rfl]
    · intro b' _ hb'
      refine sum_eq_zero fun e' _ => ?_
      change (if b = b' then φτ (patBits k b) e e' else 0) * x (b', e') = 0
      rw [ite_eq_right (Ne.symm hb'), zero_mul]
    · intro h; exact absurd (mem_univ b) h
  have hU : ∀ b, star (φτ (patBits k b) *ᵥ fun e => x (b, e)) ⬝ᵥ
      (φτ (patBits k b) *ᵥ fun e => x (b, e)) = star (fun e => x (b, e)) ⬝ᵥ fun e => x (b, e) := by
    intro b
    have hu := (Unitary.mem_iff.1 (hφ (patBits k b))).1
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose, hu, one_mulVec]
  have e1 : ∀ y : Bits L × E → ℂ,
      star y ⬝ᵥ y = ∑ b, star (fun e => y (b, e)) ⬝ᵥ fun e => y (b, e) := by
    intro y
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  rw [e1 (dressing k φτ *ᵥ x), e1 x]
  exact congrArg Complex.re (sum_congr rfl fun b _ => by rw [hrow b, hU b])

end LocalDecoder.Sweep.Circuit

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Hierarchy
import FTQCLean.FT.SweepRule.Unitary.Circuit
import FTQCLean.Stabilizer.Hilbert.AncillaMeasurement

/-!
# The steps of the circuit are products of the gates of the library

`gate_cx`, `gate_ccz`: the layers of `Circuit.lean` are products of the matrices `Clifford.cnot` and
`Clifford.ccz`, one for each gate. `gate_had`, `dualize_eq`: the layers of Hadamard gates are tensor
products of `Qubit.hadamard`. `exists_isCode`: the code space is not zero.
-/

open Finset Matrix
open LinearCode ( sgn_sum)

namespace SweepRule.Unitary

variable {L : ℕ} [NeZero L]

instance : Fintype (Anc L ⊕ Dat L → F2) := Pi.instFintype

/-- A state as a vector on one register, with the ancillas first. -/
def join (Φ : State (Dat L) (Anc L)) : (Anc L ⊕ Dat L → F2) → ℂ := fun s =>
  Φ (s ∘ Sum.inr) (s ∘ Sum.inl)

omit [NeZero L] in
theorem exists_target (b : Fin 3) (s : Bool) (l : Anc L) :
    ∃ g : Dat L, ∀ f, mat b s l f = if g = f then 1 else 0 := by
  obtain ⟨⟨v, S⟩, hS⟩ := l
  obtain ⟨i, rfl⟩ := card_eq_one.1 hS
  refine ⟨⟨(v - sh s (par i b), insert (par i b) {i}), card_pair (par_ne i b)⟩,
    fun f => if_congr ?_ rfl rfl⟩
  rw [mem_supp_cx f.property, eq_comm]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The face that the ancilla `l` meets in a layer. -/
noncomputable def target (b : Fin 3) (s : Bool) (l : Anc L) : Dat L := (exists_target b s l).choose

/-- **A layer of CNOT gates** is the product of the gates from each ancilla to its face. -/
theorem gate_cx (b : Fin 3) (s : Bool) (Φ : State (Dat L) (Anc L)) :
    join (gate (.cx b s) Φ) =
      AncillaMeas.cnotList ((univ : Finset (Anc L)).toList.map fun l => (l, target b s l)) *ᵥ
        join Φ := by
  funext u
  rw [AncillaMeas.cnotList_mulVec_apply]
  have h : AncillaMeas.parityMap ((univ : Finset (Anc L)).toList.map fun l => (l, target b s l))
      (u ∘ Sum.inl) = (u ∘ Sum.inl) ᵥ* mat b s := by
    funext f
    simp only [AncillaMeas.parityMap, List.map_map, vecMul, dotProduct]
    rw [sum_map_toList]
    refine sum_congr rfl fun l _ => ?_
    rw [(exists_target b s l).choose_spec f]
    simp [target]
  rw [h]
  refine congrArg₂ Φ ?_ ?_ <;> funext x <;> simp

omit [NeZero L] in
theorem exists_controls (f : Dat L) : ∃ l l' : Anc L, ∀ a : Anc L → F2,
    ∏ i ∈ f.val.2, a ⟨(f.val.1, {i}), card_singleton i⟩ = a l * a l' := by
  obtain ⟨i, j, hij, h⟩ := card_eq_two.1 f.property
  exact ⟨⟨(f.val.1, {i}), card_singleton i⟩, ⟨(f.val.1, {j}), card_singleton j⟩, fun a => by
    rw [h, prod_pair hij]⟩

/-- The ancillas of the two forward edges of a face. -/
noncomputable def control (f : Dat L) (k : Bool) : Anc L :=
  if k then (exists_controls f).choose_spec.choose else (exists_controls f).choose

/-- **A layer of `CCZ` gates** is the product of the gates on each face of the layer and the
ancillas of its two forward edges. -/
theorem gate_ccz (m : Fin 3) (Φ : State (Dat L) (Anc L)) :
    join (gate (.ccz m) Φ) = ((univ.filter fun f : Dat L => Mat m f.val.2).toList.map fun f =>
      Clifford.ccz (Sum.inl (control f false)) (Sum.inl (control f true)) (Sum.inr f)).prod *ᵥ
        join Φ := by
  funext u
  have key : ∀ fs : List (Dat L), ((fs.map fun f => Clifford.ccz (Sum.inl (control f false))
      (Sum.inl (control f true)) (Sum.inr f)).prod *ᵥ join Φ) u = (fs.map fun f =>
        F2.sign ℂ (u (.inl (control f false)) * u (.inl (control f true)) * u (.inr f))).prod *
          join Φ u := by
    intro fs
    induction fs with
    | nil => simp
    | cons f fs ih =>
      have h : ∀ a b c : F2, (-1 : ℂ) ^ (a.val * b.val * c.val) = F2.sign ℂ (a * b * c) := by
        have h1 : ∀ a b c : F2, (a.val * b.val * c.val) = (a * b * c).val := by decide
        exact fun a b c => by rw [h1]; rfl
      rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, Clifford.ccz, mulVec_diagonal, ih, h]
      simp only [List.map_cons, List.prod_cons]
      ring
  rw [key, prod_map_toList]
  refine congrArg (· * join Φ u) ?_
  rw [dotProduct, sgn_sum, prod_filter]
  refine prod_congr rfl fun f _ => ?_
  unfold ctl
  split_ifs
  · rw [(exists_controls f).choose_spec.choose_spec fun l => (u ∘ Sum.inl) l]
    rfl
  · rw [zero_mul, F2.sign_zero]

/-- A tensor product of Hadamard gates. -/
theorem piKron_hadamard {ι : Type} [Fintype ι] (u v : ι → F2) :
    Matrix.piKron (fun _ : ι => Qubit.hadamard) u v =
      ((√2 : ℝ) ^ Fintype.card ι : ℂ)⁻¹ * F2.sign ℂ (v ⬝ᵥ u) := by
  have h : ∀ a b : F2, (-1 : ℂ) ^ (a.val * b.val) = F2.sign ℂ (b * a) := by
    have h1 : ∀ a b : F2, a.val * b.val = (b * a).val := by decide
    exact fun a b => by rw [h1]; rfl
  simp only [Matrix.piKron_apply, Qubit.hadamard, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    prod_mul_distrib, prod_const, card_univ, h, dotProduct, sgn_sum, inv_pow]

/-- **The Hadamard gates on the ancillas.** -/
theorem gate_had (Φ : State (Dat L) (Anc L)) (y : Dat L → F2) :
    gate .had Φ y = Matrix.piKron (fun _ : Anc L => Qubit.hadamard) *ᵥ Φ y := by
  funext a
  simp only [gate, hadL, mulVec, dotProduct, piKron_hadamard, mul_sum, mul_assoc]

/-- **`dualize`** is a Hadamard gate on every data qubit and a relabelling. -/
theorem dualize_eq (φ : Vec (Dat L)) (y : Dat L → F2) : dualize dualDat φ y =
    (Matrix.piKron (fun _ : Dat L => Qubit.hadamard) *ᵥ φ) (y ∘ dualDat) := by
  simp only [dualize, mulVec, dotProduct, piKron_hadamard, mul_sum, mul_assoc]

/-! ### The code space -/

/-- Boundaries of 3-cells and coboundaries of edges are orthogonal. -/
theorem res_boundary_dotProduct (C X : Cell 4 L → F2) :
    res (boundary C) ⬝ᵥ res (Dim.coboundary X) = 0 := by
  have h1 : ∀ l : Anc L, ∑ b, ∑ s, (mat b s *ᵥ res (boundary C)) l = 0 := by
    rintro ⟨⟨v, S⟩, hS⟩
    obtain ⟨i, rfl⟩ := card_eq_one.1 hS
    refine Eq.trans ?_ (congrFun (Dim.boundary_boundary C) (v, {i}))
    rw [boundary]
    dsimp only
    rw [compl_eq_par, sum_image fun _ _ _ _ h => par_injective i h]
    refine sum_congr rfl fun b _ => ?_
    simp only [Fintype.sum_bool]
    erw [mat_mulVec, mat_mulVec]
    simp only [sum_singleton, sh, ite_true, Bool.false_eq_true, ite_false, sub_zero]
    exact add_comm _ _
  have h2 : res (Dim.coboundary X) = ∑ b, ∑ s, (fun l : Anc L => X l.val) ᵥ* mat b s :=
    funext fun f => by simp only [res, ← sum_vecMul_mat, Finset.sum_apply]
  have h3 : ∀ b s, res (boundary C) ⬝ᵥ ((fun l : Anc L => X l.val) ᵥ* mat b s) =
      (fun l : Anc L => X l.val) ⬝ᵥ (mat b s *ᵥ res (boundary C)) := fun b s => by
    rw [dotProduct_mulVec, dotProduct_comm]
  simp only [h2, dotProduct_sum, h3]
  simp only [dotProduct]
  rw [sum_congr rfl fun b _ => sum_comm, sum_comm]
  refine sum_eq_zero fun l _ => ?_
  simp only [← mul_sum, h1, mul_zero]

/-- **The code space is not zero.** -/
theorem exists_isCode (L : ℕ) [NeZero L] : ∃ ψ : Vec (Dat L), IsCode ψ ∧ ψ ≠ 0 := by
  classical
  have hadd : ∀ C C' : Cell 4 L → F2,
      Dim.coboundary (C + C') = Dim.coboundary C + Dim.coboundary C' := fun C C' => by
    funext c
    simp only [Dim.coboundary, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  refine ⟨fun y => if ∃ C, IsChain 1 C ∧ y = res (Dim.coboundary C) then 1 else 0,
    ⟨fun C hC y => if_congr ⟨?_, ?_⟩ rfl rfl, fun C _ y hy => ?_⟩, fun h => ?_⟩
  · rintro ⟨C', hC', h⟩
    refine ⟨C' + C, hC'.add hC, ?_⟩
    rw [hadd, ← F2.vec_add_add_cancel y (res (Dim.coboundary C)), h]
    rfl
  · rintro ⟨C', hC', rfl⟩
    exact ⟨C' + C, hC'.add hC, by rw [hadd]; rfl⟩
  · obtain ⟨C', -, rfl⟩ := by_contra fun h => hy (ite_eq_right h)
    exact res_boundary_dotProduct C C'
  · have h1 := congrFun h 0
    simp only [Pi.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false] at h1
    exact h1 ⟨0, fun c hc => absurd rfl hc, funext fun f => by simp [res, Dim.coboundary]⟩

end SweepRule.Unitary

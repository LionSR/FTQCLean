/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Threshold

/-!
# Pullbacks on doubled alphabets

Tensor products, wire bijections, matrix coefficients and compressions of linear pullbacks on a
doubled alphabet, and the reset of leakage.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

/-!
## Matrix coefficients of a linear pullback in a doubled wire alphabet
-/

/-- Pair the row and column at each physical site. -/
def twins (A Q : Ports) : Wire A (grid Q Q) ≃ Wire A Q × Wire A Q where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Order the indices so that composition of pullbacks becomes ordinary
matrix multiplication in forward circuit order. -/
def matrix : (Act T B B →ₗ[ℂ] Act Q A A) →ₗ[ℂ]
    Matrix (Wire B (grid T T)) (Wire A (grid Q Q)) ℂ where
  toFun L := Matrix.of fun y x =>
    L (Matrix.single (twins B T y).1 (twins B T y).2 1) (twins A Q x).1 (twins A Q x).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matrix_apply (L : Act T B B →ₗ[ℂ] Act Q A A)
    (y : Wire B (grid T T)) (x : Wire A (grid Q Q)) :
    matrix L y x =
      L (Matrix.single (twins B T y).1 (twins B T y).2 1) (twins A Q x).1 (twins A Q x).2 :=
  rfl

theorem entries (L : Act T B B →ₗ[ℂ] Act Q A A) (M : Act T B B) (x y : Wire A Q) :
    L M x y = ∑ a, ∑ b, M a b * L (Matrix.single a b 1) x y := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum, Matrix.sum_apply]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← smul_eq_mul, ← Matrix.smul_apply, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

theorem matrix_comp (L : Act T B B →ₗ[ℂ] Act Q A A) (M : Act X C C →ₗ[ℂ] Act T B B) :
    matrix (L.comp M) = matrix M * matrix L := by
  ext i j
  rw [matrix_apply, LinearMap.comp_apply, entries, Matrix.mul_apply,
    ← Equiv.sum_comp (twins B T).symm, Fintype.sum_prod_type]
  simp only [matrix_apply, Equiv.apply_symm_apply]

theorem matrix_injective : Function.Injective (matrix (A := A) (B := B) (T := T) (Q := Q)) := by
  intro L R h
  apply LinearMap.ext
  intro M
  ext i j
  rw [entries, entries R]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg (M a b * ·) ?_
  exact congrArg (fun Z => Z ((twins B T).symm (a, b)) ((twins A Q).symm (i, j))) h

theorem matrix_surjective :
    Function.Surjective (matrix (A := A) (B := B) (T := T) (Q := Q)) := by
  intro Z
  let L : Act T B B →ₗ[ℂ] Act Q A A :=
    { toFun := fun M => Matrix.of fun i j =>
        ∑ a, ∑ b, M a b * Z ((twins B T).symm (a, b)) ((twins A Q).symm (i, j))
      map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum, mul_assoc] }
  refine ⟨L, ?_⟩
  ext x y
  simp [matrix_apply, L, Matrix.single_apply, ite_and]

/-!
## Tensor products and wire bijections on doubled alphabets
-/

theorem matrix_pair (L : Pull Q A B) (M : Pull Q C F) :
    matrix (pullPair L M) = beside (matrix L) (matrix M) := by
  ext i j
  rw [matrix_apply, side_single, pullPair_apply]
  rfl

theorem flip_unit (o : F ≃ B) (x y : Wire F Q) :
    rename o.symm o.symm (Matrix.single x y (1 : ℂ)) =
      Matrix.single (move Q o x) (move Q o y) 1 := by
  ext a b
  have he (z : Wire F Q) (t : Wire B Q) : z = move Q o.symm t ↔ move Q o z = t :=
    (move Q o).eq_symm_apply
  simp only [rename, Matrix.submatrix_apply, Matrix.single_apply, he]

theorem matrix_align (i : C ≃ A) (o : F ≃ B) (L : Pull Q A B) :
    matrix (realign i o L) = rename o i (matrix L) := by
  ext x y
  rw [matrix_apply, realign_apply, flip_unit]
  rfl

def table (U : PullSpace Q A B) : Space (grid Q Q) B A := U.map matrix

theorem inside {L : Pull Q A B} {U : PullSpace Q A B} (hl : L ∈ U) :
    matrix L ∈ table U := ⟨L, hl, rfl⟩

theorem reflect_mem {L : Pull Q A B} {U : PullSpace Q A B} (hl : matrix L ∈ table U) :
    L ∈ U := by
  obtain ⟨M, hm, he⟩ := hl
  exact matrix_injective he ▸ hm

theorem table_top : table (⊤ : PullSpace Q A B) = ⊤ := by
  apply top_unique
  intro M _
  obtain ⟨L, rfl⟩ := matrix_surjective (A := A) (B := B) (Q := Q) (T := Q) M
  exact inside Submodule.mem_top

theorem table_serial (U : PullSpace Q A B) (V : PullSpace Q B C) :
    table (paired cascade U V) = serial (table V) (table U) := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    refine paired_le fun L hl M hm => ?_
    change matrix (L.comp M) ∈ serial (table V) (table U)
    rw [matrix_comp]
    exact serial_mem (inside hm) (inside hl)
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨M, hm, rfl⟩, _, ⟨L, hl, rfl⟩, rfl⟩
  rw [← matrix_comp]
  exact inside (paired_mem cascade hl hm)

theorem table_parallel (U : PullSpace Q A B) (V : PullSpace Q C F) :
    table (paired weaving U V) = parallel (table U) (table V) := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    refine paired_le fun L hl M hm => ?_
    change matrix (pullPair L M) ∈ parallel (table U) (table V)
    rw [matrix_pair]
    exact parallel_mem (inside hl) (inside hm)
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨L, hl, rfl⟩, _, ⟨M, hm, rfl⟩, rfl⟩
  rw [← matrix_pair]
  exact inside (paired_mem weaving hl hm)

theorem table_route (i : C ≃ A) (o : F ≃ B) (U : PullSpace Q A B) :
    table (U.map (realign i o)) = route o i (table U) := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨M, hm, rfl⟩, rfl⟩
    rw [matrix_align]
    exact LevelReduction.route_mem o i (inside hm)
  rintro _ ⟨_, ⟨M, hm, rfl⟩, rfl⟩
  exact ⟨_, ⟨M, hm, rfl⟩, matrix_align _ _ _⟩

section

variable (a : Adapter Q T)

/-!
## The leakage reset on an entire density matrix
-/

def enter : Mat (grid Q Q) (grid T T) := Matrix.of fun z y =>
  if a.mark y.1 = a.mark y.2 ∧ z.1 = a.report y.1 ∧ z.2 = a.report y.2 then 1 else 0

def leave : Mat (grid T T) (grid Q Q) := Matrix.of fun y z =>
  if y.1 = a.embed z.1 ∧ y.2 = a.embed z.2 then 1 else 0

theorem returns : enter a * leave a = 1 := by
  ext i j
  let b : grid T T := (a.embed j.1, a.embed j.2)
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem b (mem_univ _)]
  · have hs : i = j ↔ i.1 = j.1 ∧ i.2 = j.2 := Prod.ext_iff
    rw [enter, leave, Matrix.of_apply, Matrix.of_apply, Matrix.one_apply]
    simp only [b, a.mark_embed, a.report_embed, true_and, hs, ite_true, mul_one]
  intro y _ h
  simp [leave, show ¬ (y.1 = a.embed j.1 ∧ y.2 = a.embed j.2) from
    fun e => h (Prod.ext e.1 e.2)]

def border : Boundary (grid Q Q) (grid T T) where
  read L := L = enter a
  write M := M = leave a
  pair := by
    rintro _ _ rfl rfl
    exact ⟨1, (returns a).trans (one_smul _ _).symm⟩

theorem matrix_unpack (A : Ports) :
    matrix (a.unpack A).adjoint.map = bank (fun _ : A => enter a) := by
  ext x y
  rw [matrix_apply, a.unpack_pull, Matrix.single_apply, bank, Matrix.piKron_apply]
  simp only [enter, Matrix.of_apply, Fintype.prod_boole, forall_and, ← funext_iff, ← ite_and]
  rfl

theorem matrix_pack (A : Ports) :
    matrix (a.pack A).adjoint.map = bank (fun _ : A => leave a) := by
  ext x y
  rw [matrix_apply, a.pack_pull, Matrix.single_apply, bank, Matrix.piKron_apply]
  simp only [leave, Matrix.of_apply, Fintype.prod_boole, forall_and,
    ← funext_iff]
  rfl

/-!
## Compressing full joint replacements without splitting clean Kraus sums
-/

theorem gate_matrix (G : Alphabet Q) (g : G.Symbol) :
    matrix ((a.pack (G.output g)).comp ((G.gate g).comp (a.unpack (G.input g)))).adjoint.map =
      bank (fun _ : G.output g => leave a) * matrix (G.gate g).adjoint.map *
        bank (fun _ : G.input g => enter a) := by
  have he : ((a.pack (G.output g)).comp ((G.gate g).comp (a.unpack (G.input g)))).adjoint.map =
      (a.unpack _).adjoint.map.comp
        ((G.gate g).adjoint.map.comp (a.pack _).adjoint.map) := by
    apply LinearMap.ext
    intro M
    rw [mixed_pull_comp, mixed_pull_comp]
    rfl
  rw [he, matrix_comp, matrix_comp, matrix_pack, matrix_unpack]

/-- At every sequential cut the two adjacent masks absorb arbitrary
leakage at damaged wires. Clean letters retain their full CP map. -/
def full_fit (u : Net G J A B) (h : J → Bool) :
    LevelReduction.Fits (border a) (table (u.full (G.intact J) h))
      (table ((u.guard a).full ((G.guard a).intact J) h)) := by
  induction u with
  | gate j g =>
    change LevelReduction.Fits (border a)
      (table (if h j then ⊤ else Submodule.span ℂ {(G.gate g).adjoint.map}))
      (table (if h j then ⊤ else Submodule.span ℂ {
        ((a.pack (G.output g)).comp ((G.gate g).comp (a.unpack (G.input g)))).adjoint.map}))
    split
    · rw [table_top]
      exact LevelReduction.Fits.bad _ (a.fallback, a.fallback) _
    apply LevelReduction.Fits.good
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ rfl
    change matrix
        ((a.pack (G.output g)).comp ((G.gate g).comp (a.unpack (G.input g)))).adjoint.map ∈
      (border a).through _ _ (table (Submodule.span ℂ {(G.gate g).adjoint.map}))
    rw [gate_matrix]
    exact (border a).factor (Allows.clean fun _ => rfl) (Allows.clean fun _ => rfl)
      (inside (Submodule.subset_span rfl))
  | thenDo u v hu hv =>
    rw [Net.guard, Net.full, Net.full, table_serial, table_serial]
    exact hv.compose hu
  | both u v hu hv =>
    rw [Net.guard, Net.full, Net.full, table_parallel, table_parallel]
    exact hu.tensor hv
  | wires u i o hu =>
    rw [Net.guard, Net.full, Net.full, table_route, table_route]
    exact hu.reroute o i

theorem lower_full (u : Net G J A B) (h : J → Bool) {L : Pull T A B}
    (hl : L ∈ (u.guard a).full ((G.guard a).intact J) h) :
    a.lowerPull L ∈ u.full (G.intact J) h := by
  apply reflect_mem
  change matrix ((a.pack A).adjoint.map.comp (L.comp (a.unpack B).adjoint.map)) ∈
    table (u.full (G.intact J) h)
  rw [matrix_comp, matrix_comp, matrix_pack, matrix_unpack]
  exact (full_fit a u h).remove (fun _ => rfl) (fun _ => rfl) (inside hl)

end

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Align
import FTQCLean.FT.AharonovBenOr.Network.Response.Independent

/-!
# Physical execution with arbitrary linear replacements

A replacement need not preserve positivity or mass. Evaluation is
linear at each location which occurs once. This lets one keep
differences as maps rather than decompose them into channels.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
theorem forward_product (L : Device Q A B) (R : Device Q C D) :
    pullPair L.map R.map = (tensorDevice L R).map := by
  apply pull_ext
  intro M N
  rw [pullPair_apply]
  suffices h : ∀ (U : Act Q (side A C) (side A C)),
      (tensorDevice L R).map U =
        (((L.prod R).map (U.submatrix (split A C Q).symm (split A C Q).symm))).submatrix
          (split B D Q) (split B D Q) by
    have he : (beside M N).submatrix (split A C Q).symm (split A C Q).symm = M ⊗ₖ N := by
      ext x y
      simp only [beside, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rw [h, he, KrausFamily.map_prod]
    rfl
  intro U
  let i := (split A C Q).symm
  let V := U.submatrix i i
  have he : V.submatrix (split A C Q) (split A C Q) = U := by
    ext x y
    simp only [V, i, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change _ = ((L.prod R).map V).submatrix _ _
  conv_lhs => rw [← he]
  ext x y
  simp only [tensorDevice, KrausFamily.map_apply, KrausFamily.reindex, Matrix.sum_apply,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_apply]

theorem forward_route (L : Device Q A B) (i : C ≃ A) (o : D ≃ B) :
    realign o i L.map = (L.reindex (move Q i) (move Q o)).map := by
  apply LinearMap.ext
  intro M
  rw [← move_back i M, realign_eq]
  ext x y
  simp only [rename, KrausFamily.map_apply, KrausFamily.reindex, Matrix.sum_apply,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_apply]

abbrev Patch (G : Alphabet Q) (J : Type) :=
  J → ∀ g, Pull Q (G.output g) (G.input g)

namespace Net

def evaluate (d : Patch G J) : {A B : Ports} → Net G J A B → Pull Q B A
  | _, _, .gate j g => d j g
  | _, _, .thenDo u v => (v.evaluate d).comp (u.evaluate d)
  | _, _, .both u v => pullPair (u.evaluate d) (v.evaluate d)
  | _, _, .wires u i o => realign o i (u.evaluate d)

def switches (a : J → Bool) (d : Hardware G J) : Patch G J :=
  fun j g => (if a j then d.replace j g else G.gate g).map

theorem evaluate_run (u : Net G J A B) (a : J → Bool) (d : Hardware G J) :
    u.evaluate (switches a d) = (u.run a d).map := by
  induction u with
  | gate => rfl
  | thenDo u v ih jh =>
    rw [evaluate, run, ih, jh]
    exact LinearMap.ext fun _ => (KrausFamily.map_comp _ _ _).symm
  | both u v ih jh => rw [evaluate, run, ih, jh, forward_product]
  | wires u i o ih => rw [evaluate, run, ih, forward_route]

theorem evaluate_eq {u : Net G J A B} {d e : Patch G J}
    (h : ∀ j ∈ u.events, d j = e j) : u.evaluate d = u.evaluate e := by
  induction u with
  | gate j g => exact congrFun (h j (by simp [events])) g
  | thenDo u v ih jh | both u v ih jh =>
    rw [evaluate, evaluate, ih (fun j hj => h j (by simp [events, hj])),
      jh (fun j hj => h j (by simp [events, hj]))]
  | wires u i o ih => rw [evaluate, evaluate, ih h]

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction

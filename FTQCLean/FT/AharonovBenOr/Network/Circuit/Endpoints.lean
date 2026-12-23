/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Interface

/-!
# Endpoints of a simulated network

A nonsparse child can implement an arbitrary joint operator on its
own ports. The matrix units prove the full-space case, without any
factorization assumption on the fault. At the two external ends we
can strip comparison maps even next to a bad vertex.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

theorem bank_single (x : Wire A Q) (y : Wire A X) :
    bank (fun i => Matrix.single (x i) (y i) (1 : ℂ)) = Matrix.single x y (1 : ℂ) := by
  ext u v
  simp only [bank, Matrix.piKron_apply, Matrix.single_apply, Fintype.prod_boole,
    forall_and, ← funext_iff]

theorem Boundary.broken (b : Boundary Q X) (q : Q) (V : Space X B A) :
    V ≤ b.through (Broken A) (Broken B) ⊤ := by
  intro T _
  rw [Matrix.matrix_eq_sum_single T]
  refine Submodule.sum_mem _ fun y _ => Submodule.sum_mem _ fun x _ => ?_
  let i : Wire A Q := fun _ => q
  let j : Wire B Q := fun _ => q
  have h := b.factor (U := ⊤)
    (Allows.broken _ (fun t => Matrix.single (i t) (x t) (1 : ℂ)))
    (Allows.broken _ (fun t => Matrix.single (y t) (j t) (1 : ℂ)))
    (Submodule.mem_top : Matrix.single j i (T y x) ∈ (⊤ : Space Q B A))
  rwa [bank_single, bank_single, Matrix.single_mul_single_same, Matrix.single_mul_single_same,
    one_mul, mul_one] at h

def Fits.bad (b : Boundary Q X) (q : Q) (V : Space X B A) : Fits b ⊤ V where
  input := Broken A
  output := Broken B
  before := by intro _ _ _ _; exact Submodule.mem_top
  after := by intro _ _ _ _; exact Submodule.mem_top
  inside := b.broken q V

def Fits.good {b : Boundary Q X} {U : Space Q B A} {V : Space X B A}
    (h : V ≤ b.through (Clean A) (Clean B) U) : Fits b U V :=
  ⟨_, _, right_clean U, left_clean U, h⟩

variable {b : Boundary Q X} {U : Space Q B A} {V : Space X B A}

theorem Fits.remove (h : Fits b U V) {L : B → Mat Q X} {R : A → Mat X Q}
    (hl : ∀ j, b.read (L j)) (hr : ∀ i, b.write (R i)) {T : Act X B A} (ht : T ∈ V) :
    bank L * T * bank R ∈ U := by
  refine Submodule.span_induction (p := fun S _ => bank L * S * bank R ∈ U) ?_ ?_ ?_ ?_
    (h.inside ht)
  · rintro _ ⟨D, E, G, hd, he, hg, rfl⟩
    obtain ⟨a, m, ha, hm, hom⟩ := b.splice (Allows.clean hl) he
    obtain ⟨n, c, hn, hc, him⟩ := b.splice hd (Allows.clean hr)
    obtain ⟨x, hx⟩ := scalar_bank ha
    obtain ⟨y, hy⟩ := scalar_bank hc
    have hm' := h.before (h.after hg hm) hn
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hom, Matrix.mul_assoc _ (bank D),
      him, hx, hy, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact U.smul_mem _ (U.smul_mem _ hm')
  · simp
  · intro S T _ _ hs ht
    rw [Matrix.mul_add, Matrix.add_mul]
    exact U.add_mem hs ht
  · intro c T _ ht
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact U.smul_mem _ ht

end

end FTQCLean.AharonovBenOr.LevelReduction

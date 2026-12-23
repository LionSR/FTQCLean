/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Flow

/-!
# Removing comparison maps even on broken external wires
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {c : Code Q S} {a : A → ℕ} {b : B → ℕ} {d : C → ℕ} {f : F → ℕ}

variable {U : Space Q B A} {V : Space (words S Q) B A}

theorem Fit.remove (h : Fit c a b U V) {L : B → Mat Q (words S Q)} {R : A → Mat (words S Q) Q}
    (hl : ∀ j, (cut c (b j)).read (L j)) (hr : ∀ i, (cut c (a i)).write (R i))
    {T : Act (words S Q) B A} (ht : T ∈ V) :
    bank L * T * bank R ∈ U := by
  refine Submodule.span_induction (p := fun S _ => bank L * S * bank R ∈ U) ?_ ?_ ?_ ?_
    (h.inside ht)
  · rintro _ ⟨D, E, G, hd, he, hg, rfl⟩
    obtain ⟨a, m, ha, hm, hom⟩ :=
      splice (β := h.output) (α := Clean B) (fun j _ => hl j) he
    obtain ⟨n, c, hn, hc, him⟩ := splice (β := Clean A) hd (fun i _ => hr i)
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

def Fit.uniform (h : Fit c a b U V) (ha : ∀ i, k ≤ a i) (hb : ∀ i, b i ≤ k) :
    Fits (cut c k) U V where
  input := h.input
  output := h.output
  before := h.before
  after := h.after
  inside := by
    refine h.inside.trans (Submodule.span_mono ?_)
    rintro _ ⟨L, T, F, hL, hT, hF, rfl⟩
    refine ⟨L, T, F, ?_, ?_, hF, rfl⟩
    · intro i hi
      obtain ⟨D, hd, he⟩ := hL i hi
      exact ⟨D, fun _ ht => hd _ (sector_mono c (ha i) ht), he⟩
    intro i hi
    obtain ⟨D, hd, he⟩ := hT i hi
    exact ⟨D, sector_mono c (hb i) hd, he⟩

theorem upper (hl : 1 ≤ ℓ) (g : B → Rule J m 1) (r : Record J m) (i : B) :
    level ℓ g r i ≤ ℓ := by
  unfold level
  split <;> omega

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

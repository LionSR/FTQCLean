/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.BlockCut

/-!
# Blank preparation on its own physical ledger
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def blanks (c : Code Q S) (a : Q) (k : ℕ) : Space Q S start :=
  Submodule.span ℂ {M | ∃ T ∈ sector c k, M = T * loadWord (A := one) (fun _ => a)}

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q ℓ)

theorem prepare_branch (hn : n * ℓ ≤ k) (hk : k ≤ q) {M : Act Q S start}
    (hm : Branch h.prepare n M) : M ∈ blanks h.code W.blank k := by
  let _ := h.universal.alphabet_size
  have he := h.prepareSpread.encoded (by rw [Matrix.conjTranspose_one, Matrix.one_mul])
    h.zero.channel (hn.trans hk) hm
  rw [Matrix.mul_one] at he
  refine Submodule.span_induction (p := fun T _ => T ∈ blanks h.code W.blank k)
    ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _)
    (fun a _ _ => Submodule.smul_mem _ a) he
  rintro _ ⟨s, hs, d, b, _, rfl⟩
  rw [KrausFamily.single_op, patch_mul]
  exact Submodule.subset_span ⟨_, patch_mem _ ((Limited.card hs).trans hn) d b, rfl⟩

def prepareRows := schedule h.prepare h.prepareSpread.choose

theorem physical_prepare (hk : k ≤ q) :
    let z := h.prepareRows
    ∀ (F : Finset z.net.Live), F.card * ℓ ≤ k →
    ∀ (d : z.Fault F) (i : (z.operate (z.flags F) d).Index),
      (z.operate (z.flags F) d).op i ∈ blanks h.code W.blank k := by
  intro z F hn d i
  have hv : histories h.prepare F.card ≤ blanks h.code W.blank k :=
    Submodule.span_le.mpr (fun _ hm => h.prepare_branch hn hk hm)
  exact hv (operated_branch h.prepare h.prepareSpread.choose F d i)

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.StrictMargin
import FTQCLean.FT.AharonovBenOr.Computation.Code.CopyVote
import FTQCLean.FT.AharonovBenOr.Computation.Code.InputCost

/-!
# Readout from a correctable incoming block with a noisy leading recovery
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

def finish : Script G.clocked S S := h.recovery.thenDo h.decode

theorem finish_timed : h.finish.Timed := ⟨h.repairTime, h.readSpread.choose⟩

theorem finish_branch (hk : k + n ≤ q) {M : Act Q S S} (hm : Branch h.finish n M)
    {T : Act Q S one} (ht : T ∈ sector h.code k) :
    M * T ∈ copiesSpace Q S n := by
  let _ := h.universal.alphabet_size
  obtain ⟨a, b, L, R, rfl, hl, hr, rfl⟩ := hm
  have hy := h.readSpread.input h.code.gram h.copies.channel hr
    (show b + a ≤ a + b by omega) (by simpa using (show a + b ≤ q by omega))
    (h.unit_spread (by omega) hl ht)
  rw [Matrix.mul_assoc]
  rwa [mul_one] at hy

theorem finish_operator (hk : k + n ≤ q) {M : Act Q S S} (hm : M ∈ histories h.finish n)
    {T : Act Q S one} (ht : T ∈ sector h.code k) :
    M * T ∈ copiesSpace Q S n := by
  let V := copiesSpace Q S n
  refine Submodule.span_induction (p := fun P _ => P * T ∈ V)
    (fun _ hp => h.finish_branch hk hp ht) ?_ ?_ ?_ hm
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.add_mul]
    exact V.add_mem hx hy
  intro c x _ hx
  rw [Matrix.smul_mul]
  exact V.smul_mem c hx

def finishRows := schedule h.finish h.finish_timed

theorem finish_vote (k : ℕ) :
    let z := h.finishRows
    ∀ (F : Finset z.net.Live), k + F.card ≤ q →
    ∀ (d : z.Fault F) (j : (z.operate (z.flags F) d).Index)
      (T : Act Q S one), T ∈ sector h.code k →
    ∀ (x : Wire S Q) (a : Wire one Q), ((z.operate (z.flags F) d).op j * T) x a ≠ 0 →
    ∀ (t : Finset S), F.card + t.card ≤ q →
    ∀ (y : Wire S Q), (∀ i ∉ t, x i = y i) → Reader.voteRow S W.blank y = oneBasis Q a := by
  intro z F hk d j T ht x a hx t hb y hy
  exact copy_vote W.blank
    (h.finish_operator hk (operated_branch h.finish h.finish_timed F d j) ht)
    x a hx y t hy (by have := h.margin; omega)

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Windows
import FTQCLean.FT.Erasure.Capacity.ReadChannel
import FTQCLean.Stabilizer.ErrorStructure.Erasure.BlockRepetition
import FTQCLean.FT.Noise.TailBounds.RunAvoidance

/-!
# Repetition blocks in correlated erasures

A block contributes its probability of complete survival minus its
probability of complete loss. On an open line the interior blocks admit
an exact evaluation by the renewal equation. No independence between
blocks is assumed. Adjacent blocks generally read some of the same triggers.
-/

open Finset PatternLoss RunAvoidance

/-- For any pattern law, intermediate erasure counts cancel exactly. -/
theorem PatternLoss.netLogical_repetition {κ ι Ω : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [Fintype Ω] (loss : Ω → Finset ι) (B : RepetitionBlocks κ ι) {w : Ω → ℝ}
    (hw : ∑ a, w a = 1) :
    netLogical loss B.code w = ∑ i,
      ((∑ a with Disjoint (B.block i) (loss a), w a) -
       (∑ a with B.block i ⊆ loss a, w a)) := by
  classical
  have h (a : Ω) :
      (B.code.logicalCount (loss a) : ℝ) + (B.full (loss a)ᶜ).card =
        Fintype.card κ + ((B.full (loss a)).card : ℝ) := by
    exact_mod_cast B.logicalCount (loss a)
  have he := sum_congr (s₁ := univ) rfl fun a _ => congrArg (w a * ·) (h a)
  simp only [mul_add, sum_add_distrib] at he
  rw [← sum_mul, hw, one_mul, sum_siteRate (fun a => B.full (loss a)ᶜ),
    sum_siteRate (fun a => B.full (loss a))] at he
  simp only [siteRate, RepetitionBlocks.mem_full, subset_compl_iff_disjoint_right] at he
  rw [netLogical, B.numLogical, sum_sub_distrib, meanLogical]
  linarith

namespace HazardLoss.Line

variable {n w m : ℕ} {p : ℝ} {j : Fin (n + 1 - m)}

private def segment (hl : w ≤ j.val + 1) (hr : j.val + m + w ≤ n + 1) :
    Fin (m + w - 1) ↪ Fin (n + 1 - w) where
  toFun u := ⟨j.val + 1 - w + u.val, by omega⟩
  inj' := fun u v h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem segment_val (hl : w ≤ j.val + 1) (hr : j.val + m + w ≤ n + 1)
    (u : Fin (m + w - 1)) : (segment hl hr u).val = j.val + 1 - w + u.val := rfl

private theorem touching_window (hw : 0 < w) (hm : 0 < m)
    (hl : w ≤ j.val + 1) (hr : j.val + m + w ≤ n + 1) :
    touching (window n w) (window n m j) = univ.map (segment hl hr) := by
  ext l
  simp only [mem_touching, mem_window, mem_map, mem_univ, true_and, Fin.ext_iff, segment_val]
  constructor
  · rintro ⟨i, hi, hi'⟩
    exact ⟨⟨l.val - (j.val + 1 - w), by omega⟩, by dsimp only; omega⟩
  · rintro ⟨u, hu⟩
    refine ⟨⟨max j.val l.val, by omega⟩, ?_, ?_⟩ <;> dsimp only <;> omega

/-- An interior m-site block survives exactly if all m+w−1 relevant
triggers stay off. -/
theorem block_survival (hw : 0 < w) (hm : 0 < m)
    (hl : w ≤ j.val + 1) (hr : j.val + m + w ≤ n + 1) (p : ℝ) :
    (∑ A with Disjoint (window n m j) (lost (window n w) A), faultWeight (fun _ => p) A) =
      (1 - p) ^ (m + w - 1) := by
  rw [survival, touching_window hw hm hl hr, prod_const, card_map, card_univ, Fintype.card_fin]

private theorem full_iff_hits (hw : 0 < w)
    (hl : w ≤ j.val + 1) (hr : j.val + m + w ≤ n + 1) (A : Finset (Fin (n + 1 - w))) :
    window n m j ⊆ lost (window n w) A ↔
      Hits w (m + w - 1) ((univ.filter fun u => segment hl hr u ∈ A).map Fin.valEmbedding) := by
  constructor
  · intro hs a ha
    let i : Fin n := ⟨j.val + a, by omega⟩
    have hi : i ∈ window n m j := mem_window.2 (by dsimp [i]; omega)
    obtain ⟨l, hlA, hil⟩ := (mem_lost _).1 (hs hi)
    rw [mem_window] at hil
    dsimp [i] at hil
    let u : Fin (m + w - 1) := ⟨l.val - (j.val + 1 - w), by omega⟩
    have hu : segment hl hr u = l := Fin.ext (by rw [segment_val]; dsimp only [u]; omega)
    refine ⟨u.val, mem_map.2 ⟨u, mem_filter.2 ⟨mem_univ _, hu.symm ▸ hlA⟩, rfl⟩, ?_⟩
    dsimp [u]
    omega
  · intro hh i hi
    rw [mem_window] at hi
    obtain ⟨b, hb, hu⟩ := hh (i.val - j.val) (by omega)
    obtain ⟨u, ha, rfl⟩ := mem_map.1 hb
    rw [Fin.valEmbedding_apply] at hu
    refine (mem_lost _).2 ⟨segment hl hr u, (mem_filter.1 ha).2, mem_window.2 ?_⟩
    rw [segment_val]
    omega

/-- Complete loss means no run of w clear triggers within those
m+w−1 slots. -/
theorem block_loss (hw : 0 < w) (hl : w ≤ j.val + 1) (hr : j.val + m + w ≤ n + 1)
    (hp : p < 1) :
    (∑ A with window n m j ⊆ lost (window n w) A, faultWeight (fun _ => p) A) =
      mass w (p / (1 - p)) (m + w - 1) * (1 - p) ^ (m + w - 1) := by
  classical
  have h := sum_faultWeight_comp (segment hl hr) (fun _ => p)
    (fun U => if Hits w (m + w - 1) (U.map Fin.valEmbedding) then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, ← full_iff_hits hw hl hr] at h
  rw [← prob_hits_eq hp]
  exact h

private theorem packed_end (hm : 0 < m) (a : Fin ((n - 2 * (w - 1)) / m)) :
    w - 1 + a.val * m + m + w ≤ n + 1 := by
  have ha := (Nat.le_div_iff_mul_le hm).1 a.isLt
  rw [Nat.succ_mul] at ha
  omega

private def start (hm : 0 < m) (a : Fin ((n - 2 * (w - 1)) / m)) : Fin (n + 1 - m) :=
  ⟨w - 1 + a.val * m, by
    have h := (Nat.le_div_iff_mul_le hm).1 a.isLt
    rw [Nat.succ_mul] at h
    omega⟩

/-- Tile the interior with m-site blocks. The two edges and the
leftover sites are fixed ancillas. -/
def packed (n w : ℕ) (hm : 0 < m) : RepetitionBlocks (Fin ((n - 2 * (w - 1)) / m)) (Fin n) where
  block a := window n m (start hm a)
  nonempty a := card_pos.1 (by rw [card_window]; exact hm)
  disjoint := by
    intro a b hab
    refine disjoint_left.2 fun i ha hb => ?_
    rw [mem_window] at ha hb
    dsimp only [start] at ha hb
    rcases lt_or_gt_of_ne hab with h | h
    · have he := Nat.mul_le_mul_right m (show a.val + 1 ≤ b.val from h)
      rw [Nat.add_mul, one_mul] at he
      omega
    · have he := Nat.mul_le_mul_right m (show b.val + 1 ≤ a.val from h)
      rw [Nat.add_mul, one_mul] at he
      omega

theorem packed_interior (hw : 0 < w) (hm : 0 < m)
    {a : Fin ((n - 2 * (w - 1)) / m)} {i : Fin n}
    (hi : i ∈ (packed n w hm).block a) : w ≤ i.val + 1 ∧ i.val + w ≤ n := by
  change i ∈ window n m (start hm a) at hi
  rw [mem_window] at hi
  dsimp only [start] at hi
  have := packed_end hm a
  omega

/-- Net logical qubits per interior repetition block. -/
noncomputable def repetitionGain (w : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  (1 - mass w (p / (1 - p)) (m + w - 1)) * (1 - p) ^ (m + w - 1)

/-- Exact finite count, including all edge and divisibility effects. -/
theorem netLogical_packed (n : ℕ) (hw : 0 < w) (hm : 0 < m) (hp : p < 1) :
    netLogical (lost (window n w)) (packed n w hm).code (faultWeight (fun _ => p)) =
      ((n - 2 * (w - 1)) / m : ℕ) * repetitionGain w p m := by
  rw [netLogical_repetition _ _ (sum_faultWeight _)]
  have he (a : Fin ((n - 2 * (w - 1)) / m)) :
      (∑ A with Disjoint ((packed n w hm).block a) (lost (window n w) A),
        faultWeight (fun _ => p) A) -
      (∑ A with (packed n w hm).block a ⊆ lost (window n w) A, faultWeight (fun _ => p) A) =
      repetitionGain w p m := by
    have hl : w ≤ (start hm a).val + 1 := by dsimp only [start]; omega
    have hr : (start hm a).val + m + w ≤ n + 1 := packed_end hm a
    rw [repetitionGain, sub_mul, one_mul]
    exact congrArg₂ (· - ·) (block_survival hw hm hl hr p) (block_loss hw hl hr hp)
  simp_rw [he]
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]

end HazardLoss.Line

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.TimeReadout

/-!
# Last-location obstruction and recovery with stationary terminal patch data

The decoded bit alone need not restore the returned patches. An explicit
repair is to reserve a suffix of physical scans with stationary patch data.
Bridge X errors and faulty bulk/seam reports are still permitted throughout
the suffix. The final outgoing frame must be free of additional faults.
-/

open Matrix Finset Function
open LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Persistent (shift)

namespace LatticeSurgery.Seam.Time

variable {m T : ℕ}

/-- A single X after the recorded bridge frame has the same complete
transcript as a clean branch. On encoded 00 it reverses the returned ZZ
eigenvalue. Both branches survive for every bridge word. -/
theorem final_obstruction (r : Row m) (T : ℕ) :
    let h := {quiet m T with terminal := Persistent.patchBit r}
    let o := tape (quiet m T) 0
    h.cost = 1 ∧ tape h 0 = o ∧ ∀ t : Fin m → F2,
      let good := finished (quiet m T) o t *ᵥ basis m 0 0
      let bad := finished h o t *ᵥ basis m 0 0
      good ≠ 0 ∧ bad ≠ 0 ∧ Split.parityProj m 0 *ᵥ good = good ∧
        Split.parityProj m 0 *ᵥ bad = 0 := by
  dsimp only
  let h := {quiet m T with terminal := Persistent.patchBit r}
  have eq : tape h 0 = tape (quiet m T) 0 := rfl
  refine ⟨?_,eq,fun t => ?_⟩
  · simp [History.cost,quiet,Persistent.patchBit,hammingNorm_single _ (by decide : (1 : F2) ≠ 0)]
  have support (g : History m T) : finished g (tape g 0) t *ᵥ basis m 0 0 ≠ 0 := by
    rw [basis_support,seed_tape]; simp [bit]
  have basisP (b : F2) : Split.parityProj m b *ᵥ basis m 0 0 =
      if 0 = b then basis m 0 0 else 0 := by
    simpa only [Split.parityProj,basis,zero_add] using zzMerge_action_on_basis
      (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m) b 0 0
  have zeroBit : bit (0 : Rows m) = 0 := by simp [bit]
  refine ⟨support _,eq ▸ support h,?_,?_⟩
  · rw [finished_tape _ _ _ (Persistent.basis_encoded m 0 0)]
    have out : outgoing (quiet m T) = 0 := by simp [outgoing,quiet,patch,accumulated]
    rw [out,zeroBit,basisP,ite_eq_left rfl]
    simp only [shift,GenPauli.ofX_zero,map_one,Matrix.one_mulVec,Matrix.mulVec_smul,
      basisP,ite_true]
  · change Split.parityProj m 0 *ᵥ (finished h _ t *ᵥ _) = 0
    rw [← eq,finished_tape _ _ _ (Persistent.basis_encoded m 0 0)]
    have out : outgoing h = Persistent.patchBit r := by simp [outgoing,h,quiet,patch,accumulated]
    rw [out,zeroBit,basisP,ite_eq_left rfl,Matrix.mulVec_smul,
      Matrix.mulVec_mulVec _ (Split.parityProj m 0) (shift _),
      Persistent.parity_shift,← Matrix.mulVec_mulVec]
    simp [basisP]

/-- Data X errors on patch sites are excluded strictly after start;
the first suffix slice can itself carry data faults. -/
def Stationary (h : History m T) (start : Fin (T + 1)) : Prop :=
  ∀ i, start < i → patch (h.data i) = 0

theorem stable_suffix (h : History m T) (start : Fin (T + 1)) (stable : Stationary h start)
    (i : Fin (T + 1)) (mem : start ≤ i) : patch (accumulated h i) = patch (lastData h) := by
  have fixed (j : Fin (T + 1)) (ok : start ≤ j) :
      patch (accumulated h j) = patch (accumulated h start) := by
    induction j using Fin.induction with
    | zero => rw [Fin.le_zero_iff.mp ok]
    | succ j ih =>
      rcases eq_or_lt_of_le ok with eq|lt
      · rw [eq]
      · rw [accumulated_succ]
        change patch (h.data j.succ) + patch (accumulated h j.castSucc) = _
        rw [stable _ lt,zero_add]
        exact ih (Fin.le_castSucc_iff.mpr lt)
  exact (fixed i mem).trans (fixed _ (Fin.le_last start)).symm

/-- Whole-word Hamming disagreement across the reserved suffix. A round
with several bad inherited reports contributes one in this comparison. -/
def mismatch (o : Tape m T) (start : Fin (T + 1)) (w : Early.OldWord m) : ℕ :=
  ∑ i ∈ Ici start, if o i ∘ Sum.inl = w then 0 else 1

noncomputable def terminalWord (o : Tape m T) (start : Fin (T + 1)) : Early.OldWord m :=
  argminOn (mismatch o start) Set.univ ⟨0,Set.mem_univ _⟩

theorem terminalWord_correct (h : History m T) (s : Rows m) (start : Fin (T + 1))
    (stable : Stationary h start)
    (enough : 2 * (∑ i ∈ Ici start, hammingNorm (h.flip i)) < (Ici start).card) :
    terminalWord (tape h s) start = Early.oldWord (patch (lastData h)) := by
  let o := tape h s
  let w := Early.oldWord (patch (lastData h))
  let c := terminalWord o start
  have bound : mismatch o start w ≤ ∑ i ∈ Ici start, hammingNorm (h.flip i) := by
    apply sum_le_sum
    intro i hi
    split
    · exact Nat.zero_le _
    · rename_i bad
      by_contra! zero
      have err : h.flip i = 0 := hammingNorm_eq_zero.mp (by omega)
      apply bad
      change (expected s (accumulated h i) + h.flip i) ∘ Sum.inl = w
      rw [err,add_zero]
      exact congrArg Early.oldWord (stable_suffix _ _ stable i (mem_Ici.mp hi))
  have best : mismatch o start c ≤ mismatch o start w := argminOn_le _ Set.univ (Set.mem_univ w)
  change c = w
  by_contra ne
  have count : (Ici start).card ≤ mismatch o start c + mismatch o start w := by
    unfold mismatch
    rw [← sum_add_distrib,card_eq_sum_ones]
    apply sum_le_sum
    intro i _
    by_cases eq : o i ∘ Sum.inl = c
    · simp [eq,ne]
    · simp [eq]
  omega

/-- Apply the X correction inferred only from the suffix reports, after
the physical split and its observed Z frame. -/
noncomputable def repaired (h : History m T) (o : Tape m T) (t : Fin m → F2)
    (start : Fin (T + 1)) :=
  let c := Early.correction (terminalWord o start)
  ((Early.xLayer c).kraus QuantumCircuit.KrausGate.ev (Early.xIndex c)).submatrix input input *
    finished h o t

/-- Exact repaired branch, with its history-dependent phase, on any encoded input.
Every read, even the last inherited read in the suffix, may report wrongly. -/
theorem repaired_apply (h : History m T) (o : Tape m T) (t : Fin m → F2)
    (start : Fin (T + 1)) (stable : Stationary h start) (terminal : h.terminal = 0)
    (radius : 2 * h.cost < distance m T)
    (enough : 2 * (∑ i ∈ Ici start, hammingNorm (h.flip i)) < (Ici start).card)
    {ψ : Early.Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    repaired h o t start *ᵥ ψ = if o = tape h (seed h o) then
      Split.scalar (seed h o + syndrome (lastData h)) t •
        (Split.parityProj m (decode o) *ᵥ ψ) else 0 := by
  rw [repaired]
  dsimp only
  rw [Early.xLayer_kraus,← Matrix.mulVec_mulVec,finished_apply _ _ _ enc]
  split
  · rename_i fit
    let p := patch (lastData h)
    have observed : terminalWord o start = Early.oldWord p :=
      (congrArg (terminalWord · start) fit).trans (terminalWord_correct h _ start stable enough)
    have tag : decode o = bit (seed h o) := (congrArg decode fit).trans (decode_tape _ _ radius)
    have small : 2 * hammingNorm p < m + 1 := by
      have w := (norm_patch _).trans (norm_accumulated h (Fin.last T))
      have d := (lt_min_iff.mp radius).1
      unfold History.cost at d
      change hammingNorm p ≤ _ at w
      omega
    have stab := (Early.bounded_residual p _ (Early.correction_spec p).1
      (Early.correction_spec p).2 small).1
    rw [observed,tag,Matrix.mulVec_smul,outgoing,terminal,zero_add,Matrix.mulVec_mulVec _ (shift _)]
    have fixed := StabCode.mem_codeSpace.mp (Split.projected_mem (bit (seed h o)) enc) _ stab
    rw [← map_mul,← GenPauli.ofX_add]
    exact congrArg (_ • ·) fixed
  · simp

theorem repaired_reference {R : Type} (Ψ : Matrix (Early.Word m) R ℂ)
    (enc : ∀ j, Ψ.col j ∈ (incoming m).codeSpace) (h : History m T) (o : Tape m T)
    (t : Fin m → F2) (start : Fin (T + 1)) (stable : Stationary h start)
    (terminal : h.terminal = 0) (radius : 2 * h.cost < distance m T)
    (enough : 2 * (∑ i ∈ Ici start, hammingNorm (h.flip i)) < (Ici start).card) :
    repaired h o t start * Ψ = if o = tape h (seed h o) then
      Split.scalar (seed h o + syndrome (lastData h)) t •
        (Split.parityProj m (decode o) * Ψ) else 0 := by
  ext x j
  have hcol := congrFun (repaired_apply h o t start stable terminal radius enough (enc j)) x
  split
  · rename_i ok; rw [ite_eq_left ok] at hcol; exact hcol
  · rename_i bad; rw [ite_eq_right bad] at hcol; exact hcol

end LatticeSurgery.Seam.Time

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cat.Noise
import FTQCLean.FT.Gadget.CliffordMeasurement.QuditVerifiedCat

/-!
# Using the measured cat for fault-tolerant extraction

A proposed history with the observed flags supplies an X frame for the output
arms. Relative to this frame the entire quantum state passes the usual cat filter
with cost the *union* of actual and proposed fault locations. On every honest
record the clean frame therefore gives unit spread at all fault weights. Even
on a corrupted record one can minimize the local explanation cost, giving a
factor two without rejection. Joint decoding will instead compare histories
against shared detector constraints.

We use the cat filter of Gottesman §12.1.3, eq. (12.6), and the existing
transversal controlled-gate implementation of the measurement round in Lemma 13.5.
-/

open Finset Matrix Equiv PermutationCat QCode

namespace AtomArray.Transport.Cat

noncomputable section

variable {V : Type} {s r : ℕ} {p : Fin (s + 1) → Perm V} {τ : Perm (Fin s)}

/-- Clean paths have constant arms and hence the ideal parity record. -/
theorem parity_of_empty {q : Fin r → Perm V} {z : Fin r → V → F2} {P : Path V r}
    (h : Consistent q z ∅ P) : parity q (out P) = z := by
  have ht (j : Fin (r + 1)) : P j = P 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [← ih]
      funext i
      obtain ⟨k, rfl⟩ := (q j).surjective i
      exact (h.tip j k (notMem_empty _)).symm
  funext j i
  rw [parity, out, ht]
  simpa only [ht j.castSucc] using h.flag j i (notMem_empty _) (notMem_empty _)

/-- The ordinary binary cat and the dimension-two instance of the general
qudit cat coincide. -/
theorem catVec_eq (V : Type) [Fintype V] [DecidableEq V] :
    QuditCat.catVec 2 V = PauliFrame.CatMeasCircuit.catVec V := by
  rw [QuditCat.catVec, F2.sum_eq]
  rfl

theorem catCode_eq (V : Type) [Fintype V] [DecidableEq V] :
    QuditCat.catCode 2 V = CliffordCat.catCode V := by
  rw [QuditCat.catCode, CliffordCat.catCode, catVec_eq]

variable [Fintype V] [DecidableEq V]

/-- Apply the X frame given by a proposed output word. -/
def framed (p : Fin (s + 1) → Perm V) (τ : Perm (Fin s)) (E : Faults V s)
    (z : Record V s → F2) (x : V → F2) : (V → F2) → ℂ :=
  fun d => noisy p τ E z (d + x)

variable {z : Record V s → F2} {E : Faults V s} {F G : Finset (Loc V (s + 1))}
  {P : Path V (s + 1)}

/-- Without faults the two amplitudes must be equal. This separate argument
is necessary because support alone cannot certify a phase. -/
theorem framed_empty [Nonempty V] (hτ : ∀ j, τ j ≠ j)
    (hp : PermutationExpansion.Expands p) (hE : Supported p ∅ E)
    {x : V → F2} (hx : parity p x = decode z) :
    ∃ c : ℂ, framed p τ E z x = c • QuditCat.catVec 2 V := by
  obtain ⟨c, hc⟩ := noisy_empty p τ hE z
  refine ⟨c * scale V, ?_⟩
  funext d
  have he : d + x = x + (fun _ => (1 : F2)) ↔ d = 1 := by
    rw [add_comm x, add_left_inj]
    rfl
  have he' : d + x = x ↔ d = 0 := by simp
  simp only [framed, hc, Pi.smul_apply, branch_cat p τ hτ hp hx, he, he', catVec_eq,
    PauliFrame.CatMeasCircuit.catVec, Pi.add_apply, Pi.single_apply, smul_eq_mul]
  by_cases h0 : d = 0
  · simp [h0]
  · by_cases h1 : d = 1 <;> simp [h0, h1]

/-- **Full cat-filter theorem.** With a proposed history having the same
flags, the coherent output lies in the span of errors on at most one atom per
location in the union. This includes arbitrary phases and all fault weights. -/
theorem framed_mem [Nonempty V] (hτ : ∀ j, τ j ≠ j)
    (hp : PermutationExpansion.Expands p) (hE : Supported p F E)
    (hP : Consistent p (decode z) G P) :
    framed p τ E z (out P) ∈ filterSpace (X := fun _ : V => F2)
      (CliffordCat.catCode V) #(F ∪ G) := by
  rw [← catCode_eq]
  rcases Nat.eq_zero_or_pos #(F ∪ G) with h0 | h1
  · obtain ⟨rfl, rfl⟩ : F = ∅ ∧ G = ∅ := by simpa using h0
    obtain ⟨c, hc⟩ := framed_empty hτ hp hE (parity_of_empty hP)
    rw [hc, h0]
    exact Submodule.smul_mem _ c QuditCat.catVec_mem_filterSpace
  · refine QuditVerifiedCat.mem_filterSpace_of_support h1 fun d hd => ?_
    by_contra hne
    obtain ⟨Q, hQ, he⟩ := supported_path p τ hτ hE
      (show noisy p τ E z (d + out P) ≠ 0 from hne)
    obtain ⟨b, hb⟩ := hQ.same_record hP hp
    rw [he, add_assoc d (out P), F2.vec_add_self, add_zero] at hb
    refine hd ⟨b, ?_⟩
    simpa only [hammingNorm, Pi.add_apply, ne_eq, add_eq_zero_iff_eq_neg, F2.neg_eq] using hb

/-- When the flags are compatible with a clean history, unit spread holds
with no restriction on the actual number of faults. The record can be random. -/
theorem clean_frame_mem [Nonempty V] (hτ : ∀ j, τ j ≠ j)
    (hp : PermutationExpansion.Expands p) (hE : Supported p F E)
    {x : V → F2} (hx : parity p x = decode z) :
    framed p τ E z x ∈ filterSpace (X := fun _ : V => F2) (CliffordCat.catCode V) #F := by
  have hc := consistent_ideal p x
  rw [hx] at hc
  simpa only [out, union_empty] using framed_mem hτ hp hE hc

/-- **Controlled-involution measurement on the data.** Every cat arm couples to
one data site. The standard fault allowance includes gate and X-readout faults
in addition to the actual and proposed preparation locations. When the allowance
is zero the result is a scalar multiple of the reported ideal projector. -/
theorem measured [Nonempty V] (hτ : ∀ j, τ j ≠ j)
    (hp : PermutationExpansion.Expands p) (hE : Supported p F E)
    (hP : Consistent p (decode z) G P)
    {U : V → Matrix F2 F2 ℂ} (hU : ∀ i, U i * U i = 1) (m : V → F2)
    {T : Finset V} {A : V → Matrix (F2 × F2) (F2 × F2) ℂ} (hA : ∀ i ∉ T, A i = 1)
    {T' : Finset V} {B : V → Matrix F2 F2 ℂ} (hB : ∀ i ∉ T', B i = 1) :
    IsCliffRound (Matrix.piKron U) (#(F ∪ G) + #T + #T') (∑ i, m i)
      (CliffordCat.round U (framed p τ E z (out P)) A B m) :=
  CliffordCat.round_isCliffRound hU m (framed_mem hτ hp hE hP) hA hB

/-- **One online frame per record, with no rejection.** Choose the least-cost
explanation of the private flags alone. The factor two is avoided by keeping
`framed_mem` in pairwise form for joint decoding. Here the frame is chosen
before and independently of the actual fault sets and operators. -/
theorem online_frame [Nonempty V] (hτ : ∀ j, τ j ≠ j)
    (hp : PermutationExpansion.Expands p) (z : Record V s → F2) :
    ∃ x : V → F2, ∀ {F : Finset (Loc V (s + 1))} {E : Faults V s}, Supported p F E →
      framed p τ E z x ∈ filterSpace (X := fun _ : V => F2)
        (CliffordCat.catCode V) (2 * #F) := by
  classical
  have h : ∃ n : ℕ, ∃ (G : Finset (Loc V (s + 1))) (P : Path V (s + 1)),
      Consistent p (decode z) G P ∧ #G = n :=
    ⟨_, univ, 0, ⟨fun _ _ hi => (hi (mem_univ _)).elim,
      fun _ _ hi => (hi (mem_univ _)).elim⟩, rfl⟩
  obtain ⟨B, P, hP, hn⟩ := Nat.find_spec h
  refine ⟨out P, ?_⟩
  intro F E hE
  by_cases hz : ∃ d, noisy p τ E z d ≠ 0
  · obtain ⟨d, hd⟩ := hz
    obtain ⟨Q, hQ, -⟩ := supported_path p τ hτ hE hd
    have hb : #B ≤ #F := hn.trans_le (Nat.find_min' h ⟨F, Q, hQ, rfl⟩)
    exact filterSpace_mono _ ((card_union_le F B).trans (by omega))
      (framed_mem hτ hp hE hP)
  · push Not at hz
    rw [show framed p τ E z (out P) = 0 from funext fun _ => hz _]
    exact Submodule.zero_mem _

end

end AtomArray.Transport.Cat

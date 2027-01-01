/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleShotEngine.JunctionInput
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.CliffordLaw

/-!
# The rounds of the locations of the single-shot engine

The physical circuit of one run of the single-shot engine (`SingleShotBlocks.Phys.Spec`,
Gottesman `arXiv:1310.2984v3`, Sections 5–7) is written round after round. This file gives every
label its round (`Spec.timeRank`) and records the causal structure used when the pairs of later
gates are chosen from the records of earlier rounds (Gottesman, Section 6: the classical
controller acts on the outcomes of the measurements already made):

* the program of the engine with the pairs as inputs (`Spec.circJ`) is ordered by rounds;
* a location acting on a qubit of pair `c` belongs to a round no earlier than the injection
  round `Spec.pairRound c` of the pair;
* the controller's frame after gate `k` (`Spec.physFrame`) reads only records of rounds up to
  the measurement time of gate `k`, and only the frame corrections of the gates up to `k`.

## Main definitions

* `SingleShotBlocks.Phys.Spec.timeRank`: the round of a label; the final read-outs are at
  round `T`, the initial preparations at round `0`.

## Main statements

* `CSSTower.eq_or_le_of_mem_supp_unfoldFrom`: in the unfolding of a program ordered by a rank, a
  location acts on a lifetime started at rank at most its own, or on a lifetime current before
  the program.
* `SingleShotBlocks.Phys.Spec.pairwise_circProgJ`: the program of `Spec.circJ` is ordered by
  rounds.
* `SingleShotBlocks.Phys.Spec.pairRound_le_timeRank_of_mem_supp`: a location of `Spec.circJ`
  acting on a qubit of pair `c` is in a round no earlier than `Spec.pairRound c`.
* `SingleShotBlocks.Phys.Spec.physFrame_congr`: the frame after gate `k` depends only on the
  records of rounds up to the measurement time of gate `k` and on the frame corrections of the
  gates up to `k`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 5–7.
-/

open Finset CSSTower CSSTower.BlockProg CSSTower.ExtProg SingleShotCirc

/-! ### Lifetimes in the unfolding of an ordered program -/

namespace CSSTower

variable {Q L : Type} [DecidableEq Q]

/-- **Lifetimes in the unfolding of an ordered program**: in the unfolding of a program `P` whose
labels are ordered by a rank `rk`, a location acts on the lifetime `(q, l)` only if `l` is the
current lifetime of `q` before `P`, or `l` is a label of rank at most that of the location. -/
theorem eq_or_le_of_mem_supp_unfoldFrom (rk : L → ℕ) {P : List (L × Op Q)}
    (hP : P.Pairwise fun x y => rk x.1 ≤ rk y.1) {cur : Q → Option L}
    {y : L × Op (Q × Option L)} (hy : y ∈ unfoldFrom cur P) {q : Q} {l : L}
    (hn : (q, some l) ∈ y.2.supp) : cur q = some l ∨ rk l ≤ rk y.1 := by
  have hnext : ∀ (cur : Q → Option L) (l' : L) (op : Op Q),
      nextCur cur l' op q = some l → cur q = some l ∨ l = l' := by
    intro cur l' op h
    cases op with
    | prep p =>
      by_cases hq : q = p
      · subst hq
        simp only [nextCur, Function.update_self, Option.some.injEq] at h
        exact Or.inr h.symm
      · simp only [nextCur, Function.update_of_ne hq] at h
        exact Or.inl h
    | _ => exact Or.inl h
  induction P generalizing cur with
  | nil => simp at hy
  | cons x P ih =>
    rw [List.pairwise_cons] at hP
    rcases List.mem_cons.1 hy with rfl | hy
    · simp only [Op.supp_tagged, List.mem_map, Prod.mk.injEq] at hn
      obtain ⟨q', -, rfl, h⟩ := hn
      exact (hnext cur x.1 x.2 h).imp id fun e => by subst e; exact le_rfl
    · rcases ih hP.2 hy with h | h
      · refine (hnext cur x.1 x.2 h).imp id fun e => ?_
        obtain ⟨x', hx', g, rfl⟩ := mem_unfoldFrom hy
        subst e
        exact hP.1 x' hx'
      · exact Or.inr h

end CSSTower

namespace SingleShotCirc

variable {κ Q : Type} [Fintype Q] {T : ℕ}

/-- **The decoder's frame at round `n` reads the syndromes of the rounds before `n` only.** -/
theorem frameOfSyn_congr (HX : Matrix κ Q F2) (L : ℕ → (Q → F2) → Q → F2)
    (decS : (κ → F2) → (κ → F2) × (Q → F2)) {σ σ' : Fin T → κ → F2} :
    ∀ n, (∀ t : Fin T, (t : ℕ) < n → σ t = σ' t) →
      frameOfSyn HX L decS σ n = frameOfSyn HX L decS σ' n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have ih' := ih fun t ht => h t (Nat.lt_succ_of_lt ht)
    by_cases hn : n < T
    · rw [frameOfSyn, frameOfSyn, dite_eq_left hn, dite_eq_left hn, ih',
        h ⟨n, hn⟩ (Nat.lt_succ_self n)]
    · rw [frameOfSyn, frameOfSyn, dite_eq_right hn, dite_eq_right hn, ih']

end SingleShotCirc

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ)

/-! ### The round of a label -/

/-- **The round of a label**: round `t` for the engine cells of round `t`, the round boundary `b`
for a read-out at `b` (the final read-outs at `T`), the injection round `Spec.pairRound c` for the
encoding network and the injection waits of pair `c`, and `0` for the initial preparations. -/
def timeRank : E.Lab → ℕ
  | .inl (.inl (t, _, _)) => t
  | .inl (.inr (b, _)) => b
  | .inr (.inl (c, _)) => E.pairRound c
  | .inr (.inr (.inl (c, _))) => E.pairRound c
  | .inr (.inr (.inr (.inl (c, _)))) => E.pairRound c
  | .inr (.inr (.inr (.inr _))) => 0

variable [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The labels of round `t` have rank `t`. -/
theorem timeRank_of_mem_roundProg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.roundProg t) : E.timeRank x.1 = t := by
  simp only [roundProg, List.mem_append] at hx
  rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
  · obtain ⟨i, q, -, hq⟩ := fst_readSeg hx
    rw [hq]
    rfl
  · obtain ⟨c, hc, ⟨o, ho⟩ | ⟨pr, ho⟩ | ⟨o, ho⟩⟩ := fst_injSeg hx <;> rw [ho] <;> exact hc
  · obtain ⟨k, q, -, hq⟩ := fst_cnotSeg hx
    rw [hq]
    rfl
  · obtain ⟨k, e, q, -, hq⟩ := fst_linkSeg hx
    rw [hq]
    rfl
  · obtain ⟨i, q, -, -, -, hq⟩ := fst_gwaitSeg hx
    rw [hq]
    rfl
  · obtain ⟨i, -, ⟨q, J, -, hq⟩ | ⟨a, j, hq⟩⟩ := fst_extSeg hx <;> rw [hq] <;> rfl

omit [DecidableEq CX] [DecidableEq CZ] in
theorem timeRank_lt_of_mem_roundsUpTo {n : ℕ} {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.roundsUpTo n) : E.timeRank x.1 < n := by
  obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
  split_ifs at hx with h
  · rw [E.timeRank_of_mem_roundProg hx]
    exact List.mem_range.1 ht
  · simp at hx

omit [DecidableEq CX] [DecidableEq CZ] in
theorem pairwise_roundsUpTo (n : ℕ) :
    (E.roundsUpTo n).Pairwise fun x y => E.timeRank x.1 ≤ E.timeRank y.1 := by
  induction n with
  | zero => simp [roundsUpTo]
  | succ n ih =>
    rw [E.roundsUpTo_succ]
    refine List.pairwise_append.2 ⟨ih, ?_, fun x hx y hy => ?_⟩
    · split_ifs with h
      · exact List.pairwise_of_forall_mem_list fun x hx y hy => by
          rw [E.timeRank_of_mem_roundProg hx, E.timeRank_of_mem_roundProg hy]
      · exact List.Pairwise.nil
    · split_ifs at hy with h
      · rw [E.timeRank_of_mem_roundProg hy]
        exact (E.timeRank_lt_of_mem_roundsUpTo hx).le
      · simp at hy

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The program of the physical circuit is ordered by rounds.** -/
theorem pairwise_prog : E.prog.Pairwise fun x y => E.timeRank x.1 ≤ E.timeRank y.1 := by
  have hinit : ∀ x ∈ E.initSeg, E.timeRank x.1 = 0 := fun x hx => by
    obtain ⟨iq, -, rfl⟩ := List.mem_map.1 hx
    rfl
  have hfin : ∀ x ∈ E.finalSeg, E.timeRank x.1 = T := fun x hx => by
    obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
    split_ifs at hx
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
      rfl
    · simp at hx
  refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨List.pairwise_of_forall_mem_list
    fun x hx y hy => by rw [hinit x hx, hinit y hy], E.pairwise_roundsUpTo T,
      fun x hx y _ => by rw [hinit x hx]; exact Nat.zero_le _⟩,
    List.pairwise_of_forall_mem_list fun x hx y hy => by rw [hfin x hx, hfin y hy],
    fun x hx y hy => ?_⟩
  rw [hfin y hy]
  rcases List.mem_append.1 hx with hx | hx
  · rw [hinit x hx]
    exact Nat.zero_le _
  · exact (E.timeRank_lt_of_mem_roundsUpTo hx).le

/-- **The program of the engine with the pairs as inputs is ordered by rounds** (the form of the
ordering hypothesis of `CSSInput.sum_recDistI_outExt_adaptive` for `Spec.circJ`, with the rank
`fun l => E.timeRank l.1`). -/
theorem pairwise_circProgJ :
    E.circProgJ.Pairwise fun x y => E.timeRank x.1.val ≤ E.timeRank y.1.val := by
  have h := (List.pairwise_map (f := Prod.fst)
    (R := fun a b => E.timeRank a ≤ E.timeRank b)).2 E.pairwise_prog
  rw [← map_fst_unfoldL] at h
  have hJ := (List.pairwise_map.1 h).filter fun x => !E.isPair x.1
  exact hJ.pmap _ fun _ _ _ _ hxy => hxy

/-- **A location acting on a qubit of a pair is not earlier than the injection of the pair**: in
`Spec.circJ`, a location acting on qubit `o` of pair `c` (`Spec.pairIn`) is in a round no earlier
than the injection round `Spec.pairRound c` of the pair (`start + period k` for the ancilla pair of
gate `k`, `Spec.pairRound_castAdd`). -/
theorem pairRound_le_timeRank_of_mem_supp {x : E.labsJ × Op E.Name} (hx : x ∈ E.circProgJ)
    {c : Fin (Nt + Ni)} {o : Q ⊕ Q} (h : E.pairIn ⟨c, o⟩ ∈ x.2.supp) :
    E.pairRound c ≤ E.timeRank x.1.val := by
  obtain ⟨y, hy, rfl⟩ := List.mem_pmap.1 hx
  have hy' := (List.mem_filter.1 hy).1
  rcases eq_or_le_of_mem_supp_unfoldFrom E.timeRank E.pairwise_prog hy' h with h' | h'
  · exact absurd h' (by simp)
  · exact h'

/-! ### The frame of the controller reads earlier records only -/

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **The decoded `X`-sector outcome at the round boundary `m.1` reads the records of rounds up
to `m.1` only.** -/
theorem decX_congr (decS : (Fin B × CX → F2) → (Fin B × CX → F2) × (Fin B × Q → F2))
    (decS₁ : (CX → F2) → (CX → F2) × (Q → F2)) {rec rec' : E.Lab → Bool}
    (m : Fin (T + 1) × Fin B) (h : ∀ l, E.timeRank l ≤ m.1 → rec l = rec' l) :
    E.decX decS decS₁ rec m = E.decX decS decS₁ rec' m := by
  have hσ : ∀ t : Fin T, (t : ℕ) < m.1 → E.synX rec t = E.synX rec' t := fun t ht => by
    funext ic
    unfold synX
    rw [h (E.cellA t ic.1 (.inl ic.2) (lastStep E.evenOrder.two_le)) ht.le]
  have hr : E.rawR rec m = E.rawR rec' m := funext fun q => by
    unfold rawR
    rw [h (E.lR m.1 m.2 q) le_rfl]
  unfold decX decOfRec
  rw [frameOfSyn_congr _ _ _ _ hσ, hr]

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **The decoded `Z`-sector outcome at the round boundary `m.1` reads the records of rounds up
to `m.1` only.** -/
theorem decZ_congr (decS : (Fin B × CZ → F2) → (Fin B × CZ → F2) × (Fin B × Q → F2))
    (decS₁ : (CZ → F2) → (CZ → F2) × (Q → F2)) {rec rec' : E.Lab → Bool}
    (m : Fin (T + 1) × Fin B) (h : ∀ l, E.timeRank l ≤ m.1 → rec l = rec' l) :
    E.decZ decS decS₁ rec m = E.decZ decS decS₁ rec' m := by
  have hσ : ∀ t : Fin T, (t : ℕ) < m.1 → E.synZ rec t = E.synZ rec' t := fun t ht => by
    funext ic
    unfold synZ
    rw [h (E.cellA t ic.1 (.inr ic.2) (lastStep E.evenOrder.two_le)) ht.le]
  have hr : E.rawR rec m = E.rawR rec' m := funext fun q => by
    unfold rawR
    rw [h (E.lR m.1 m.2 q) le_rfl]
  unfold decZ decOfRec
  rw [frameOfSyn_congr _ _ _ _ hσ, hr]

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **The controller's frame after gate `k` is known at the measurement time of gate `k`**
(Gottesman `arXiv:1310.2984v3`, Section 6): two records agreeing on all labels of rounds up to
the measurement time `start + period k + 2` of gate `k`, and two families of frame corrections
agreeing on the gates up to `k`, give the same frame on the output block of gate `k` right after
gate `k`. -/
theorem physFrame_congr {O : Type*} [AddCommGroup O] [Module F2 O]
    (decSX : (Fin B × CX → F2) → (Fin B × CX → F2) × (Fin B × Q → F2))
    (decSX₁ : (CX → F2) → (CX → F2) × (Q → F2))
    (decSZ : (Fin B × CZ → F2) → (Fin B × CZ → F2) × (Fin B × Q → F2))
    (decSZ₁ : (CZ → F2) → (CZ → F2) × (Q → F2)) {Γ Γ' : Fin Nt → Symp Q F2 →ₗ[F2] Symp Q F2}
    (rd : Symp Q F2 →ₗ[F2] O) {rec rec' : E.Lab → Bool} (k : Fin Nt)
    (hΓ : ∀ i ≤ k, Γ i = Γ' i) (h : ∀ l, E.timeRank l ≤ E.chain.measTime k → rec l = rec' l) :
    E.physFrame decSX decSX₁ decSZ decSZ₁ Γ rd rec k =
      E.physFrame decSX decSX₁ decSZ decSZ₁ Γ' rd rec' k := by
  unfold physFrame ctrlFrame TeleChain.frameRun
  refine congrArg (fun F => rd (F (E.chain.gate k).anc₂))
    (E.chain.blockRun_congr_out _ _ _ fun i hi => ?_)
  beta_reduce
  have hik : i ≤ k := Fin.le_iff_val_le_val.2 (Nat.lt_succ_iff.1 hi)
  have hm : ∀ l, E.timeRank l ≤ E.chain.measTime i → rec l = rec' l := fun l hl =>
    h l (hl.trans (by
      simp only [TeleChain.measTime]
      have := Nat.mul_le_mul_left E.chain.period (Fin.le_iff_val_le_val.1 hik)
      omega))
  rw [hΓ i hik, E.decX_congr decSX decSX₁ _ hm, E.decZ_congr decSZ decSZ₁ _ hm]

end SingleShotBlocks.Phys.Spec

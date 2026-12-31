/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.SingleShot

/-!
# Locality of the noisy-syndrome small-set-flip decoder

A run of the decoder of `SingleShot` is a list of admissible flips (`Run`). Whether a flip `F`
is admissible depends on the observed syndrome `s` only through its overlap with `HX F`
(`adm_iff`). The decoder therefore acts locally. Suppose a set `N` of checks contains the
syndromes of the flips of a sub-list (selected by `P`), and the syndromes of the other flips
vanish on `N`. Then the sub-list is a run from the restriction of the syndrome to `N`
(`Run.restrict`). If the full run stops, so does the restricted one (`terminal_res`). A stopped
state also stays stopped when the observed syndrome is restricted.

Two consequences:

* `Run.sum_le`: along a run, the total weight of the flips is at most `2 K` times the initial
  syndrome weight. Applied to a restricted run, this bounds the weight of the flips inside a
  cluster by the weight of the errors inside it.
* `cluster_round`: the single-shot theorem `SingleShot.round` applies to every cluster separately.
  The cluster's part of the residual is within `20 K` times the cluster's syndrome error of the
  stabilizers, provided the cluster's own error is small.

These are the deterministic steps of the analysis of random errors in Fawzi–Grospellier–
Leverrier: the decoder acts on each connected cluster of errors and flips as if the cluster were
alone.

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Section 5.
-/

open Finset Matrix Relation

namespace SingleShot

variable {κ Q ι : Type*} [Fintype κ] [Fintype Q]

/-! ### Restriction of vectors -/

section Res

variable {α : Type*}

variable [DecidableEq α]

theorem res_apply_of_mem {N : Finset α} {s : α → F2} {k : α} (hk : k ∈ N) :
    F2.restrict N s k = s k := by
  simp [F2.restrict, hk]

theorem res_apply_of_notMem {N : Finset α} {s : α → F2} {k : α} (hk : k ∉ N) :
    F2.restrict N s k = 0 := by
  simp [F2.restrict, hk]

theorem res_add (N : Finset α) (s t : α → F2) : F2.restrict N (s + t) = F2.restrict N s +
  F2.restrict N t := by
  funext k
  by_cases hk : k ∈ N <;> simp [F2.restrict, hk]

theorem res_eq_self {N : Finset α} {s : α → F2} (h : ∀ k, s k ≠ 0 → k ∈ N) :
    F2.restrict N s = s := by
  funext k
  by_cases hk : k ∈ N
  · exact res_apply_of_mem hk
  · rw [res_apply_of_notMem hk]
    by_contra h'
    exact hk (h k (Ne.symm h'))

theorem res_eq_zero {N : Finset α} {s : α → F2} (h : ∀ k ∈ N, s k = 0) : F2.restrict N s = 0 := by
  funext k
  by_cases hk : k ∈ N
  · rw [res_apply_of_mem hk, h k hk]; rfl
  · exact res_apply_of_notMem hk

theorem res_add_res_compl (N : Finset α) (s : α → F2) [Fintype α] : F2.restrict N s + F2.restrict
  Nᶜ s = s := by
  funext k
  by_cases hk : k ∈ N <;> simp [F2.restrict, hk]

theorem res_ne_zero {N : Finset α} {s : α → F2} {k : α} (h : F2.restrict N s k ≠ 0) : k ∈ N ∧ s k ≠
  0 := by
  by_cases hk : k ∈ N
  · exact ⟨hk, by rwa [res_apply_of_mem hk] at h⟩
  · exact absurd (res_apply_of_notMem hk) h

variable [Fintype α]

theorem hammingNorm_res_le (N : Finset α) (s : α → F2) : hammingNorm (F2.restrict N s) ≤
  hammingNorm s := by
  unfold hammingNorm
  refine card_le_card fun k hk => ?_
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  exact (res_ne_zero hk).2

theorem ov_res_le (N : Finset α) (s d : α → F2) : ov (F2.restrict N s) d ≤ ov s d := by
  unfold ov
  refine card_le_card fun k hk => ?_
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  exact ⟨(res_ne_zero hk.1).2, hk.2⟩

theorem ov_res_eq {N : Finset α} (s : α → F2) {d : α → F2} (hd : ∀ k, d k ≠ 0 → k ∈ N) :
    ov (F2.restrict N s) d = ov s d := by
  unfold ov
  congr 1
  ext k
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(res_ne_zero h1).2, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rwa [res_apply_of_mem (hd k h2)], h2⟩

end Res

/-! ### Admissibility through overlaps -/

variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K : ℕ}

/-- The drop condition of admissibility, in terms of the overlap of the observed syndrome with the
syndrome of the flip: `3 |HX F| ≤ 4 ov(s, HX F)`. -/
theorem adm_iff {s : κ → F2} {F : Q → F2} :
    Adm HX G K s F ↔ SmallSetFlip.Small G F ∧ hammingNorm F ≤ K * hammingNorm (HX *ᵥ F) ∧
      3 * hammingNorm (HX *ᵥ F) ≤ 4 * ov s (HX *ᵥ F) := by
  have := hammingNorm_add_add_two_mul_ov s (HX *ᵥ F)
  unfold Adm
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩

variable [DecidableEq κ]

/-- Admissibility for a restricted syndrome implies admissibility for the full one. -/
theorem Adm.of_res {N : Finset κ} {s : κ → F2} {F : Q → F2} (h : Adm HX G K (F2.restrict N s) F) :
    Adm HX G K s F := by
  rw [adm_iff] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.trans (Nat.mul_le_mul_left 4 (ov_res_le N s _))⟩

/-- A flip whose syndrome lies in `N` is admissible for the restricted syndrome if it is for the
full one. -/
theorem Adm.res {N : Finset κ} {s : κ → F2} {F : Q → F2} (h : Adm HX G K s F)
    (hF : ∀ k, (HX *ᵥ F) k ≠ 0 → k ∈ N) : Adm HX G K (F2.restrict N s) F := by
  rw [adm_iff] at h ⊢
  rwa [ov_res_eq s hF]

/-- A stopped state stays stopped when its syndrome is restricted. -/
theorem terminal_res {N : Finset κ} {s : (κ → F2) × (Q → F2)} (h : Terminal HX G K s) (C : Q → F2) :
    Terminal HX G K (F2.restrict N s.1, C) := fun F hF => h F hF.of_res

/-! ### Runs as lists of flips -/

variable (HX G K) in
/-- A run of the decoder from the syndrome `s`: a list of flips, each admissible for the syndrome
left by the previous ones. -/
inductive Run : (κ → F2) → List (Q → F2) → Prop
  | nil (s : κ → F2) : Run s []
  | cons (s : κ → F2) (F : Q → F2) (L : List (Q → F2)) (h : Adm HX G K s F)
      (hL : Run (s + HX *ᵥ F) L) : Run s (F :: L)

omit [DecidableEq κ] in
theorem Run.reflTransGen {s : κ → F2} {L : List (Q → F2)} (h : Run HX G K s L) (C : Q → F2) :
    ReflTransGen (Step HX G K) (s, C) (s + HX *ᵥ L.sum, C + L.sum) := by
  induction h generalizing C with
  | nil s => simpa using ReflTransGen.refl
  | cons s F L hF _ ih =>
    refine ReflTransGen.head (Step.flip s C F hF) ?_
    have := ih (C + F)
    simpa [List.sum_cons, mulVec_add, add_assoc] using this

omit [DecidableEq κ] in
theorem exists_run_of_reflTransGen {a b : (κ → F2) × (Q → F2)}
    (h : ReflTransGen (Step HX G K) a b) :
    ∃ L, Run HX G K a.1 L ∧ b = (a.1 + HX *ᵥ L.sum, a.2 + L.sum) := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], Run.nil _, by simp⟩
  | head hac _ ih =>
    obtain ⟨L, hL, rfl⟩ := ih
    cases hac with
    | flip s C F hF =>
      refine ⟨F :: L, Run.cons s F L hF hL, ?_⟩
      simp [List.sum_cons, mulVec_add, add_assoc]

omit [DecidableEq κ] in
/-- **Along a run, the flips weigh at most `2 K` times the initial syndrome weight.** -/
theorem Run.sum_le {s : κ → F2} {L : List (Q → F2)} (h : Run HX G K s L) :
    (L.map hammingNorm).sum + K * (2 * hammingNorm (s + HX *ᵥ L.sum)) ≤
      K * (2 * hammingNorm s) := by
  induction h with
  | nil s => simp
  | cons s F L hF _ ih =>
    obtain ⟨-, hK, hd⟩ := hF
    have h2 := Nat.mul_le_mul_left K hd
    rw [mul_add] at h2
    simp only [List.map_cons, List.sum_cons, mulVec_add, ← add_assoc] at ih ⊢
    omega

omit [DecidableEq κ] in
/-- **Runs are linear in time.** Every admissible flip lowers the syndrome weight, so a run from
`s` has at most `|s|` flips. -/
theorem Run.length_le {s : κ → F2} {L : List (Q → F2)} (h : Run HX G K s L) :
    L.length + hammingNorm (s + HX *ᵥ L.sum) ≤ hammingNorm s := by
  induction h with
  | nil s => simp
  | cons s F L hF _ ih =>
    have := hF.lt
    simp only [List.length_cons, List.sum_cons, mulVec_add, ← add_assoc] at ih ⊢
    omega

/-- **Locality of runs.** Suppose the syndromes of the flips selected by `P` lie in `N`, and the
syndromes of the others vanish on `N`. Then the selected flips form a run from the restriction of
the syndrome to `N`. -/
theorem Run.restrict {N : Finset κ} (P : (Q → F2) → Prop) [DecidablePred P] {s : κ → F2}
    {L : List (Q → F2)} (h : Run HX G K s L)
    (hP : ∀ F ∈ L, P F → ∀ k, (HX *ᵥ F) k ≠ 0 → k ∈ N)
    (hnP : ∀ F ∈ L, ¬ P F → ∀ k ∈ N, (HX *ᵥ F) k = 0) :
    Run HX G K (F2.restrict N s) (L.filter P) := by
  induction h with
  | nil s => exact Run.nil _
  | cons s F L hF _ ih =>
    have ih' := ih (fun F' hF' => hP F' (List.mem_cons_of_mem _ hF'))
      (fun F' hF' => hnP F' (List.mem_cons_of_mem _ hF'))
    by_cases hPF : P F
    · rw [List.filter_cons_of_pos (by simpa using hPF)]
      have hsupp := hP F List.mem_cons_self hPF
      refine Run.cons _ F _ (hF.res hsupp) ?_
      rwa [res_add, res_eq_self hsupp] at ih'
    · rw [List.filter_cons_of_neg (by simpa using hPF)]
      rwa [res_add, res_eq_zero (hnP F List.mem_cons_self hPF), add_zero] at ih'

omit [Fintype κ] in
/-- The syndrome left by a run, restricted to `N`, is the one left by the restricted run. -/
theorem res_add_mulVec_sum {N : Finset κ} (P : (Q → F2) → Prop) [DecidablePred P] (s : κ → F2)
    (L : List (Q → F2))
    (hP : ∀ F ∈ L, P F → ∀ k, (HX *ᵥ F) k ≠ 0 → k ∈ N)
    (hnP : ∀ F ∈ L, ¬ P F → ∀ k ∈ N, (HX *ᵥ F) k = 0) :
    F2.restrict N (s + HX *ᵥ L.sum) = F2.restrict N s + HX *ᵥ (L.filter P).sum := by
  induction L generalizing s with
  | nil => simp
  | cons F L ih =>
    have ih' := ih (s + HX *ᵥ F) (fun F' hF' => hP F' (List.mem_cons_of_mem _ hF'))
      (fun F' hF' => hnP F' (List.mem_cons_of_mem _ hF'))
    rw [List.sum_cons, mulVec_add, ← add_assoc, ih']
    by_cases hPF : P F
    · rw [List.filter_cons_of_pos (by simpa using hPF), List.sum_cons, mulVec_add, res_add,
        res_eq_self (hP F List.mem_cons_self hPF), add_assoc]
    · rw [List.filter_cons_of_neg (by simpa using hPF), res_add,
        res_eq_zero (hnP F List.mem_cons_self hPF), add_zero]

/-! ### Single-shot decoding on one cluster -/

variable [DecidableEq Q]

/-- **Single-shot decoding of one cluster.** Let a stopped run `L` start from the observed
syndrome `HX e + D`. Let `R` be a set of qubits and `N` a set of checks such that:

* the flips selected by `P` lie in `R` and have their syndromes in `N`, and the other flips have
  syndromes vanishing on `N`;
* the syndrome of the error inside `R` lies in `N`, and that of the error outside `R` vanishes on
  `N`;
* the cluster's error is small: `|e_R| + 2 K |HX e_R + D_N| < W`.

Then the cluster's residual `e_R + ∑ F` (over the selected flips) is within `20 K |D_N|` of `S`.
-/
theorem cluster_round [Finite ι] {S : Submodule F2 (Q → F2)} {W : ℕ} (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    {e : Q → F2} {D : κ → F2} {L : List (Q → F2)} (hrun : Run HX G K (HX *ᵥ e + D) L)
    (hterm : Terminal HX G K (HX *ᵥ e + D + HX *ᵥ L.sum, (0 : Q → F2)))
    (R : Finset Q) (N : Finset κ) (P : (Q → F2) → Prop) [DecidablePred P]
    (hP : ∀ F ∈ L, P F → ∀ k, (HX *ᵥ F) k ≠ 0 → k ∈ N)
    (hnP : ∀ F ∈ L, ¬ P F → ∀ k ∈ N, (HX *ᵥ F) k = 0)
    (heR : ∀ k, (HX *ᵥ F2.restrict R e) k ≠ 0 → k ∈ N) (heRc : ∀ k ∈ N, (HX *ᵥ F2.restrict Rᶜ e) k
      = 0)
    (hsmall : hammingNorm (F2.restrict R e) + K * (2 * hammingNorm (HX *ᵥ F2.restrict R e +
      F2.restrict N D)) < W) :
    ∃ y ∈ S, hammingNorm (F2.restrict R e + (L.filter P).sum + y) ≤ 20 * K * hammingNorm
      (F2.restrict N D) := by
  have h0 : F2.restrict N (HX *ᵥ e + D) = HX *ᵥ F2.restrict R e + F2.restrict N D := by
    conv_lhs => rw [← res_add_res_compl R e]
    rw [mulVec_add, res_add, res_add, res_eq_self heR, res_eq_zero heRc, add_zero]
  have hrun' := hrun.restrict P hP hnP
  rw [h0] at hrun'
  have hfin := res_add_mulVec_sum P (HX *ᵥ e + D) L hP hnP
  rw [h0] at hfin
  have hterm' : Terminal HX G K
      (HX *ᵥ F2.restrict R e + F2.restrict N D + HX *ᵥ (L.filter P).sum, (0 : Q → F2) + (L.filter
        P).sum) := by
    rw [← hfin]
    exact terminal_res hterm _
  obtain ⟨-, h2⟩ := round hS0 hdist hkey hsmall
  have := h2 _ (hrun'.reflTransGen 0) hterm'
  simpa using this

end SingleShot

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.SingleShot
import FTQCLean.ForMathlib.Computability.Worklist

/-!
# The noisy-syndrome small-set-flip decoder stops quickly

Every admissible flip of the noisy-syndrome decoder lowers the weight of the observed syndrome
(`SingleShot.Adm.lt`). Hence every run of the decoder from the observed syndrome `σ` has at most
`|σ| ≤ |κ|` flips: the number of decoding steps is at most the number of checks, which is linear
in the length for LDPC codes.

The next flip is found with a list of pending generators (`LocalSearch.run`). Whether a generator
has an admissible flip depends only on the syndrome at the checks that meet it, so a flip in one
generator wakes only the generators that share a check with it. The program `SingleShot.search`
makes a number of tests that is linear in the length for LDPC codes
(`SingleShot.search_linear`). A test searches the subsets of one generator, a constant number for
bounded generator size. This is the count behind the linear running time of Leverrier–Tillich–
Zémor (arXiv:1504.00822) and Fawzi–Grospellier–Leverrier (arXiv:1808.03821, Algorithm 2). The
count is of tests; a machine model, with the cost of memory access, is not formalized.

The noiseless decoder `SmallSetFlip.Step` takes a flip of largest ratio among all generators. The
list does not apply to it, and its running time is not covered.

## Main statements

* `SingleShot.add_hammingNorm_le_of_steps`: a run of `n` flips lowers the observed syndrome
  weight by at least `n`.
* `SingleShot.steps_le_card`: a run has at most `|κ|` flips.
* `SingleShot.search_linear`: the program with a list of pending generators stops in a final state
  after a linear number of tests.
-/

open Finset Matrix

namespace SingleShot

variable {κ Q ι : Type*} [Fintype κ] [Fintype Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K : ℕ}

/-- Every flip lowers the weight of the observed syndrome. -/
theorem Step.lt {a b : (κ → F2) × (Q → F2)} (h : Step HX G K a b) :
    hammingNorm b.1 < hammingNorm a.1 := by
  cases h with
  | flip _ _ F hF => exact hF.lt

/-- **A run of `n` flips lowers the observed syndrome weight by at least `n`.** -/
theorem add_hammingNorm_le_of_steps {s : ℕ → (κ → F2) × (Q → F2)} :
    ∀ n, (∀ i < n, Step HX G K (s i) (s (i + 1))) →
      n + hammingNorm (s n).1 ≤ hammingNorm (s 0).1 := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have h1 := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h2 := (h n (Nat.lt_succ_self n)).lt
    omega

/-- **The decoder stops within `|κ|` flips**: every run from `(σ, C)` has at most
`|σ| ≤ |κ|` flips. -/
theorem steps_le_card {s : ℕ → (κ → F2) × (Q → F2)} {n : ℕ}
    (h : ∀ i < n, Step HX G K (s i) (s (i + 1))) :
    n ≤ hammingNorm (s 0).1 ∧ hammingNorm (s 0).1 ≤ Fintype.card κ :=
  ⟨le_trans (Nat.le_add_right _ _) (add_hammingNorm_le_of_steps n h), hammingNorm_le_card_fintype⟩

/-! ### Finding the next flip -/

/-- An admissible flip supported in the generator `G i`. -/
def AdmAt (HX : Matrix κ Q F2) (G : ι → Finset Q) (K : ℕ) (i : ι) (s : κ → F2) (F : Q → F2) :
    Prop :=
  Adm HX G K s F ∧ ∀ q, F q ≠ 0 → q ∈ G i

theorem Adm.exists_admAt {s : κ → F2} {F : Q → F2} (h : Adm HX G K s F) :
    ∃ i, AdmAt HX G K i s F :=
  let ⟨i, hi⟩ := h.1.2
  ⟨i, h, hi⟩

/-- Changes of a word on disjoint sets change its weight independently. -/
theorem hammingNorm_add_add_of_disjoint (s : κ → F2) {u v : κ → F2}
    (h : ∀ j, u j = 0 ∨ v j = 0) :
    hammingNorm (s + u + v) + hammingNorm s = hammingNorm (s + u) + hammingNorm (s + v) := by
  simp only [hammingNorm, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases h j with h | h <;> simp [h, add_comm]

variable [Fintype ι] [DecidableEq ι] [DecidableEq Q]

/-- The generators that share a check with the generator `i`. -/
def sharing (HX : Matrix κ Q F2) (G : ι → Finset Q) (i : ι) : Finset ι :=
  (G i).biUnion fun q => ({j | HX j q ≠ 0} : Finset κ).biUnion fun j =>
    ({q' | HX j q' ≠ 0} : Finset Q).biUnion fun q' => {i' | q' ∈ G i'}

/-- If the generators have weight at most `w`, the checks have weight at most `w'`, and each qubit
is in at most `D` checks and `D'` generators, a generator shares a check with at most
`w D w' D'` generators. -/
theorem card_sharing_le {w D w' D' : ℕ} (hw : ∀ i, #(G i) ≤ w)
    (hD : ∀ q, #{j | HX j q ≠ 0} ≤ D) (hw' : ∀ j, #{q | HX j q ≠ 0} ≤ w')
    (hD' : ∀ q, #{i | q ∈ G i} ≤ D') (i : ι) :
    #(sharing HX G i) ≤ w * (D * (w' * D')) :=
  (card_biUnion_le_card_mul _ _ _ fun q _ =>
    (card_biUnion_le_card_mul _ _ _ fun j _ =>
      (card_biUnion_le_card_mul _ _ _ fun q' _ => hD' q').trans
        (Nat.mul_le_mul_right _ (hw' j))).trans (Nat.mul_le_mul_right _ (hD q))).trans
    (Nat.mul_le_mul_right _ (hw i))

/-- Flips in generators that share no check change disjoint sets of syndrome bits. -/
theorem mulVec_eq_zero_or {i i' : ι} (h : i' ∉ sharing HX G i) {F F' : Q → F2}
    (hF : ∀ q, F q ≠ 0 → q ∈ G i) (hF' : ∀ q, F' q ≠ 0 → q ∈ G i') (j : κ) :
    (HX *ᵥ F) j = 0 ∨ (HX *ᵥ F') j = 0 := by
  by_contra hj
  rw [not_or] at hj
  obtain ⟨q, -, hq⟩ := exists_ne_zero_of_sum_ne_zero hj.1
  obtain ⟨q', -, hq'⟩ := exists_ne_zero_of_sum_ne_zero hj.2
  refine h ?_
  simp only [sharing, mem_biUnion, mem_filter, mem_univ, true_and]
  exact ⟨q, hF q (right_ne_zero_of_mul hq), j, left_ne_zero_of_mul hq, q',
    left_ne_zero_of_mul hq', hF' q' (right_ne_zero_of_mul hq')⟩

open Classical in
/-- **The noisy-syndrome decoder as a local search**: the sites are the generators, a move applies
an admissible flip in the generator, the potential is the weight of the observed syndrome, and a
flip wakes only generators that share a check with its generator. -/
noncomputable def search (HX : Matrix κ Q F2) (G : ι → Finset Q) (K : ℕ) :
    LocalSearch ((κ → F2) × (Q → F2)) ι where
  move i s := if h : ∃ F, AdmAt HX G K i s.1 F then some (s.1 + HX *ᵥ h.choose, s.2 + h.choose)
    else none
  near i := i :: (sharing HX G i).toList
  pot s := hammingNorm s.1
  pot_lt {i s t} h := by
    split_ifs at h with hF
    obtain rfl := Option.some_injective _ h
    exact hF.choose_spec.1.lt
  self_mem i := List.mem_cons_self
  stuck {i i' s t} h hi' hs := by
    split_ifs at h with hF
    obtain rfl := Option.some_injective _ h
    simp only [dite_eq_right_iff, reduceCtorEq, imp_false, not_exists] at hs ⊢
    rintro F' ⟨⟨hsm, hK, hle⟩, hsupp⟩
    refine hs F' ⟨⟨hsm, hK, ?_⟩, hsupp⟩
    have := hammingNorm_add_add_of_disjoint s.1 (mulVec_eq_zero_or
      (fun h => hi' (List.mem_cons_of_mem _ (mem_toList.2 h))) hF.choose_spec.2 hsupp)
    omega

/-- **The noisy-syndrome decoder makes a linear number of tests.** Started from the observed
syndrome `σ` with every generator pending, the program reaches by flips of the decoder a state in
which it has stopped, and it tests at most `|ι| + (w D w' D' + 1) |σ|` generators. -/
theorem search_linear {w D w' D' : ℕ} (hw : ∀ i, #(G i) ≤ w)
    (hD : ∀ q, #{j | HX j q ≠ 0} ≤ D) (hw' : ∀ j, #{q | HX j q ≠ 0} ≤ w')
    (hD' : ∀ q, #{i | q ∈ G i} ≤ D') (s : (κ → F2) × (Q → F2)) :
    Relation.ReflTransGen (Step HX G K) s ((search HX G K).run s univ.toList).1 ∧
      Terminal HX G K ((search HX G K).run s univ.toList).1 ∧
      ((search HX G K).run s univ.toList).2.length ≤
        Fintype.card ι + (w * (D * (w' * D')) + 1) * hammingNorm s.1 := by
  obtain ⟨hreach, hstop, hlen⟩ := (search HX G K).run_univ (C := w * (D * (w' * D')) + 1)
    (fun i => by simpa [search] using card_sharing_le hw hD hw' hD' i) s
  refine ⟨Relation.ReflTransGen.mono ?_ _ _ hreach, fun F hF => ?_, hlen⟩
  · rintro ⟨σ, C⟩ t ⟨i, h⟩
    simp only [search] at h
    split_ifs at h with hF
    exact Option.some_injective _ h ▸ Step.flip σ C _ hF.choose_spec.1
  · obtain ⟨i, hi⟩ := hF.exists_admAt
    have := hstop i
    simp only [search, dite_eq_right_iff, reduceCtorEq, imp_false] at this
    exact this ⟨F, hi⟩

end SingleShot

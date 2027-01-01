/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.SingleShotLocal
import FTQCLean.ForMathlib.Combinatorics.Graphs.GreedyColoring

/-!
# Parallel rounds of the noisy-syndrome small-set-flip decoder

The parallel decoder of Fawzi–Grospellier–Leverrier (Algorithm 3) applies, in one step, flips
chosen for many generators at once, all decided on the same observed syndrome. It stays correct
because the generators of one colour have pairwise disjoint syndrome neighbourhoods (Lemma
`partition`), so the flips applied together have pairwise disjoint syndromes.

* `ParAdm`: a **parallel round** for the observed syndrome `s`, a list of flips each admissible
  for `s` whose syndromes are pairwise disjoint.
* `ParAdm.run`: **a parallel round is a sequential run** (Remark `rq:eq algo`): applying the
  flips one after the other in the listed order, each remains admissible, because a flip with a
  disjoint syndrome does not change its overlap with the observed syndrome.
* `ParRun`, `ParRun.run`: a sequence of parallel rounds, and its flattening into one run. Every
  bound on runs of `SingleShotLocal` therefore applies; for example `ParRun.sum_le` (the weight of
  all flips is at most `2 K` times the initial syndrome weight) and `ParRun.round` (if the final
  state is stopped, the residual is within `20 K |D|` of the stabilizers).
* `adm_res_iff`: the admissibility of a flip reads only the observed syndrome on the checks of its
  own syndrome, so each generator decides locally.
* `ParRun.restrict`: **locality of the parallel decoder** (Lemma `np locality`): the flips with
  syndromes inside a set `N` of checks, round by round, form a parallel run from the restriction
  of the observed syndrome to `N`, provided the other flips have syndromes vanishing on `N`.
* `exists_coloring_parAdm`: **Lemma `partition` for the decoder.** If the syndrome neighbourhood
  `N i` of each generator meets those of at most `m` others, the generators split into `m + 1`
  colours such that flips chosen inside the generators of one colour, each admissible for the
  same syndrome, form a parallel round.

Algorithm 3 here is a relation: a round may apply any admissible flips of one colour, not
necessarily one for every generator of that colour that has one. The number of rounds is not
bounded beyond the bound `|σ|` on the number of flips (`Run.length_le`).

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Section `sec:parallel`
(`References/arXiv/1808.03821/src/main.tex`, Lemma `partition` lines 994–1006, Algorithm 3
lines 1011–1035, Remark `rq:eq algo` lines 1037–1041, Lemma `np locality` lines 1058–1062).
-/

open Finset Matrix

namespace SingleShot

variable {κ Q ι : Type*} [Fintype κ] [Fintype Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K : ℕ}

omit [Fintype Q] in
/-- Adding a vector whose support is disjoint from that of `d` does not change the overlap
with `d`. -/
theorem ov_add_of_disjoint {s t d : κ → F2} (h : ∀ k, t k ≠ 0 → d k = 0) :
    ov (s + t) d = ov s d := by
  unfold ov
  congr 1
  ext k
  simp only [mem_filter, mem_univ, true_and, Pi.add_apply]
  by_cases ht : t k = 0
  · simp [ht]
  · simp [h k ht]

/-! ### Parallel rounds -/

variable (HX G K) in
/-- **One parallel round** of the decoder (FGL, Algorithm 3, one iteration of the loop, lines
1021–1031): flips each admissible for the same observed syndrome `s`, with pairwise disjoint
syndromes. -/
def ParAdm (s : κ → F2) (L : List (Q → F2)) : Prop :=
  (∀ F ∈ L, Adm HX G K s F) ∧
    L.Pairwise fun F F' => ∀ k, (HX *ᵥ F) k ≠ 0 → (HX *ᵥ F') k = 0

/-- **A parallel round is a sequential run** (FGL, Remark `rq:eq algo`, lines 1037–1041: "the
sequence of flips performed by Algorithm 3 could have been performed by Algorithm 2"), in the
listed order. -/
theorem ParAdm.run {s : κ → F2} {L : List (Q → F2)} (h : ParAdm HX G K s L) :
    Run HX G K s L := by
  induction L generalizing s with
  | nil => exact Run.nil s
  | cons F L ih =>
    obtain ⟨hA, hP⟩ := h
    rw [List.pairwise_cons] at hP
    refine Run.cons s F L (hA F List.mem_cons_self) (ih ⟨fun F' hF' => ?_, hP.2⟩)
    have h' := hA F' (List.mem_cons_of_mem _ hF')
    rw [adm_iff] at h' ⊢
    rwa [ov_add_of_disjoint (hP.1 F' hF')]

variable (HX G K) in
/-- **A run of the parallel decoder** (FGL, Algorithm 3): a list of parallel rounds, each for the
syndrome left by the previous ones. -/
inductive ParRun : (κ → F2) → List (List (Q → F2)) → Prop
  | nil (s : κ → F2) : ParRun s []
  | cons (s : κ → F2) (L : List (Q → F2)) (Ls : List (List (Q → F2)))
      (h : ParAdm HX G K s L) (hLs : ParRun (s + HX *ᵥ L.sum) Ls) : ParRun s (L :: Ls)

/-- Runs compose: a run from `s` followed by a run from the syndrome it leaves. -/
theorem Run.append {s : κ → F2} {L L' : List (Q → F2)} (h : Run HX G K s L)
    (h' : Run HX G K (s + HX *ᵥ L.sum) L') : Run HX G K s (L ++ L') := by
  induction h with
  | nil s => simpa using h'
  | cons s F L hF _ ih =>
    refine Run.cons s F (L ++ L') hF (ih ?_)
    simpa [List.sum_cons, mulVec_add, add_assoc] using h'

/-- **The parallel decoder performs a run of the sequential decoder** (FGL, Remark `rq:eq algo`):
the rounds, flattened, form a run. -/
theorem ParRun.run {s : κ → F2} {Ls : List (List (Q → F2))} (h : ParRun HX G K s Ls) :
    Run HX G K s Ls.flatten := by
  induction h with
  | nil s => exact Run.nil s
  | cons s L Ls hL _ ih => exact hL.run.append ih

/-- **The flips of the parallel decoder weigh at most `2 K` times the initial syndrome weight**
(FGL, Remark `rq:eq algo`, the consequence drawn from Proposition `linear number of flips synd
error`). -/
theorem ParRun.sum_le {s : κ → F2} {Ls : List (List (Q → F2))} (h : ParRun HX G K s Ls) :
    (Ls.flatten.map hammingNorm).sum + K * (2 * hammingNorm (s + HX *ᵥ Ls.flatten.sum)) ≤
      K * (2 * hammingNorm s) :=
  h.run.sum_le

/-- **Single-shot decoding by the parallel decoder.** Under the hypotheses of `round`, if a run of
the parallel decoder from the observed syndrome `HX e + D` ends in a stopped state, the residual
error `e + ∑ F` is within `20 K |D|` of the stabilizers. -/
theorem ParRun.round [Finite ι] {S : Submodule F2 (Q → F2)} {W : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    {e : Q → F2} {D : κ → F2}
    (hsmall : hammingNorm e + K * (2 * hammingNorm (HX *ᵥ e + D)) < W)
    {Ls : List (List (Q → F2))} (h : ParRun HX G K (HX *ᵥ e + D) Ls)
    (hterm : Terminal HX G K (HX *ᵥ e + D + HX *ᵥ Ls.flatten.sum, (0 : Q → F2))) :
    ∃ y ∈ S, hammingNorm (e + Ls.flatten.sum + y) ≤ 20 * K * hammingNorm D := by
  simpa using (_root_.SingleShot.round hS0 hdist hkey hsmall).2 _ (h.run.reflTransGen 0) hterm

/-! ### Locality -/

variable [DecidableEq κ]

/-- **Admissibility is decided locally**: if the syndrome of `F` lies in `N`, then `F` is
admissible for the observed syndrome restricted to `N` exactly when it is for the full one. -/
theorem adm_res_iff {N : Finset κ} {s : κ → F2} {F : Q → F2}
    (hN : ∀ k, (HX *ᵥ F) k ≠ 0 → k ∈ N) : Adm HX G K (F2.restrict N s) F ↔ Adm HX G K s F :=
  ⟨Adm.of_res, fun h => h.res hN⟩

/-- The flips of a parallel round selected by `P`, with syndromes in `N`, form a parallel round
for the observed syndrome restricted to `N`. -/
theorem ParAdm.restrict {N : Finset κ} (P : (Q → F2) → Prop) [DecidablePred P] {s : κ → F2}
    {L : List (Q → F2)} (h : ParAdm HX G K s L)
    (hP : ∀ F ∈ L, P F → ∀ k, (HX *ᵥ F) k ≠ 0 → k ∈ N) :
    ParAdm HX G K (F2.restrict N s) (L.filter P) := by
  refine ⟨fun F hF => ?_, h.2.filter _⟩
  obtain ⟨hFL, hPF⟩ := List.mem_filter.1 hF
  exact (h.1 F hFL).res (hP F hFL (by simpa using hPF))

/-- **Locality of the parallel decoder** (FGL, Lemma `np locality`, lines 1058–1062). Suppose the
syndromes of the flips selected by `P` lie in `N`, and the syndromes of the others vanish on `N`.
Then the selected flips, round by round, form a run of the parallel decoder from the restriction
of the observed syndrome to `N`. -/
theorem ParRun.restrict {N : Finset κ} (P : (Q → F2) → Prop) [DecidablePred P] {s : κ → F2}
    {Ls : List (List (Q → F2))} (h : ParRun HX G K s Ls)
    (hP : ∀ F ∈ Ls.flatten, P F → ∀ k, (HX *ᵥ F) k ≠ 0 → k ∈ N)
    (hnP : ∀ F ∈ Ls.flatten, ¬ P F → ∀ k ∈ N, (HX *ᵥ F) k = 0) :
    ParRun HX G K (F2.restrict N s) (Ls.map fun L => L.filter P) := by
  induction h with
  | nil s => exact ParRun.nil _
  | cons s L Ls hL _ ih =>
    simp only [List.flatten_cons, List.mem_append] at hP hnP
    have hPL : ∀ F ∈ L, P F → ∀ k, (HX *ᵥ F) k ≠ 0 → k ∈ N := fun F hF => hP F (.inl hF)
    have hnPL : ∀ F ∈ L, ¬ P F → ∀ k ∈ N, (HX *ᵥ F) k = 0 := fun F hF => hnP F (.inl hF)
    have ih' := ih (fun F hF => hP F (.inr hF)) (fun F hF => hnP F (.inr hF))
    rw [res_add_mulVec_sum P s L hPL hnPL] at ih'
    exact ParRun.cons _ _ _ (hL.restrict P hPL) ih'

/-! ### Colouring the generators -/

/-- **Lemma `partition` for the decoder** (FGL, lines 994–1006). Let `N i` contain the syndrome of
every flip supported in `G i` (FGL: `N g = Γ_X(Γ_Z(g))`), and let each `N i`, `i ∈ gens`, meet at
most `m` of the `N j`, `j ∈ gens`, `j ≠ i`. Then there is a colouring `c` of the generators with
`m + 1` colours such that, for every observed syndrome `s` and colour `col`, flips `pick i`
chosen inside the generators `i` of colour `col`, each admissible for `s`, form a parallel round
(in any enumeration of the colour class). -/
theorem exists_coloring_parAdm [DecidableEq ι] (gens : Finset ι) (N : ι → Finset κ)
    (hN : ∀ i ∈ gens, ∀ F : Q → F2, (∀ q, F q ≠ 0 → q ∈ G i) →
      ∀ k, (HX *ᵥ F) k ≠ 0 → k ∈ N i)
    {m : ℕ} (hdeg : ∀ i ∈ gens, (gens.filter fun j => j ≠ i ∧ (N i ∩ N j).Nonempty).card ≤ m) :
    ∃ c : ι → Fin (m + 1), ∀ (s : κ → F2) (col : Fin (m + 1)) (pick : ι → Q → F2),
      (∀ i ∈ gens, c i = col → (∀ q, pick i q ≠ 0 → q ∈ G i) ∧ Adm HX G K s (pick i)) →
      ParAdm HX G K s ((gens.filter fun i => c i = col).toList.map pick) := by
  obtain ⟨c, hc⟩ := gens.exists_disjoint_coloring_of_card_filter_le N hdeg
  refine ⟨c, fun s col pick hpick => ⟨?_, ?_⟩⟩
  · intro F hF
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hF
    rw [mem_toList, mem_filter] at hi
    exact (hpick i hi.1 hi.2).2
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {i j} hi hj hij k hk => ?_) (nodup_toList _)
    rw [mem_toList, mem_filter] at hi hj
    by_contra hk'
    have h1 := hN i hi.1 _ (hpick i hi.1 hi.2).1 k hk
    have h2 := hN j hj.1 _ (hpick j hj.1 hj.2).1 k hk'
    exact disjoint_left.1 (hc i hi.1 j hj.1 hij (hi.2.trans hj.2.symm)) h1 h2

end SingleShot

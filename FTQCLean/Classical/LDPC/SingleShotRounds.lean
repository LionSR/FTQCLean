/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.SingleShotParallel
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The parallel decoder corrects in a logarithmic number of rounds

The parallel decoder of Fawzi–Grospellier–Leverrier (Algorithm 3) visits the colours of a
colouring of the generators in turn. At a round of colour `a`, every generator of colour `a` that
has an admissible flip applies one, all decided on the same observed syndrome. A full **sweep**
visits every colour once.

* `IsParColoring`: the setting of Lemma `partition`. A colouring of the generators and, for each
  generator `i`, a set `N i` of checks containing the syndrome of every flip inside `G i`, such
  that generators of one colour have disjoint sets `N i`.
* `MaxRound`: **the maximal rule** of Algorithm 3. A parallel round (`ParAdm`) of colour `a` whose
  flips lie in generators of colour `a`, with a flip inside `G i` for every generator `i` of colour
  `a` that has an admissible flip. `exists_maxRound`: such a round always exists.
* `MaxRun`: a run of Algorithm 3 along a list of colours, each round maximal; `exists_maxRun`.
* `Mass`: the conclusion of FGL Proposition `error_qubits_syn` together with the choice of one
  colour, as an abstract hypothesis. For every residual error `x` of weight below `W` and every
  syndrome error `D` there are a colour and admissible flips `pick i`, one inside each generator
  `i` of a set `A` of generators of that colour, of total syndrome weight at least
  `m (|HX x| − c₂ |D ∩ HX x|)` (FGL: `m = c₁ / χ`).
* `MaxRun.card_le`: the counting step of the proof of Lemma `pn synd decrease`. A sweep lowers the
  syndrome weight by at least half the number of generators carrying such flips.
* `MaxRun.contract`: **Lemma `pn synd decrease`.** If `|σ| ≥ c |D|`, one sweep multiplies the
  syndrome weight by at most `η = 1 − m (c − 1 − c₂) / (2 b c)`, where `b` bounds the sets `N i`
  (FGL: `β = 1/2`, `b = d_A d_B`).
* `MaxRun.le_max_pow`: after `n` sweeps the syndrome weight is at most
  `max (ηⁿ |σ₀|, c |D|)`.
* `MaxRun.round`: **the parallel decoder is single-shot after `O(log |σ₀|)` sweeps.** After
  `n > log_{1/η} |σ₀|` sweeps the syndrome weight is at most `c |D|` and the residual error is
  within `5 K (c + 1) |D| / 4` of the stabilizers.

Theorem `np correction` itself, for local stochastic errors, is not formalized here: it needs the
witnesses of Lemma `np small witness` for every subset of the residual and the percolation
argument. `MaxRun.round` is the case of Lemma `np small witness` for the whole residual, from the
same two ingredients (Lemma `pn synd decrease` and Lemma `robust`).

**Scope restriction:** `Mass` is assumed, not derived for quantum expander codes, and it asks
for at most one flip per generator, which the proof of Lemma `pn synd decrease` needs but the
decomposition of Proposition `error_qubits_syn` does not give; the parameter `β` of the source is
`1/2` (`Adm`). Documented in `docs/paper-gaps/fgl18_parallel_rounds.tex`.

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821 (`References/arXiv/1808.03821/src/main.tex`),
Proposition `error_qubits_syn` (lines 583–595), Lemma `partition` (lines 994–1006), Algorithm 3
(lines 1011–1035), Lemma `pn synd decrease` (lines 1066–1122), Lemma `np small witness`
(lines 1126–1178), the constants `η`, `f₀` (lines 534–545).
-/

open Finset Matrix

namespace SingleShot

variable {κ Q ι γ : Type*} [Fintype κ] [Fintype Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K : ℕ}

/-! ### Syndromes of lists of flips -/

/-- Along a run, the syndrome of the total flip plus twice the final syndrome weight is at most
twice the initial syndrome weight. -/
theorem Run.hammingNorm_mulVec_sum_le {s : κ → F2} {L : List (Q → F2)} (h : Run HX G K s L) :
    hammingNorm (HX *ᵥ L.sum) + 2 * hammingNorm (s + HX *ᵥ L.sum) ≤ 2 * hammingNorm s := by
  induction h with
  | nil s => simp
  | cons s F L hF _ ih =>
    obtain ⟨-, -, hd⟩ := hF
    have h1 := hammingNorm_add_le (HX *ᵥ F) (HX *ᵥ L.sum)
    simp only [List.sum_cons, mulVec_add, ← add_assoc] at ih ⊢
    omega

omit [Fintype κ] in
theorem mulVec_sum_apply_eq_zero {L : List (Q → F2)} {k : κ} (h : ∀ F ∈ L, (HX *ᵥ F) k = 0) :
    (HX *ᵥ L.sum) k = 0 := by
  induction L with
  | nil => simp
  | cons F L ih =>
    rw [List.sum_cons, mulVec_add, Pi.add_apply, h F List.mem_cons_self,
      ih fun F' hF' => h F' (List.mem_cons_of_mem _ hF'), add_zero]

omit [Fintype κ] in
/-- If the flips of a list have pairwise disjoint syndromes, a check in the syndrome of one of
them is in the syndrome of their sum. -/
theorem mulVec_sum_apply_ne_zero {L : List (Q → F2)}
    (hL : L.Pairwise fun F F' => ∀ k, (HX *ᵥ F) k ≠ 0 → (HX *ᵥ F') k = 0)
    {F : Q → F2} (hF : F ∈ L) {k : κ} (hk : (HX *ᵥ F) k ≠ 0) : (HX *ᵥ L.sum) k ≠ 0 := by
  induction L with
  | nil => simp at hF
  | cons F₀ L ih =>
    rw [List.pairwise_cons] at hL
    rw [List.sum_cons, mulVec_add, Pi.add_apply]
    rcases List.mem_cons.1 hF with rfl | hF
    · rwa [mulVec_sum_apply_eq_zero fun F' hF' => hL.1 F' hF' k hk, add_zero]
    · have h0 : (HX *ᵥ F₀) k = 0 := by
        by_contra h0
        exact hk (hL.1 F hF k h0)
      rw [h0, zero_add]
      exact ih hL.2 hF

omit [Fintype κ] in
/-- An admissible flip has a nonzero syndrome. -/
theorem Adm.exists_mulVec_ne_zero [Fintype κ] {s : κ → F2} {F : Q → F2}
    (h : Adm HX G K s F) : ∃ k, (HX *ᵥ F) k ≠ 0 := by
  by_contra h0
  have := h.lt
  rw [show HX *ᵥ F = 0 from funext fun k => by_contra fun hk => h0 ⟨k, hk⟩, add_zero] at this
  exact lt_irrefl _ this

theorem hammingNorm_list_sum_le (L : List (Q → F2)) :
    hammingNorm L.sum ≤ (L.map hammingNorm).sum := by
  induction L with
  | nil => simp
  | cons F L ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (hammingNorm_add_le F L.sum).trans (Nat.add_le_add_left ih _)

/-! ### Colourings and maximal rounds -/

variable (HX G) in
/-- **The colouring of Lemma `partition`** (FGL, lines 994–1006). The set `N i` contains the
syndrome of every flip supported in `G i` (FGL: `N g = Γ_X(Γ_Z(g))`), and distinct generators of
the same colour have disjoint sets `N i`. -/
def IsParColoring (colour : ι → γ) (N : ι → Finset κ) : Prop :=
  (∀ i (F : Q → F2), (∀ q, F q ≠ 0 → q ∈ G i) → ∀ k, (HX *ᵥ F) k ≠ 0 → k ∈ N i) ∧
    ∀ i j, i ≠ j → colour i = colour j → Disjoint (N i) (N j)

/-- Generators of one colour, each with a check of `v` in its set `N i`, are at most `|v|`
many. -/
theorem card_le_hammingNorm_of_disjoint {N : ι → Finset κ} {A : Finset ι}
    (hA : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (N i) (N j)) {v : κ → F2}
    (hv : ∀ i ∈ A, ∃ k ∈ N i, v k ≠ 0) : #A ≤ hammingNorm v := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  obtain ⟨k₀, -, -⟩ := hv i₀ hi₀
  have : Inhabited κ := ⟨k₀⟩
  choose! g hgN hgv using hv
  unfold hammingNorm
  refine card_le_card_of_injOn g (fun i hi => ?_) fun i hi j hj hij => ?_
  · simpa using hgv i hi
  · by_contra hne
    refine disjoint_left.1 (hA i hi j hj hne) (hgN i hi) ?_
    rw [hij]
    exact hgN j hj

theorem IsParColoring.hammingNorm_le {colour : ι → γ} {N : ι → Finset κ}
    (hc : IsParColoring HX G colour N) {i : ι} {F : Q → F2} (hF : ∀ q, F q ≠ 0 → q ∈ G i) :
    hammingNorm (HX *ᵥ F) ≤ #(N i) := by
  unfold hammingNorm
  refine card_le_card fun k hk => ?_
  exact hc.1 i F hF k (by simpa using hk)

variable (HX G K) in
/-- **A maximal round of colour `a`** (FGL, Algorithm 3, one iteration of the loop, lines
1021–1031): a parallel round for the observed syndrome `s` whose flips lie in generators of colour
`a`, containing a flip inside `G i` for every generator `i` of colour `a` that has an admissible
flip. -/
def MaxRound (colour : ι → γ) (a : γ) (s : κ → F2) (L : List (Q → F2)) : Prop :=
  ParAdm HX G K s L ∧ (∀ F ∈ L, ∃ i, colour i = a ∧ ∀ q, F q ≠ 0 → q ∈ G i) ∧
    ∀ i, colour i = a → ∀ F, (∀ q, F q ≠ 0 → q ∈ G i) → Adm HX G K s F →
      ∃ F' ∈ L, ∀ q, F' q ≠ 0 → q ∈ G i

/-- **Maximal rounds exist**: choosing one admissible flip for every generator of colour `a` that
has one gives a maximal round. -/
theorem exists_maxRound [Finite ι] {colour : ι → γ} {N : ι → Finset κ}
    (hc : IsParColoring HX G colour N) (s : κ → F2) (a : γ) :
    ∃ L, MaxRound HX G K colour a s L := by
  classical
  have := Fintype.ofFinite ι
  let P : ι → Prop := fun i => colour i = a ∧
    ∃ F : Q → F2, (∀ q, F q ≠ 0 → q ∈ G i) ∧ Adm HX G K s F
  have hP : ∀ i, P i → ∃ F : Q → F2, (∀ q, F q ≠ 0 → q ∈ G i) ∧ Adm HX G K s F :=
    fun i hi => hi.2
  choose! pick hsupp hadm using hP
  refine ⟨(univ.filter P).toList.map pick, ⟨fun F hF => ?_, ?_⟩, fun F hF => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hF
    rw [mem_toList, mem_filter] at hi
    exact hadm i hi.2
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {i j} hi hj hij k hk => ?_) (nodup_toList _)
    rw [mem_toList, mem_filter] at hi hj
    by_contra hk'
    exact disjoint_left.1 (hc.2 i j hij (hi.2.1.trans hj.2.1.symm))
      (hc.1 i _ (hsupp i hi.2) k hk) (hc.1 j _ (hsupp j hj.2) k hk')
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hF
    rw [mem_toList, mem_filter] at hi
    exact ⟨i, hi.2.1, hsupp i hi.2⟩
  · intro i hi F hF hFa
    have hPi : P i := ⟨hi, F, hF, hFa⟩
    exact ⟨pick i, List.mem_map.2 ⟨i, by simpa using hPi, rfl⟩, hsupp i hPi⟩

variable (HX G K) in
/-- **A run of Algorithm 3 with the maximal rule** along a list of colours: one maximal round of
each listed colour in turn, each for the syndrome left by the previous ones. -/
inductive MaxRun (colour : ι → γ) : (κ → F2) → List γ → List (List (Q → F2)) → Prop
  | nil (s : κ → F2) : MaxRun colour s [] []
  | cons (s : κ → F2) (a : γ) (as : List γ) (L : List (Q → F2)) (Ls : List (List (Q → F2)))
      (h : MaxRound HX G K colour a s L) (hLs : MaxRun colour (s + HX *ᵥ L.sum) as Ls) :
      MaxRun colour s (a :: as) (L :: Ls)

/-- A run with the maximal rule exists along every list of colours. -/
theorem exists_maxRun [Finite ι] {colour : ι → γ} {N : ι → Finset κ}
    (hc : IsParColoring HX G colour N) (s : κ → F2) (as : List γ) :
    ∃ Ls, MaxRun HX G K colour s as Ls := by
  induction as generalizing s with
  | nil => exact ⟨[], MaxRun.nil s⟩
  | cons a as ih =>
    obtain ⟨L, hL⟩ := exists_maxRound (K := K) hc s a
    obtain ⟨Ls, hLs⟩ := ih (s + HX *ᵥ L.sum)
    exact ⟨L :: Ls, MaxRun.cons s a as L Ls hL hLs⟩

variable {colour : ι → γ}

/-- A run with the maximal rule is a run of the parallel decoder. -/
theorem MaxRun.parRun {s : κ → F2} {as : List γ} {Ls : List (List (Q → F2))}
    (h : MaxRun HX G K colour s as Ls) : ParRun HX G K s Ls := by
  induction h with
  | nil s => exact ParRun.nil s
  | cons s a as L Ls hL _ ih => exact ParRun.cons s L Ls hL.1 ih

/-- A run along `as₁ ++ as₂` splits into a run along `as₁` and a run along `as₂`. -/
theorem MaxRun.split {s : κ → F2} {as₁ as₂ : List γ} {Ls : List (List (Q → F2))}
    (h : MaxRun HX G K colour s (as₁ ++ as₂) Ls) :
    ∃ Ls₁ Ls₂, Ls = Ls₁ ++ Ls₂ ∧ MaxRun HX G K colour s as₁ Ls₁ ∧
      MaxRun HX G K colour (s + HX *ᵥ Ls₁.flatten.sum) as₂ Ls₂ := by
  induction as₁ generalizing s Ls with
  | nil => exact ⟨[], Ls, rfl, MaxRun.nil s, by simpa using h⟩
  | cons a as₁ ih =>
    cases h with
    | cons _ _ _ L Ls' hL hLs =>
      obtain ⟨Ls₁, Ls₂, rfl, h₁, h₂⟩ := ih hLs
      refine ⟨L :: Ls₁, Ls₂, rfl, MaxRun.cons s a as₁ L Ls₁ hL h₁, ?_⟩
      simpa [List.flatten_cons, List.sum_append, mulVec_add, add_assoc] using h₂

/-! ### The decrease of the syndrome over one sweep -/

/-- **The counting step of Lemma `pn synd decrease`** (FGL, eqs. (eq3)–(eq5), lines 1086–1108).
Let `pick i`, for the generators `i` of a set `A` of one colour `a`, be admissible flips inside
`G i` for the syndrome `s`. A run with the maximal rule from `s` along colours including `a`
lowers twice the syndrome weight by at least `|A|`: a flip `pick i` stays admissible until the
round of colour `a` unless an earlier flip touches `N i`, and then generator `i` flips. -/
theorem MaxRun.card_le {N : ι → Finset κ} (hc : IsParColoring HX G colour N) {s : κ → F2}
    {as : List γ} {Ls : List (List (Q → F2))} (h : MaxRun HX G K colour s as Ls) {a : γ}
    (ha : a ∈ as) {A : Finset ι} {pick : ι → Q → F2}
    (hA : ∀ i ∈ A, colour i = a ∧ (∀ q, pick i q ≠ 0 → q ∈ G i) ∧ Adm HX G K s (pick i)) :
    #A + 2 * hammingNorm (s + HX *ᵥ Ls.flatten.sum) ≤ 2 * hammingNorm s := by
  classical
  induction h generalizing A with
  | nil s => simp at ha
  | cons s a' as L Ls hL hLs ih =>
    have hdisj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (N i) (N j) := fun i hi j hj hij =>
      hc.2 i j hij ((hA i hi).1.trans (hA j hj).1.symm)
    have h0 := hL.1.run.hammingNorm_mulVec_sum_le
    have h1 := hLs.parRun.run.hammingNorm_mulVec_sum_le
    simp only [List.flatten_cons, List.sum_append, mulVec_add, ← add_assoc]
    by_cases haa : a' = a
    · subst haa
      have hcard : #A ≤ hammingNorm (HX *ᵥ L.sum) := by
        refine card_le_hammingNorm_of_disjoint hdisj fun i hi => ?_
        obtain ⟨hci, hsupp, hadm⟩ := hA i hi
        obtain ⟨F', hF'L, hF'⟩ := hL.2.2 i hci _ hsupp hadm
        obtain ⟨k, hk⟩ := (hL.1.1 F' hF'L).exists_mulVec_ne_zero
        exact ⟨k, hc.1 i F' hF' k hk, mulVec_sum_apply_ne_zero hL.1.2 hF'L hk⟩
      omega
    · have ha' : a ∈ as := by
        rcases List.mem_cons.1 ha with h | h
        · exact absurd h.symm haa
        · exact h
      set d := HX *ᵥ L.sum
      let P : ι → Prop := fun i => ∀ k, d k ≠ 0 → (HX *ᵥ pick i) k = 0
      have hA₁ := ih ha' (A := A.filter P) fun i hi => by
        obtain ⟨hiA, hPi⟩ := mem_filter.1 hi
        obtain ⟨hci, hsupp, hadm⟩ := hA i hiA
        refine ⟨hci, hsupp, ?_⟩
        rw [adm_iff] at hadm ⊢
        rwa [ov_add_of_disjoint hPi]
      have hA₂ : #(A.filter fun i => ¬ P i) ≤ hammingNorm d := by
        refine card_le_hammingNorm_of_disjoint (fun i hi j hj => hdisj i (mem_filter.1 hi).1 j
          (mem_filter.1 hj).1) fun i hi => ?_
        obtain ⟨hiA, hPi⟩ := mem_filter.1 hi
        simp only [P, not_forall] at hPi
        obtain ⟨k, hdk, hk⟩ := hPi
        exact ⟨k, hc.1 i _ (hA i hiA).2.1 k hk, hdk⟩
      have := card_filter_add_card_filter_not (s := A) P
      omega

variable (HX G K) in
/-- **The mass hypothesis** (FGL, Proposition `error_qubits_syn`, lines 583–595, followed by the
choice of one of the `χ` colours, eq. (eq2), lines 1079–1083). For every residual error `x` of
weight below `W` and every syndrome error `D`, there are a colour `a` and flips `pick i`, one
inside `G i` for each generator `i` of a set `A` of generators of colour `a`, each admissible for
the observed syndrome `HX x + D`, whose syndromes have total weight at least
`m (|HX x| − c₂ |D ∩ HX x|)`. In the source, `m = c₁ / χ`. -/
def Mass (colour : ι → γ) (W : ℕ) (m c₂ : ℝ) : Prop :=
  ∀ (x : Q → F2) (D : κ → F2), hammingNorm x < W →
    ∃ (a : γ) (A : Finset ι) (pick : ι → Q → F2),
      (∀ i ∈ A, colour i = a ∧ (∀ q, pick i q ≠ 0 → q ∈ G i) ∧
        Adm HX G K (HX *ᵥ x + D) (pick i)) ∧
      m * ((hammingNorm (HX *ᵥ x) : ℝ) - c₂ * ov D (HX *ᵥ x)) ≤
        ∑ i ∈ A, (hammingNorm (HX *ᵥ pick i) : ℝ)

theorem ov_le_hammingNorm_left {α : Type*} [Fintype α] (s d : α → F2) :
    ov s d ≤ hammingNorm s := by
  unfold ov hammingNorm
  refine card_le_card fun k hk => ?_
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  exact hk.1

/-- **Lemma `pn synd decrease`** (FGL, lines 1066–1122). Assume the colouring of Lemma
`partition` with sets `N i` of at most `b` checks, and the mass hypothesis. Let the observed
syndrome be `σ = HX x + D` with `|x| < W` and `|σ| ≥ c |D|`. Then a sweep of the maximal rule
through all colours leaves a syndrome of weight at most `η |σ|`, with
`η = 1 − m (c − 1 − c₂) / (2 b c)` (FGL: `1 − β c₁ (c − 1 − c₂) / (d_A d_B χ c)` with
`β = 1/2`). -/
theorem MaxRun.contract {N : ι → Finset κ} (hc : IsParColoring HX G colour N) {b : ℕ}
    (hb : ∀ i, #(N i) ≤ b) (hb0 : 0 < b) {W : ℕ} {m c₂ c : ℝ}
    (hmass : Mass HX G K colour W m c₂) (hm : 0 ≤ m) (hc₂ : 0 ≤ c₂) (hc0 : 0 < c)
    {x : Q → F2} {D : κ → F2} (hx : hammingNorm x < W) {as : List γ} (has : ∀ a, a ∈ as)
    {Ls : List (List (Q → F2))} (h : MaxRun HX G K colour (HX *ᵥ x + D) as Ls)
    (hbig : c * hammingNorm D ≤ hammingNorm (HX *ᵥ x + D)) :
    (hammingNorm (HX *ᵥ x + D + HX *ᵥ Ls.flatten.sum) : ℝ) ≤
      (1 - m * (c - 1 - c₂) / (2 * b * c)) * hammingNorm (HX *ᵥ x + D) := by
  obtain ⟨a, A, pick, hA, hM⟩ := hmass x D hx
  have hcard := h.card_le hc (has a) hA
  have hsum : ∑ i ∈ A, hammingNorm (HX *ᵥ pick i) ≤ b * #A := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => (hc.hammingNorm_le (hA i hi).2.1).trans (hb i)
  have hsum' : (∑ i ∈ A, (hammingNorm (HX *ᵥ pick i) : ℝ)) ≤ b * #A := by
    exact_mod_cast hsum
  have hcard' : (#A : ℝ) + 2 * hammingNorm (HX *ᵥ x + D + HX *ᵥ Ls.flatten.sum) ≤
      2 * hammingNorm (HX *ᵥ x + D) := by exact_mod_cast hcard
  have hS : (hammingNorm (HX *ᵥ x + D) : ℝ) ≤ hammingNorm (HX *ᵥ x) + hammingNorm D := by
    exact_mod_cast hammingNorm_add_le _ _
  have hov : (ov D (HX *ᵥ x) : ℝ) ≤ hammingNorm D := by
    exact_mod_cast ov_le_hammingNorm_left D (HX *ᵥ x)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb0
  set S := (hammingNorm (HX *ᵥ x + D) : ℝ)
  set E := (hammingNorm (HX *ᵥ x + D + HX *ᵥ Ls.flatten.sum) : ℝ)
  set h' := (hammingNorm (HX *ᵥ x) : ℝ)
  set Dn := (hammingNorm D : ℝ)
  set o := (ov D (HX *ᵥ x) : ℝ)
  have hkey : 2 * b * c * E ≤ (2 * b * c - m * (c - 1 - c₂)) * S := by
    have h1 : m * (h' - c₂ * o) ≤ b * #A := hM.trans hsum'
    have h2 : 0 ≤ m * ((1 + c₂) * (S - c * Dn)) :=
      mul_nonneg hm (mul_nonneg (by linarith) (by linarith))
    have h3 : 0 ≤ m * (c₂ * (Dn - o)) := mul_nonneg hm (mul_nonneg hc₂ (by linarith))
    have h4 : 0 ≤ m * (h' + Dn - S) := mul_nonneg hm (by linarith)
    have h5 : c * (2 * b * E) ≤ c * (2 * b * S - b * #A) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hc0.le
    nlinarith
  have hpos : (0 : ℝ) < 2 * b * c := by positivity
  rw [show (1 - m * (c - 1 - c₂) / (2 * b * c)) = (2 * b * c - m * (c - 1 - c₂)) / (2 * b * c) by
    field_simp, div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

/-! ### The number of sweeps -/

/-- **The syndrome decreases geometrically until it is `c |D|`-small** (FGL, Lemma
`pn synd decrease` iterated, as in the proof of Lemma `np small witness`, lines 1150–1160). Let
`cyc` list every colour, and run `n` sweeps of the maximal rule along `cyc` from the syndrome
`HX e + D`, with `|e| + 2 K |HX e + D| < W`. If `η` is at least the factor of
`MaxRun.contract` and `0 ≤ η ≤ 1`, the final syndrome weight is at most
`max (ηⁿ |HX e + D|, c |D|)`. -/
theorem MaxRun.le_max_pow {N : ι → Finset κ} (hc : IsParColoring HX G colour N) {b : ℕ}
    (hb : ∀ i, #(N i) ≤ b) (hb0 : 0 < b) {W : ℕ} {m c₂ c η : ℝ}
    (hmass : Mass HX G K colour W m c₂) (hm : 0 ≤ m) (hc₂ : 0 ≤ c₂) (hc0 : 0 < c)
    (hη : 1 - m * (c - 1 - c₂) / (2 * b * c) ≤ η) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {cyc : List γ} (hcyc : ∀ a, a ∈ cyc) (n : ℕ) {e : Q → F2} {D : κ → F2}
    (hsmall : hammingNorm e + K * (2 * hammingNorm (HX *ᵥ e + D)) < W)
    {Ls : List (List (Q → F2))}
    (h : MaxRun HX G K colour (HX *ᵥ e + D) (List.replicate n cyc).flatten Ls) :
    (hammingNorm (HX *ᵥ e + D + HX *ᵥ Ls.flatten.sum) : ℝ) ≤
      max (η ^ n * hammingNorm (HX *ᵥ e + D)) (c * hammingNorm D) := by
  induction n generalizing e Ls with
  | zero =>
    cases h
    simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons] at h
    obtain ⟨Ls₁, Ls₂, rfl, h₁, h₂⟩ := h.split
    have hs₁ : HX *ᵥ e + D + HX *ᵥ Ls₁.flatten.sum = HX *ᵥ (e + Ls₁.flatten.sum) + D := by
      rw [mulVec_add, add_right_comm]
    rw [hs₁] at h₂
    have hsum := h₁.parRun.sum_le
    have hnorm := hammingNorm_list_sum_le Ls₁.flatten
    have he := hammingNorm_add_le e Ls₁.flatten.sum
    rw [hs₁] at hsum
    have hsmall' : hammingNorm (e + Ls₁.flatten.sum) +
        K * (2 * hammingNorm (HX *ᵥ (e + Ls₁.flatten.sum) + D)) < W := by omega
    have ih' := ih hsmall' h₂
    rw [List.flatten_append, List.sum_append, mulVec_add, ← add_assoc, hs₁]
    have hS₁ : (hammingNorm (HX *ᵥ (e + Ls₁.flatten.sum) + D) : ℝ) ≤
        hammingNorm (HX *ᵥ e + D) := by
      have := h₁.parRun.run.length_le
      rw [hs₁] at this
      have : hammingNorm (HX *ᵥ (e + Ls₁.flatten.sum) + D) ≤ hammingNorm (HX *ᵥ e + D) := by
        omega
      exact_mod_cast this
    set S := (hammingNorm (HX *ᵥ e + D) : ℝ)
    set S₁ := (hammingNorm (HX *ᵥ (e + Ls₁.flatten.sum) + D) : ℝ)
    have hηn : 0 ≤ η ^ n := pow_nonneg hη0 n
    refine ih'.trans (max_le ?_ (le_max_right _ _))
    by_cases hbig : c * hammingNorm D ≤ S
    · have hcon := h₁.contract hc hb hb0 hmass hm hc₂ hc0 (by omega) hcyc hbig
      rw [hs₁] at hcon
      have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
      refine le_max_of_le_left ?_
      calc η ^ n * S₁ ≤ η ^ n * (η * S) :=
            mul_le_mul_of_nonneg_left (hcon.trans (mul_le_mul_of_nonneg_right hη hS0)) hηn
        _ = η ^ (n + 1) * S := by ring
    · refine le_max_of_le_right ?_
      calc η ^ n * S₁ ≤ 1 * S₁ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hη0 hη1) (Nat.cast_nonneg _)
        _ ≤ c * hammingNorm D := by linarith

/-- After more than `log_{1/η} s` sweeps, `ηⁿ s < 1`: the number of sweeps of Algorithm 3 is
`f₀(s) / χ` (FGL, the function `f₀`, lines 534–545). -/
theorem pow_mul_lt_one_of_logb_lt {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {s : ℕ} {n : ℕ}
    (hn : Real.logb η⁻¹ s < n) : η ^ n * s < 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 : 1 < η⁻¹ := one_lt_inv₀ hη0 |>.2 hη1
  rw [Real.logb_lt_iff_lt_rpow h1 hs', Real.rpow_natCast, inv_pow] at hn
  have hηn : 0 < η ^ n := pow_pos hη0 n
  calc η ^ n * s < η ^ n * (η ^ n)⁻¹ := mul_lt_mul_of_pos_left hn hηn
    _ = 1 := mul_inv_cancel₀ hηn.ne'

/-- **Single-shot decoding by the parallel decoder after `O(log |σ₀|)` sweeps** (FGL, the case of
Lemma `np small witness` for the whole residual error, lines 1126–1178, from Lemma
`pn synd decrease` and Lemma `robust`). Under `Key` (which gives robustness, `robust`), the
colouring of Lemma `partition` and the mass hypothesis, let `0 < η < 1` be at least the factor
of `MaxRun.contract`. Run `n > log_{1/η} |σ₀|` sweeps of the maximal rule through all colours
from `σ₀ = HX e + D`, with `|e| + 2 K |σ₀| < W`. Then the final syndrome weight is at most
`c |D|` and the residual error is within `5 K (c + 1) |D| / 4` of the stabilizers `S`. -/
theorem MaxRun.round {N : ι → Finset κ} (hc : IsParColoring HX G colour N) {b : ℕ}
    (hb : ∀ i, #(N i) ≤ b) (hb0 : 0 < b) {S : Submodule F2 (Q → F2)} {W : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    {m c₂ c η : ℝ} (hmass : Mass HX G K colour W m c₂) (hm : 0 ≤ m) (hc₂ : 0 ≤ c₂)
    (hc0 : 0 < c) (hη : 1 - m * (c - 1 - c₂) / (2 * b * c) ≤ η) (hη0 : 0 < η) (hη1 : η < 1)
    {cyc : List γ} (hcyc : ∀ a, a ∈ cyc) {e : Q → F2} {D : κ → F2}
    (hsmall : hammingNorm e + K * (2 * hammingNorm (HX *ᵥ e + D)) < W) {n : ℕ}
    (hn : Real.logb η⁻¹ (hammingNorm (HX *ᵥ e + D)) < n) {Ls : List (List (Q → F2))}
    (h : MaxRun HX G K colour (HX *ᵥ e + D) (List.replicate n cyc).flatten Ls) :
    (hammingNorm (HX *ᵥ e + D + HX *ᵥ Ls.flatten.sum) : ℝ) ≤ c * hammingNorm D ∧
      ∃ y ∈ S, 4 * (hammingNorm (e + Ls.flatten.sum + y) : ℝ) ≤
        5 * K * (c + 1) * hammingNorm D := by
  have hmax := h.le_max_pow hc hb hb0 hmass hm hc₂ hc0 hη hη0.le hη1.le hcyc n hsmall
  have hlt := pow_mul_lt_one_of_logb_lt hη0 hη1 hn
  have hDn : (0 : ℝ) ≤ c * hammingNorm D := mul_nonneg hc0.le (Nat.cast_nonneg _)
  set E := hammingNorm (HX *ᵥ e + D + HX *ᵥ Ls.flatten.sum)
  have hE : (E : ℝ) ≤ c * hammingNorm D := by
    rcases le_max_iff.1 hmax with h1 | h1
    · have : E = 0 := by
        have : (E : ℝ) < 1 := h1.trans_lt hlt
        exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
      rw [this, Nat.cast_zero]
      exact hDn
    · exact h1
  refine ⟨hE, ?_⟩
  obtain ⟨y, hy, hred, hle⟩ := exists_red S (e + Ls.flatten.sum)
  have hsum := h.parRun.sum_le
  have hnorm := hammingNorm_list_sum_le Ls.flatten
  have hex := hammingNorm_add_le e Ls.flatten.sum
  have hW : hammingNorm (e + Ls.flatten.sum + y) < W := by omega
  have hrob := robust hdist hkey hred hW
  have hσ : HX *ᵥ (e + Ls.flatten.sum + y) = (HX *ᵥ e + D + HX *ᵥ Ls.flatten.sum) + D := by
    rw [mulVec_add HX (e + Ls.flatten.sum) y, hS0 y hy, add_zero, mulVec_add, add_right_comm _ D,
      add_assoc _ D D, F2.vec_add_self, add_zero]
  have hxE : hammingNorm (HX *ᵥ (e + Ls.flatten.sum + y)) ≤ E + hammingNorm D := by
    rw [hσ]
    exact hammingNorm_add_le _ _
  refine ⟨y, hy, ?_⟩
  generalize e + Ls.flatten.sum + y = z at hrob hxE ⊢
  have hrob' : (4 * hammingNorm z : ℝ) ≤ 5 * K * hammingNorm (HX *ᵥ z) := by
    exact_mod_cast hrob
  have hxE' : (hammingNorm (HX *ᵥ z) : ℝ) ≤ E + hammingNorm D := by exact_mod_cast hxE
  have hK : (0 : ℝ) ≤ 5 * K := by positivity
  calc 4 * (hammingNorm z : ℝ) ≤ 5 * K * hammingNorm (HX *ᵥ z) := hrob'
    _ ≤ 5 * K * (c * hammingNorm D + hammingNorm D) :=
        mul_le_mul_of_nonneg_left (hxE'.trans (by linarith)) hK
    _ = 5 * K * (c + 1) * hammingNorm D := by ring

end SingleShot

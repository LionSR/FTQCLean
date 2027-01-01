/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromePacking.CriticalTilt
import FTQCLean.FT.Decoding.SyndromePacking.ObservableQueries

/-!
# Decoding at the critical branching factor

At `2 b √(p(1-p)) = 1` the usual minimum-weight bound for a single
bit stops decaying. An alternative decoder rejects errors that admit
an excessive prefix or a long balanced sequence ending in a majority.
It works also for logical observables in the presence of short kernel
words. The error scales as a stretched exponential in the cube root of
distance, with no dependence on the number of checks or sites outside
the observable support.

For comparison, the cube-root scale occurs for a killed branching
random walk in Jaffuel, arXiv:0911.2227, Proposition 1.4. Here both
overlap between branches and correlations between faults are allowed.
-/

open Matrix Finset
open scoped symmDiff

namespace SyndromePacking.Critical

open BinarySearch Observable

variable {V X Z : Type*} [Fintype V] [LinearOrder V] [Fintype X] [LinearOrder X]
  {H : Matrix X V F2} {E F U A B C I : Finset V} {i : V} {b L k h d : ℕ}

/-- Extend by exactly `L` fresh sites using the pivot rule. -/
def front (H : Matrix X V F2) (L : ℕ) (U : Finset V) : Finset (Finset V) :=
  (leaves H L U).filter fun A => #A = #U + L

theorem front_spec (ha : A ∈ front H L U) :
    U ⊆ A ∧ #A = #U + L ∧ #(A \ U) = L := by
  obtain ⟨hm, he⟩ := mem_filter.mp ha
  have hu := (leaf_structure hm).1
  exact ⟨hu, he, by rw [card_sdiff_of_subset hu, he, Nat.add_sub_cancel_left]⟩

theorem front_count (hh : H.RowWeightLe (b + 1)) (hb : 0 < b) (L : ℕ) (U : Finset V) :
    #(front H L U) ≤ b ^ L :=
  (card_filter_le _ _).trans (Quiet.Search.leaf_count hh hb L U)

theorem front_circuit (hc : Circuit H C) (hu : U.Nonempty) (hus : U ⊆ C)
    (hs : #U + L ≤ #C) : ∃ A ∈ front H L U, A ⊆ C := by
  obtain ⟨A, ha, hs'⟩ := Quiet.Search.occupied (G := H) (t := L) hus
    fun x _ => congrFun hc.2.1 x
  refine ⟨A, mem_filter.mpr ⟨ha, ?_⟩, hs'⟩
  obtain ⟨hle, hsize, he | he⟩ := leaf_structure ha
  · have hh := hc.2.2 A (hu.mono hle) hs' he
    exact hsize.antisymm (hh ▸ hs)
  · exact he

/-- Flag if the walk crosses the upper barrier at one of the first
three block boundaries, or if a balanced pair leads to another flag.
At depth zero the test uses a weak majority on the entire prefix. -/
def Bad (H : Matrix X V F2) (L h : ℕ) : ℕ → Finset V → Finset V → Prop
  | 0, U, E => #U ≤ 2 * #(U ∩ E)
  | k + 1, U, E => #U + h ≤ 2 * #(U ∩ E) ∨
      ∃ A ∈ front H L U, #A + h ≤ 2 * #(A ∩ E) ∨
        ∃ B ∈ front H L A, #B + h ≤ 2 * #(B ∩ E) ∨
          Tilt.Close h (A \ U) (B \ A) E ∧ Bad H L h k B E

instance decBad (H : Matrix X V F2) (L h k : ℕ) (U E : Finset V) :
    Decidable (Bad H L h k U E) := by
  induction k generalizing U with
  | zero => rw [Bad]; infer_instance
  | succ k ih =>
    rw [Bad]
    letI := ih
    infer_instance

omit [Fintype V] in
theorem opposite (hc : U ⊆ E ∆ F) : #(U ∩ E) + #(U ∩ F) = #U := by
  have he : U ∩ F = U \ (U ∩ E) := by
    ext i
    by_cases hi : i ∈ U
    · have hs := mem_symmDiff.mp (hc hi)
      simp only [mem_sdiff, mem_inter]
      tauto
    · simp [hi]
  rw [he, card_sdiff_of_subset inter_subset_left,
    Nat.add_sub_of_le (card_le_card inter_subset_left)]

omit [Fintype V] in
theorem gain_sites (hu : U ⊆ A) (E : Finset V) :
    #(A ∩ E) = #(U ∩ E) + #((A \ U) ∩ E) := by
  rw [show (A \ U) ∩ E = (A ∩ E) \ (U ∩ E) by
    ext i; simp only [mem_sdiff, mem_inter]; tauto]
  have hs : U ∩ E ⊆ A ∩ E := inter_subset_inter_right hu
  rw [card_sdiff_of_subset hs, Nat.add_sub_of_le (card_le_card hs)]

omit [Fintype V] in
theorem close_of_barriers (ha : U ⊆ A) (hb : A ⊆ B)
    (ha' : #A = #U + L) (hb' : #B = #A + L)
    (hc : B ⊆ E ∆ F)
    (hu : ¬#U + h ≤ 2 * #(U ∩ E)) (hu' : ¬#U + h ≤ 2 * #(U ∩ F))
    (hv : ¬#A + h ≤ 2 * #(A ∩ E)) (hv' : ¬#A + h ≤ 2 * #(A ∩ F))
    (hw : ¬#B + h ≤ 2 * #(B ∩ E)) (hw' : ¬#B + h ≤ 2 * #(B ∩ F)) :
    Tilt.Close h (A \ U) (B \ A) E := by
  have h₁ := opposite (ha.trans (hb.trans hc))
  have h₂ := opposite (hb.trans hc)
  have h₃ := opposite hc
  have he := gain_sites ha E
  have he' := gain_sites hb E
  unfold Tilt.Close
  omega

/-- On a circuit of disagreement one of the two errors is flagged.
The circuit is minimal, so the pivot rule can follow it without ever
being interrupted by a short trivial kernel support. -/
theorem flag_pair (hc : Circuit H C) (hs : C ⊆ E ∆ F) (hu : U.Nonempty) (hus : U ⊆ C)
    (hd : #U + k * (2 * L) ≤ #C) : Bad H L h k U E ∨ Bad H L h k U F := by
  induction k generalizing U with
  | zero =>
    have := opposite (hus.trans hs)
    rw [Bad, Bad]
    omega
  | succ k ih =>
    rw [Nat.succ_mul] at hd
    obtain ⟨A, ha, ha'⟩ := front_circuit hc hu hus (show #U + L ≤ #C by omega)
    obtain ⟨hua, hea, _⟩ := front_spec ha
    obtain ⟨B, hb, hb'⟩ := front_circuit hc (hu.mono hua) ha' (show #A + L ≤ #C by omega)
    obtain ⟨hab, heb, _⟩ := front_spec hb
    have hk := ih (hu.mono (hua.trans hab)) hb' (by omega)
    rw [Bad, Bad]
    by_contra hbad
    obtain ⟨hE, hF⟩ := not_or.mp hbad
    have noH {G : Finset V} (hG : ¬Bad H L h (k + 1) U G) :
        (¬#U + h ≤ 2 * #(U ∩ G)) ∧ (¬#A + h ≤ 2 * #(A ∩ G)) ∧
        (¬#B + h ≤ 2 * #(B ∩ G)) ∧ ¬(Tilt.Close h (A \ U) (B \ A) G ∧ Bad H L h k B G) := by
      rw [Bad] at hG
      obtain ⟨h₁, h₂⟩ := not_or.mp hG
      obtain ⟨h₃, h₄⟩ := not_or.mp (show ¬_ from fun hm => h₂ ⟨A, ha, hm⟩)
      exact ⟨h₁, h₃, not_or.mp (fun hm => h₄ ⟨B, hb, hm⟩)⟩
    obtain ⟨huE, haE, hbE, he⟩ := noH hE
    obtain ⟨huF, haF, hbF, hf⟩ := noH hF
    rcases hk with hk | hk
    · exact he ⟨close_of_barriers hua hab hea heb (hb'.trans hs) huE huF haE haF hbE hbF, hk⟩
    · rw [symmDiff_comm] at hs
      exact hf ⟨close_of_barriers hua hab hea heb (hb'.trans hs) huF huE haF haE hbF hbE, hk⟩

section Prob

variable {p c v : ℝ} {T : Tilt b p} {w : Finset V → ℝ}

/-- Tilted upper moments off the current prefix. -/
structure State (T : Tilt b p) (U : Finset V) (c : ℝ) (w : Finset V → ℝ) : Prop where
  nonneg : ∀ E, 0 ≤ w E
  bound : Bound p U c (fun E => w E * T.score U E)

namespace State

omit [Fintype X] [LinearOrder X] in
theorem init (T : Tilt b p) (hw : IsLocalStochastic w fun _ => p) (U : Finset V) :
    State T U (((b : ℝ)⁻¹) ^ #U) w := by
  have he : Bound p ∅ 1 w :=
    ⟨hw.nonneg, fun A _ => by simpa using hw.sum_superset_le A⟩
  exact ⟨hw.nonneg, by simpa using T.single he (disjoint_empty_left U)⟩

theorem step (hs : State T U c w) (ha : A ∈ front H L U) :
    State T A (c * ((b : ℝ)⁻¹) ^ L) w := by
  obtain ⟨hu, _, hd⟩ := front_spec ha
  have hd' : Disjoint U (A \ U) := disjoint_sdiff_self_right
  have he := T.single hs.bound hd'
  simp_rw [mul_assoc (w _), ← T.score_union hd', union_sdiff_of_subset hu, hd] at he
  exact ⟨hs.nonneg, he⟩

theorem pair (hs : State T U c w) (ha : A ∈ front H L U) (hb : B ∈ front H L A)
    (hl : 0 < L) (hh : 64 * h ^ 2 ≤ L) :
    State T B (c * ((b : ℝ)⁻¹) ^ L * ((b : ℝ)⁻¹) ^ L * (15 / 16))
      (fun E => if Tilt.Close h (A \ U) (B \ A) E then w E else 0) := by
  obtain ⟨hu, _, ha'⟩ := front_spec ha
  obtain ⟨hav, _, hb'⟩ := front_spec hb
  have hd₁ : Disjoint (A \ U) (B \ A) := Disjoint.mono_left sdiff_subset disjoint_sdiff_self_right
  have hd₂ : Disjoint U ((A \ U) ∪ (B \ A)) :=
    disjoint_union_right.mpr ⟨disjoint_sdiff_self_right,
      Disjoint.mono_left hu disjoint_sdiff_self_right⟩
  have he := T.pair hs.bound hd₂ hd₁ ha' hb' hl hh
  have hsum : U ∪ ((A \ U) ∪ (B \ A)) = B := by
    rw [← union_assoc, union_sdiff_of_subset hu, union_sdiff_of_subset hav]
  have hmul : c * (((b : ℝ)⁻¹) ^ #((A \ U) ∪ (B \ A)) * (15 / 16)) =
      c * ((b : ℝ)⁻¹) ^ L * ((b : ℝ)⁻¹) ^ L * (15 / 16) := by
    rw [card_union_of_disjoint hd₁, ha', hb', pow_add]; ring
  rw [hmul, hsum] at he
  refine ⟨fun E => ite_nonneg (hs.nonneg E) le_rfl, ?_⟩
  convert he using 1
  funext E
  split
  · have hscore := T.score_union hd₂ E
    rw [hsum] at hscore
    rw [hscore, mul_assoc]
  · rw [zero_mul, mul_zero]

omit [Fintype X] [LinearOrder X] in
theorem large (hs : State T U c w) (h : ℕ) :
    ∑ E with #U + h ≤ 2 * #(U ∩ E), w E ≤ c * (b : ℝ)⁻¹ ^ h := by
  have hb := T.branch
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), sum_mul]
  refine le_trans ?_ hs.bound.total
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun E => #U + h ≤ 2 * #(U ∩ E)) univ) fun E _ _ => hs.bound.nonneg E)
  exact sum_le_sum fun E he => mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) T.branch_le h).trans (T.score_ge _ _ (mem_filter.mp he).2))
    (hs.nonneg E)

end State

/-- The branching factors are paid exactly by the tilted costs. -/
theorem sum_front (hh : H.RowWeightLe (b + 1)) (hb : 0 < b)
    (hw : ∀ E, 0 ≤ w E) (hv : 0 ≤ v)
    (P : Finset V → Finset V → Prop) [∀ A, DecidablePred (P A)]
    (he : ∀ A ∈ front H L U, ∑ E with P A E, w E ≤ ((b : ℝ)⁻¹) ^ L * v) :
    ∑ E with ∃ A ∈ front H L U, P A E, w E ≤ v := by
  refine (sum_filter_exists_le _ P w hw).trans ((sum_le_sum he).trans ?_)
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  have hle : (#(front H L U) : ℝ) ≤ b ^ L := by exact_mod_cast front_count hh hb L U
  refine mul_le_of_le_one_left hv ?_
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
  exact hle

/-- Excess has a geometric cost. If both signs of the walk stay
between the barriers for one more pair of blocks, the tilted bound
contracts by a constant. -/
noncomputable def penalty (b h k : ℕ) : ℝ :=
  48 * (b : ℝ)⁻¹ ^ h + (15 / 16) ^ k

theorem State.bad_le (hs : State T U c w) (hh : H.RowWeightLe (b + 1))
    (hl : 0 < L) (hwid : 64 * h ^ 2 ≤ L) (k : ℕ) :
    ∑ E with Bad H L h k U E, w E ≤ c * penalty b h k := by
  have hb := T.branch
  induction k generalizing w c U with
  | zero =>
    have hc := hs.bound.cap
    simp only [Bad]
    have he := hs.large 0
    rw [Nat.add_zero, pow_zero, mul_one] at he
    exact he.trans (le_mul_of_one_le_right hc (by
      unfold penalty
      rw [pow_zero]
      exact le_add_of_nonneg_left (by positivity)))
  | succ k ih =>
    let a := (b : ℝ)⁻¹ ^ h
    let q := (15 : ℝ) / 16 * penalty b h k
    let m := ((b : ℝ)⁻¹) ^ L
    have hq : 0 ≤ q := by unfold q penalty; positivity
    have hc := hs.bound.cap
    have hbound : c * penalty b h (k + 1) =
        c * a + c * (a + (a + q)) := by
      unfold q penalty a
      rw [pow_succ]; ring
    simp only [Bad]
    rw [hbound]
    refine (sum_filter_or_le hs.nonneg _ _).trans (add_le_add (hs.large h) ?_)
    refine sum_front hh hb hs.nonneg (by unfold a; positivity) _ fun A ha => ?_
    have hsA := hs.step ha
    rw [show m * (c * (a + (a + q))) = c * m * a + c * m * (a + q) by ring]
    refine (sum_filter_or_le hs.nonneg _ _).trans (add_le_add (hsA.large h) ?_)
    refine sum_front hh hb hs.nonneg (by unfold a m; positivity) _ fun B hb' => ?_
    have hsB := hsA.step hb'
    rw [show m * (c * m * (a + q)) = c * m * m * a + c * m * m * q by ring]
    refine (sum_filter_or_le hs.nonneg _ _).trans (add_le_add (hsB.large h) ?_)
    have he := ih (hs.pair ha hb' hl hwid)
    rw [← sum_filter] at he
    simpa only [filter_filter, and_comm, q, m, mul_assoc] using he

/-- Bound for one root, independent of the size of the check system. -/
theorem bad_le (T : Tilt b p) (hw : IsLocalStochastic w fun _ => p)
    (hh : H.RowWeightLe (b + 1)) (hl : 0 < L) (hwid : 64 * h ^ 2 ≤ L) (k : ℕ) (i : V) :
    ∑ E with Bad H L h k {i} E, w E ≤ penalty b h k / b := by
  simpa only [card_singleton, pow_one, div_eq_inv_mul] using
    (State.init T hw {i}).bad_le hh hl hwid k

end Prob

section Recovery

variable [Fintype Z] {P : DistProblem X Z V} {w : Finset V → ℝ} {p : ℝ}

/-- A syndrome-compatible solution that passes all prefix tests on
the support of the requested observables. -/
def options (H : Matrix X V F2) (I : Finset V) (L h k : ℕ) (σ : X → F2) :=
  univ.filter fun E => fiber H σ E ∧ ∀ i ∈ I, ¬Bad H L h k {i} E

theorem mem_options {σ : X → F2} :
    E ∈ options H I L h k σ ↔ fiber H σ E ∧ ∀ i ∈ I, ¬Bad H L h k {i} E := by
  simp [options]

/-- All surviving solutions agree on the observable register. -/
theorem unique (hs : Supported P I) (hd : P.DistGE d) (hk : 1 + k * (2 * L) ≤ d)
    {σ : X → F2} (he : E ∈ options P.H I L h k σ) (hf : F ∈ options P.H I L h k σ) :
    P.L *ᵥ F2.indicator E = P.L *ᵥ F2.indicator F := by
  obtain ⟨he, he'⟩ := mem_options.mp he
  obtain ⟨hf, hf'⟩ := mem_options.mp hf
  have hz : fiber P.H 0 (E ∆ F) := by
    unfold fiber at *
    rw [F2.indicator_symmDiff, mulVec_add, he, hf, F2.vec_add_eq_zero_iff]
  rw [← F2.vec_add_eq_zero_iff, ← mulVec_add, ← F2.indicator_symmDiff]
  by_contra hn
  obtain ⟨C, hc, hC, hne⟩ := circuit_of_nonzero hz hn
  obtain ⟨i, hi, hi'⟩ := hs.hit C hne
  have hh := hd _ ⟨hC.2.1, hne⟩
  rw [F2.hammingNorm_indicator] at hh
  have hp := flag_pair (h := h) (k := k) (L := L) hC hc (singleton_nonempty i)
    (singleton_subset_iff.mpr hi') (by rw [card_singleton]; exact hk.trans hh)
  exact hp.elim (he' i hi) (hf' i hi)

/-- Deterministic exhaustive reference solver. Pick any surviving
word, breaking ties by colex. Fall back to the full comparison decoder
when no such word exists. -/
def solve (P : DistProblem X Z V) (I : Finset V) (L h k : ℕ) : Decoder P := ⟨fun σ =>
  let R := options P.H I L h k σ
  if hh : R.Nonempty then
    F2.indicator (ofColex ((R.image toColex).min' (hh.image toColex)))
  else (BinarySearch.decoder P).decode σ⟩

omit [Fintype V] in
theorem chosen {R : Finset (Finset V)} (hh : R.Nonempty) :
    ofColex ((R.image toColex).min' (hh.image toColex)) ∈ R := by
  obtain ⟨F, hf, he⟩ := mem_image.mp (min'_mem (R.image toColex) (hh.image toColex))
  rw [← he]
  exact hf

theorem consistent (P : DistProblem X Z V) (I : Finset V) (L h k : ℕ) :
    (solve P I L h k).IsConsistent := by
  intro e
  simp only [solve]
  split
  next hh => exact (mem_options.mp (chosen hh)).1
  next => exact (decoder_minWeight P).1 e

theorem failure (hs : Supported P I) (hd : P.DistGE d) (hk : 1 + k * (2 * L) ≤ d)
    (he : (solve P I L h k).Fails (F2.indicator E)) :
    ∃ i ∈ I, Bad P.H L h k {i} E := by
  by_contra! hn
  have hm : E ∈ options P.H I L h k (P.H *ᵥ F2.indicator E) :=
    mem_options.mpr ⟨rfl, hn⟩
  apply ((consistent P I L h k).fails_iff.mp he)
  rw [mulVec_add, F2.vec_add_eq_zero_iff]
  have hr : (options P.H I L h k (P.H *ᵥ F2.indicator E)).Nonempty := ⟨E, hm⟩
  simp only [solve, dite_eq_left hr]
  exact unique hs hd hk hm (chosen hr)

/-- **Recovery at equality in the branching condition.** The right
hand side depends on the observable support, even though consistency
is enforced on every syndrome. Choosing `L = 64 h²` and `k = h`
gives stretched-exponential decay at distances `1 + 128 h³`. -/
theorem failProb (hs : Supported P I) (hd : P.DistGE d) (hh : P.H.RowWeightLe (b + 1))
    (hb : 2 ≤ b) (hp : 0 < p) (hp' : p ≤ 1 / 2) (hcrit : BranchCode.Blocks.base b p ≤ 1)
    (hl : 0 < L) (hwid : 64 * h ^ 2 ≤ L) (hk : 1 + k * (2 * L) ≤ d)
    (hw : IsLocalStochastic w fun _ => p) :
    (solve P I L h k).failProb w ≤ #I * (penalty b h k / b) := by
  obtain ⟨T⟩ := tilt hb hp hp' hcrit
  refine le_trans ?_ ((sum_filter_exists_le I (fun i E => Bad P.H L h k {i} E)
    w hw.nonneg).trans ?_)
  · exact sum_le_sum_of_subset_of_nonneg
      (monotone_filter_right _ fun _ _ => failure hs hd hk) (fun E _ _ => hw.nonneg E)
  · simpa only [sum_const, nsmul_eq_mul] using
      sum_le_sum (s := I) (fun i _ => bad_le T hw hh hl hwid k i)

/-- Restrict the search to the queries of the desired depth. -/
def signs (P : DistProblem X Z V) (I : Finset V) (Q : Finset X) (L h k : ℕ)
    (σ : X → F2) : Z → F2 :=
  P.L *ᵥ (solve (restrict P Q) I L h k).decode fun x => σ x.val

theorem signs_uses (P : DistProblem X Z V) (I : Finset V) (Q : Finset X) (L h k : ℕ) :
    Uses Q (signs P I Q L h k) := by
  intro σ σ' h
  have he : (fun x : Q => σ x.val) = fun x => σ' x.val := funext fun x => h _ x.property
  rw [signs, signs, he]

/-- Predict the requested logical signs from local queries without
needing a solution to the full syndrome. -/
theorem signs_error (hs : Supported P I) (hd : P.DistGE d) (hh : P.H.RowWeightLe (b + 1))
    (hb : 2 ≤ b) (hp : 0 < p) (hp' : p ≤ 1 / 2) (hcrit : BranchCode.Blocks.base b p ≤ 1)
    (hl : 0 < L) (hwid : 64 * h ^ 2 ≤ L) (hk : 1 + k * (2 * L) ≤ d)
    (hw : IsLocalStochastic w fun _ => p) {Q : Finset X}
    (hq : probes P I (fun _ => k * (2 * L)) ⊆ Q) :
    error P w (signs P I Q L h k) ≤ #I * (penalty b h k / b) := by
  have hfail := failProb (hs.restrict Q) (distance hs hd hq) (row_le hh Q) hb hp hp' hcrit
    hl hwid (le_min hk (by omega)) hw
  rw [(consistent _ _ _ _ _).failProb_eq] at hfail
  refine le_trans ?_ hfail
  refine sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ ?_) (fun E _ _ => hw.nonneg E)
  intro E _ he
  rw [mulVec_add, ne_eq, F2.vec_add_eq_zero_iff, eq_comm]
  exact he

end Recovery

theorem cube_penalty (hb : 2 ≤ b) (h : ℕ) :
    penalty b h (11 * h) ≤ 49 * (2 : ℝ)⁻¹ ^ h := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  unfold penalty
  rw [pow_mul]
  have h₁ := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hb') h
  have h₂ := pow_le_pow_left₀ (by positivity)
    (show (15 / 16 : ℝ) ^ 11 ≤ 2⁻¹ by norm_num) h
  linarith

theorem cube_length (h : ℕ) : 1 + 11 * h * (2 * (64 * h ^ 2)) = 1 + 1408 * h ^ 3 := by ring

/-- For any polynomial number of active sites, the total failure
bound tends to zero. This includes equality at the transition. -/
theorem eventually_small (hb : 2 ≤ b) (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ h : ℕ, 0 < h ∧ 1 + 1408 * h ^ 3 ≤ d ∧
      (d : ℝ) ^ r * (penalty b h (11 * h) / b) ≤ ε := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one (3 * r)
    (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  let c := (11264 : ℝ) ^ r * 49
  have hc := ht.const_mul c
  rw [mul_zero] at hc
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (hc.eventually_lt_const he)
  refine ⟨1 + 1408 * (m + 1) ^ 3, fun d hd => ?_⟩
  let P := fun j : ℕ => 1 + 1408 * j ^ 3 ≤ d
  let h := Nat.findGreatest P d
  have hlow : m + 1 ≤ d := (Nat.le_self_pow (by decide : 3 ≠ 0) (m + 1)).trans (by omega)
  have hp : P h := Nat.findGreatest_spec hlow hd
  have hh : m + 1 ≤ h := Nat.le_findGreatest hlow hd
  have hsmall : d ≤ 11264 * h ^ 3 := by
    have hh' := Nat.le_self_pow (by decide : 3 ≠ 0) h
    have hbound : h + 1 ≤ d := by unfold P at hp; omega
    have hn : ¬P (h + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hbound
    have hcube := Nat.pow_le_pow_left (show h + 1 ≤ 2 * h by omega) 3
    rw [mul_pow] at hcube
    unfold P at hn
    omega
  refine ⟨h, by omega, hp, le_trans ?_ (hm h (by omega)).le⟩
  have hn : 0 ≤ penalty b h (11 * h) := by unfold penalty; positivity
  have hle : (d : ℝ) ≤ 11264 * h ^ 3 := by exact_mod_cast hsmall
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hle r) ((div_le_self hn
    (by exact_mod_cast (show 1 ≤ b by omega))).trans (cube_penalty hb h))
      (by positivity) (by positivity)).trans_eq ?_
  unfold c
  rw [pow_mul, mul_pow]
  ring

omit [Fintype X] [LinearOrder X] [LinearOrder V] in
/-- The critical exponent upper bound for a specified bit. The
predictor reads only the syndrome entries reached before depth
`1408 h³`. -/
theorem cube_upper [Finite X] [dV : DecidableEq V] {p : ℝ}
    (hh : H.RowWeightLe (b + 1)) (hb : 2 ≤ b) (hp : 0 < p)
    (hp' : p ≤ 1 / 2) (hcrit : BranchCode.Blocks.base b p ≤ 1)
    (i : V) (hd : ∀ D, fiber H 0 D → i ∈ D → d ≤ #D)
    (hh' : 0 < h) (hl : 1 + 1408 * h ^ 3 ≤ d) :
    ∃ Q δ, #Q ≤ Quiet.full b (1408 * h ^ 3) ∧ Reads Q δ ∧
      ∀ w, IsLocalStochastic w (fun _ => p) →
        BranchCode.Blocks.risk H i w δ ≤ 49 * (2 : ℝ)⁻¹ ^ h / b := by
  let _ := Fintype.ofFinite X
  let ord := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hdV : dV = ord.toDecidableEq := Subsingleton.elim _ _
  subst dV
  let _ := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  let P := sign H (Pi.single i 1)
  have hs : Supported P {i} := by
    intro _ j hj
    by_contra hn
    have hji : j ≠ i := mt mem_singleton.mpr hn
    simp [P, sign, Pi.single_apply, hji] at hj
  have hmul (e : V → F2) : P.L *ᵥ e = fun _ => e i := by
    funext j
    change (Pi.single i 1 : V → F2) ⬝ᵥ e = _
    rw [single_dotProduct, one_mul]
  have hd' : P.DistGE d := by
    intro e he
    have hne : e i ≠ 0 := fun hz => he.2 (by rw [hmul, hz]; rfl)
    rw [← F2.card_support]
    exact hd _ (by rw [fiber, F2.indicator_support]; exact he.1) (F2.mem_support.mpr hne)
  let L := 64 * h ^ 2
  let Q := probes P {i} (fun _ => 11 * h * (2 * L))
  let f := signs P {i} Q L h (11 * h)
  have hq := probes_uniform (P := P) (b := b) hh {i} (11 * h * (2 * L))
  rw [card_singleton, one_mul, show 11 * h * (2 * L) = 1408 * h ^ 3 by unfold L; ring] at hq
  refine ⟨Q, fun σ => f σ (), ?_, fun σ τ he =>
    congrFun (signs_uses P {i} Q L h (11 * h) σ τ he) (), fun w hw => ?_⟩
  · unfold Q
    rw [show 11 * h * (2 * L) = 1408 * h ^ 3 by unfold L; ring]
    exact hq
  have he := signs_error (L := L) (k := 11 * h) (h := h) hs hd' hh hb hp hp' hcrit
    (by unfold L; positivity) le_rfl ((cube_length h).trans_le hl) hw (Q := Q) Subset.rfl
  rw [card_singleton, Nat.cast_one, one_mul] at he
  refine le_trans ?_ (he.trans (div_le_div_of_nonneg_right (cube_penalty hb _) (by positivity)))
  refine sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ ?_) fun E _ _ => hw.nonneg E
  intro E _ hn heq
  rw [hmul] at heq
  exact hn (congrFun heq ())

end SyndromePacking.Critical

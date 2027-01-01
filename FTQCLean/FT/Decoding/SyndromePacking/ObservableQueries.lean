/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromePacking.QuietQueries
import FTQCLean.FT.Decoding.ProductSlice

/-!
# Local syndrome access for a register of binary observables

Take the union of the pivot queries from sites supporting the requested
observables. Discard all other checks. A small circuit of the surviving
matrix which flips an observable must already be a word of the original
kernel. This protects even a degenerate problem with many short neutral
words. The number of queried rows and the risk prefactor depend only on
the support of the requested register.

The exact decoder on the restricted syndrome is executable, with no
claim of polynomial computation. A second estimate covers capped
comparisons on each site, with a separate physical noise requirement.
-/

open Finset Matrix

namespace SyndromePacking.Observable

open BinarySearch BranchCode.Blocks

variable {V X Z : Type*} [Fintype V] [Fintype X] [Fintype Z]
  {P : DistProblem X Z V} {I : Finset V} {Q : Finset X} {d t b : ℕ} {p q : ℝ}

/-- All the requested observables together use only sites in `I`. -/
def Supported (P : DistProblem X Z V) (I : Finset V) : Prop :=
  ∀ z i, P.L z i ≠ 0 → i ∈ I

theorem Supported.hit (hs : Supported P I) (D : Finset V) [DecidableEq V]
    (hn : P.L *ᵥ F2.indicator D ≠ 0) : ∃ i ∈ I, i ∈ D := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hn
  rw [row_sum, Pi.zero_apply] at hz
  obtain ⟨i, hi, hm⟩ := exists_ne_zero_of_sum_ne_zero hz
  exact ⟨i, hs z i hm, hi⟩

theorem Supported.congr (hs : Supported P I) {e f : V → F2}
    (h : ∀ i ∈ I, e i = f i) : P.L *ᵥ e = P.L *ᵥ f := by
  funext z
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : P.L z i = 0
  · simp [hi]
  · rw [h i (hs z i hi)]

/-- Keep exactly the queried rows, leaving the output register unchanged. -/
def restrict (P : DistProblem X Z V) (Q : Finset X) : DistProblem Q Z V :=
  ⟨P.H.submatrix Subtype.val id, P.L⟩

theorem Supported.restrict (hs : Supported P I) (Q : Finset X) :
    Supported (Observable.restrict P Q) I := hs

theorem row_le (hh : P.H.RowWeightLe b) (Q : Finset X) :
    (restrict P Q).H.RowWeightLe b := fun x => hh x.val

theorem restrict_mul (P : DistProblem X Z V) (Q : Finset X) (e : V → F2) (x : Q) :
    ((restrict P Q).H *ᵥ e) x = (P.H *ᵥ e) x.val := rfl

theorem restrict_kernel [DecidableEq V] {D : Finset V} :
    fiber (restrict P Q).H 0 D ↔ Quiet.Silent Q (P.H *ᵥ F2.indicator D) := by
  constructor
  · exact fun h x hx => congrFun h ⟨x, hx⟩
  · exact fun h => funext fun x => h x.val x.property

/-- Joint error probability for the requested register. -/
noncomputable def error [DecidableEq V] (P : DistProblem X Z V)
    (ρ : Finset V → ℝ) (δ : (X → F2) → Z → F2) : ℝ :=
  ∑ E with δ (P.H *ᵥ F2.indicator E) ≠ P.L *ᵥ F2.indicator E, ρ E

/-- Reading `Q` determines every output. -/
def Uses (Q : Finset X) (δ : (X → F2) → Z → F2) : Prop :=
  ∀ σ σ', (∀ x ∈ Q, σ x = σ' x) → δ σ = δ σ'

section Charge

variable [DecidableEq V] {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {R : Ω → Finset V}
  {u : ℝ} {ρ : Finset V → ℝ}

/-- A separate circuit length can be assigned to each root. It is
enough to find one admissible root for each harmful circuit. -/
theorem charge (hl : KernelLaw P.H w R fun _ => u)
    (hh : P.H.RowWeightLe (b + 1)) (hb : 0 < b) (hu : 0 ≤ u) (hq : b * u ≤ 1)
    {m : V → ℕ}
    (hc : ∀ C, Circuit P.H C → P.L *ᵥ F2.indicator C ≠ 0 →
      ∃ i ∈ I, i ∈ C ∧ m i ≤ #C) :
    ∑ ω with P.L *ᵥ F2.indicator (R ω) ≠ 0, w ω ≤
      ∑ i ∈ I, (b * u) ^ m i / b := by
  classical
  let A := fun i ω => ∃ C ∈ large P.H (m i), i ∈ C ∧ C ⊆ R ω
  refine le_trans ?_ ((sum_filter_exists_le I A w hl.nonneg).trans ?_)
  · refine sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ ?_)
      (fun ω _ _ => hl.nonneg ω)
    intro ω _ he
    obtain ⟨C, hs, hC, hn⟩ := circuit_of_nonzero (hl.closed ω) he
    obtain ⟨i, hi, hi', hm⟩ := hc C hC hn
    exact ⟨i, hi, C, mem_large.mpr ⟨hC, hm⟩, hi', hs⟩
  · exact sum_le_sum fun i _ => hl.rooted hh hb hu hq i _ fun ω hω => (mem_filter.mp hω).2

/-- Support-local risk with any minimum-weight decoder on the full
matrix. The prefactor can be much smaller than the block length. -/
theorem minimum {dec : Decoder P} (hm : dec.IsMinWeight)
    (hs : Supported P I) (hd : P.DistGE d) (hρ : IsLocalStochastic ρ fun _ => p)
    (hh : P.H.RowWeightLe (b + 1)) (hb : 0 < b) (hp : 0 ≤ p)
    (hp' : p ≤ 1 / 2) (hq : base b p ≤ 1) :
    error P ρ (fun s => P.L *ᵥ dec.decode s) ≤ #I * (base b p ^ d / b) := by
  have hc (C) (hC : Circuit P.H C) (hn : P.L *ᵥ F2.indicator C ≠ 0) :
      ∃ i ∈ I, i ∈ C ∧ d ≤ #C := by
    obtain ⟨i, hi, hi'⟩ := hs.hit C hn
    have hle := hd _ ⟨hC.2.1, hn⟩
    rw [F2.hammingNorm_indicator] at hle
    exact ⟨i, hi, hi', hle⟩
  have he := charge (P := P) (m := fun _ => d) (minWeight_law hm hρ hp hp')
    hh hb (by positivity) hq hc
  rw [sum_const, nsmul_eq_mul] at he
  refine (sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ ?_)
    (fun F _ _ => hρ.nonneg F)).trans he
  intro F _ h
  rw [residual, F2.indicator_support, Decoder.residualOfSet, mulVec_add, add_comm,
    ne_eq, add_eq_zero_iff_eq_neg]
  simpa only [Pi.neg_def, F2.neg_eq, ne_eq] using h

end Charge

section Search

variable [LinearOrder V] [LinearOrder X]

/-- Queries on the sites of the observable register. Different sites
may have different depth limits. -/
def probes (P : DistProblem X Z V) (I : Finset V) (τ : V → ℕ) :=
  I.biUnion fun i => queries P.H (τ i) {i}

theorem probes_le (hh : P.H.RowWeightLe (b + 1)) (I : Finset V) (τ : V → ℕ) :
    #(probes P I τ) ≤ ∑ i ∈ I, Quiet.full b (τ i) :=
  card_biUnion_le.trans (sum_le_sum fun i _ => queries_le hh (τ i) {i})

theorem probes_uniform (hh : P.H.RowWeightLe (b + 1)) (I : Finset V) (t : ℕ) :
    #(probes P I fun _ => t) ≤ #I * Quiet.full b t := by
  simpa using probes_le hh I fun _ => t

/-- The occupied subbranch must be the entire circuit if the depth
limit has not been reached. Minimality is with respect to the reduced
matrix, even though we use pivots of the original matrix. -/
theorem small_circuit {i : V} {C : Finset V}
    (hc : Circuit (restrict P Q).H C) (hi : i ∈ C)
    (hq : queries P.H t {i} ⊆ Q) (ht : #C ≤ t) : fiber P.H 0 C := by
  have hs := restrict_kernel.mp hc.2.1
  obtain ⟨D, hD, hd⟩ := Quiet.Search.occupied (G := P.H) (t := t)
    (singleton_subset_iff.mpr hi) fun x hx => hs x (hq hx)
  obtain ⟨hi', _, hk | hsize⟩ := leaf_structure hD
  · have he := hc.2.2 D ⟨i, singleton_subset_iff.mp hi'⟩ hd
      (restrict_kernel.mpr fun x _ => congrFun hk x)
    exact he ▸ hk
  · rw [card_singleton] at hsize
    have := card_le_card hd
    omega

/-- A harmful circuit at a given root is either long or is
already a logical support of the full detector. -/
theorem circuit_length {i : V} {C : Finset V}
    (hc : Circuit (restrict P Q).H C) (hi : i ∈ C) (hn : P.L *ᵥ F2.indicator C ≠ 0)
    (hd : P.DistGE d) (hq : queries P.H t {i} ⊆ Q) : min d (t + 1) ≤ #C := by
  rcases le_or_gt (t + 1) #C with h | h
  · exact min_le_of_right_le h
  have hle := hd _ ⟨small_circuit hc hi hq (by omega), hn⟩
  rw [F2.hammingNorm_indicator] at hle
  exact min_le_of_left_le hle

/-- Restricting the checks at depth `t` preserves all logical
distance up to `t+1`. No bit distance is assumed at any site. -/
theorem distance (hs : Supported P I) (hd : P.DistGE d)
    (hq : probes P I (fun _ => t) ⊆ Q) : (restrict P Q).DistGE (min d (t + 1)) := by
  intro e he
  let D := F2.support e
  rw [← F2.card_support]
  have hk : fiber (restrict P Q).H 0 D := by rw [fiber, F2.indicator_support]; exact he.1
  have hn : P.L *ᵥ F2.indicator D ≠ 0 := by rw [F2.indicator_support]; exact he.2
  obtain ⟨C, hc, hC, hn'⟩ := circuit_of_nonzero hk hn
  refine le_trans ?_ (card_le_card hc)
  obtain ⟨i, hi, hi'⟩ := hs.hit C hn'
  exact circuit_length hC hi' hn' hd fun _ hx => hq (mem_biUnion.mpr ⟨i, hi, hx⟩)

variable {ρ : Finset V → ℝ}

/-- A common estimate for minimum-weight residuals on the queried
matrix and for physical faults with all queried parities zero. -/
theorem reduced {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {R : Ω → Finset V}
    {u : ℝ} {τ : V → ℕ} (hl : KernelLaw (restrict P Q).H w R fun _ => u)
    (hs : Supported P I) (hd : P.DistGE d) (hh : P.H.RowWeightLe (b + 1))
    (hb : 0 < b) (hu : 0 ≤ u) (hr : b * u ≤ 1) (hq : probes P I τ ⊆ Q) :
    ∑ ω with P.L *ᵥ F2.indicator (R ω) ≠ 0, w ω ≤
      ∑ i ∈ I, (b * u) ^ min d (τ i + 1) / b := by
  refine charge (P := restrict P Q) (m := fun i => min d (τ i + 1))
    hl (row_le hh Q) hb hu hr fun C hC hn => ?_
  obtain ⟨i, hi, hi'⟩ := hs.hit C hn
  exact ⟨i, hi, hi', circuit_length hC hi' hn hd fun _ hx =>
    hq (mem_biUnion.mpr ⟨i, hi, hx⟩)⟩

/-- Run the executable minimum-weight comparison with exactly the
selected constraints. -/
def predict (P : DistProblem X Z V) (Q : Finset X) (σ : X → F2) : Z → F2 :=
  P.L *ᵥ (decoder (restrict P Q)).decode fun x => σ x.val

theorem predict_uses (P : DistProblem X Z V) (Q : Finset X) : Uses Q (predict P Q) := by
  intro σ σ' h
  have he : (fun x : Q => σ x.val) = fun x => σ' x.val := funext fun x => h _ x.property
  rw [predict, predict, he]

/-- **Local access to a register of observables.** Each site of the
support costs at most the query count for a single protected bit,
even though the individual bits can have arbitrarily low distance. -/
theorem fixed (hs : Supported P I) (hd : P.DistGE d) (hρ : IsLocalStochastic ρ fun _ => p)
    (hh : P.H.RowWeightLe (b + 1)) (hb : 0 < b) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hr : base b p ≤ 1) {τ : V → ℕ} (hq : probes P I τ ⊆ Q) :
    error P ρ (predict P Q) ≤ ∑ i ∈ I, base b p ^ min d (τ i + 1) / b := by
  have hl := minWeight_law (decoder_minWeight (restrict P Q)) hρ hp hp'
  refine (sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ ?_)
    (fun F _ _ => hρ.nonneg F)).trans (reduced hl hs hd hh hb (by positivity) hr hq)
  intro F _ h
  rw [residual, F2.indicator_support, Decoder.residualOfSet, mulVec_add, add_comm, ne_eq,
    add_eq_zero_iff_eq_neg]
  have he : (restrict P Q).H *ᵥ F2.indicator F = fun x : Q =>
      (P.H *ᵥ F2.indicator F) x.val := funext (restrict_mul P Q _)
  simpa only [he, predict, Pi.neg_def, F2.neg_eq, ne_eq] using h

/-- The probability of a missed sign if a zero transcript is
immediately accepted. No upper bound on computation after an alert
is assumed here. -/
theorem quiet (hs : Supported P I) (hd : P.DistGE d) (hρ : IsLocalStochastic ρ fun _ => p)
    (hh : P.H.RowWeightLe (b + 1)) (hb : 0 < b) (hp : 0 ≤ p) (hr : b * p ≤ 1)
    {τ : V → ℕ} (hq : probes P I τ ⊆ Q) :
    ∑ F with Quiet.Silent Q (P.H *ᵥ F2.indicator F) ∧ P.L *ᵥ F2.indicator F ≠ 0, ρ F ≤
      ∑ i ∈ I, (b * p) ^ min d (τ i + 1) / b := by
  let R := fun F => if Quiet.Silent Q (P.H *ᵥ F2.indicator F) then F else ∅
  have hl : KernelLaw (restrict P Q).H ρ R (fun _ => p) := by
    refine ⟨hρ.nonneg, fun F => ?_, fun D _ => ?_⟩
    · unfold R
      split
      next h => exact restrict_kernel.mpr h
      next => rw [fiber, show F2.indicator (∅ : Finset V) = 0 by ext; simp, mulVec_zero]
    · refine (sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ ?_)
        (fun F _ _ => hρ.nonneg F)).trans (hρ.sum_superset_le D)
      intro F _ h
      exact h.trans (by unfold R; split <;> simp)
  refine (sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ ?_)
    (fun F _ _ => hρ.nonneg F)).trans (reduced hl hs hd hh hb hp hr hq)
  intro F _ h
  rw [show R F = F from ite_eq_left h.1]
  exact h.2

/-- Comparison-capped rule. Only the bits on `I` enter the answer if
the observables are supported there. -/
def capped (P : DistProblem X Z V) (τ : V → ℕ) (σ : X → F2) : Z → F2 :=
  P.L *ᵥ fun i => candidate P.H (τ i) σ i

theorem capped_uses (hs : Supported P I) (τ : V → ℕ) :
    Uses (probes P I τ) (capped P τ) := by
  intro σ σ' h
  exact hs.congr fun i hi => candidate_congr fun _ hx => h _ (mem_biUnion.mpr ⟨i, hi, hx⟩)

/-- **Capped computation for the requested register.** The first term
charges circuits of the full decoder and the second charges disagreements
on the requested support. Both prefactors are free of total block size.
For the second term, `minWeight_correction` supplies a rate `q`. -/
theorem capped_error (hs : Supported P I) (hd : P.DistGE d)
    (hρ : IsLocalStochastic ρ fun _ => p)
    (hh : P.H.RowWeightLe (b + 1)) (hb : 0 < b) (hp : 0 ≤ p)
    (hp' : p ≤ 1 / 2) (hr : base b p ≤ 1)
    (hc : SmallSetFlip.IsLocalStochasticSet ρ (correction (decoder P)) q)
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hr' : base b q ≤ 1) (τ : V → ℕ) :
    error P ρ (capped P τ) ≤
      #I * (base b p ^ d / b) + ∑ i ∈ I, base b q ^ (τ i + 1) / b := by
  let σ := fun F => P.H *ᵥ F2.indicator F
  let A := fun F => P.L *ᵥ (decoder P).decode (σ F) ≠ P.L *ᵥ F2.indicator F
  let B := fun i F => candidate P.H (τ i) (σ F) i ≠ (decoder P).decode (σ F) i
  have hB : ∑ F with ∃ i ∈ I, B i F, ρ F ≤ ∑ i ∈ I, base b q ^ (τ i + 1) / b := by
    refine (sum_filter_exists_le I B ρ hρ.nonneg).trans (sum_le_sum fun i _ => ?_)
    simpa only [B, base, correction, F2.indicator_support, σ] using
      truncated_bit hh hb hρ.nonneg hρ.sum_eq_one (s := σ)
        (fun F => best_decoder P (F2.indicator F)) hc hq hq' hr' (τ i) i
  refine le_trans ?_ ((sum_filter_or_le hρ.nonneg A (fun F => ∃ i ∈ I, B i F)).trans
    (add_le_add (minimum (decoder_minWeight P) hs hd hρ hh hb hp hp' hr) hB))
  refine sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ ?_) fun F _ _ => hρ.nonneg F
  intro F _ h
  by_contra! he
  apply h
  exact (hs.congr fun i hi => not_ne_iff.mp (he.2 i hi)).trans (not_ne_iff.mp he.1)

end Search

section CSS

/-- Distances of the prescribed signs are inherited from the CSS code.
The checks may be redundant, and the requested logical operators can
overlap or be linearly dependent. -/
theorem css_distance {C : CSSCode V} (hC : C.ZDistGE d)
    (hh : LinearCode.ofGenerator P.H = C.C_X)
    (hx : ∀ z, P.L.row z ∈ C.C_Z.dual) : P.DistGE d := by
  intro e he
  by_contra! hlt
  have hm : e ∈ C.C_X.dual := by
    rw [← hh, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    exact he.1
  apply he.2
  funext z
  exact (dotProduct_comm (P.L.row z) e).trans (LinearCode.mem_dual.mp (hx z) e (hC e hm hlt))

variable {W : Type*} [Fintype W]

/-- Delete sites known to be fault-free, leaving all syndrome and
output entries available. Row weights need only count remaining sites. -/
def onSites (P : DistProblem X Z V) (j : W ↪ V) : DistProblem X Z W :=
  ⟨P.H.submatrix id j, P.L.submatrix id j⟩

variable [DecidableEq V] [dW : DecidableEq W]

omit [Fintype X] in
theorem sites_mul (G : Matrix X V F2) (j : W ↪ V) (F : Finset W) :
    G *ᵥ F2.indicator (F.map j) = G.submatrix id j *ᵥ F2.indicator F := by
  funext x
  rw [row_sum, row_sum, sum_map]
  rfl

omit [DecidableEq V] dW in
theorem sites_distance (hd : P.DistGE d) (j : W ↪ V) : (onSites P j).DistGE d := by
  classical
  intro e he
  let D := (F2.support e).map j
  have hk : P.IsLogical (F2.indicator D) := by
    rw [DistProblem.IsLogical, sites_mul, sites_mul, F2.indicator_support]
    exact he
  have h := hd _ hk
  simpa only [D, F2.hammingNorm_indicator, card_map, F2.card_support] using h

theorem sites_error (P : DistProblem X Z V) (j : W ↪ V) (ρ : Finset W → ℝ)
    (δ : (X → F2) → Z → F2) :
    error P (ProductSlice.push j ρ) δ = error (onSites P j) ρ δ := by
  rw [error, ProductSlice.push_event]
  simp_rw [sites_mul]
  rfl

/-- Risk of predicting the sign of one Pauli observable on the basis
of the ideal syndrome. The error here is in the conjugate CSS sector. -/
noncomputable def signRisk (H : Matrix X V F2) (x : V → F2) (ρ : Finset V → ℝ)
    (δ : (X → F2) → F2) : ℝ :=
  ∑ F with δ (H *ᵥ F2.indicator F) ≠ x ⬝ᵥ F2.indicator F, ρ F

/-- A single sign as a register of size one. -/
def sign (H : Matrix X V F2) (x : V → F2) : DistProblem X Unit V :=
  ⟨H, Matrix.of fun _ i => x i⟩

theorem signRisk_eq (H : Matrix X V F2) (x : V → F2) (ρ : Finset V → ℝ)
    (δ : (X → F2) → Unit → F2) :
    signRisk H x ρ (fun σ => δ σ ()) = error (sign H x) ρ δ := by
  unfold error signRisk
  congr 1
  apply filter_congr
  intro F _
  rw [ne_eq, ne_eq]
  apply not_congr
  exact ⟨fun h => funext fun _ => h, fun h => congrFun h ()⟩

omit [Fintype X] in
/-- **Syndrome accesses for a logical Pauli frame bit.** For a known
set of possible fault sites, both the row width and the observable
weight count only these sites. Take `j` to be the identity to allow
noise on the full register. -/
theorem sign_upper [Finite X] {C : CSSCode V} (hC : C.ZDistGE d) {H : Matrix X V F2}
    (hh : LinearCode.ofGenerator H = C.C_X) {x : V → F2} (hx : x ∈ C.C_Z.dual)
    (j : W ↪ V) (hrow : (H.submatrix id j).RowWeightLe (b + 1))
    (hb : 0 < b) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hr : base b p ≤ 1) (t : ℕ) :
    ∃ Q δ, #Q ≤ hammingNorm (x ∘ j) * Quiet.full b t ∧ Reads Q δ ∧
      ∀ ρ, IsLocalStochastic ρ (fun _ => p) →
        signRisk H x (ProductSlice.push j ρ) δ ≤
          hammingNorm (x ∘ j) * (base b p ^ min d (t + 1) / b) := by
  let _ := Fintype.ofFinite X
  let ord := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  have hdW : dW = ord.toDecidableEq := Subsingleton.elim _ _
  subst dW
  let _ := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  let A := onSites (sign H x) j
  let I := F2.support (x ∘ j)
  let Q := probes A I fun _ => t
  have hi : #I = hammingNorm (x ∘ j) := F2.card_support _
  have hs : Supported A I := fun _ _ h => F2.mem_support.mpr h
  have hd : A.DistGE d := sites_distance (css_distance (P := sign H x) hC hh fun _ => hx) j
  have hw : A.H.RowWeightLe (b + 1) := hrow
  refine ⟨Q, fun σ => predict A Q σ (), (probes_uniform hw I t).trans_eq (by rw [hi]),
    fun σ σ' h => congrFun (predict_uses A Q σ σ' h) (), fun ρ hρ => ?_⟩
  rw [signRisk_eq, sites_error]
  simpa only [sum_const, nsmul_eq_mul, hi] using
    fixed hs hd hρ hw hb hp hp' hr (τ := fun _ => t) (Q := Q) Subset.rfl

end CSS

end SyndromePacking.Observable

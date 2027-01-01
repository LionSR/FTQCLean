/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.Cat.EncodedQuditCat
import FTQCLean.FT.Gadget.Cat.VerifiedCatChain
import Mathlib.InformationTheory.Hamming

/-!
# Verified cat states of qudits of every dimension

The cat-state measurement of an operator of order `r` uses the cat state `∑_b |b b … b⟩` of
qudits of dimension `r` (Gottesman, proof of Lemma 13.5). Here the verified preparation of
Section 12.1.3 is written for qudits and its output is shown to pass the filter of the cat code
for its number of faults, which is the hypothesis on the cat states of the rounds of
`QuditCat.round_isQuditRound` and `CtrlGadget.round_isQuditRound`.

* `chainState`: the encoder of Figure 12.3a for qudits, `∑_b |b 0 … 0⟩` followed by the chain of
  `SUM` gates, with a fault location after every preparation and every gate.
* `parityOp`: the check of Figure 12.4 for qudits: an ancilla `|0⟩`, the gates adding the first
  qudit to it and subtracting the second, and the readout kept when the ancilla is `0`.
* `QVerCat`: a Kraus branch of the encoder and of `tv` rounds of the adjacent checks, with
  arbitrary operators at the faulty locations; `QVerCat.state`, `QVerCat.faults`.
* `QVerCat.mem_filterSpace`: the accepted state passes the filter of the cat code for the number
  of faults of the branch.
* `reindex_mem_filterSpace`: relabelling the cat qudits preserves the filters.

The proof is combinatorial: for `s ≥ 1` the `s`-filter of the cat code contains every basis state
within Hamming distance `s` of a constant string (`single_mem_filterSpace`), a fault-free round
of checks keeps the constant strings only, and a faulty location of a check changes at most one
cat qudit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 12.1.3 (Figures 12.3a and 12.4, eq. (12.6)) and the proof of Lemma 13.5.
-/

open Finset Matrix QCode

namespace QuditVerifiedCat

open QuditCat
open VerifiedCatChain (descProd ChainLoc chainSupp faultAt)
open PauliFrame (chainLo chainHi)
open PauliFrame.CatPrepCircuit (ParLoc parSupp)

variable {r : ℕ} [NeZero r]

/-! ### Strings close to a constant string and the filters of the cat code -/

section Near

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The string `x` differs from some constant string in at most `s` places. -/
def IsNearConst (x : ι → ZMod r) (s : ℕ) : Prop :=
  ∃ b : ZMod r, (univ.filter fun i => x i ≠ b).card ≤ s

omit [NeZero r] [DecidableEq ι] in
theorem isNearConst_of_card_le {s : ℕ} (h : Fintype.card ι ≤ s) (x : ι → ZMod r) :
    IsNearConst x s :=
  ⟨0, (card_filter_le _ _).trans (by simpa using h)⟩

omit [DecidableEq ι] in
/-- The amplitudes of the cat state: the number of constant strings equal to `y`. -/
theorem catVec_apply (y : ι → ZMod r) :
    catVec r ι y = ∑ b : ZMod r, if y = (fun _ => b) then 1 else 0 := by
  simp [catVec, Finset.sum_apply, Pi.single_apply]

/-- An operator applied to the cat state: the sum of its columns at the constant strings. -/
theorem mulVec_catVec_apply (E : Matrix (ι → ZMod r) (ι → ZMod r) ℂ) (y : ι → ZMod r) :
    (E *ᵥ catVec r ι) y = ∑ b : ZMod r, E y (fun _ => b) := by
  simp only [Matrix.mulVec, dotProduct, catVec_apply, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- **The basis states close to a constant string pass the filter of the cat code**: for
`s ≥ 1`, a basis state differing from a constant string in at most `s` places is an error on at
most `s` qudits applied to the cat state. -/
theorem single_mem_filterSpace {x : ι → ZMod r} {s : ℕ} (hs : 1 ≤ s) (hx : IsNearConst x s) :
    (Pi.single x 1 : (ι → ZMod r) → ℂ) ∈
      filterSpace (X := fun _ : ι => ZMod r) (catCode r ι) s := by
  obtain ⟨b, hb⟩ := hx
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have hcat : catVec r ι = (r : ℂ) • Pi.single x 1 := by
      funext y
      rw [catVec_apply, Subsingleton.elim y x]
      have hx : ∀ c : ZMod r, x = fun _ => c := fun c => Subsingleton.elim _ _
      simp only [Finset.sum_boole, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      rw [Finset.filter_true_of_mem fun c _ => hx c, Finset.card_univ, ZMod.card]
    have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
    have h : (Pi.single x 1 : (ι → ZMod r) → ℂ) = (r : ℂ)⁻¹ • catVec r ι := by
      rw [hcat, smul_smul, inv_mul_cancel₀ hr, one_smul]
    rw [h]
    exact le_filterSpace _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  set D := univ.filter fun i => x i ≠ b
  set D' := if D.Nonempty then D else {i₀}
  have hD' : D'.Nonempty := by
    by_cases h : D.Nonempty
    · simp [D', h]
    · simp [D', h]
  have hcard : D'.card ≤ s := by
    by_cases h : D.Nonempty
    · simpa [D', h] using hb
    · simpa [D', h] using hs
  have hoff : ∀ i ∉ D', x i = b := by
    intro i hi
    by_contra hne
    have hiD : i ∈ D := by simp [D, hne]
    exact hi (by simp [D', show D.Nonempty from ⟨i, hiD⟩, hiD])
  let cond : (ι → ZMod r) → (ι → ZMod r) → Prop := fun y z =>
    (∀ i ∈ D', z i = b ∧ y i = x i) ∧ ∀ i ∉ D', y i = z i
  let E : Matrix (ι → ZMod r) (ι → ZMod r) ℂ := Matrix.of fun y z => if cond y z then 1 else 0
  have htr : ∀ σ τ σ' τ' : ι → ZMod r, (∀ v ∈ D', σ v = σ' v) → (∀ v ∈ D', τ v = τ' v) →
      (∀ v ∉ D', σ' v = τ' v) → cond σ τ → cond σ' τ' := by
    intro σ τ σ' τ' h1 h2 h4 hc
    refine ⟨fun i hi => ⟨?_, ?_⟩, h4⟩
    · rw [← h2 i hi]; exact (hc.1 i hi).1
    · rw [← h1 i hi]; exact (hc.1 i hi).2
  have hE : E.IsSupportedOn (X := fun _ : ι => ZMod r) D' := by
    refine ⟨fun σ τ ⟨v, hv, hne⟩ => ite_eq_right fun h => hne (h.2 v hv),
      fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
    simp only [E, Matrix.of_apply]
    exact if_congr ⟨htr σ τ σ' τ' h1 h2 h4,
      htr σ' τ' σ τ (fun v hv => (h1 v hv).symm) (fun v hv => (h2 v hv).symm) h3⟩ rfl rfl
  have hEcat : E *ᵥ catVec r ι = Pi.single x 1 := by
    funext y
    rw [mulVec_catVec_apply, Finset.sum_eq_single b]
    · simp only [E, cond, Matrix.of_apply, Pi.single_apply, true_and]
      refine if_congr ⟨fun h => funext fun i => ?_, fun h => ?_⟩ rfl rfl
      · by_cases hi : i ∈ D'
        · exact h.1 i hi
        · rw [h.2 i hi, hoff i hi]
      · subst h
        exact ⟨fun _ _ => rfl, fun i hi => hoff i hi⟩
    · intro b' _ hb'
      obtain ⟨i, hi⟩ := hD'
      exact ite_eq_right fun h => hb' (h.1 i hi).1
    · simp
  rw [← hEcat]
  exact mulVec_mem_filterSpace (hE.mem_siteErrors hcard) (Submodule.mem_span_singleton_self _)

/-- A state supported on the strings within distance `s ≥ 1` of a constant string passes the
`s`-filter of the cat code. -/
theorem mem_filterSpace_of_support {ψ : (ι → ZMod r) → ℂ} {s : ℕ} (hs : 1 ≤ s)
    (h : ∀ x, ¬ IsNearConst x s → ψ x = 0) :
    ψ ∈ filterSpace (X := fun _ : ι => ZMod r) (catCode r ι) s := by
  have hψ : ψ = ∑ x, ψ x • (Pi.single x 1 : (ι → ZMod r) → ℂ) := by
    funext y
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hψ]
  refine Submodule.sum_mem _ fun x _ => ?_
  by_cases hx : IsNearConst x s
  · exact Submodule.smul_mem _ _ (single_mem_filterSpace hs hx)
  · rw [h x hx, zero_smul]
    exact Submodule.zero_mem _

/-- The filter of the cat code for at least as many errors as there are qudits, and at least
one, is the whole space. -/
theorem filterSpace_catCode_eq_top {s : ℕ} (hs : 1 ≤ s) (h : Fintype.card ι ≤ s) :
    filterSpace (X := fun _ : ι => ZMod r) (catCode r ι) s = ⊤ :=
  eq_top_iff.2 fun _ _ =>
    mem_filterSpace_of_support hs fun x hx => absurd (isNearConst_of_card_le h x) hx

end Near

/-! ### Basis maps and fault operators -/

section Basis

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The matrix of a map `f` of strings: the entry `1` at `(f x, x)` and `0` elsewhere. -/
def basisMat (f : (Q → ZMod r) → (Q → ZMod r)) : Matrix (Q → ZMod r) (Q → ZMod r) ℂ :=
  Matrix.of fun y x => if y = f x then 1 else 0

/-- The basis map of the gate adding `a` times the qudit `c` to the qudit `g` (the `SUM` gate
for `a = 1`, its inverse for `a = -1`). -/
def sumQ (a : ZMod r) (c g : Q) (x : Q → ZMod r) : Q → ZMod r := x + Pi.single g (a * x c)

/-- The family `N` of fault operators is faulty at most on the fault path `Φ`: on `Φ` each
operator acts on the qudits of its location, and off `Φ` it is a multiple of the identity. -/
def IsFaultOps {Loc : Type*} (supp : Loc → Finset Q) (Φ : Finset Loc)
    (N : Loc → Matrix (Q → ZMod r) (Q → ZMod r) ℂ) : Prop :=
  (∀ l ∈ Φ, (N l).IsSupportedOn (X := fun _ : Q => ZMod r) (supp l)) ∧
    ∀ l ∉ Φ, N l ∈ Submodule.span ℂ {(1 : Matrix (Q → ZMod r) (Q → ZMod r) ℂ)}

/-- A basis map sends a basis state to a basis state. -/
theorem basisMat_mulVec_single (f : (Q → ZMod r) → (Q → ZMod r)) (x : Q → ZMod r) :
    basisMat f *ᵥ (Pi.single x 1 : (Q → ZMod r) → ℂ) = Pi.single (f x) 1 := by
  funext y
  simp [basisMat, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The product of two basis maps is the basis map of the composition. -/
theorem basisMat_mul_basisMat (f g : (Q → ZMod r) → (Q → ZMod r)) :
    basisMat f * basisMat g = basisMat (f ∘ g) := by
  ext y x
  simp [basisMat, Matrix.mul_apply]

/-- An operator in the span of the identity is a multiple of the identity. -/
theorem exists_eq_smul_one {Y : Type*} [DecidableEq Y] {N : Matrix Y Y ℂ}
    (h : N ∈ Submodule.span ℂ {(1 : Matrix Y Y ℂ)}) : ∃ c : ℂ, N = c • 1 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h
  exact ⟨c, rfl⟩

end Basis

/-! ### The encoder of Figure 12.3a for qudits -/

section Chain

variable (r) (n : ℕ)

/-- The initial state `∑_b |b 0 … 0⟩` (unnormalized). -/
noncomputable def initVec : (Fin (n + 1) → ZMod r) → ℂ :=
  ∑ b : ZMod r, Pi.single (Pi.single 0 b) 1

/-- The gate of step `k` of the chain: the `SUM` gate from the qudit `k` to the qudit `k + 1`
for `k < n`. -/
def gateM (k : ℕ) : Matrix (Fin (n + 1) → ZMod r) (Fin (n + 1) → ZMod r) ℂ :=
  if h : k < n then basisMat (sumQ 1 (⟨k, by omega⟩ : Fin (n + 1)) ⟨k + 1, by omega⟩) else 1

variable {r n}

/-- **The output of the encoder of Figure 12.3a for qudits** with the fault operators `N`: the
state `∑_b |b 0 … 0⟩`, a fault location on every qudit, then the `SUM` gates from the qudit `k`
to the qudit `k + 1`, each followed by a fault location on its two qudits. -/
noncomputable def chainState
    (N : ChainLoc n → Matrix (Fin (n + 1) → ZMod r) (Fin (n + 1) → ZMod r) ℂ) :
    (Fin (n + 1) → ZMod r) → ℂ :=
  descProd (fun k => faultAt n (fun j => N (Sum.inr j)) k * gateM r n k) n *ᵥ
    ((List.ofFn fun k => N (Sum.inl k)).prod *ᵥ initVec r n)

end Chain

section ChainFree

variable {n : ℕ}

/-- The chain of the first `m ≤ n` `SUM` gates maps `∑_b |b 0 … 0⟩` to the sum of the strings
equal to `b` on the first `m + 1` qudits and `0` elsewhere. -/
theorem descProd_gateM_mulVec_initVec {m : ℕ} (hm : m ≤ n) :
    descProd (gateM r n) m *ᵥ initVec r n =
      ∑ b : ZMod r, Pi.single (fun i : Fin (n + 1) => if i.val ≤ m then b else 0) 1 := by
  induction m with
  | zero =>
    rw [descProd, Matrix.one_mulVec, initVec]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    funext i
    by_cases h : (i : ℕ) = 0 <;> simp [Pi.single_apply, Fin.ext_iff, h]
  | succ m ih =>
    rw [descProd, ← Matrix.mulVec_mulVec, ih (by omega), gateM, dite_eq_left (by omega),
      Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [basisMat_mulVec_single]
    congr 1
    funext i
    simp only [sumQ, Pi.add_apply, Pi.single_apply, Fin.ext_iff, one_mul]
    split_ifs <;> first | omega | simp_all

/-- The `SUM` chain maps `∑_b |b 0 … 0⟩` to the cat state. -/
theorem descProd_gateM_mulVec_initVec_eq_catVec :
    descProd (gateM r n) n *ᵥ initVec r n = catVec r (Fin (n + 1)) := by
  rw [descProd_gateM_mulVec_initVec le_rfl, catVec]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  funext i
  simp [Nat.lt_succ_iff.mp i.isLt]

/-- A product of multiples of the identity, one per step, with the steps interleaved. -/
theorem descProd_smul {Y : Type*} [Fintype Y] [DecidableEq Y] (d : ℕ → ℂ)
    (G : ℕ → Matrix Y Y ℂ) (m : ℕ) :
    descProd (fun k => (d k • (1 : Matrix Y Y ℂ)) * G k) m =
      (∏ k ∈ range m, d k) • descProd G m := by
  induction m with
  | zero => simp [descProd]
  | succ m ih =>
    rw [descProd, ih, descProd, prod_range_succ, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

/-- **The encoder without faults gives the cat state**, up to a scalar. -/
theorem chainState_eq_smul_catVec
    {N : ChainLoc n → Matrix (Fin (n + 1) → ZMod r) (Fin (n + 1) → ZMod r) ℂ}
    (hN : IsFaultOps (chainSupp n) ∅ N) : ∃ c : ℂ, chainState N = c • catVec r (Fin (n + 1)) := by
  choose c hc using fun l => exists_eq_smul_one (hN.2 l (Finset.notMem_empty l))
  let d : ℕ → ℂ := fun k => if h : k < n then c (Sum.inr ⟨k, h⟩) else 1
  have hf : ∀ k, faultAt n (fun j => N (Sum.inr j)) k = d k • 1 := by
    intro k
    by_cases h : k < n
    · simp [faultAt, d, h, hc]
    · simp [faultAt, d, h]
  have hp : (List.ofFn fun k => N (Sum.inl k)).prod =
      algebraMap ℂ (Matrix (Fin (n + 1) → ZMod r) (Fin (n + 1) → ZMod r) ℂ)
        (List.ofFn fun k => c (Sum.inl k)).prod := by
    rw [map_list_prod, List.map_ofFn]
    congr 1
    refine List.ofFn_inj.mpr (funext fun k => ?_)
    simp [hc, Algebra.algebraMap_eq_smul_one]
  refine ⟨(∏ k ∈ range n, d k) * (List.ofFn fun k => c (Sum.inl k)).prod, ?_⟩
  rw [chainState, hp, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul, funext hf, descProd_smul, Matrix.smul_mulVec,
    descProd_gateM_mulVec_initVec_eq_catVec, smul_smul, mul_comm]

end ChainFree

/-! ### The check of Figure 12.4 for qudits -/

section Parity

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

variable (r) in
/-- Bringing in the ancilla in the state `|0⟩`. -/
def ancIn : Matrix (κ ⊕ Unit → ZMod r) (κ → ZMod r) ℂ :=
  Matrix.of fun σ x => if σ = Sum.elim x (fun _ => 0) then 1 else 0

variable (r) in
/-- The readout of the ancilla kept when it is `0`. -/
def ancOut : Matrix (κ → ZMod r) (κ ⊕ Unit → ZMod r) ℂ :=
  Matrix.of fun x σ => if σ = Sum.elim x (fun _ => 0) then 1 else 0

/-- **The Kraus operator of the check of the cat qudits `i`, `j`** (Figure 12.4 for qudits),
kept when the ancilla reads `0`: the ancilla is prepared in `|0⟩`, the qudit `i` is added to it,
the qudit `j` is subtracted from it, and it is read out; every preparation, gate and readout is
followed (the readout: preceded) by its fault operator. The value is an operator on the cat
qudits. -/
def parityOp (i j : κ) (N : ParLoc → Matrix (κ ⊕ Unit → ZMod r) (κ ⊕ Unit → ZMod r) ℂ) :
    Matrix (κ → ZMod r) (κ → ZMod r) ℂ :=
  ancOut r (κ := κ) * N (Sum.inr (Sum.inr (Sum.inr ()))) *
    (N (Sum.inr (Sum.inr (Sum.inl ()))) * basisMat (sumQ (-1) (Sum.inl j) (Sum.inr ()))) *
    (N (Sum.inr (Sum.inl ())) * basisMat (sumQ 1 (Sum.inl i) (Sum.inr ()))) *
    N (Sum.inl ()) * ancIn r (κ := κ)

/-- The checks of one round applied in turn to a state. -/
def roundApply {Y : Type*} [Fintype Y] (K : ℕ → Matrix Y Y ℂ) (w : Y → ℂ) : ℕ → Y → ℂ
  | 0 => w
  | j + 1 => K j *ᵥ roundApply K w j

/-- `tv` rounds of `m` checks applied in turn to a state. -/
def allApply {Y : Type*} [Fintype Y] (m : ℕ) (K : ℕ → ℕ → Matrix Y Y ℂ) (w : Y → ℂ) :
    ℕ → Y → ℂ
  | 0 => w
  | i + 1 => roundApply (K i) (allApply m K w i) m

end Parity

section ParityFree

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Reading out the ancilla picks the rows where the ancilla is `0`. -/
theorem ancOut_mul_apply {Z : Type*} (B : Matrix (κ ⊕ Unit → ZMod r) Z ℂ)
    (y : κ → ZMod r) (z : Z) : (ancOut r (κ := κ) * B) y z = B (Sum.elim y fun _ => 0) z := by
  simp [ancOut, Matrix.mul_apply]

/-- Bringing in the ancilla picks the columns where the ancilla is `0`. -/
theorem mul_ancIn_apply {Y : Type*} (B : Matrix Y (κ ⊕ Unit → ZMod r) ℂ) (y : Y)
    (x : κ → ZMod r) : (B * ancIn r (κ := κ)) y x = B y (Sum.elim x fun _ => 0) := by
  simp [ancIn, Matrix.mul_apply]

omit [NeZero r] [Fintype κ] in
/-- The two gates of the check move `x i - x j` into the ancilla `|0⟩`. -/
theorem sumQ_sumQ_elim (i j : κ) (x y : κ → ZMod r) :
    (Sum.elim y fun _ => 0) = sumQ (-1) (Sum.inl j) (Sum.inr ())
        (sumQ 1 (Sum.inl i) (Sum.inr ()) (Sum.elim x fun _ => 0)) ↔ y = x ∧ x i = x j := by
  constructor
  · intro h
    refine ⟨funext fun k => ?_, ?_⟩
    · simpa [sumQ] using congrFun h (Sum.inl k)
    · have h' := congrFun h (Sum.inr ())
      simp [sumQ] at h'
      linear_combination -h'
  · rintro ⟨rfl, h⟩
    funext σ
    rcases σ with k | u
    · simp [sumQ]
    · simp [sumQ, h]

/-- **A check without faults** is a multiple of the projection onto the strings with `x i = x j`. -/
theorem parityOp_mulVec_of_empty {i j : κ}
    {N : ParLoc → Matrix (κ ⊕ Unit → ZMod r) (κ ⊕ Unit → ZMod r) ℂ}
    (hN : IsFaultOps (parSupp i j) ∅ N) :
    ∃ c : ℂ, ∀ (v : (κ → ZMod r) → ℂ) (y : κ → ZMod r),
      (parityOp i j N *ᵥ v) y = c * if y i = y j then v y else 0 := by
  choose c hc using fun l => exists_eq_smul_one (hN.2 l (Finset.notMem_empty l))
  refine ⟨c (Sum.inr (Sum.inr (Sum.inr ()))) * c (Sum.inr (Sum.inr (Sum.inl ()))) *
    c (Sum.inr (Sum.inl ())) * c (Sum.inl ()), fun v y => ?_⟩
  have hM : parityOp i j N = (c (Sum.inr (Sum.inr (Sum.inr ()))) *
      c (Sum.inr (Sum.inr (Sum.inl ()))) * c (Sum.inr (Sum.inl ())) * c (Sum.inl ())) •
      (ancOut r (κ := κ) * (basisMat (sumQ (-1) (Sum.inl j) (Sum.inr ())) *
        basisMat (sumQ 1 (Sum.inl i) (Sum.inr ()))) * ancIn r (κ := κ)) := by
    simp only [parityOp, hc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  rw [hM, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, basisMat_mul_basisMat]
  congr 1
  simp only [Matrix.mulVec, dotProduct, mul_ancIn_apply, ancOut_mul_apply, basisMat,
    Matrix.of_apply, Function.comp_apply, sumQ_sumQ_elim, ite_and, ite_mul, one_mul, zero_mul]
  simp

end ParityFree

section Moves

variable {κ : Type*} [Fintype κ]

/-- The operator `M` changes at most `k` cat qudits: its nonzero entries join strings whose cat
parts, read through `p` and `q`, differ in at most `k` places. -/
def MovesAtMost {Y Z : Type*} (p : Y → κ → ZMod r) (q : Z → κ → ZMod r) (M : Matrix Y Z ℂ)
    (k : ℕ) : Prop :=
  ∀ y z, M y z ≠ 0 → hammingDist (p y) (q z) ≤ k

variable {Y Z W : Type*} {p : Y → κ → ZMod r} {q : Z → κ → ZMod r} {w : W → κ → ZMod r}

omit [NeZero r] in
/-- A bound on the changes can be enlarged. -/
theorem MovesAtMost.mono {M : Matrix Y Z ℂ} {k k' : ℕ} (h : MovesAtMost p q M k) (hk : k ≤ k') :
    MovesAtMost p q M k' :=
  fun y z hyz => (h y z hyz).trans hk

omit [NeZero r] in
/-- The changes of a product add up. -/
theorem MovesAtMost.mul [Fintype Z] {M : Matrix Y Z ℂ} {M' : Matrix Z W ℂ} {k k' : ℕ}
    (h : MovesAtMost p q M k) (h' : MovesAtMost q w M' k') :
    MovesAtMost p w (M * M') (k + k') := by
  intro y z hyz
  rw [Matrix.mul_apply] at hyz
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hyz
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
  exact (hammingDist_triangle _ (q x) _).trans (add_le_add (h _ _ h1) (h' _ _ h2))

omit [NeZero r] in
/-- A multiple of the identity changes nothing. -/
theorem movesAtMost_smul_one [DecidableEq Y] (c : ℂ) :
    MovesAtMost p p (c • (1 : Matrix Y Y ℂ)) 0 := by
  intro y z hyz
  have : y = z := by
    by_contra hne
    exact hyz (by simp [hne])
  simp [this]

variable [DecidableEq κ]

omit [NeZero r] [DecidableEq κ] in
/-- A basis map that keeps the cat part changes nothing. -/
theorem movesAtMost_basisMat {Q : Type*} [Fintype Q] {p : (Q → ZMod r) → κ → ZMod r}
    {f : (Q → ZMod r) → (Q → ZMod r)} (hf : ∀ σ, p (f σ) = p σ) :
    MovesAtMost p p (basisMat f) 0 := by
  intro y z hyz
  have : y = f z := by
    by_contra hne
    exact hyz (by simp [basisMat, hne])
  simp [this, hf]

omit [NeZero r] [DecidableEq κ] in
/-- Bringing in the ancilla changes no cat qudit. -/
theorem movesAtMost_ancIn :
    MovesAtMost (fun σ : κ ⊕ Unit → ZMod r => σ ∘ Sum.inl) id (ancIn r (κ := κ)) 0 := by
  intro σ x h
  have : σ = Sum.elim x fun _ => 0 := by
    by_contra hne
    exact h (by simp [ancIn, hne])
  subst this
  simp [Function.comp_def]

omit [NeZero r] [DecidableEq κ] in
/-- Reading out the ancilla changes no cat qudit. -/
theorem movesAtMost_ancOut :
    MovesAtMost id (fun σ : κ ⊕ Unit → ZMod r => σ ∘ Sum.inl) (ancOut r (κ := κ)) 0 := by
  intro x σ h
  have : σ = Sum.elim x fun _ => 0 := by
    by_contra hne
    exact h (by simp [ancOut, hne])
  subst this
  simp [Function.comp_def]

omit [NeZero r] in
/-- An operator supported on a set `S` of sites changes at most the cat qudits in `S`. -/
theorem movesAtMost_of_isSupportedOn {A : Matrix (κ ⊕ Unit → ZMod r) (κ ⊕ Unit → ZMod r) ℂ}
    {S : Finset (κ ⊕ Unit)} (hA : A.IsSupportedOn (X := fun _ : κ ⊕ Unit => ZMod r) S) :
    MovesAtMost (fun σ : κ ⊕ Unit → ZMod r => σ ∘ Sum.inl) (fun σ => σ ∘ Sum.inl) A
      (univ.filter fun k => Sum.inl k ∈ S).card := by
  intro σ τ h
  refine Finset.card_le_card fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
  by_contra hS
  exact h (hA.apply_eq_zero hS hk)

omit [NeZero r] in
/-- Every location of a check touches at most one cat qudit. -/
theorem card_parSupp_le (i j : κ) (l : ParLoc) :
    (univ.filter fun k => Sum.inl k ∈ parSupp i j l).card ≤ 1 := by
  rcases l with _ | _ | _ | _ <;> simp [parSupp, Finset.filter_eq']

omit [NeZero r] in
/-- The fault operator of a location of a check changes at most one cat qudit, and none when
the location is not faulty. -/
theorem movesAtMost_fault {i j : κ} {Φ : Finset ParLoc}
    {N : ParLoc → Matrix (κ ⊕ Unit → ZMod r) (κ ⊕ Unit → ZMod r) ℂ}
    (hN : IsFaultOps (parSupp i j) Φ N) (l : ParLoc) :
    MovesAtMost (fun σ : κ ⊕ Unit → ZMod r => σ ∘ Sum.inl) (fun σ => σ ∘ Sum.inl) (N l)
      (if l ∈ Φ then 1 else 0) := by
  by_cases hl : l ∈ Φ
  · rw [ite_eq_left hl]
    exact (movesAtMost_of_isSupportedOn (hN.1 l hl)).mono (card_parSupp_le i j l)
  · rw [ite_eq_right hl]
    obtain ⟨c, hc⟩ := exists_eq_smul_one (hN.2 l hl)
    rw [hc]
    exact movesAtMost_smul_one c

/-- **A check with the faulty locations `Φ` changes at most `#Φ` cat qudits.** -/
theorem movesAtMost_parityOp {i j : κ} {Φ : Finset ParLoc}
    {N : ParLoc → Matrix (κ ⊕ Unit → ZMod r) (κ ⊕ Unit → ZMod r) ℂ}
    (hN : IsFaultOps (parSupp i j) Φ N) : MovesAtMost id id (parityOp i j N) Φ.card := by
  have hg : ∀ (a : ZMod r) (c : κ), MovesAtMost (fun σ : κ ⊕ Unit → ZMod r => σ ∘ Sum.inl)
      (fun σ => σ ∘ Sum.inl) (basisMat (sumQ a (Sum.inl c) (Sum.inr ()))) 0 :=
    fun a c => movesAtMost_basisMat fun σ => by
      funext k
      simp [sumQ]
  have h := ((((movesAtMost_ancOut.mul (movesAtMost_fault hN (Sum.inr (Sum.inr (Sum.inr ()))))).mul
    ((movesAtMost_fault hN (Sum.inr (Sum.inr (Sum.inl ())))).mul (hg (-1) j))).mul
    ((movesAtMost_fault hN (Sum.inr (Sum.inl ()))).mul (hg 1 i))).mul
    (movesAtMost_fault hN (Sum.inl ()))).mul movesAtMost_ancIn
  refine h.mono (le_of_eq ?_)
  have hΦ : Φ.card = ∑ l : ParLoc, if l ∈ Φ then 1 else 0 := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  rw [hΦ, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.univ_unit, Finset.sum_singleton]
  ring

end Moves

section Rounds

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [NeZero r] [Fintype ι] [DecidableEq ι] in
/-- `IsNearConst` is monotone in the distance. -/
theorem IsNearConst.mono [Fintype ι] {x : ι → ZMod r} {s s' : ℕ} (hx : IsNearConst x s)
    (h : s ≤ s') : IsNearConst x s' :=
  let ⟨b, hb⟩ := hx
  ⟨b, hb.trans h⟩

omit [NeZero r] [DecidableEq ι] in
/-- A string within distance `k` of a string near a constant one is near it as well. -/
theorem IsNearConst.of_hammingDist_le {x y : ι → ZMod r} {s k : ℕ} (hx : IsNearConst x s)
    (h : hammingDist y x ≤ k) : IsNearConst y (s + k) := by
  obtain ⟨b, hb⟩ := hx
  have hb' : hammingDist x (fun _ => b) ≤ s := hb
  exact ⟨b, (hammingDist_triangle y x (fun _ => b)).trans (by omega)⟩

omit [DecidableEq ι] in
/-- The cat state vanishes off the constant strings. -/
theorem catVec_apply_eq_zero {y : ι → ZMod r} {s : ℕ} (hy : ¬ IsNearConst y s) :
    catVec r ι y = 0 := by
  rw [catVec_apply]
  refine Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => hy ⟨b, ?_⟩
  simp [hb]

/-- An operator changing at most `k` cat qudits moves a state supported near the constant
strings within distance `s` to one supported within distance `s + k`. -/
theorem mulVec_apply_eq_zero {M : Matrix (ι → ZMod r) (ι → ZMod r) ℂ} {k s : ℕ}
    (hM : MovesAtMost id id M k) {ψ : (ι → ZMod r) → ℂ}
    (hψ : ∀ x, ¬ IsNearConst x s → ψ x = 0) (y : ι → ZMod r)
    (hy : ¬ IsNearConst y (s + k)) : (M *ᵥ ψ) y = 0 := by
  by_contra hne
  simp only [Matrix.mulVec, dotProduct] at hne
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
  have hxs : IsNearConst x s := by
    by_contra hns
    exact h2 (hψ x hns)
  exact hy (hxs.of_hammingDist_le (hM y x h1))

/-- The changes of the checks of a round add up. -/
theorem roundApply_apply_eq_zero {K : ℕ → Matrix (ι → ZMod r) (ι → ZMod r) ℂ} {f : ℕ → ℕ}
    {m : ℕ} (hK : ∀ j < m, MovesAtMost id id (K j) (f j)) {w : (ι → ZMod r) → ℂ} {s : ℕ}
    (hw : ∀ x, ¬ IsNearConst x s → w x = 0) (y : ι → ZMod r)
    (hy : ¬ IsNearConst y (s + ∑ j ∈ range m, f j)) : roundApply K w m y = 0 := by
  induction m generalizing y with
  | zero => exact hw y (by simpa using hy)
  | succ m ih =>
    rw [sum_range_succ, ← add_assoc] at hy
    exact mulVec_apply_eq_zero (hK m (by omega))
      (ih fun j hj => hK j (by omega)) y hy

/-- The changes of the rounds after the round `i₀` add up. -/
theorem allApply_apply_eq_zero {m : ℕ} {K : ℕ → ℕ → Matrix (ι → ZMod r) (ι → ZMod r) ℂ}
    {f : ℕ → ℕ → ℕ} (hK : ∀ i, ∀ j < m, MovesAtMost id id (K i j) (f i j))
    {w : (ι → ZMod r) → ℂ} {i₀ s : ℕ}
    (hw : ∀ x, ¬ IsNearConst x s → allApply m K w i₀ x = 0) (d : ℕ) (y : ι → ZMod r)
    (hy : ¬ IsNearConst y (s + ∑ l ∈ range d, ∑ j ∈ range m, f (i₀ + l) j)) :
    allApply m K w (i₀ + d) y = 0 := by
  induction d generalizing y with
  | zero => exact hw y (by simpa using hy)
  | succ d ih =>
    rw [sum_range_succ, ← add_assoc] at hy
    rw [← add_assoc, allApply]
    exact roundApply_apply_eq_zero (hK (i₀ + d)) ih y hy

/-- A round of checks without faults keeps only the strings passing all of its checks. -/
theorem roundApply_ne_zero {K : ℕ → Matrix (ι → ZMod r) (ι → ZMod r) ℂ} {a b : ℕ → ι} {m : ℕ}
    (hK : ∀ j < m, ∃ c : ℂ, ∀ (v : (ι → ZMod r) → ℂ) (y : ι → ZMod r),
      (K j *ᵥ v) y = c * if y (a j) = y (b j) then v y else 0)
    (w : (ι → ZMod r) → ℂ) (y : ι → ZMod r) (h : roundApply K w m y ≠ 0) :
    ∀ j < m, y (a j) = y (b j) := by
  induction m with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    obtain ⟨c, hc⟩ := hK m (by omega)
    rw [roundApply, hc] at h
    by_cases hy : y (a m) = y (b m)
    · rw [ite_eq_left hy] at h
      have ih' := ih (fun j hj => hK j (by omega)) (right_ne_zero_of_mul h)
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact ih' j hj
      · exact hy
    · rw [ite_eq_right hy, mul_zero] at h
      exact absurd rfl h

/-- A round of checks without faults maps a multiple of the cat state to a multiple of it. -/
theorem roundApply_eq_smul_catVec {K : ℕ → Matrix (ι → ZMod r) (ι → ZMod r) ℂ} {a b : ℕ → ι}
    {m : ℕ} (hK : ∀ j < m, ∃ c : ℂ, ∀ (v : (ι → ZMod r) → ℂ) (y : ι → ZMod r),
      (K j *ᵥ v) y = c * if y (a j) = y (b j) then v y else 0)
    {w : (ι → ZMod r) → ℂ} (hw : ∃ c : ℂ, w = c • catVec r ι) :
    ∃ c : ℂ, roundApply K w m = c • catVec r ι := by
  induction m with
  | zero => exact hw
  | succ m ih =>
    obtain ⟨c', hc'⟩ := ih fun j hj => hK j (by omega)
    obtain ⟨c, hc⟩ := hK m (by omega)
    refine ⟨c * c', funext fun y => ?_⟩
    rw [roundApply, hc, hc']
    by_cases hy : y (a m) = y (b m)
    · simp [hy, mul_assoc]
    · have h0 : catVec r ι y = 0 :=
        catVec_apply_eq_zero (s := 0) fun ⟨e, he⟩ => hy (by
          have h1 : ∀ i, y i = e := fun i => by
            by_contra hi
            exact absurd he (by
              rw [Nat.le_zero, card_eq_zero]
              exact Finset.ne_empty_of_mem (a := i) (by simp [hi]))
          rw [h1, h1])
      simp [hy, h0]

omit [NeZero r] in
/-- A string passing the checks of all adjacent pairs is constant. -/
theorem isNearConst_zero_of_chain {n : ℕ} {y : Fin (n + 1) → ZMod r}
    (h : ∀ j < n, y (chainLo n j) = y (chainHi n j)) : IsNearConst y 0 := by
  have hall : ∀ k (hk : k < n + 1), y ⟨k, hk⟩ = y 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← ih (by omega)]
      have e1 : chainLo n k = ⟨k, by omega⟩ := Fin.ext (by simp [chainLo]; omega)
      have e2 : chainHi n k = ⟨k + 1, hk⟩ := Fin.ext (by simp [chainHi]; omega)
      have := h k (by omega)
      rw [e1, e2] at this
      exact this.symm
  refine ⟨y 0, ?_⟩
  rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
  intro i _
  exact not_not.mpr (hall i i.isLt)

end Rounds

/-! ### The verified qudit cat state with any number of faults -/

section Verified

variable (r) (n : ℕ)

/-- **A Kraus branch of the verified preparation of the cat state of `n + 1` qudits of dimension
`r`** (Section 12.1.3): fault operators on the locations of the encoder (`chainState`) and on the
four locations (ancilla preparation, two gates, readout) of every check. The checks of round `i`
test the adjacent pairs `(j, j + 1)` in turn, each kept when the two qudits agree. -/
structure QVerCat where
  /-- The faulty locations of the encoder. -/
  Ψe : Finset (ChainLoc n)
  /-- The fault operators of the encoder. -/
  Ne : ChainLoc n → Matrix (Fin (n + 1) → ZMod r) (Fin (n + 1) → ZMod r) ℂ
  hNe : IsFaultOps (chainSupp n) Ψe Ne
  /-- The faulty locations of the check `j` of round `i`. -/
  Φ : ℕ → ℕ → Finset ParLoc
  /-- The fault operators of the check `j` of round `i`. -/
  N : ℕ → ℕ → ParLoc →
    Matrix (Fin (n + 1) ⊕ Unit → ZMod r) (Fin (n + 1) ⊕ Unit → ZMod r) ℂ
  hN : ∀ i j, IsFaultOps (parSupp (chainLo n j) (chainHi n j)) (Φ i j) (N i j)

variable {r n}

/-- The accepted (unnormalized) state of a branch with `tv` rounds of checks. -/
noncomputable def QVerCat.state (b : QVerCat r n) (tv : ℕ) : (Fin (n + 1) → ZMod r) → ℂ :=
  allApply n (fun i j => parityOp (chainLo n j) (chainHi n j) (b.N i j)) (chainState b.Ne) tv

/-- The number of faulty locations of a branch with `tv` rounds of checks. -/
def QVerCat.count (b : QVerCat r n) (tv : ℕ) : ℕ :=
  b.Ψe.card + ∑ i ∈ range tv, ∑ j ∈ range n, (b.Φ i j).card

/-- The number of faults charged to a branch: its number of faulty locations when the
verification can handle them (`≤ tv`), and at least `n + 1` otherwise. -/
def QVerCat.faults (b : QVerCat r n) (tv : ℕ) : ℕ :=
  if b.count tv ≤ tv then b.count tv else max (b.count tv) (n + 1)

omit [NeZero r] in
theorem QVerCat.faults_eq_count {b : QVerCat r n} {tv : ℕ} (h : b.count tv ≤ tv) :
    b.faults tv = b.count tv := by
  rw [QVerCat.faults, ite_eq_left h]

/-- **Without faults the verified preparation gives the cat state**, up to a scalar. -/
theorem QVerCat.state_eq_smul_catVec {b : QVerCat r n} {tv : ℕ} (h : b.count tv = 0) :
    ∃ c : ℂ, b.state tv = c • catVec r (Fin (n + 1)) := by
  rw [QVerCat.count, Nat.add_eq_zero_iff, card_eq_zero] at h
  obtain ⟨hΨ, hΦ⟩ := h
  have hΦ' : ∀ i < tv, ∀ j < n, b.Φ i j = ∅ := fun i hi j hj =>
    card_eq_zero.mp ((sum_eq_zero_iff.mp ((sum_eq_zero_iff.mp hΦ) i (mem_range.mpr hi)))
      j (mem_range.mpr hj))
  have hw : ∃ c : ℂ, chainState b.Ne = c • catVec r (Fin (n + 1)) := by
    have hNe := b.hNe
    rw [hΨ] at hNe
    exact chainState_eq_smul_catVec hNe
  suffices ∀ i ≤ tv, ∃ c : ℂ, allApply n (fun i j => parityOp (chainLo n j) (chainHi n j)
      (b.N i j)) (chainState b.Ne) i = c • catVec r (Fin (n + 1)) from this tv le_rfl
  intro i hi
  induction i with
  | zero => exact hw
  | succ i ih =>
    refine roundApply_eq_smul_catVec (a := chainLo n) (b := chainHi n) (fun j hj => ?_)
      (ih (by omega))
    have hN := b.hN i j
    rw [hΦ' i (by omega) j hj] at hN
    exact parityOp_mulVec_of_empty hN

/-- **Equation (12.6) for qudits, on basis states**: with `1 ≤ s ≤ tv` faulty locations in the
encoder and the `tv` rounds of checks, the accepted state is supported on the strings within
Hamming distance `s` of a constant string. -/
theorem QVerCat.state_apply_eq_zero {b : QVerCat r n} {tv : ℕ} (h1 : 1 ≤ b.count tv)
    (h : b.count tv ≤ tv) (x : Fin (n + 1) → ZMod r) (hx : ¬ IsNearConst x (b.count tv)) :
    b.state tv x = 0 := by
  set g : ℕ → ℕ := fun i => ∑ j ∈ range n, (b.Φ i j).card with hg
  have hcount : b.count tv = b.Ψe.card + ∑ i ∈ range tv, g i := rfl
  have hK : ∀ i, ∀ j < n, MovesAtMost id id
      (parityOp (chainLo n j) (chainHi n j) (b.N i j)) (b.Φ i j).card :=
    fun i j _ => movesAtMost_parityOp (b.hN i j)
  rcases Nat.eq_zero_or_pos b.Ψe.card with ha | ha
  · obtain ⟨c, hc⟩ : ∃ c : ℂ, chainState b.Ne = c • catVec r (Fin (n + 1)) := by
      have hNe := b.hNe
      rw [card_eq_zero.mp ha] at hNe
      exact chainState_eq_smul_catVec hNe
    have hw : ∀ y, ¬ IsNearConst y 0 → allApply n (fun i j => parityOp (chainLo n j)
        (chainHi n j) (b.N i j)) (chainState b.Ne) 0 y = 0 := fun y hy => by
      rw [allApply, hc, Pi.smul_apply, catVec_apply_eq_zero hy, smul_zero]
    have := allApply_apply_eq_zero hK hw tv x (fun hx' => hx (hx'.mono (by
      simp only [zero_add, hcount, ha]
      exact le_rfl)))
    simpa [QVerCat.state] using this
  · obtain ⟨i₀, hi₀, hg₀⟩ : ∃ i₀ < tv, g i₀ = 0 := by
      by_contra hall
      push Not at hall
      have : tv ≤ ∑ i ∈ range tv, g i := by
        calc tv = ∑ _i ∈ range tv, 1 := by simp
          _ ≤ ∑ i ∈ range tv, g i :=
            sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (hall i (mem_range.mp hi))
      exact absurd (h1.trans h) (by omega)
    have hΦ : ∀ j < n, b.Φ i₀ j = ∅ := fun j hj =>
      card_eq_zero.mp (sum_eq_zero_iff.mp hg₀ j (mem_range.mpr hj))
    have hw : ∀ y, ¬ IsNearConst y 0 → allApply n (fun i j => parityOp (chainLo n j)
        (chainHi n j) (b.N i j)) (chainState b.Ne) (i₀ + 1) y = 0 := fun y hy => by
      by_contra hne
      rw [allApply] at hne
      refine hy (isNearConst_zero_of_chain (roundApply_ne_zero (fun j hj => ?_) _ y hne))
      have hN := b.hN i₀ j
      rw [hΦ j hj] at hN
      exact parityOp_mulVec_of_empty hN
    have hle : ∑ l ∈ range (tv - (i₀ + 1)), g (i₀ + 1 + l) ≤ b.count tv := by
      rw [← Finset.sum_Ico_eq_sum_range, hcount]
      refine le_add_left (sum_le_sum_of_subset fun i hi => ?_)
      simp only [mem_Ico, mem_range] at hi ⊢
      omega
    have := allApply_apply_eq_zero hK hw (tv - (i₀ + 1)) x (fun hx' => hx (hx'.mono (by
      rw [zero_add]
      exact hle)))
    rwa [Nat.add_sub_cancel' (by omega)] at this

/-- **The verified qudit cat state passes the filter of the cat code for its number of faults**
(Section 12.1.3 for the cat states of the proof of Lemma 13.5), for every branch with any number
of faults: the hypothesis on the cat state of a round of the measurement of an operator of
order `r`. -/
theorem QVerCat.mem_filterSpace (b : QVerCat r n) (tv : ℕ) :
    b.state tv ∈ filterSpace (X := fun _ : Fin (n + 1) => ZMod r) (catCode r (Fin (n + 1)))
      (b.faults tv) := by
  by_cases h : b.count tv ≤ tv
  · rw [QVerCat.faults_eq_count h]
    rcases Nat.eq_zero_or_pos (b.count tv) with h0 | h1
    · obtain ⟨c, hc⟩ := b.state_eq_smul_catVec h0
      rw [hc, h0]
      exact Submodule.smul_mem _ _ catVec_mem_filterSpace
    · exact mem_filterSpace_of_support h1 fun x hx => b.state_apply_eq_zero h1 h x hx
  · have hf : n + 1 ≤ b.faults tv := by
      rw [QVerCat.faults, ite_eq_right h]
      exact le_max_right _ _
    rw [filterSpace_catCode_eq_top (by omega) (by simpa using hf)]
    exact Submodule.mem_top

end Verified

/-! ### Relabelling the cat qudits -/

section Reindex

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- A state of the cat qudits `κ` read on the sites `ι` through `e : κ ≃ ι` (the cat qudit `k`
becomes the qudit `e k`). -/
def reindex (e : κ ≃ ι) (γ : (κ → ZMod r) → ℂ) : (ι → ZMod r) → ℂ := fun x => γ (x ∘ e)

/-- `reindex` as a linear map. -/
def reindexLin (e : κ ≃ ι) : ((κ → ZMod r) → ℂ) →ₗ[ℂ] ((ι → ZMod r) → ℂ) where
  toFun := reindex e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq κ] [DecidableEq ι] in
/-- Relabelling the cat qudits maps the cat state to the cat state. -/
theorem reindex_catVec (e : κ ≃ ι) : reindex e (catVec r κ) = catVec r ι := by
  funext x
  have hb : ∀ b : ZMod r, x ∘ e = (fun _ => b) ↔ x = fun _ => b := fun b =>
    ⟨fun h => funext fun i => by simpa using congrFun h (e.symm i), fun h => by rw [h]; rfl⟩
  simp only [reindex, catVec, Finset.sum_apply, Pi.single_apply, hb]

/-- Relabelling the cat qudits intertwines an operator with its relabelled operator. -/
theorem reindex_mulVec (e : κ ≃ ι) (E : Matrix (κ → ZMod r) (κ → ZMod r) ℂ)
    (ψ : (κ → ZMod r) → ℂ) :
    reindex e (E *ᵥ ψ) = E.submatrix (· ∘ e) (· ∘ e) *ᵥ reindex e ψ := by
  funext x
  simp only [reindex, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact (Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (ZMod r))).symm _ _ fun y => by
    simp [Equiv.arrowCongr]).symm

/-- **Relabelling the cat qudits preserves the filters of the cat code.** -/
theorem reindex_mem_filterSpace (e : κ ≃ ι) {s : ℕ} {γ : (κ → ZMod r) → ℂ}
    (h : γ ∈ filterSpace (X := fun _ : κ => ZMod r) (catCode r κ) s) :
    reindex e γ ∈ filterSpace (X := fun _ : ι => ZMod r) (catCode r ι) s := by
  change γ ∈ (filterSpace (X := fun _ : ι => ZMod r) (catCode r ι) s).comap (reindexLin e)
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨E, hE, ψ, hψ, rfl⟩
  change reindex e (E *ᵥ ψ) ∈ filterSpace (X := fun _ : ι => ZMod r) (catCode r ι) s
  rw [reindex_mulVec]
  refine mulVec_mem_filterSpace ?_ ?_
  · have hle : siteErrors (fun _ : κ => ZMod r) s ≤ (siteErrors (fun _ : ι => ZMod r) s).comap
        ({ toFun := fun A : Matrix (κ → ZMod r) (κ → ZMod r) ℂ => A.submatrix (· ∘ e) (· ∘ e)
           map_add' := fun A B => by rw [Matrix.submatrix_add]; rfl
           map_smul' := fun c A => by ext; simp } :
          Matrix (κ → ZMod r) (κ → ZMod r) ℂ →ₗ[ℂ] Matrix (ι → ZMod r) (ι → ZMod r) ℂ) := by
      refine iSup_le fun S A hA => ?_
      exact (Matrix.IsSupportedOn.submatrix_equiv hA e).mem_siteErrors
        (by rw [Finset.card_map]; exact S.property)
    exact hle hE
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hψ
    change reindexLin e (c • catVec r κ) ∈ catCode r ι
    rw [map_smul]
    exact Submodule.smul_mem _ c (by
      change reindex e (catVec r κ) ∈ catCode r ι
      rw [reindex_catVec]
      exact Submodule.mem_span_singleton_self _)

end Reindex

end QuditVerifiedCat

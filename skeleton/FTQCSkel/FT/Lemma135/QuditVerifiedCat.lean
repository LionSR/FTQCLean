/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.EncodedQuditCat
import FTQCLean.FT.VerifiedCatChain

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

-- SKEL unit=g13.qudit_cat size=M route=SUM chain gives catVec, clean checks fix it
/-- **Without faults the verified preparation gives the cat state**, up to a scalar. -/
theorem QVerCat.state_eq_smul_catVec {b : QVerCat r n} {tv : ℕ} (h : b.count tv = 0) :
    ∃ c : ℂ, b.state tv = c • catVec r (Fin (n + 1)) := by
  sorry

-- SKEL unit=g13.qudit_cat size=L route=track supports; a clean round leaves constants only
/-- **Equation (12.6) for qudits, on basis states**: with `1 ≤ s ≤ tv` faulty locations in the
encoder and the `tv` rounds of checks, the accepted state is supported on the strings within
Hamming distance `s` of a constant string. -/
theorem QVerCat.state_apply_eq_zero {b : QVerCat r n} {tv : ℕ} (h1 : 1 ≤ b.count tv)
    (h : b.count tv ≤ tv) (x : Fin (n + 1) → ZMod r) (hx : ¬ IsNearConst x (b.count tv)) :
    b.state tv x = 0 := by
  sorry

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
        (by rw [Finset.card_map]; exact S.2)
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

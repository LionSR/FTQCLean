/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.Program

/-!
# Magic-state slots with their delivered states

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §13.5 (Protocol 13.2,
Protocol 13.4) and §17.3.5.

`SurfaceComputation.IsFactorySlot` records the outcomes of a 15-to-1 factory as labels, with a
bad input treated as `Z|T⟩`; the state actually delivered is tied to the label only by the
hypothesis `ReadOp.deliver`. Here a slot carries the logical state it delivers on every run,
and "good" means that this state is a multiple of `|T⟩`. A bad input is then an arbitrary
state, and a round is sound because a product of fifteen states of which at most two are not
multiples of `|T⟩` is taken by every Kraus operator of Protocol 13.2 to a multiple of `|T⟩`.

## Main definitions

* `tensorVec χ`: the product state of fifteen one-qubit states.
* `IsMagicSlot path ρ K ε₀ δ k R out st`: a level-`k` slot with outcome `out` and delivered
  logical state `st`.
* `encLogical m`: the encoding of a one-qubit state in `surfaceCode m`.
* `ReadOp.ofMagicSlot`: the readout-with-delivery operation whose delivered state is the
  encoded state of a slot; its field `deliver` is proved.

## Main statements

* `protocol132Kraus_mulVec_tensorVec`: at most two inputs that are not multiples of `|T⟩` give
  an output that is a multiple of `|T⟩` (the code of Protocol 13.2 detects two errors).
* `IsMagicSlot.deliver`, `IsMagicSlot.slotBound`: a good slot delivers a multiple of `|T⟩`, and
  the slot has the factory bound `factoryBound 15 3 K ε₀ δ k` of `IsFactorySlot`.
* `surface_threshold_numbers`: the choice of the distance and of the factory level.
* `universal_surgery_threshold_magic`: the threshold statement of
  `universal_surgery_threshold_prepared` with `IsMagicSlot` in place of `IsFactorySlot`.

## Restrictions

The delivered state of a slot is a logical state on every run, also when the slot is bad
(gadget laws in the library speak about code states only). A round is given by its Kraus
operator on the fifteen logical inputs, a multiple of a Kraus operator of Protocol 13.2 when
the round does not fail (`law`), and a round on good inputs that does not fail is accepted
(`hacc`, as in `IsFactorySlot.step`). The register program that implements the round, and the
level-`0` slots from `SurfaceGrowth.NoisyGrowth`, are not constructed here.
-/

open Finset Matrix

namespace SurfaceComputation

open Distillation DistillationHilbert GateTeleportation MagicTwirl LatticeSurgery

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-- The product state of fifteen one-qubit states. -/
def tensorVec (χ : Q15 → F2 → ℂ) : (Q15 → F2) → ℂ := fun x => ∏ i, χ i (x i)

/-- The amplitudes of `|T⟩` are nonzero. -/
theorem magicStateT_apply_ne_zero (a : F2) : magicStateT a ≠ 0 := by
  rw [magicStateT_apply]
  exact mul_ne_zero (Complex.exp_ne_zero _) (by simp)

/-- `X⁰ Z⁰` is the identity. -/
theorem xzMat_zero_zero : xzMat 0 0 = 1 := by
  ext t s
  simp [xzMat_apply, Matrix.one_apply]

/-- The sign of a sum in `𝔽₂` is the product of the signs. -/
theorem neg_one_pow_val_sum {ι : Type*} (s : Finset ι) (f : ι → F2) :
    (-1 : ℂ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℂ) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add, ih]

/-- A nonzero `Z` error on at most two qubits of `QRM15` is detected: it is not in `C_X^⊥`, the
Hamming code of distance three. -/
theorem notMem_dual_C_X_of_card_le_two {e : Q15 → F2} (he : e ≠ 0)
    (h : (univ.filter fun i => e i ≠ 0).card ≤ 2) : e ∉ QRM15.C_X.dual := by
  intro hd
  rw [QRM15.dual_C_X_eq_binaryHammingCode, binaryHammingCode] at hd
  have h3 := ClassicalCode.le_minDist_iff.mp
    (Matrix.IsHammingMatrix.three_le_minDist_ofCheck (isHammingMatrix_binaryHammingMatrix _)) e
    hd 0 (Submodule.zero_mem _) he
  rw [hammingDist_zero_right, hammingNorm] at h3
  exact absurd h3 (by exact_mod_cast (by omega : ¬ 3 ≤ (univ.filter fun i => e i ≠ 0).card))

open Classical in
/-- **Protocol 13.2 on arbitrary bad inputs.** If at most two of the fifteen inputs are not
multiples of `|T⟩`, every Kraus operator of the protocol gives a multiple of `|T⟩` (possibly
zero): the components of the input with a `Z` on a nonempty set of at most two qubits are
rejected. -/
theorem protocol132Kraus_mulVec_tensorVec (b : Q15 → F2) (χ : Q15 → F2 → ℂ)
    (h : (univ.filter fun i => ¬ ∃ κ : ℂ, χ i = κ • magicStateT).card ≤ 2) :
    ∃ c : ℂ, protocol132Kraus b *ᵥ tensorVec χ = c • magicStateT := by
  have hT := magicStateT_apply_ne_zero
  set α : Q15 → ℂ := fun i => (χ i 0 / magicStateT 0 + χ i 1 / magicStateT 1) / 2 with hα
  set β : Q15 → ℂ := fun i => (χ i 0 / magicStateT 0 - χ i 1 / magicStateT 1) / 2 with hβ
  have hdec : ∀ i a, χ i a = (α i + β i * (-1) ^ a.val) * magicStateT a := by
    intro i a
    rcases F2_cases a with rfl | rfl
    · simp only [hα, hβ, ZMod.val_zero, pow_zero, mul_one]
      field_simp [hT 0]
      ring
    · simp only [hα, hβ, show (1 : F2).val = 1 from rfl, pow_one, mul_neg_one]
      field_simp [hT 1]
      ring
  have hbad : ∀ i, β i ≠ 0 → ¬ ∃ κ : ℂ, χ i = κ • magicStateT := by
    rintro i hi ⟨κ, hκ⟩
    refine hi ?_
    simp only [hβ, hκ, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self (hT 0),
      div_self (hT 1), sub_self, zero_div]
  set w : (Q15 → F2) → ℂ := fun e => ∏ i, if e i = 0 then α i else β i with hw
  set Ψ := magicState (Clifford.transversalT Q15) with hΨ
  have hexp : tensorVec χ = ∑ e, w e • (Pauli.toMatrix (Pauli.ofZ e) *ᵥ Ψ) := by
    funext y
    have hprod : ∏ i, (α i + β i * (-1) ^ (y i).val) =
        ∑ e : Q15 → F2, w e * ∏ i, (-1 : ℂ) ^ (e i * y i).val := by
      calc ∏ i, (α i + β i * (-1) ^ (y i).val)
          = ∏ i, ∑ a : F2, (if a = 0 then α i else β i) * (-1 : ℂ) ^ (a * y i).val := by
            refine prod_congr rfl fun i _ => ?_
            rw [sum_F2]
            simp
        _ = ∑ e : Q15 → F2, ∏ i, (if e i = 0 then α i else β i) * (-1 : ℂ) ^ (e i * y i).val :=
            Fintype.prod_sum _
        _ = _ := by simp only [hw, prod_mul_distrib]
    simp only [tensorVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      CSSCode.toMatrix_ofZ_mulVec_apply, hΨ, magicState_transversalT, hdec, prod_mul_distrib,
      hprod, dotProduct, neg_one_pow_val_sum, sum_mul, mul_assoc]
  have hterm : ∀ e : Q15 → F2, ∃ c : ℂ,
      w e • (protocol132Kraus b *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ Ψ)) =
        c • magicStateT := by
    intro e
    rw [hΨ, protocol132Kraus_mulVec_ofZ]
    split_ifs with he
    · by_cases hw0 : w e = 0
      · exact ⟨0, by rw [hw0, zero_smul, zero_smul]⟩
      have he0 : e = 0 := by
        by_contra hne
        refine notMem_dual_C_X_of_card_le_two hne ((card_le_card fun i hi => ?_).trans h) he
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        refine hbad i fun h0 => hw0 ?_
        exact prod_eq_zero (mem_univ i) (by simp [hi, h0])
      subst he0
      exact ⟨w 0 * ((-1 : ℂ) ^ ((0 : Q15 → F2) ⬝ᵥ b).val * telNorm Q15), by
        simp only [zero_dotProduct, xzMat_zero_zero, one_mulVec, smul_smul]⟩
    · exact ⟨0, by rw [smul_zero, zero_smul]⟩
  choose c hc using hterm
  refine ⟨∑ e, c e, ?_⟩
  rw [hexp, mulVec_sum, sum_smul]
  simp only [mulVec_smul, hc]

variable {Loc : Type*} [DecidableEq Loc] {Ω : Type*}

/-- **A level-`k` magic-state slot with its delivered state** (`K` candidates per slot,
injection weight `ε₀`, round-failure weight `δ`).

* `leaf`: an injected state never rejects, is bad only on a witnessed event of weight `ε₀`, and
  when good is a multiple of `|T⟩`.
* `step`: candidate `c` takes fifteen level-`k` slots in pairwise disjoint regions and applies
  the Kraus operator `noisy c ω` to the product of their states; if its gadgets do not fail
  (`nodeFail c`, witnessed with weight `δ`) this is a multiple of a Kraus operator of
  Protocol 13.2. The candidate is accepted on `acc c` (never with a rejected input, always
  without failure on good inputs); an accepted candidate is good when its output is a multiple
  of `|T⟩`. The slot outputs the first accepted candidate and delivers its state. -/
inductive IsMagicSlot (path : Ω → Finset Loc) (ρ : Loc → ℝ) (K : ℕ) (ε₀ δ : ℝ) :
    ℕ → Finset Loc → (Ω → Outcome) → (Ω → F2 → ℂ) → Prop
  | leaf {R : Finset Loc} {out : Ω → Outcome} {st : Ω → F2 → ℂ}
      (never : ∀ ω, out ω ≠ .reject)
      (inj : Witnessed path ρ R (fun ω => out ω = .bad) ε₀)
      (good : ∀ ω, out ω = .good → ∃ κ : ℂ, st ω = κ • magicStateT) :
      IsMagicSlot path ρ K ε₀ δ 0 R out st
  | step {k : ℕ} {child : Fin K → Q15 → Ω → Outcome} {cst : Fin K → Q15 → Ω → F2 → ℂ}
      {Rc : Fin K → Q15 → Finset Loc} {nodeFail : Fin K → Ω → Prop} {Rn : Fin K → Finset Loc}
      {acc : Fin K → Ω → Prop} {noisy : Fin K → Ω → Matrix F2 (Q15 → F2) ℂ}
      {cand : Fin K → Ω → Outcome} {out : Ω → Outcome} {st : Ω → F2 → ℂ}
      (hchild : ∀ c i, IsMagicSlot path ρ K ε₀ δ k (Rc c i) (child c i) (cst c i))
      (hnode : ∀ c, Witnessed path ρ (Rn c) (nodeFail c) δ)
      (disjChild : ∀ c i j, i ≠ j → Disjoint (Rc c i) (Rc c j))
      (disjCand : ∀ c c', c ≠ c' →
        Disjoint (Rn c ∪ univ.biUnion (Rc c)) (Rn c' ∪ univ.biUnion (Rc c')))
      (law : ∀ c ω, ¬ nodeFail c ω →
        ∃ (κ : ℂ) (b : Q15 → F2), noisy c ω = κ • protocol132Kraus b)
      (hacc : ∀ c ω, ¬ nodeFail c ω → (∀ i, child c i ω = .good) → acc c ω)
      (hrej : ∀ c ω, acc c ω → ∀ i, child c i ω ≠ .reject)
      (candReject : ∀ c ω, cand c ω = .reject ↔ ¬ acc c ω)
      (candGood : ∀ c ω, cand c ω = .good ↔ acc c ω ∧
        ∃ κ : ℂ, noisy c ω *ᵥ tensorVec (fun i => cst c i ω) = κ • magicStateT)
      (first : ∀ ω, out ω = firstAccepted (List.ofFn fun c => cand c ω))
      (hst : ∀ ω c, acc c ω → (∀ c', c' < c → ¬ acc c' ω) →
        st ω = noisy c ω *ᵥ tensorVec (fun i => cst c i ω)) :
      IsMagicSlot path ρ K ε₀ δ (k + 1) (univ.biUnion fun c => Rn c ∪ univ.biUnion (Rc c))
        out st

variable {path : Ω → Finset Loc} {ρ : Loc → ℝ} {K : ℕ} {ε₀ δ : ℝ}

/-- The first accepted candidate: if the first candidate that is not rejected has outcome
`o ≠ reject`, then some candidate `c` has outcome `o` and all candidates before `c` are
rejected. -/
theorem firstAccepted_ofFn_eq : ∀ {K : ℕ} (f : Fin K → Outcome) {o : Outcome},
    o ≠ .reject → firstAccepted (List.ofFn f) = o →
      ∃ c, f c = o ∧ ∀ c' < c, f c' = .reject
  | 0, f, o, ho, h => absurd (by simpa [firstAccepted] using h.symm) ho
  | K + 1, f, o, ho, h => by
    rw [List.ofFn_succ] at h
    unfold firstAccepted at h
    split_ifs at h with h0
    · obtain ⟨c, hc, hlt⟩ := firstAccepted_ofFn_eq (fun i : Fin K => f i.succ) ho h
      refine ⟨c.succ, hc, fun c' hc' => ?_⟩
      cases c' using Fin.cases with
      | zero => exact h0
      | succ c' => exact hlt c' (Fin.succ_lt_succ_iff.mp hc')
    · exact ⟨0, h, fun c' hc' => absurd hc' (Fin.not_lt_zero c')⟩

open Classical in
/-- A round whose Kraus operator is a multiple of one of Protocol 13.2, with at most two inputs
that are not good and every good input a multiple of `|T⟩`, outputs a multiple of `|T⟩`. -/
theorem exists_mulVec_tensorVec_eq_smul {M : Matrix F2 (Q15 → F2) ℂ}
    (hM : ∃ (κ : ℂ) (b : Q15 → F2), M = κ • protocol132Kraus b) {o : Q15 → Outcome}
    {χ : Q15 → F2 → ℂ} (hle : (univ.filter fun i => o i ≠ .good).card ≤ 2)
    (hgood : ∀ i, o i = .good → ∃ κ : ℂ, χ i = κ • magicStateT) :
    ∃ κ : ℂ, M *ᵥ tensorVec χ = κ • magicStateT := by
  obtain ⟨κ, b, rfl⟩ := hM
  have hsub : (univ.filter fun i => ¬ ∃ κ : ℂ, χ i = κ • magicStateT) ⊆
      univ.filter fun i => o i ≠ .good := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact fun h => hi (hgood i h)
  obtain ⟨c, hc⟩ := protocol132Kraus_mulVec_tensorVec b χ ((card_le_card hsub).trans hle)
  exact ⟨κ * c, by rw [smul_mulVec, hc, smul_smul]⟩

/-- **A good slot delivers a multiple of `|T⟩`**, at every level. -/
theorem IsMagicSlot.deliver {k : ℕ} {R : Finset Loc} {out : Ω → Outcome} {st : Ω → F2 → ℂ}
    (h : IsMagicSlot path ρ K ε₀ δ k R out st) (ω : Ω) (hω : out ω = .good) :
    ∃ κ : ℂ, st ω = κ • magicStateT := by
  cases h with
  | leaf never inj good => exact good ω hω
  | step hchild hnode disjChild disjCand law hacc hrej candReject candGood first hst =>
    obtain ⟨c, hc, hlt⟩ := firstAccepted_ofFn_eq _ (by decide) ((first ω).symm.trans hω)
    obtain ⟨hac, κ, hκ⟩ := (candGood c ω).mp hc
    exact ⟨κ, (hst ω c hac fun c' hc' => (candReject c' ω).mp (hlt c' hc')).trans hκ⟩

/-- **The factory bound for slots with delivered states**: the bound of
`IsFactorySlot.slotBound` for the 15-to-1 protocol, which detects two bad inputs. -/
theorem IsMagicSlot.slotBound (hρ : ∀ l, 0 ≤ ρ l) {k : ℕ} {R : Finset Loc} {out : Ω → Outcome}
    {st : Ω → F2 → ℂ} (h : IsMagicSlot path ρ K ε₀ δ k R out st) :
    SlotBound path ρ R out (factoryBound 15 3 K ε₀ δ k) := by
  classical
  induction h with
  | leaf never inj good =>
    have key : ∀ o : Outcome, o ≠ .reject → o ≠ .good → o = .bad := by decide
    exact ⟨inj, inj.mono subset_rfl (fun ω h => key _ (never ω) h) le_rfl⟩
  | @step k child cst Rc nodeFail Rn acc noisy cand out st hchild hnode disjChild disjCand law
      hacc hrej candReject candGood first hst ih =>
    have hcard : Fintype.card Q15 = 15 := QRM15.card
    have hgood : ∀ c ω, ¬ nodeFail c ω → acc c ω →
        (univ.filter fun i => child c i ω ≠ .good).card ≤ 2 → cand c ω = .good := by
      intro c ω hn ha hle
      refine (candGood c ω).mpr ⟨ha, exists_mulVec_tensorVec_eq_smul (law c ω hn) ?_
        fun i hi => (hchild c i).deliver ω hi⟩
      convert hle
    have hbad : ∀ c, Witnessed path ρ (Rn c ∪ univ.biUnion (Rc c)) (fun ω => cand c ω = .bad)
        (δ + (15 : ℕ).choose 3 * factoryBound 15 3 K ε₀ δ k ^ 3) := by
      intro c
      have h3 := Witnessed.atLeast hρ 3 (disjChild c) fun i => (ih c i).1
      rw [hcard] at h3
      refine ((hnode c).or hρ h3).mono subset_rfl (fun ω hω => ?_) le_rfl
      by_cases hn : nodeFail c ω
      · exact Or.inl hn
      refine Or.inr (by_contra fun hno => ?_)
      have ha : acc c ω := by
        by_contra ha
        rw [← candReject] at ha
        rw [ha] at hω
        exact absurd hω (by decide)
      have hle : (univ.filter fun i => child c i ω ≠ .good).card ≤ 2 := by
        by_contra hlt
        obtain ⟨S, hS, hSc⟩ :=
          exists_subset_card_eq (s := univ.filter fun i => child c i ω ≠ .good) (n := 3)
            (by omega)
        refine hno ⟨S, mem_powersetCard.mpr ⟨subset_univ S, hSc⟩, fun i hi => ?_⟩
        have hi' := (mem_filter.mp (hS hi)).2
        have key : ∀ o : Outcome, o ≠ .reject → o ≠ .good → o = .bad := by decide
        exact key _ (hrej c ω ha i) hi'
      rw [hgood c ω hn ha hle] at hω
      exact absurd hω (by decide)
    have hng : ∀ c, Witnessed path ρ (Rn c ∪ univ.biUnion (Rc c)) (fun ω => cand c ω ≠ .good)
        (δ + 15 * factoryBound 15 3 K ε₀ δ k) := by
      intro c
      have h1 := Witnessed.biUnion hρ univ fun i _ => (ih c i).2
      rw [sum_const, card_univ, hcard, nsmul_eq_mul] at h1
      push_cast at h1
      refine ((hnode c).or hρ h1).mono subset_rfl (fun ω hω => ?_) le_rfl
      by_cases hn : nodeFail c ω
      · exact Or.inl hn
      refine Or.inr (by_contra fun hall => hω (hgood c ω hn ?_ ?_))
      · push Not at hall
        exact hacc c ω hn fun i => hall i (mem_univ i)
      · push Not at hall
        simp [hall]
    exact slot_witnessed hρ disjCand hbad hng first

/-- The encoding of a one-qubit state in `surfaceCode m`. -/
noncomputable def encLogical (m : ℕ) (v : F2 → ℂ) : (SurfaceQubit m → F2) → ℂ :=
  v 0 • (surfaceLogicalBlock m).ket 0 + v 1 • (surfaceLogicalBlock m).ket 1

/-- The encoding commutes with scalars. -/
theorem encLogical_smul (m : ℕ) (κ : ℂ) (v : F2 → ℂ) :
    encLogical m (κ • v) = κ • encLogical m v := by
  simp [encLogical, smul_add, smul_smul]

/-- An encoded state is a code state. -/
theorem encLogical_mem (m : ℕ) (v : F2 → ℂ) :
    encLogical m v ∈ (surfaceCode m).toStabCode.codeSpace := by
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ ((surfaceLogicalBlock m).ket_mem_codeSpace 0))
    (Submodule.smul_mem _ _ ((surfaceLogicalBlock m).ket_mem_codeSpace 1))

/-- **A readout with delivery from a slot with a delivered state**: the delivered state is the
encoded state of the slot, the intended state is the encoded `|T⟩`, and `ReadOp.deliver` holds
because a good slot delivers a multiple of `|T⟩`. -/
noncomputable def ReadOp.ofMagicSlot {n d nT : ℕ} {slot : Fin nT → Ω → Outcome} (i j : Fin n)
    (ne : i ≠ j) (emb : SurfaceQubit (d - 1) ↪ Loc) (loc : Ω → Finset (SurfaceQubit (d - 1)))
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) (y : Ω → SurfaceQubit (d - 1) → F2) (k : Fin nT)
    (st : Ω → F2 → ℂ) (hk : ∀ ω, slot k ω = .good → ∃ κ : ℂ, st ω = κ • magicStateT) :
    ReadOp Ω Loc n d path slot :=
  ⟨i, j, ne, emb, loc, hloc, y, encLogical (d - 1) magicStateT, encLogical_mem _ _,
    fun ω => encLogical (d - 1) (st ω), k, fun ω hω => by
      obtain ⟨κ, hκ⟩ := hk ω hω
      exact ⟨κ, by rw [hκ, encLogical_smul]⟩⟩

/-- **The choice of the distance and of the factory level** (the arithmetic of
`surface_threshold`, which does not depend on the computation). Below the threshold there are
constants `a`, `b` such that for all `N` and `ε` a distance `d` and a level `r` with
`d, 3 ^ r ≤ a log (N / ε) + b` make the union bound of `cG N` gadgets of weight
`uniformBound c Δ p d` and `N` slots of level `r` at most `ε`. -/
theorem surface_threshold_numbers {Δ : ℕ} (hΔ : 1 ≤ Δ) {c cG cR ε₀ p : ℝ} (hc : 0 ≤ c)
    (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (hε₀ : 0 < ε₀) (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        cG * N * uniformBound c Δ p d +
          N * factoryBound 15 3 3 ε₀ (cR * uniformBound c Δ p d) r ≤ ε := by
  set ρ := 2 * Real.exp 1 * Δ * Real.sqrt p with hρdef
  have hΔ' : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
  have hρ0 : 0 < ρ := by have := Real.sqrt_pos.2 hp; positivity
  set s := Real.log ρ⁻¹ with hs
  have hs0 : 0 < s := Real.log_pos ((one_lt_inv₀ hρ0).mpr hr)
  set c' := c / (Real.exp 1 * Δ * (1 - ρ)) with hc'def
  have hc' : 0 ≤ c' := by
    have : 0 < 1 - ρ := by linarith
    positivity
  set M := 2 * (cG + 8 * cR) + 2800 * cR + 1 with hMdef
  have hM : 0 < M := by positivity
  set X := 48 * c' * M / s ^ 3 with hX
  set q := 4 * 14865 * ε₀ ^ 2 with hqdef
  have hq0 : 0 < q := by positivity
  set Lq := Real.log q⁻¹ with hLq
  have hLq0 : 0 < Lq := Real.log_pos ((one_lt_inv₀ hq0).mpr hq)
  have hlq : Real.log q = -Lq := by rw [hLq, Real.log_inv, neg_neg]
  refine ⟨max (2 / s) (6 / Lq),
    max (2 / s * |Real.log X| + 2) (6 * |Real.log (2 * ε₀)| / Lq + 9), ?_⟩
  intro N ε hN hε hε1
  set Y := (N : ℝ) / ε with hYdef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hY : 1 ≤ Y := by rw [hYdef, le_div_iff₀ hε]; linarith
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have ha1 : 2 / s ≤ max (2 / s) (6 / Lq) := le_max_left _ _
  have ha2 : 6 / Lq ≤ max (2 / s) (6 / Lq) := le_max_right _ _
  have hb1 : 2 / s * |Real.log X| + 2 ≤
      max (2 / s * |Real.log X| + 2) (6 * |Real.log (2 * ε₀)| / Lq + 9) := le_max_left _ _
  have hb2 : 6 * |Real.log (2 * ε₀)| / Lq + 9 ≤
      max (2 / s * |Real.log X| + 2) (6 * |Real.log (2 * ε₀)| / Lq + 9) := le_max_right _ _
  -- the distance
  set η := ε / (N * M) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨d, hd1, hdβ, hdlog⟩ := exists_distance_le_log hc' hρ0 hr hη
  have hXY : 48 * c' / (Real.log ρ⁻¹ ^ 3 * η) = X * Y := by
    rw [hX, hYdef, hηdef, ← hs]
    field_simp
  have hlogXY : Real.log (X * Y) ≤ |Real.log X| + Real.log Y := by
    rcases eq_or_ne X 0 with h0 | h0
    · rw [h0, zero_mul, Real.log_zero]
      positivity
    · rw [Real.log_mul h0 (by positivity)]
      linarith [le_abs_self (Real.log X)]
  set β := uniformBound c Δ p d with hβdef
  have hβeq : β = c' * (d : ℝ) ^ 3 * ρ ^ d := uniformBound_eq c hΔ d hr
  have hβ : β ≤ η := hβeq ▸ hdβ
  have hβ0 : 0 ≤ β := by rw [hβeq]; positivity
  -- the number of levels
  set x := ε / (2 * N * ε₀) with hxdef
  have hx : 0 < x := by positivity
  obtain ⟨j, hqj, hjlog⟩ := exists_pow_le_of_log hq0 hq hx
  obtain ⟨r, hr1, hr2⟩ := exists_three_pow j
  have hlogx : Real.log x / Real.log q ≤ (Real.log Y + |Real.log (2 * ε₀)|) / Lq := by
    have hxe : x = (2 * ε₀ * Y)⁻¹ := by
      rw [hxdef, hYdef]
      field_simp
    rw [hxe, Real.log_inv, Real.log_mul (by positivity) (by positivity), hlq, neg_div_neg_eq]
    apply div_le_div_of_nonneg_right _ hLq0.le
    linarith [le_abs_self (Real.log (2 * ε₀))]
  have hj : (j : ℝ) ≤ (Real.log Y + |Real.log (2 * ε₀)|) / Lq + 1 := by
    refine hjlog.trans ?_
    gcongr
    exact max_le (by positivity) hlogx
  refine ⟨d, r, hd1, ?_, ?_, ?_⟩
  · -- `d = O(log (N / ε))`
    rw [hXY] at hdlog
    refine hdlog.trans (max_le ?_ ?_)
    · have : 0 ≤ max (2 / s) (6 / Lq) * Real.log Y := by
        have := le_trans (by positivity : (0 : ℝ) ≤ 2 / s) ha1
        positivity
      linarith [hb1, (by positivity : (0 : ℝ) ≤ 2 / s * |Real.log X|)]
    · have h1 : 2 / s * Real.log (X * Y) ≤ 2 / s * (|Real.log X| + Real.log Y) := by
        gcongr
      have h2 : 2 / s * Real.log Y ≤ max (2 / s) (6 / Lq) * Real.log Y :=
        mul_le_mul_of_nonneg_right ha1 hlogY
      nlinarith
  · -- `3^r = O(log (N / ε))`
    have h3 : (3 : ℝ) ^ r ≤ 3 * (2 * j + 1) := by exact_mod_cast hr2
    have h4 : (3 : ℝ) * (2 * j + 1) ≤
        6 / Lq * Real.log Y + (6 * |Real.log (2 * ε₀)| / Lq + 9) := by
      have e : (6 : ℝ) * ((Real.log Y + |Real.log (2 * ε₀)|) / Lq + 1) + 3 =
          6 / Lq * Real.log Y + (6 * |Real.log (2 * ε₀)| / Lq + 9) := by
        ring
      have e2 : (3 : ℝ) * (2 * j + 1) = 6 * j + 3 := by ring
      linarith
    have h5 : 6 / Lq * Real.log Y ≤ max (2 / s) (6 / Lq) * Real.log Y :=
      mul_le_mul_of_nonneg_right ha2 hlogY
    linarith
  · -- the failure probability
    set δ := cR * β with hδdef
    have hδ0 : 0 ≤ δ := by positivity
    have hδs : δ ≤ 1 / 2800 := by
      have h1 : δ ≤ cR * η := mul_le_mul_of_nonneg_left hβ hcR
      have h2 : η ≤ 1 / M := by
        rw [hηdef, div_le_div_iff₀ (by positivity) hM, one_mul]
        exact mul_le_mul_of_nonneg_right (hε1.trans hN1) hM.le
      have h3 : cR * (1 / M) ≤ 1 / 2800 := by
        rw [mul_one_div, div_le_div_iff₀ hM (by norm_num)]
        linarith
      calc δ ≤ cR * η := h1
        _ ≤ cR * (1 / M) := mul_le_mul_of_nonneg_left h2 hcR
        _ ≤ 1 / 2800 := h3
    have hD4 : 3 * δ + 4 * δ ^ 3 ≤ 4 * δ := by
      have hsq : δ ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ hδ0 hδs 2
        norm_num at this ⊢
        linarith
      have e : δ ^ 3 = δ * δ ^ 2 := by ring
      rw [e]
      linarith [mul_le_mul_of_nonneg_left hsq hδ0]
    have hD : 32 * 14865 * (3 * δ + 4 * δ ^ 3) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ 3 * δ + 4 * δ ^ 3 := by positivity
      have : (3 * δ + 4 * δ ^ 3) ^ 2 ≤ (4 / 2800) ^ 2 := by
        apply pow_le_pow_left₀ h0
        linarith
      calc 32 * 14865 * (3 * δ + 4 * δ ^ 3) ^ 2 ≤ 32 * 14865 * (4 / 2800) ^ 2 := by gcongr
        _ ≤ 1 := by norm_num
    have hqJ : q ^ ((3 ^ r - 1) / 2) ≤ q ^ j :=
      pow_le_pow_of_le_one hq0.le hq.le (by omega)
    have hslotb : ε₀ * q ^ ((3 ^ r - 1) / 2) + 2 * (3 * δ + 4 * δ ^ 3) ≤
        ε / (2 * N) + 8 * δ := by
      have h1 : ε₀ * q ^ ((3 ^ r - 1) / 2) ≤ ε₀ * x :=
        mul_le_mul_of_nonneg_left (hqJ.trans hqj) hε₀.le
      have h2 : ε₀ * x = ε / (2 * N) := by rw [hxdef]; field_simp
      linarith
    have hfin : cG * N * β + N * (ε / (2 * N) + 8 * δ) ≤ ε := by
      have e1 : (N : ℝ) * (ε / (2 * N)) = ε / 2 := by field_simp
      have e2 : (cG + 8 * cR) * N * η ≤ ε / 2 := by
        rw [hηdef]
        have : (cG + 8 * cR) * N * (ε / (N * M)) = (cG + 8 * cR) / M * ε := by
          field_simp
        rw [this]
        have : (cG + 8 * cR) / M ≤ 1 / 2 := by
          rw [div_le_iff₀ hM]
          linarith
        calc (cG + 8 * cR) / M * ε ≤ 1 / 2 * ε := mul_le_mul_of_nonneg_right this hε.le
          _ = ε / 2 := by ring
      have e3 : (cG + 8 * cR) * N * β ≤ (cG + 8 * cR) * N * η :=
        mul_le_mul_of_nonneg_left hβ (by positivity)
      calc cG * N * β + N * (ε / (2 * N) + 8 * δ)
          = (cG + 8 * cR) * N * β + N * (ε / (2 * N)) := by rw [hδdef]; ring
        _ ≤ (cG + 8 * cR) * N * η + ε / 2 := by rw [e1]; linarith
        _ ≤ ε := by linarith
    have hfb := factoryBound_le hε₀.le hδ0 hD r
    have hu : N * factoryBound 15 3 3 ε₀ δ r ≤ N * (ε / (2 * N) + 8 * δ) :=
      mul_le_mul_of_nonneg_left (hfb.trans hslotb) hNpos.le
    linarith

open scoped Classical in
/-- **§17.3.5 with magic states that carry their delivered states.** The statement of
`universal_surgery_threshold_prepared` with every slot an `IsMagicSlot` of level `r`: no
hypothesis on the labels of a factory beyond its construction, and the delivery of every
readout built by `ReadOp.ofMagicSlot` is a theorem (`IsMagicSlot.deliver`). -/
theorem universal_surgery_threshold_magic {Δ : ℕ} (hΔ : 10 ≤ Δ) {c cG cR ε₀ p : ℝ}
    (hc : 36 ≤ c) (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (hε₀ : 0 < ε₀) (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
          (path : Ω → Finset Loc) (μ : Ω → ℝ),
          (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ (n nT : ℕ) (slotRegion : Fin nT → Finset Loc)
            (slot : Fin nT → Ω → Distillation.Outcome) (st : Fin nT → Ω → F2 → ℂ)
            (prog : List (SurgeryOpV Ω Loc n d path slot p (uniformBound (2 * c) Δ p d))),
          (prog.length : ℝ) ≤ cG * N → nT ≤ N →
          (∀ j, IsMagicSlot path (fun _ => p) 3 ε₀
            (cR * uniformBound (2 * c) Δ p d) r (slotRegion j) (slot j) (st j)) →
          ∑ ω with RunWrong ((prog.map SurgeryOpV.toPairStep).map PairStep.lift) ω,
            μ ω ≤ ε := by
  obtain ⟨a, b, h⟩ := surface_threshold_numbers (c := 2 * c) (cG := cG) (cR := cR) (ε₀ := ε₀)
    (by omega) (by linarith) hcG hcR hp hr hε₀ hq
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hda, hra, hb⟩ := h N ε hN hε hε1
  refine ⟨d, r, hd, hda, hra, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise n nT slotRegion slot st prog hG hT hslot
  have hβ0 : 0 ≤ uniformBound (2 * c) Δ p d := clusterBound_nonneg (by positivity) hr
  have hu0 : 0 ≤ factoryBound 15 3 3 ε₀ (cR * uniformBound (2 * c) Δ p d) r :=
    factoryBound_nonneg hε₀.le (by positivity) r
  have hW := register_prob_runWrong_le (fun _ => hp.le) hμ noise
    (prog.map SurgeryOpV.toPairStep) slotRegion slot
    (fun g hg ω hω => by
      obtain ⟨g', -, rfl⟩ := List.mem_map.mp hg
      exact g'.needs_of_good ω hω)
    (fun k => (prog.get (Fin.cast (List.length_map _) k)).region) 
    (fun k => by
      have := SurgeryOpV.witnessed hd hΔ hc hp.le hr (prog.get (Fin.cast (List.length_map _) k))
      simpa using this)
    (fun j => (hslot j).slotBound fun _ => hp.le)
  rw [List.length_map] at hW
  have hT' : (nT : ℝ) ≤ N := by exact_mod_cast hT
  have h1 := mul_le_mul_of_nonneg_right hG hβ0
  have h2 := mul_le_mul_of_nonneg_right hT' hu0
  linarith

end SurfaceComputation

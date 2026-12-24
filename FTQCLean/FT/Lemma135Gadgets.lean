/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.EncodedQuditCat

/-!
# Lemma 13.5: non-transversal gadgets and the derived correction

This file completes Gottesman's Lemma 13.5 in two directions left open by
`FTQCLean.FT.Lemma135General` and `FTQCLean.FT.EncodedQuditCat`.

## Non-transversal measurement gadgets ("one cat qudit per gate")

The proof of Lemma 13.5 ends: "To do the measurement, simply use a cat state with one qubit per
gate in the implementation of the Clifford `U` being measured, and perform the fault-tolerant
implementation of `U` with each gate being controlled by a different cat state qubit", and for
order `r`: "for a qudit in the `j`th block of `m` qudits in the cat state, perform a controlled
gate operation […] which activates the gate only if the cat state qudit is `≥ j`".

* `CtrlGadget.round`: the Kraus operator of such a round. Position `p` of the gadget carries the
  gate `g p`, activated when the cat value exceeds the threshold `θ p`
  (`CtrlGadget.act`). The location `p` (the controlled gate together with any fault on it and on
  cat qudit `p`) is described by its cat-basis matrix elements `Λ p x y`, data operators; a
  fault-free location has `Λ p x y = δ_{x y} g_p^{[y > θ p]}`. Cat qudit `p` interacts only with
  location `p`, so this is the exact Kraus operator of the circuit.
* `CtrlGadget.IsCtrlImpl`: the gadget implements `U` (all cat values `a` give `U^a`), and faults
  at a set `A` of locations, each acting within the span `locOps p` of the operators of its
  gate, give `F U^a` with `F` on at most `#A` sites. This is the fault-propagation property of a
  fault-tolerant gadget ("a single fault in the cat state preparation can only propagate errors
  into the data block via a single gate").
* `CtrlGadget.round_isQuditRound`: with a cat state passing the `s`-filter and faults at the
  locations `T`, the round is an `IsQuditRound` with `s + #T` faults. With
  `QCode.IdealDecoder.IsLogicalOrder.of_isFTGate` (no transversality),
  `CtrlGadget.rounds_isFTMeas` and `CtrlGadget.rounds_isFTPrep` give Lemma 13.5 for every such
  gadget.
* `Staircase.isCtrlImpl`: the hypotheses hold for the staircase of the book (copies of the
  one-qubit gates `W_i` of `U = ⨂ W_i`, copy `j` activated for cat values `> j`), for every `r`
  (`Staircase.exists_count`, `|ι| (r - 1)` cat qudits); `Staircase.rounds_isFTMeas`
  instantiates the measurement for every stabilizer code.

## The derived correction (`V ∈ C₃`, a stabilizer for `|ξ⟩`)

`QCode.IdealDecoder.measBlocks_correct_isFTPrep` assumed the logical correction `U_c` and the
spanning condition `hv`. Here they are derived as in the book: for `U_a = V P_a V†` with `P_a`
generating the stabilizer of a stabilizer state `|ξ⟩`, measure the `U_a` (order `2`), form the
syndrome `s` of the reported values, choose a Pauli `Q(s)` of syndrome `s`, and apply
`U(s) = V Q(s) V†`.

* `Lemma135Derived.conjOps_mul_self`: `U_a² = 1` (so `r = 2` suffices).
* `Lemma135Derived.blockProjQ_mulVec_eigen`: the measured state is a joint eigenvector of the
  `U_a` with the reported signs.
* `Lemma135Derived.correction_mulVec`: `V Q V† Π̄ y ∈ ℂ V|ξ⟩` (this is the former `hv`).
* `Lemma135Derived.measBlocksQ_derived_isFTPrep`: **Lemma 13.5, deterministic, with derived
  correction**: no `U_c`, no `hv`; the measured operators only need fault-tolerant gate gadgets
  (any `IsLogicalOrder`, for example non-transversal ones through `of_isFTGate`).
* `Lemma135Derived.lemma135_deterministic`: the full statement. For `V ∈ C₃`, a basis `P_a` of
  the stabilizer of `|ξ⟩` and a code with fault-tolerant gadgets for every Clifford gate, there is
  a Pauli `Q` of the observed syndrome, `V Q V†` is Clifford, and the gadget with its correction
  prepares `V |ξ⟩` fault-tolerantly.
* `SteaneDerived.tPlus_derived_isFTPrep`: the deterministic Steane `T|+⟩` of
  `SteaneMagicDet.tPlus_isFTPrep`, now with `V = T̄`, `P = X̄`, `ξ = |+⟩` and the correction
  derived (`Q = Z` for the outcome `1`).

## Restrictions

* `IsCtrlImpl` is a hypothesis on the gadget; it is verified here for the staircase of one-qubit
  gates (transversal in support, any number of gates per qubit). A gadget with multi-qubit gates
  inside one block does not satisfy it with weight `#A`; Gottesman's gadgets with ancilla blocks
  and the conversion of measurements and classical processing to unitary gates (Section 15.3)
  are not formalized.
* Qudit cat states are assumed to pass the filter of the qudit cat code; the verification
  circuits are in `FTQCLean.FT.VerifiedCatChain` (`r = 2`) and
  `FTQCLean.FT.Lemma135.QuditVerifiedCat`.

## References

* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Lemma 13.5 and its proof,
  Proposition 13.4, Proposition 3.16, Definitions 10.10–10.15, Section 13.3.
-/

open Finset Matrix
open CliffordMeasurement (ω eigProj zpowMod zpowMod_add zpowMod_zero eigProj_two_conj ω_two_one)
open PauliFrame.CatMeasCircuit (repProd)
open VerifiedCatChain (descProd)

/-! ### Qubit cat rounds are qudit rounds for `r = 2` -/

namespace QCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- **A qubit round is a qudit round for `r = 2`**: `F₀ + F₁ U = ∑_{b ∈ ℤ/2} F_b U^b` and
`(-1)^o = ω^{-o}`. -/
theorem IsCliffRound.isQuditRound {U K : Matrix (∀ i, X i) (∀ i, X i) ℂ} {s : ℕ} {o : F2}
    (h : IsCliffRound U s o K) : IsQuditRound (r := 2) U s o K := by
  obtain ⟨F₀, hF₀, F₁, hF₁, rfl, h0⟩ := h
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  refine ⟨fun b => if b = 0 then F₀ else F₁, fun b => by dsimp only; split_ifs <;> assumption, ?_,
    fun hs b => ?_⟩
  · rw [huniv, Finset.sum_pair (by decide)]
    simp [zpowMod, show (1 : ZMod 2).val = 1 from rfl]
  · rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · simp
    · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, mul_one, h0 hs]
      rcases F2.eq_zero_or_eq_one o with rfl | rfl
      · simp
      · rw [show -(1 : ZMod 2) = 1 from rfl, ω_two_one, PauliFrame.ECCircuit.sgn_one]

end QCode

namespace CliffordCat

open QCode

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The readout amplitudes `⟨μ|H|c⟩` of a cat qubit are those of a cat qudit for `r = 2`. -/
theorem hAmp_eq_qAmp (μ c : F2) : hAmp μ c = QuditCat.qAmp (r := 2) μ c := by
  rw [hAmp, QuditCat.qAmp]
  rcases F2.eq_zero_or_eq_one μ with rfl | rfl <;> rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · simp
  · simp
  · simp
  · rw [show -((1 : F2) * 1) = 1 from rfl, ω_two_one, mul_one, PauliFrame.ECCircuit.sgn_one]
    simp

/-- **A qubit cat round is the qudit cat round for `r = 2`.** -/
theorem round_eq_quditRound (W : ι → Matrix F2 F2 ℂ) (γ : (ι → F2) → ℂ)
    (G : ι → Matrix (F2 × F2) (F2 × F2) ℂ) (M : ι → Matrix F2 F2 ℂ) (m : ι → F2) :
    round W γ G M m = QuditCat.round (r := 2) W γ G M m := by
  have h1 : ∀ μ : F2, catOut μ = QuditCat.catOut (r := 2) μ := fun μ => by
    ext y p
    simp only [catOut, QuditCat.catOut, Matrix.of_apply, hAmp_eq_qAmp]
  have h2 : ∀ w : Matrix F2 F2 ℂ, ctrlW w = QuditCat.ctrlW 2 w := fun w => by
    ext p q
    simp only [ctrlW, QuditCat.ctrlW, Matrix.of_apply]
    split_ifs with h
    · rw [h]
      rcases F2.eq_zero_or_eq_one q.2 with h' | h' <;> rw [h']
      · simp [wpow]
      · simp [wpow, zpowMod, show (1 : ZMod 2).val = 1 from rfl]
    · rfl
  simp only [round, QuditCat.round, h1, h2]
  rfl

/-- The code of the qubit cat state is that of the qudit cat state for `r = 2`. -/
theorem catCode_eq : catCode ι = QuditCat.catCode 2 ι := by
  rw [catCode, QuditCat.catCode, QuditCat.catVec, F2.sum_univ]
  rfl

/-- **One round with a qubit cat state passing the `s`-filter of the cat code**, for invertible
factors `W i` of any order: with gate faults on the sites `T` and readout faults on the sites
`T'` it is a round of the measurement of `⨂ W i` with `s + #T + #T'` faults reporting `∑ m`. -/
theorem round_isQuditRound {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, IsUnit (W i)) (m : ι → F2)
    {s : ℕ} {γ : (ι → F2) → ℂ} (hγ : γ ∈ filterSpace (X := fun _ : ι => F2) (catCode ι) s)
    {T : Finset ι} {G : ι → Matrix (F2 × F2) (F2 × F2) ℂ} (hG : ∀ i ∉ T, G i = 1)
    {T' : Finset ι} {M : ι → Matrix F2 F2 ℂ} (hM : ∀ i ∉ T', M i = 1) :
    IsQuditRound (r := 2) (Matrix.piKron W) (s + T.card + T'.card) (∑ i, m i)
      (round W γ G M m) := by
  rw [round_eq_quditRound]
  rw [catCode_eq] at hγ
  exact QuditCat.round_isQuditRound hW m hγ hG hM

end CliffordCat

/-! ### Controlled gadgets with one cat qudit per gate -/

namespace CtrlGadget

open QCode

/-- **Expanding a product of sums** in a (noncommutative) semiring: the ordered product of
`∑_y f p y` is the sum over all choices `c` of the ordered products of `f p (c p)`. -/
theorem prod_ofFn_sum {R Y : Type*} [Semiring R] [Fintype Y] :
    ∀ {n : ℕ} (f : Fin n → Y → R),
      (List.ofFn fun p => ∑ y, f p y).prod = ∑ c : Fin n → Y, (List.ofFn fun p => f p (c p)).prod
  | 0, f => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_sum (fun p => f p.succ), Finset.sum_mul_sum,
      ← (Fin.consEquiv fun _ => Y).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => ?_
    simp [Fin.consEquiv, List.ofFn_succ]

/-- Scalars come out of an ordered product of matrices. -/
theorem prod_ofFn_smul {m : Type*} [Fintype m] [DecidableEq m] :
    ∀ {n : ℕ} (c : Fin n → ℂ) (R : Fin n → Matrix m m ℂ),
      (List.ofFn fun p => c p • R p).prod = (∏ p, c p) • (List.ofFn R).prod
  | 0, c, R => by simp
  | n + 1, c, R => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_smul (fun p => c p.succ), Fin.prod_univ_succ,
      List.ofFn_succ, List.prod_cons, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {r : ℕ} [NeZero r] {n : ℕ}

/-- **The gate of position `p` at the cat value `a`**: `g p` if `a > θ p`, the identity
otherwise (the book's staircase activation "only if the cat state qudit is `≥ j`"). -/
def act (g : Fin n → Matrix (∀ i, X i) (∀ i, X i) ℂ) (θ : Fin n → ℕ) (p : Fin n) (a : ZMod r) :
    Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  if θ p < a.val then g p else 1

/-- **A controlled implementation of `U` with one cat qudit per gate.** The gates `g p` with
thresholds `θ p` give `U^a` when every cat qudit carries `a`; `locOps p` is a space of operators
of location `p` (containing its gate and the identity). Faults at a set `A` of locations
(arbitrary operators of `locOps p` instead of the gates) give `F U^a` with `F` an error on at
most `#A` sites. -/
structure IsCtrlImpl (U : Matrix (∀ i, X i) (∀ i, X i) ℂ)
    (g : Fin n → Matrix (∀ i, X i) (∀ i, X i) ℂ) (θ : Fin n → ℕ)
    (locOps : Fin n → Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ)) : Prop where
  prod_act : ∀ a : ZMod r, (List.ofFn fun p => act g θ p a).prod = zpowMod U a
  act_mem : ∀ p (a : ZMod r), act g θ p a ∈ locOps p
  faultProp : ∀ (A : Finset (Fin n)) (a : ZMod r) (R : Fin n → Matrix (∀ i, X i) (∀ i, X i) ℂ),
    (∀ p ∉ A, R p = act g θ p a) → (∀ p ∈ A, R p ∈ locOps p) →
      ∃ F ∈ siteErrors X A.card, (List.ofFn R).prod = F * zpowMod U a

/-- **The Kraus operator of one round of the controlled-gadget measurement**, for the cat
state `γ` (on `n` qudits, one per location) and the readout record `m` (after the inverse
Fourier transforms). Location `p` is described by its cat-basis matrix elements `Λ p x y`
(data operators): cat qudit `p` interacts only with location `p`, so the round is
`∑_c γ(c) ∏_p (∑_x ⟨m_p|F†|x⟩ Λ p x (c p))`. -/
noncomputable def round (Λ : Fin n → ZMod r → ZMod r → Matrix (∀ i, X i) (∀ i, X i) ℂ)
    (γ : (Fin n → ZMod r) → ℂ) (m : Fin n → ZMod r) : Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  ∑ c, γ c • (List.ofFn fun p => ∑ x, QuditCat.qAmp (m p) x • Λ p x (c p)).prod

/-- The round as a linear function of the cat state. -/
noncomputable def roundLin (Λ : Fin n → ZMod r → ZMod r → Matrix (∀ i, X i) (∀ i, X i) ℂ)
    (m : Fin n → ZMod r) : ((Fin n → ZMod r) → ℂ) →ₗ[ℂ] Matrix (∀ i, X i) (∀ i, X i) ℂ where
  toFun γ := round Λ γ m
  map_add' γ γ' := by simp only [round, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c γ := by simp only [round, Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum,
    RingHom.id_apply]

/-- A fault-free location: `Λ p x y = δ_{x y} g_p^{[y > θ p]}`. -/
def IsClean (g : Fin n → Matrix (∀ i, X i) (∀ i, X i) ℂ) (θ : Fin n → ℕ) (p : Fin n)
    (Λp : ZMod r → ZMod r → Matrix (∀ i, X i) (∀ i, X i) ℂ) : Prop :=
  ∀ x y, Λp x y = if x = y then act g θ p y else 0

omit [DecidableEq ι] [∀ i, Fintype (X i)] in
theorem IsClean.readout {g : Fin n → Matrix (∀ i, X i) (∀ i, X i) ℂ} {θ : Fin n → ℕ} {p : Fin n}
    {Λp : ZMod r → ZMod r → Matrix (∀ i, X i) (∀ i, X i) ℂ} (h : IsClean g θ p Λp) (μ y : ZMod r) :
    ∑ x, QuditCat.qAmp μ x • Λp x y = QuditCat.qAmp μ y • act g θ p y := by
  have h' : ∀ x, Λp x y = if x = y then act g θ p y else 0 := fun x => h x y
  simp only [h', smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **One round of a controlled gadget with a cat state having errors on the cat qudits `S`**
(a product operator `⨂ N p`, `N p = 1` off `S`, applied to the qudit cat state) and faults at the
locations `T` is a round of the measurement of `U` with `#S + #T` faults reporting `∑ m`. -/
theorem round_piKron_catVec {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {g : Fin n → Matrix (∀ i, X i) (∀ i, X i) ℂ} {θ : Fin n → ℕ}
    {locOps : Fin n → Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ)}
    (hI : IsCtrlImpl (r := r) U g θ locOps) (m : Fin n → ZMod r) {S : Finset (Fin n)}
    (N : Fin n → Matrix (ZMod r) (ZMod r) ℂ) (hN : ∀ p ∉ S, N p = 1) {T : Finset (Fin n)}
    {Λ : Fin n → ZMod r → ZMod r → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hΛ : ∀ p ∉ T, IsClean g θ p (Λ p)) (hΛT : ∀ p ∈ T, ∀ x y, Λ p x y ∈ locOps p) :
    IsQuditRound U (S.card + T.card) (∑ p, m p)
      (round Λ (Matrix.piKron N *ᵥ QuditCat.catVec r (Fin n)) m) := by
  set A := S ∪ T
  obtain ⟨L, hL⟩ : ∃ L : Fin n → ZMod r → Matrix (∀ i, X i) (∀ i, X i) ℂ,
      L = fun p y => ∑ x, QuditCat.qAmp (m p) x • Λ p x y := ⟨_, rfl⟩
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ZMod r → Fin n → Matrix (∀ i, X i) (∀ i, X i) ℂ,
      Rr = fun a p => ∑ y, N p y a • L p y := ⟨_, rfl⟩
  -- the cat state, branch by branch
  have hγ : ∀ c, (Matrix.piKron N *ᵥ QuditCat.catVec r (Fin n)) c = ∑ a, ∏ p, N p (c p) a := by
    intro c
    rw [QuditCat.catVec_eq_sum_blockVec, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [piKron_mulVec_blockVec, blockVec_apply]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hround : round Λ (Matrix.piKron N *ᵥ QuditCat.catVec r (Fin n)) m =
      ∑ a, (List.ofFn fun p => Rr a p).prod := by
    simp only [round, hγ, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hRr]
    dsimp only
    rw [prod_ofFn_sum (fun p y => N p y a • L p y)]
    simp only [prod_ofFn_smul, hL]
  -- the clean locations
  have hLclean : ∀ p ∉ T, ∀ y, L p y = QuditCat.qAmp (m p) y • act g θ p y :=
    fun p hp y => by rw [hL]; exact (hΛ p hp).readout (m p) y
  have hRoff : ∀ a, ∀ p ∉ A, Rr a p = QuditCat.qAmp (m p) a • act g θ p a := by
    intro a p hp
    have hpS : p ∉ S := fun h => hp (Finset.mem_union_left _ h)
    have hpT : p ∉ T := fun h => hp (Finset.mem_union_right _ h)
    rw [hRr]
    simp only [hN p hpS, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hLclean p hpT]
  have hLmem : ∀ p ∈ A, ∀ y, L p y ∈ locOps p := by
    intro p _ y
    by_cases hpT : p ∈ T
    · rw [hL]
      exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (hΛT p hpT x y)
    · rw [hLclean p hpT]
      exact Submodule.smul_mem _ _ (hI.act_mem p y)
  have hRon : ∀ a, ∀ p ∈ A, Rr a p ∈ locOps p :=
    fun a p hp => by
      rw [hRr]
      exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (hLmem p hp y)
  -- separate the scalars of the clean locations
  set R : ZMod r → Fin n → Matrix (∀ i, X i) (∀ i, X i) ℂ :=
    fun a p => if p ∈ A then Rr a p else act g θ p a
  set cc : ZMod r → Fin n → ℂ := fun a p => if p ∈ A then 1 else QuditCat.qAmp (m p) a
  have hsplit : ∀ a, (List.ofFn fun p => Rr a p).prod = (∏ p, cc a p) • (List.ofFn (R a)).prod := by
    intro a
    rw [← prod_ofFn_smul]
    congr 1
    refine List.ofFn_inj.2 (funext fun p => ?_)
    simp only [cc, R]
    split_ifs with hp
    · rw [one_smul]
    · exact hRoff a p hp
  have hcard : A.card ≤ S.card + T.card := Finset.card_union_le _ _
  by_cases h0 : S.card + T.card = 0
  · -- no fault: every location is clean and every cat qudit is undisturbed
    have hA : A = ∅ := by rw [← Finset.card_eq_zero]; omega
    have hR : ∀ a, R a = fun p => act g θ p a := fun a => funext fun p => by simp [R, hA]
    have hcc : ∀ a, ∏ p, cc a p = ∏ p, QuditCat.qAmp (m p) a :=
      fun a => Finset.prod_congr rfl fun p _ => by simp [cc, hA]
    refine ⟨fun a => (∏ p, QuditCat.qAmp (m p) a) • 1,
      fun a => Submodule.smul_mem _ _ (siteErrors_mono (Nat.zero_le _) (one_mem_siteErrors 0)),
      ?_, fun _ a => ?_⟩
    · rw [hround]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hsplit, hR, hI.prod_act, hcc, Matrix.smul_mul, Matrix.one_mul]
    · change (∏ p, QuditCat.qAmp (m p) a) • (1 : Matrix (∀ i, X i) (∀ i, X i) ℂ) =
        ω (-((∑ p, m p) * a)) • ((∏ p, QuditCat.qAmp (m p) 0) • 1)
      rw [smul_smul]
      congr 1
      simp only [QuditCat.qAmp, mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one,
        Finset.prod_mul_distrib, ← CliffordMeasurement.addChar_sum, Finset.sum_mul,
        Finset.sum_neg_distrib]
      ring
  · choose F hF hFR using fun a : ZMod r => hI.faultProp A a (R a)
      (fun p hp => by simp [R, hp]) (fun p hp => by simpa [R, hp] using hRon a p hp)
    refine ⟨fun a => (∏ p, cc a p) • F a,
      fun a => Submodule.smul_mem _ _ (siteErrors_mono hcard (hF a)), ?_, fun hs => absurd hs ?_⟩
    · rw [hround]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hsplit, hFR, Matrix.smul_mul]
    · omega

/-- **One round of a controlled gadget with a cat state passing the `s`-filter of the qudit cat
code** (for example a verified cat with `s` faults) and faults at the locations `T` is a round
of the measurement of `U` with `s + #T` faults reporting `∑ m`. -/
theorem round_isQuditRound {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {g : Fin n → Matrix (∀ i, X i) (∀ i, X i) ℂ} {θ : Fin n → ℕ}
    {locOps : Fin n → Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ)}
    (hI : IsCtrlImpl (r := r) U g θ locOps) (m : Fin n → ZMod r) {s : ℕ}
    {γ : (Fin n → ZMod r) → ℂ}
    (hγ : γ ∈ filterSpace (X := fun _ : Fin n => ZMod r) (QuditCat.catCode r (Fin n)) s)
    {T : Finset (Fin n)} {Λ : Fin n → ZMod r → ZMod r → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hΛ : ∀ p ∉ T, IsClean g θ p (Λ p)) (hΛT : ∀ p ∈ T, ∀ x y, Λ p x y ∈ locOps p) :
    IsQuditRound U (s + T.card) (∑ p, m p) (round Λ γ m) := by
  set P := (quditRoundSpace U (s + T.card) (∑ p, m p)).comap (roundLin Λ m)
  let ev : Matrix (Fin n → ZMod r) (Fin n → ZMod r) ℂ →ₗ[ℂ] ((Fin n → ZMod r) → ℂ) :=
    { toFun := fun E => E *ᵥ QuditCat.catVec r (Fin n)
      map_add' := fun E E' => Matrix.add_mulVec E E' _
      map_smul' := fun c E => Matrix.smul_mulVec c E _ }
  have hgen : siteErrors (fun _ : Fin n => ZMod r) s ≤ P.comap ev := by
    refine iSup_le fun S => ?_
    rw [supportedOperators_eq_span_piKron, Submodule.span_le]
    rintro _ ⟨B, rfl⟩
    exact (round_piKron_catVec hI m (S := S.val) (fun p => if p ∈ S.val then B p else 1)
      (fun p hp => by simp [hp]) hΛ hΛT).mono (by have := S.property; omega)
  have hle : filterSpace (X := fun _ : Fin n => ZMod r) (QuditCat.catCode r (Fin n)) s ≤ P := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨E, hE, ψ, hψ, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hψ
    rw [Matrix.mulVec_smul]
    exact P.smul_mem a (hgen hE)
  exact hle hγ

/-! #### Lemma 13.5 for controlled gadgets -/

variable {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]
  {D : IdealDecoder C t L}

/-- **Lemma 13.5 (measurement form) with a non-transversal gadget.** Let `U` implement the
logical `Ū` of order `r` (`IsLogicalOrder`, for example a fault-free fault-tolerant gate gadget
through `IsLogicalOrder.of_isFTGate`) by a controlled gadget with one cat qudit per gate
(`IsCtrlImpl`). Run `2 t + 1` rounds (round `i`: a cat state passing the `sc i`-filter, faults at
the locations `T i`, readout record `m i`) interleaved with `2 t` EC branches. Every Kraus
operator satisfies the MCP for the spectral projector of `Ū` for the reported value. -/
theorem rounds_isFTMeas [Nonempty L] {U : Matrix (∀ i, X i) (∀ i, X i) ℂ} {Ubar : Matrix L L ℂ}
    (hU : D.IsLogicalOrder r U Ubar) {g : Fin n → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {θ : Fin n → ℕ} {locOps : Fin n → Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ)}
    (hI : IsCtrlImpl (r := r) U g θ locOps) {γ : ℕ → (Fin n → ZMod r) → ℂ} {sc : ℕ → ℕ}
    (hγ : ∀ i, γ i ∈ filterSpace (X := fun _ : Fin n => ZMod r) (QuditCat.catCode r (Fin n))
      (sc i))
    {T : ℕ → Finset (Fin n)} {Λ : ℕ → Fin n → ZMod r → ZMod r → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hΛ : ∀ i, ∀ p ∉ T i, IsClean g θ p (Λ i p)) (hΛT : ∀ i, ∀ p ∈ T i, ∀ x y, Λ i p x y ∈ locOps p)
    (m : ℕ → Fin n → ZMod r) {B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j)) :
    D.IsFTMeas (eigProj Ubar (qmaj t fun i => ∑ p, m i p))
      (repProd (fun i => round (Λ i) (γ i) (m i)) B (2 * t))
      (∑ i ∈ range (2 * t + 1), (sc i + (T i).card) + ∑ j ∈ range (2 * t), sB j) :=
  hU.repProdQ_isFTMeas (fun i _ => round_isQuditRound hI (m i) (hγ i) (hΛ i) (hΛT i)) hB

/-- **Lemma 13.5 (post-selected preparation) with a non-transversal gadget.** -/
theorem rounds_isFTPrep [Nonempty L] {U : Matrix (∀ i, X i) (∀ i, X i) ℂ} {Ubar : Matrix L L ℂ}
    (hU : D.IsLogicalOrder r U Ubar) {g : Fin n → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {θ : Fin n → ℕ} {locOps : Fin n → Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ)}
    (hI : IsCtrlImpl (r := r) U g θ locOps) {γ : ℕ → (Fin n → ZMod r) → ℂ} {sc : ℕ → ℕ}
    (hγ : ∀ i, γ i ∈ filterSpace (X := fun _ : Fin n => ZMod r) (QuditCat.catCode r (Fin n))
      (sc i))
    {T : ℕ → Finset (Fin n)} {Λ : ℕ → Fin n → ZMod r → ZMod r → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hΛ : ∀ i, ∀ p ∉ T i, IsClean g θ p (Λ i p)) (hΛT : ∀ i, ∀ p ∈ T i, ∀ x y, Λ i p x y ∈ locOps p)
    (m : ℕ → Fin n → ZMod r) {B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j)) {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ} {f₀ : ℕ}
    (hB₀ : D.IsFTEC B₀ f₀) {v : L → ℂ}
    (hv : ∀ y, ∃ a : ℂ, eigProj Ubar (qmaj t fun i => ∑ p, m i p) *ᵥ y = a • v)
    (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v (repProd (fun i => round (Λ i) (γ i) (m i)) B (2 * t) *ᵥ (B₀ *ᵥ ψ))
      (f₀ + (∑ i ∈ range (2 * t + 1), (sc i + (T i).card) + ∑ j ∈ range (2 * t), sB j)) :=
  hU.repProdQ_isFTPrep (fun i _ => round_isQuditRound hI (m i) (hγ i) (hΛ i) (hΛT i)) hB hB₀ hv ψ

end CtrlGadget

/-! ### The staircase of one-qubit gates (the book's construction for order `r`) -/

namespace Staircase

open QCode CtrlGadget

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The one-qubit operator `B` on the qubit `i` of the block. -/
def embed (i : ι) (B : Matrix F2 F2 ℂ) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.piKron fun j => if j = i then B else 1

theorem embed_apply (i : ι) (B : Matrix F2 F2 ℂ) (x y : ι → F2) :
    embed i B x y = B (x i) (y i) * ∏ j ∈ ({i}ᶜ : Finset ι), (1 : Matrix F2 F2 ℂ) (x j) (y j) := by
  rw [embed, Matrix.piKron_apply, Fintype.prod_eq_mul_prod_compl i]
  simp only [↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_compl, Finset.mem_singleton] at hj
  simp only [hj, ↓reduceIte]

theorem embed_one (i : ι) : embed i 1 = 1 := by
  simp only [embed, ite_self]
  exact Matrix.piKron_one

/-- `embed i` as a linear map. -/
noncomputable def embedLin (i : ι) : Matrix F2 F2 ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ where
  toFun := embed i
  map_add' B B' := by
    ext x y
    rw [Matrix.add_apply, embed_apply, embed_apply, embed_apply, Matrix.add_apply, add_mul]
  map_smul' c B := by
    ext x y
    rw [Matrix.smul_apply, embed_apply, embed_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      RingHom.id_apply, mul_assoc]

/-- **An ordered product of one-qubit operators is the product operator of the ordered products
on each qubit.** -/
theorem prod_ofFn_embed : ∀ {n : ℕ} (site : Fin n → ι) (B : Fin n → Matrix F2 F2 ℂ),
    (List.ofFn fun p => embed (site p) (B p)).prod =
      Matrix.piKron fun i => (List.ofFn fun p => if i = site p then B p else 1).prod
  | 0, site, B => by simp only [List.ofFn_zero, List.prod_nil]; exact Matrix.piKron_one.symm
  | n + 1, site, B => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_embed (fun p => site p.succ) (fun p => B p.succ),
      embed, Matrix.piKron_mul]
    congr 1
    funext i
    rw [List.ofFn_succ, List.prod_cons]

/-- An ordered product of `w`'s and identities is `w` to the number of `w`'s. -/
theorem prod_ofFn_ite {M : Type*} [Monoid M] (w : M) :
    ∀ {n : ℕ} (P : Fin n → Prop) [DecidablePred P],
      (List.ofFn fun p => if P p then w else 1).prod = w ^ (univ.filter P).card
  | 0, P, _ => by simp
  | n + 1, P, _ => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_ite w (fun p => P p.succ),
      Fin.card_filter_univ_succ]
    split_ifs <;> simp [pow_succ']

variable {r : ℕ} [NeZero r] {n : ℕ}

/-- The one-qubit factor of position `p` at the cat value `a`. -/
def actOne (W : ι → Matrix F2 F2 ℂ) (site : Fin n → ι) (θ : Fin n → ℕ) (p : Fin n) (a : ZMod r) :
    Matrix F2 F2 ℂ :=
  if θ p < a.val then W (site p) else 1

omit [NeZero r] in
theorem act_eq (W : ι → Matrix F2 F2 ℂ) (site : Fin n → ι) (θ : Fin n → ℕ) (p : Fin n)
    (a : ZMod r) :
    act (fun p => embed (site p) (W (site p))) θ p a = embed (site p) (actOne W site θ p a) := by
  unfold act actOne
  split_ifs
  · rfl
  · exact (embed_one _).symm

omit [Fintype ι] [NeZero r] in
/-- On a qubit with no faulty position the staircase applies `W_i^a`. -/
theorem prod_site {W : ι → Matrix F2 F2 ℂ} {site : Fin n → ι} {θ : Fin n → ℕ}
    (hcount : ∀ i (a : ZMod r), (univ.filter fun p => i = site p ∧ θ p < a.val).card = a.val)
    (i : ι) (a : ZMod r) :
    (List.ofFn fun p => if i = site p then actOne W site θ p a else 1).prod = W i ^ a.val := by
  have h : (fun p => if i = site p then actOne W site θ p a else 1) =
      fun p => if (i = site p ∧ θ p < a.val) then W i else 1 := by
    funext p
    unfold actOne
    by_cases h1 : i = site p
    · subst h1
      by_cases h2 : θ p < a.val <;> simp [h2]
    · simp [h1]
  rw [h, prod_ofFn_ite, hcount]

omit [NeZero r] in
/-- **The staircase is a controlled implementation of `⨂ W_i`.** Position `p` carries the
one-qubit gate `W_{site p}` with threshold `θ p`; on every qubit exactly `a` positions are
active at the cat value `a` (`hcount`). Faults at a set `A` of positions give an error on the
qubits `site '' A`. -/
theorem isCtrlImpl {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, IsUnit (W i)) (site : Fin n → ι)
    (θ : Fin n → ℕ)
    (hcount : ∀ i (a : ZMod r), (univ.filter fun p => i = site p ∧ θ p < a.val).card = a.val) :
    IsCtrlImpl (r := r) (Matrix.piKron W) (fun p => embed (site p) (W (site p))) θ
      (fun p => LinearMap.range (embedLin (site p))) where
  prod_act a := by
    simp only [act_eq, prod_ofFn_embed, prod_site hcount]
    rw [zpowMod, ← CliffordMeasurement.piKron_pow]
  act_mem p a := by
    rw [act_eq]
    exact ⟨_, rfl⟩
  faultProp A a R hoff hon := by
    choose Bc hBc using fun p (hp : p ∈ A) => hon p hp
    set B : Fin n → Matrix F2 F2 ℂ := fun p => if h : p ∈ A then Bc p h else actOne W site θ p a
    have hR : R = fun p => embed (site p) (B p) := by
      funext p
      by_cases hp : p ∈ A
      · simp only [B, hp, ↓reduceDIte]
        exact (hBc p hp).symm
      · simp only [B, hp, ↓reduceDIte, hoff p hp, act_eq]
    set P : ι → Matrix F2 F2 ℂ :=
      fun i => (List.ofFn fun p => if i = site p then B p else 1).prod
    have hP : ∀ i ∉ A.image site, P i = W i ^ a.val := by
      intro i hi
      rw [← prod_site (W := W) hcount i a]
      change (List.ofFn fun p => if i = site p then B p else 1).prod = _
      congr 1
      refine List.ofFn_inj.2 (funext fun p => ?_)
      by_cases h1 : i = site p
      · have hp : p ∉ A := fun hp => hi (Finset.mem_image.2 ⟨p, hp, h1.symm⟩)
        simp only [h1, ↓reduceIte, B, hp, ↓reduceDIte]
      · simp only [h1, ↓reduceIte]
    refine ⟨Matrix.piKron fun i => if i ∈ A.image site then P i * (zpowMod (W i) a)⁻¹ else 1,
      (Matrix.isSupportedOn_piKron_ite _ _).mem_siteErrors Finset.card_image_le, ?_⟩
    rw [hR, prod_ofFn_embed, zpowMod, ← CliffordMeasurement.piKron_pow, Matrix.piKron_mul]
    congr 1
    funext i
    split_ifs with hi
    · rw [Matrix.mul_assoc, ← zpowMod, QuditCat.inv_zpowMod_mul (hW i), Matrix.mul_one]
    · rw [Matrix.one_mul]
      exact hP i hi

/-- **The staircase exists for every `r`**: `n = |ι| (r - 1)` positions, position
`(i, j)` on qubit `i` with threshold `j < r - 1` (the book's `r m`-qudit cat state, with the
always-inactive last copy dropped). -/
theorem exists_count (ι : Type) [Finite ι] [DecidableEq ι] (r : ℕ) [NeZero r] :
    ∃ (n : ℕ) (site : Fin n → ι) (θ : Fin n → ℕ),
      ∀ i (a : ZMod r), (univ.filter fun p => i = site p ∧ θ p < a.val).card = a.val := by
  have := Fintype.ofFinite ι
  set e := (Fintype.equivFin (ι × Fin (r - 1))).symm
  refine ⟨_, fun p => (e p).1, fun p => (e p).2.val, fun i a => ?_⟩
  rw [← Fintype.card_subtype, Fintype.card_congr (e.subtypeEquiv
    (q := fun q : ι × Fin (r - 1) => i = q.1 ∧ q.2.val < a.val) fun p => Iff.rfl),
    Fintype.card_subtype]
  have hfilt : (univ.filter fun q : ι × Fin (r - 1) => i = q.1 ∧ q.2.val < a.val) =
      {i} ×ˢ (univ.filter fun j : Fin (r - 1) => j.val < a.val) := by
    ext ⟨i', j⟩
    simp [eq_comm, and_comm]
  have ha : a.val ≤ r - 1 := by have := ZMod.val_lt a; omega
  rw [hfilt, Finset.card_product, Finset.card_singleton, one_mul, Fin.card_filter_val_lt,
    min_eq_right ha]

section Stabilizer

variable {lam κ : Type} [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ]

/-- **Lemma 13.5 with the staircase gadget, for every stabilizer code**: a transversal
`⨂ W_i` (`W_i` invertible) implementing `Ū` with `Ū^r = 1` is measured with one cat
qudit per gate of the staircase (arbitrary faults at the locations `T i`, cat states passing the
`sc i`-filter), with `2 t + 1` rounds and `2 t` EC branches; the result satisfies the MCP. -/
theorem rounds_isFTMeas {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1)) {W : ι → Matrix F2 F2 ℂ}
    (hW : ∀ i, IsUnit (W i)) {Ubar : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * Ubar) (hr : Ubar ^ r = 1)
    (site : Fin n → ι)
    (θ : Fin n → ℕ)
    (hcount : ∀ i (a : ZMod r), (univ.filter fun p => i = site p ∧ θ p < a.val).card = a.val)
    {γ : ℕ → (Fin n → ZMod r) → ℂ} {sc : ℕ → ℕ}
    (hγ : ∀ i, γ i ∈ filterSpace (X := fun _ : Fin n => ZMod r) (QuditCat.catCode r (Fin n))
      (sc i))
    {T : ℕ → Finset (Fin n)} {Λ : ℕ → Fin n → ZMod r → ZMod r → Matrix (ι → F2) (ι → F2) ℂ}
    (hΛ : ∀ i, ∀ p ∉ T i, IsClean (fun p => embed (site p) (W (site p))) θ p (Λ i p))
    (hΛT : ∀ i, ∀ p ∈ T i, ∀ x y, ∃ B, embed (site p) B = Λ i p x y)
    (m : ℕ → Fin n → ZMod r) {B : ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * t, (F.toIdealDecoder z hMin hd).IsFTEC (B j) (sB j)) :
    (F.toIdealDecoder z hMin hd).IsFTMeas (eigProj Ubar (qmaj t fun i => ∑ p, m i p))
      (repProd (fun i => CtrlGadget.round (Λ i) (γ i) (m i)) B (2 * t))
      (∑ i ∈ range (2 * t + 1), (sc i + (T i).card) + ∑ j ∈ range (2 * t), sB j) :=
  CtrlGadget.rounds_isFTMeas
    (IdealDecoder.isLogicalOrder_piKron (D := F.toIdealDecoder z hMin hd) hW hU hr)
    (isCtrlImpl hW site θ hcount) hγ hΛ (fun i p hp x y => hΛT i p hp x y) m hB

end Stabilizer

end Staircase

/-! ### The derived correction: `U_a = V P_a V†`, `U(s) = V Q(s) V†` -/

namespace Lemma135Derived

open QCode HierarchyTeleportation

variable {lam : Type} [Fintype lam] [DecidableEq lam]

/-- **The measured operators `U_a = V P_a V†` are involutions** (`V` unitary, `P_a` Hermitian):
their eigenvalues are `±1`, so the qubit (`r = 2`) measurement suffices. -/
theorem conjOps_mul_self {V : Matrix (lam → F2) (lam → F2) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (lam → F2) ℂ) {M : ℕ → Pauli lam} {a : ℕ}
    (hM : (M a).IsHermitian) : conjOps V M a * conjOps V M a = 1 := by
  have hV' : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hV
  have hV'' : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV
  calc conjOps V M a * conjOps V M a
      = V * Pauli.toMatrix (M a) * (Vᴴ * V) * Pauli.toMatrix (M a) * Vᴴ := by
        simp only [conjOps, Matrix.mul_assoc]
    _ = 1 := by
        rw [hV', Matrix.mul_one, Matrix.mul_assoc V, Pauli.toMatrix_mul_self_of_isHermitian hM,
          Matrix.mul_one, hV'']

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ} {D : IdealDecoder C t (lam → F2)}

/-- **A fault-free fault-tolerant gate gadget for `V P V†` is a logical operator of order `2`**
(no transversality is needed). -/
theorem isLogicalOrder_conj_of_isFTGate {V : Matrix (lam → F2) (lam → F2) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (lam → F2) ℂ) {M : ℕ → Pauli lam} {a : ℕ}
    (hM : (M a).IsHermitian) {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hU : D.IsFTGate (conjOps V M a) U 0)
    (henc : U * D.enc.toMatrix = D.enc.toMatrix * conjOps V M a) :
    D.IsLogicalOrder 2 U (conjOps V M a) :=
  IdealDecoder.IsLogicalOrder.of_isFTGate hU henc (by rw [pow_two, conjOps_mul_self hV hM])

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
/-- **After the measurements the logical state is a joint eigenvector of the measured
`U_a = V P_a V†` with the reported signs** (for commuting Hermitian `P_a`). -/
theorem blockProjQ_mulVec_eigen {V : Matrix (lam → F2) (lam → F2) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (lam → F2) ℂ) {M : ℕ → Pauli lam} {k : ℕ}
    (hherm : ∀ a < k, (M a).IsHermitian) (hcomm : ∀ a < k, ∀ b < k, Commute (M a) (M b))
    (oA : ℕ → ℕ → ZMod 2) (y : (lam → F2) → ℂ) :
    ∀ a < k, conjOps V M a *ᵥ (IdealDecoder.blockProjQ oA (conjOps V M) t k *ᵥ y) =
      (-1 : ℂ) ^ (qmaj t (oA a)).val • (IdealDecoder.blockProjQ oA (conjOps V M) t k *ᵥ y) := by
  induction k with
  | zero => intro a ha; omega
  | succ k ih =>
    intro a ha
    have hsplit : IdealDecoder.blockProjQ oA (conjOps V M) t (k + 1) *ᵥ y =
        conjMeasProj V (M k) (qmaj t (oA k)) *ᵥ
          (IdealDecoder.blockProjQ oA (conjOps V M) t k *ᵥ y) := by
      change (eigProj (conjOps V M k) (qmaj t (oA k)) *
        IdealDecoder.blockProjQ oA (conjOps V M) t k) *ᵥ y = _
      rw [← Matrix.mulVec_mulVec, conjOps, eigProj_two_conj hV]
    rw [hsplit]
    rcases Nat.lt_or_ge a k with hak | hak
    · exact conjMeasProj_mulVec_preserves hV (hcomm a ha k (by omega)) _ _
        (ih (fun b hb => hherm b (by omega)) (fun b hb c hc => hcomm b (by omega) c (by omega))
          a hak)
    · obtain rfl : a = k := by omega
      exact conjMeasProj_mulVec_eigen hV (hherm a ha) _ _

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
/-- **The derived correction** (the former hypothesis `hv`): let `P_0, …, P_{k-1}` generate the
stabilizer `S` of a stabilizer state `|ξ⟩`, `U_a = V P_a V†`, and `Q` a Pauli operator whose
syndrome is the reported values. Then `V Q V†` maps the measured logical state into `ℂ V|ξ⟩`. -/
theorem correction_mulVec {V : Matrix (lam → F2) (lam → F2) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (lam → F2) ℂ) {S : StabCode lam} {k : ℕ} {M : ℕ → Pauli lam}
    (hM : S.IsGeneratedBy fun i : Fin k => M i) (hS : S.numLogical = 0)
    {ξ : (lam → F2) → ℂ} (hξ : ξ ∈ S.codeSpace) (hξ0 : ξ ≠ 0) (oA : ℕ → ℕ → ZMod 2)
    {Q : Pauli lam} (hQ : Pauli.syndrome (fun i : Fin k => M i) Q = fun i : Fin k => qmaj t (oA i))
    (y : (lam → F2) → ℂ) :
    ∃ c : ℂ, (V * Pauli.toMatrix Q * Vᴴ) *ᵥ
      (IdealDecoder.blockProjQ oA (conjOps V M) t k *ᵥ y) = c • (V *ᵥ ξ) := by
  have hMS : ∀ a < k, M a ∈ S := fun a ha => hM.mem ⟨a, ha⟩
  have heig := blockProjQ_mulVec_eigen (t := t) hV (fun a ha => S.isHermitian (hMS a ha))
    (fun a ha b hb => S.commute (hMS a ha) (hMS b hb)) oA y
  have hmeas : IdealDecoder.blockProjQ oA (conjOps V M) t k *ᵥ y ∈
      eigSpace (conjOps V fun i : Fin k => M i) fun i : Fin k => qmaj t (oA i) :=
    fun i => heig i i.isLt
  have hcorr := conj_mulVec_mem_eigSpace_conjOps hV hmeas Q
  have hzero : ((fun i : Fin k => qmaj t (oA i)) + pauliSyn (fun i : Fin k => M i) Q) = 0 := by
    have : pauliSyn (fun i : Fin k => M i) Q = fun i : Fin k => qmaj t (oA i) := hQ
    rw [this]
    exact fn_add_self _
  rw [hzero, mem_eigSpace_conjOps_iff hV, eigSpace_zero_eq_codeSpace hM.symm] at hcorr
  exact exists_eq_smul_of_mem_conjFixedSpace hV hS hξ hξ0 ((mem_conjFixedSpace_iff hV).2 hcorr)

/-- **Lemma 13.5, deterministic, with the correction derived** (no `U_c`, no spanning
hypothesis). Let `P_0, …, P_{k-1}` generate the stabilizer of the stabilizer state `|ξ⟩`, `V`
be unitary, and `U a` implement `U_a = V P_a V†` (`IsLogicalOrder 2`, for example a transversal
involution, or any fault-free FT gate gadget by `isLogicalOrder_conj_of_isFTGate`). Measure the
`U_a` in sequence (block `a`: `2 t + 1` rounds, for example qubit cat rounds through
`IsCliffRound.isQuditRound` or controlled-gadget rounds, interleaved with EC), form the syndrome
`s` of the reported values, and apply a fault-tolerant gate branch for `V Q V†` with `Q` of
syndrome `s`. Starting from an EC branch on **any** input, the output is a fault-tolerant
preparation of `V |ξ⟩`, whatever the outcomes. -/
theorem measBlocksQ_derived_isFTPrep {V : Matrix (lam → F2) (lam → F2) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (lam → F2) ℂ) {S : StabCode lam} {k : ℕ} {M : ℕ → Pauli lam}
    (hM : S.IsGeneratedBy fun i : Fin k => M i) (hS : S.numLogical = 0)
    {ξ : (lam → F2) → ℂ} (hξ : ξ ∈ S.codeSpace) (hξ0 : ξ ≠ 0)
    {U : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hU : ∀ a < k, D.IsLogicalOrder 2 (U a) (conjOps V M a))
    {A B : ℕ → ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ → ℕ} {oA : ℕ → ℕ → ZMod 2}
    (hA : ∀ a < k, ∀ i ≤ 2 * t, IsQuditRound (U a) (sA a i) (oA a i) (A a i))
    (hB : ∀ a < k, ∀ j < 2 * t, D.IsFTEC (B a j) (sB a j)) {Q : Pauli lam}
    (hQ : Pauli.syndrome (fun i : Fin k => M i) Q = fun i : Fin k => qmaj t (oA i))
    {Cop : Matrix (∀ i, X i) (∀ i, X i) ℂ} {sC : ℕ}
    (hC : D.IsFTGate (V * Pauli.toMatrix Q * Vᴴ) Cop sC) {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {f₀ : ℕ} (hB₀ : D.IsFTEC B₀ f₀) (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep (V *ᵥ ξ) (Cop *ᵥ (IdealDecoder.measBlocks A B t k *ᵥ (B₀ *ᵥ ψ)))
      (f₀ + (IdealDecoder.blockFaults sA sB t k + sC)) :=
  IdealDecoder.measBlocksQ_correct_isFTPrep hU hA hB hC hB₀
    (fun y => correction_mulVec hV hM hS hξ hξ0 oA hQ y) ψ

/-- **Lemma 13.5 (Gottesman), deterministic form, in full.** Let `V ∈ C₃`, let
`P_0, …, P_{k-1}` be a basis of the stabilizer of a stabilizer state `|ξ⟩`, and let the code have
a fault-tolerant gate branch `gad W` (with `sC` faults) for **every** logical Clifford gate `W`.
Measure the Clifford operators `U_a = V P_a V†` as in `measBlocksQ_derived_isFTPrep`. Then for the
reported values there is a Pauli `Q` with that syndrome, the correction `V Q V†` is a Clifford gate
(as are the `U_a`), and applying its gadget prepares `V |ξ⟩` fault-tolerantly. -/
theorem lemma135_deterministic {V : Matrix.unitaryGroup (lam → F2) ℂ}
    (hV3 : V ∈ Clifford.hierarchy lam 3) {S : StabCode lam} {k : ℕ} {M : ℕ → Pauli lam}
    (hM : S.IsBasis fun i : Fin k => M i) (hS : S.numLogical = 0) {ξ : (lam → F2) → ℂ}
    (hξ : ξ ∈ S.codeSpace) (hξ0 : ξ ≠ 0)
    (gad : Matrix.unitaryGroup (lam → F2) ℂ → Matrix (∀ i, X i) (∀ i, X i) ℂ) {sC : ℕ}
    (hgad : ∀ W ∈ Clifford lam, D.IsFTGate (W : Matrix (lam → F2) (lam → F2) ℂ) (gad W) sC)
    {U : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hU : ∀ a < k, D.IsLogicalOrder 2 (U a) (conjOps (V : Matrix (lam → F2) (lam → F2) ℂ) M a))
    {A B : ℕ → ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ → ℕ} {oA : ℕ → ℕ → ZMod 2}
    (hA : ∀ a < k, ∀ i ≤ 2 * t, IsQuditRound (U a) (sA a i) (oA a i) (A a i))
    (hB : ∀ a < k, ∀ j < 2 * t, D.IsFTEC (B a j) (sB a j)) {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {f₀ : ℕ} (hB₀ : D.IsFTEC B₀ f₀) (ψ : (∀ i, X i) → ℂ) :
    (∀ a, teleportCorr V (M a) ∈ Clifford lam) ∧
      ∃ Q : Pauli lam, Pauli.syndrome (fun i : Fin k => M i) Q = (fun i : Fin k => qmaj t (oA i)) ∧
        teleportCorr V Q ∈ Clifford lam ∧
        D.IsFTPrep ((V : Matrix (lam → F2) (lam → F2) ℂ) *ᵥ ξ)
          (gad (teleportCorr V Q) *ᵥ (IdealDecoder.measBlocks A B t k *ᵥ (B₀ *ᵥ ψ)))
          (f₀ + (IdealDecoder.blockFaults sA sB t k + sC)) := by
  refine ⟨fun a => teleportCorr_mem_clifford hV3 (M a), ?_⟩
  obtain ⟨Q, hQ⟩ := hM.exists_syndrome_eq fun i : Fin k => qmaj t (oA i)
  have hcl := teleportCorr_mem_clifford hV3 Q
  refine ⟨Q, hQ, hcl, ?_⟩
  have hC := hgad _ hcl
  rw [coe_teleportCorr] at hC
  exact measBlocksQ_derived_isFTPrep V.property hM.isGeneratedBy hS hξ hξ0 hU hA hB hQ hC hB₀ ψ

end Lemma135Derived

/-! ### Example: the deterministic Steane `T|+⟩` with the derived correction -/

namespace SteaneDerived

open QCode HierarchyTeleportation SteaneMagicT SteaneMagicDet Lemma135Derived
open PauliFrame.TInjection (omega8)
open PauliFrame.ECCircuit (sgn sgn_zero sgn_one)

/-- The logical `X` of one qubit, as a Pauli operator. -/
def xP : Pauli (Fin 1) := xz (fun _ => 1) 0

/-- The logical `Z` of one qubit, as a Pauli operator. -/
def zP : Pauli (Fin 1) := xz 0 (fun _ => 1)

/-- The generator `X` of the stabilizer of `|+⟩`. -/
def plusGens : Fin 1 → Pauli (Fin 1) := fun _ => xP

theorem plusGens_isHermitian : ∀ i, (plusGens i).IsHermitian := by decide

theorem plusGens_commute : ∀ i j, Commute (plusGens i) (plusGens j) := by decide

theorem plusGens_isIndependent : GenPauli.IsIndependent plusGens := by
  rw [GenPauli.isIndependent_iff, Fintype.linearIndependent_iff]
  decide

/-- The stabilizer `⟨X⟩` of `|+⟩`. -/
def plusCode : StabCode (Fin 1) :=
  StabCode.ofGenerators plusGens plusGens_isHermitian plusGens_commute plusGens_isIndependent

theorem plusCode_isBasis : plusCode.IsBasis plusGens :=
  StabCode.ofGenerators_isBasis plusGens plusGens_isHermitian plusGens_commute
    plusGens_isIndependent

theorem numLogical_plusCode : plusCode.numLogical = 0 := by
  have h := plusCode_isBasis.card_add_numLogical
  simp only [Fintype.card_fin] at h
  omega

/-- `|+⟩` up to normalization. -/
def plusVec : (Fin 1 → F2) → ℂ := fun _ => 1

theorem plusVec_mem : plusVec ∈ plusCode.codeSpace := by
  rw [plusCode_isBasis.isGeneratedBy.mem_codeSpace_iff]
  intro i
  funext y
  rw [plusGens, xP, toMatrix_xz_zero_mulVec]
  rfl

theorem plusVec_ne_zero : plusVec ≠ 0 := fun h => by simpa [plusVec] using congrFun h 0

theorem star_omega8_mul : star omega8 * omega8 = 1 := by
  have hq : star qinv = qinv := by
    rw [qinv, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [omega8_eq, star_mul', hq, star_add, star_one, Complex.star_def, Complex.conj_I]
  linear_combination (2 : ℂ) * qinv_mul_self - qinv * qinv * Complex.I_mul_I

theorem star_omega8 : star omega8 = omega8 ^ 7 := by
  calc star omega8 = star omega8 * omega8 ^ 8 := by rw [omega8_pow_eight, mul_one]
    _ = (star omega8 * omega8) * omega8 ^ 7 := by ring
    _ = _ := by rw [star_omega8_mul, one_mul]

theorem phL_conjTranspose (c : ℂ) : (phL c)ᴴ = phL (star c) := by
  rw [phL, Matrix.diagonal_conjTranspose, phL]
  congr 1
  funext x
  by_cases h : x 0 = 0 <;> simp [h]

/-- The logical `T = diag(1, e^{iπ/4})` is unitary. -/
theorem tL_mem_unitaryGroup : phL omega8 ∈ Matrix.unitaryGroup (Fin 1 → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, phL_conjTranspose, phL, phL,
    Matrix.diagonal_mul_diagonal]
  have h : (starRingEnd ℂ) omega8 * omega8 = 1 := star_omega8_mul
  ext x y
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h1 h2 <;> simp_all

/-- **`T X T† = T̄ X̄ T̄†`**: the measured operator of the Steane magic-state preparation is
`V P V†` with `V = T`, `P = X`. -/
theorem conjOps_tL_xP (a : ℕ) : conjOps (phL omega8) (fun _ => xP) a = tBar := by
  refine PauliFrame.matrix_eq_of_forall_mulVec fun v => funext fun s => ?_
  have h11 : (1 : F2) + 1 = 0 := rfl
  rw [conjOps, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, phL_conjTranspose,
    phL_mulVec_apply, xP, toMatrix_xz_zero_mulVec, phL_mulVec_apply, tBar_mulVec_apply,
    star_omega8]
  simp only [Pi.add_apply]
  rcases F2.eq_zero_or_eq_one (s 0) with hs | hs
  · simp only [hs, zero_add, ↓reduceIte, show (1 : F2) ≠ 0 by decide, one_mul]
    rw [show s + (fun _ => (1 : F2)) = fun _ => 1 from
      funext fun i => by rw [Fin.fin_one_eq_zero i, Pi.add_apply, hs, zero_add]]
  · simp only [hs, h11, ↓reduceIte, show (1 : F2) ≠ 0 by decide, one_mul]
    rw [← mul_assoc, omega8_pow_seven_mul_I]
    congr 2
    funext i
    rw [Fin.fin_one_eq_zero i, Pi.add_apply, hs, h11]

/-- `V |+⟩ = T|+⟩`. -/
theorem tL_mulVec_plusVec : phL omega8 *ᵥ plusVec = tPlus := by
  funext s
  rw [phL_mulVec_apply]
  simp [plusVec, tPlus]

/-- The derived correction `V Q V†` for the outcome `b` (`Q = Z^b`) is `Z̄^b = diag(1, (-1)^b)`. -/
theorem correction_eq (b : F2) :
    phL omega8 * Pauli.toMatrix (if b = 0 then 1 else zP) * (phL omega8)ᴴ = phL (sgn b ^ 3) := by
  have hV' : phL omega8 * (phL omega8)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem tL_mem_unitaryGroup
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp only [↓reduceIte, map_one, Matrix.mul_one, hV', sgn_zero, one_pow, phL_one]
  · refine PauliFrame.matrix_eq_of_forall_mulVec fun v => funext fun s => ?_
    simp only [show (1 : F2) ≠ 0 by decide, ↓reduceIte]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, phL_conjTranspose, phL_mulVec_apply, zP,
      toMatrix_xz_zero_left_mulVec, phL_mulVec_apply, phL_mulVec_apply, sgn_one]
    have hdot : ((fun _ => (1 : F2)) ⬝ᵥ s) = s 0 := by simp [dotProduct]
    rw [hdot]
    rcases F2.eq_zero_or_eq_one (s 0) with hs | hs
    · simp [hs]
    · simp only [hs, show (1 : F2) ≠ 0 by decide, ↓reduceIte, show (1 : F2).val = 1 from rfl]
      linear_combination (-v s) * star_omega8_mul

/-- The Pauli `Z^b` has syndrome `b` with respect to `X`. -/
theorem syndrome_corr (b : F2) :
    Pauli.syndrome (fun _ : Fin 1 => xP) (if b = 0 then 1 else zP) = fun _ => b := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp only [↓reduceIte, Pauli.syndrome_one]
    rfl
  · simp only [show (1 : F2) ≠ 0 by decide, ↓reduceIte]
    decide

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Steane713.code.Frame (Fin 1) κ}
  {z : F.toLogicalFrame.ZeroState}

variable (hZ : F.zbar 0 = Steane713.logicalZ) (hX : F.xbar 0 = Steane713.logicalX)

variable (F z) (hMin : F.IsMinWeight)

open CliffordCat in
include hZ hX in
/-- **The deterministic fault-tolerant preparation of the Steane `T|+⟩` with the derived
correction** (Lemma 13.5 with `V = T̄`, `P = X̄`, `|ξ⟩ = |+⟩`): an EC branch on any input, three
cat-state rounds of `W^⊗7 = T̄ X̄ T̄†` with cat states passing the `sc i`-filter and arbitrary
gate and readout faults, two EC branches, then the transversal `Z^⊗7` when the reported value is
`1`. The correction is `V Q V†` for the Pauli `Q = Z^b` of syndrome `b`, obtained from
`Lemma135Derived.measBlocksQ_derived_isFTPrep`; no spanning hypothesis is assumed. -/
theorem tPlus_derived_isFTPrep {γ : ℕ → (Fin 7 → F2) → ℂ} {sc : ℕ → ℕ}
    (hγ : ∀ i, γ i ∈ filterSpace (X := fun _ : Fin 7 => F2) (catCode (Fin 7)) (sc i))
    {T T' : ℕ → Finset (Fin 7)} {G : ℕ → Fin 7 → Matrix (F2 × F2) (F2 × F2) ℂ}
    (hG : ∀ i, ∀ j ∉ T i, G i j = 1) {M : ℕ → Fin 7 → Matrix F2 F2 ℂ}
    (hM : ∀ i, ∀ j ∉ T' i, M i j = 1) (mm : ℕ → Fin 7 → F2)
    {B : ℕ → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * 1, (F.toIdealDecoder z hMin steane_distGE).IsFTEC (B j) (sB j))
    {B₀ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {f₀ : ℕ}
    (hB₀ : (F.toIdealDecoder z hMin steane_distGE).IsFTEC B₀ f₀)
    {E : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {s : ℕ}
    (hE : E ∈ siteErrors (fun _ : Fin 7 => F2) s) (ψ : (Fin 7 → F2) → ℂ) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep tPlus
      ((E * FT.transversal1 (fun _ => phOne (sgn (qmaj 1 fun i => ∑ j, mm i j)))) *ᵥ
        (IdealDecoder.measBlocks (fun _ i => round (fun _ => wOne) (γ i) (G i) (M i) (mm i))
          (fun _ => B) 1 1 *ᵥ (B₀ *ᵥ ψ)))
      (f₀ + (IdealDecoder.blockFaults (fun _ i => sc i + (T i).card + (T' i).card)
        (fun _ => sB) 1 1 + s)) := by
  set b := qmaj 1 fun i => ∑ j, mm i j
  have hσ : sgn b ^ 4 = 1 := by
    rcases F2.eq_zero_or_eq_one b with h | h <;> rw [h] <;> norm_num [sgn_one]
  have hC : (F.toIdealDecoder z hMin steane_distGE).IsFTGate
      (phL omega8 * Pauli.toMatrix (if b = 0 then 1 else zP) * (phL omega8)ᴴ)
      (E * FT.transversal1 (fun _ => phOne (sgn b))) s := by
    rw [correction_eq]
    exact F.transversal1_isFTGate z hMin steane_distGE
      (fun _ => phOne_unitary (c := sgn b) (by
        rcases F2.eq_zero_or_eq_one b with h | h <;> rw [h] <;> simp [sgn_one]))
      (transversal1_phOne_mul_encoderMatrix (z := z) (c := sgn b) hZ hX hσ) hE
  have hU : ∀ a < 1, (F.toIdealDecoder z hMin steane_distGE).IsLogicalOrder 2
      (Matrix.piKron fun _ : Fin 7 => wOne) (conjOps (phL omega8) (fun _ => xP) a) := by
    intro a _
    rw [conjOps_tL_xP]
    exact IdealDecoder.isLogicalOrder_piKron (fun _ => IsUnit.of_mul_eq_one _ wOne_mul_self)
      (hU_wOne hZ hX) (IdealDecoder.pow_eq_one_of_piKron
        (D := F.toIdealDecoder z hMin steane_distGE) (r := 2)
        (fun _ => by rw [pow_two, wOne_mul_self]) (hU_wOne hZ hX))
  have h := measBlocksQ_derived_isFTPrep (D := F.toIdealDecoder z hMin steane_distGE)
    (t := 1) (k := 1) (M := fun _ => xP) tL_mem_unitaryGroup plusCode_isBasis.isGeneratedBy
    numLogical_plusCode plusVec_mem plusVec_ne_zero hU
    (A := fun _ i => round (fun _ => wOne) (γ i) (G i) (M i) (mm i)) (oA := fun _ i => ∑ j, mm i j)
    (fun _ _ i _ => (round_isCliffRound (fun _ => wOne_mul_self) (mm i) (hγ i) (hG i)
      (hM i)).isQuditRound)
    (B := fun _ => B) (sB := fun _ => sB) (fun _ _ j hj => hB j hj)
    (syndrome_corr b) hC hB₀ ψ
  rwa [tL_mulVec_plusVec] at h

end SteaneDerived

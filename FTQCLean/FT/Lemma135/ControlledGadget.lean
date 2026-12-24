/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lemma135Gadgets
import FTQCLean.FT.Lemma135.MeasRound
import FTQCLean.FT.Lemma135.QuditVerifiedCat

/-!
# Lemma 13.5 for fault-tolerant gadgets of unitary gates with scratch qudits

The last part of the proof of Lemma 13.5 measures a logical operator `Ū` that has a
fault-tolerant gadget made of unitary gates, possibly on scratch systems, by controlling each
gate of the gadget by its own qudit of a verified cat state.

* `CtrlGadget.IsFTCtrl`: the hypothesis on the gadget. Its gates `g p` act on a register that
  contains the block and the scratch systems; `In` brings the scratch systems in and `Out` reads
  them out. For every cat value `a` the gates active at `a` implement `Ū^a` on the code, and with
  arbitrary operators of the locations of a set `A` in place of their gates the circuit is a
  fault-tolerant gate gadget for `Ū^a` with `#A` faults (Definitions 10.10 and 10.11). For
  `r = 2` these are the gate gadget of `Ū` and the idle circuit with faults.
* `IsFTCtrl.round_isMeasRound`: one round with a cat state passing the `s`-filter of the cat code
  and faults at the locations `T` is a round of the measurement of `Ū` with `s + #T` faults.
* `IsCtrlImpl.isFTCtrl`: the gadgets of `CtrlGadget.IsCtrlImpl` (no scratch, errors of weight
  `#A` times a power of the implementation) are of this kind.
* `IsFTCtrl.rounds_isFTMeas`, `IsFTCtrl.rounds_isFTPrep`, `IsFTCtrl.rounds_correct_isFTPrep`:
  Lemma 13.5 for such a gadget with verified cat states of qudits of dimension `r`: no
  hypothesis on the cat states remains.
* `catRoundsQ_verified_isFTMeas`, `catRoundsQ_verified_isFTPrep`: the same for a transversal
  implementation, with factors of any order, of an operator of order `r`.
* `lemma135_postselected`: the post-selected form of Lemma 13.5 for a state determined by its
  eigenvalues under several commuting operators with transversal implementations.
* `lemma135_deterministic_of_isMeasRound`: the deterministic form of Lemma 13.5 for rounds of
  either kind.

Gadgets with measurements and classical processing (which the book converts to unitary gadgets
in Section 15.3) are not treated.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 13.5 and its proof, Section 12.1.3, Definitions 10.10–10.12 and 10.15.
-/

open Finset Matrix QCode
open CliffordMeasurement (ω eigProj zpowMod)
open PauliFrame.CatMeasCircuit (repProd)

namespace CtrlGadget

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {σ : Type} [Fintype σ] [DecidableEq σ] {Y : σ → Type}
  [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] {r : ℕ} [NeZero r] {n : ℕ}
  {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]

/-- **A fault-tolerant gadget for the logical operator `Ū` of order `r`, controlled by one cat
qudit per gate** (Gottesman, proof of Lemma 13.5, last part). The gates `g p` act on the register
`∀ j, Y j` of the block and the scratch systems, `In` brings the scratch systems in and `Out`
reads them out; the gate `p` is active at the cat value `a` when `a > θ p`. Without faults the
gates active at `a` implement `Ū^a` on the code. With arbitrary operators of `locOps p` in place
of the gates of a set `A` of locations, the circuit is a fault-tolerant gate gadget for `Ū^a` with
`#A` faults. -/
structure IsFTCtrl (D : IdealDecoder C t L) (Ubar : Matrix L L ℂ)
    (In : Matrix (∀ j, Y j) (∀ i, X i) ℂ) (Out : Matrix (∀ i, X i) (∀ j, Y j) ℂ)
    (g : Fin n → Matrix (∀ j, Y j) (∀ j, Y j) ℂ) (θ : Fin n → ℕ)
    (locOps : Fin n → Submodule ℂ (Matrix (∀ j, Y j) (∀ j, Y j) ℂ)) : Prop where
  pow_eq_one : Ubar ^ r = 1
  clean : ∀ a : ZMod r, Out * (List.ofFn fun p => act g θ p a).prod * In * D.enc.toMatrix =
    D.enc.toMatrix * zpowMod Ubar a
  act_mem : ∀ p (a : ZMod r), act g θ p a ∈ locOps p
  faultProp : ∀ (A : Finset (Fin n)) (a : ZMod r) (R : Fin n → Matrix (∀ j, Y j) (∀ j, Y j) ℂ),
    (∀ p ∉ A, R p = act g θ p a) → (∀ p ∈ A, R p ∈ locOps p) →
      D.IsFTGate (zpowMod Ubar a) (Out * (List.ofFn R).prod * In) A.card

variable {D : IdealDecoder C t L} {Ubar : Matrix L L ℂ} {In : Matrix (∀ j, Y j) (∀ i, X i) ℂ}
  {Out : Matrix (∀ i, X i) (∀ j, Y j) ℂ} {g : Fin n → Matrix (∀ j, Y j) (∀ j, Y j) ℂ}
  {θ : Fin n → ℕ} {locOps : Fin n → Submodule ℂ (Matrix (∀ j, Y j) (∀ j, Y j) ℂ)}

/-- **The character sum of a fault-free round**: the readout amplitudes `∏_p ⟨m_p|F†|a⟩` of the
cat value `a`, weighted by the eigenvalue `ω^{a c}`, sum to zero over `a` unless `c = ∑ m`. -/
theorem sum_prod_qAmp_mul_ω (m : Fin n → ZMod r) {c : ZMod r} (hc : ∑ p, m p ≠ c) :
    ∑ a : ZMod r, (∏ p, QuditCat.qAmp (m p) a) * ω (a * c) = 0 := by
  have h : ∀ a : ZMod r, (∏ p, QuditCat.qAmp (m p) a) * ω (a * c) =
      ((Real.sqrt r : ℝ) : ℂ)⁻¹ ^ n * ω (a * (c - ∑ p, m p)) := by
    intro a
    simp only [QuditCat.qAmp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← CliffordMeasurement.addChar_sum, mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring
  rw [Finset.sum_congr rfl fun a _ => h a, ← Finset.mul_sum, CliffordMeasurement.sum_mulShift_ω,
    ite_eq_right_iff.2 fun h => absurd (sub_eq_zero.1 h).symm hc, mul_zero]

/-- **A round with errors `⨂ N p` on the cat qudits of `S` and faults at `T`, cat value by cat
value**: it is `∑_a c_a ∏_p R_a p` with `R_a p` the gate of `p` at `a` off `S ∪ T` and an
operator of location `p` on `S ∪ T`; without errors and faults `c_a = ∏_p ⟨m_p|F†|a⟩`. -/
theorem exists_round_piKron_catVec_eq_sum {g : Fin n → Matrix (∀ j, Y j) (∀ j, Y j) ℂ}
    {θ : Fin n → ℕ} {locOps : Fin n → Submodule ℂ (Matrix (∀ j, Y j) (∀ j, Y j) ℂ)}
    (hact : ∀ p (a : ZMod r), act g θ p a ∈ locOps p) (m : Fin n → ZMod r) {S : Finset (Fin n)}
    (N : Fin n → Matrix (ZMod r) (ZMod r) ℂ) (hN : ∀ p ∉ S, N p = 1) {T : Finset (Fin n)}
    {Λ : Fin n → ZMod r → ZMod r → Matrix (∀ j, Y j) (∀ j, Y j) ℂ}
    (hΛ : ∀ p ∉ T, IsClean g θ p (Λ p)) (hΛT : ∀ p ∈ T, ∀ x y, Λ p x y ∈ locOps p) :
    ∃ (cc : ZMod r → ℂ) (R : ZMod r → Fin n → Matrix (∀ j, Y j) (∀ j, Y j) ℂ),
      round Λ (Matrix.piKron N *ᵥ QuditCat.catVec r (Fin n)) m =
        ∑ a, cc a • (List.ofFn (R a)).prod ∧
      (∀ a, ∀ p ∉ S ∪ T, R a p = act g θ p a) ∧ (∀ a, ∀ p ∈ S ∪ T, R a p ∈ locOps p) ∧
      (S ∪ T = ∅ → ∀ a, cc a = ∏ p, QuditCat.qAmp (m p) a) := by
  set A := S ∪ T
  obtain ⟨L, hL⟩ : ∃ L : Fin n → ZMod r → Matrix (∀ j, Y j) (∀ j, Y j) ℂ,
      L = fun p y => ∑ x, QuditCat.qAmp (m p) x • Λ p x y := ⟨_, rfl⟩
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ZMod r → Fin n → Matrix (∀ j, Y j) (∀ j, Y j) ℂ,
      Rr = fun a p => ∑ y, N p y a • L p y := ⟨_, rfl⟩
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
      exact Submodule.smul_mem _ _ (hact p y)
  have hRon : ∀ a, ∀ p ∈ A, Rr a p ∈ locOps p := fun a p hp => by
    rw [hRr]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (hLmem p hp y)
  set cc : ZMod r → Fin n → ℂ := fun a p => if p ∈ A then 1 else QuditCat.qAmp (m p) a
  refine ⟨fun a => ∏ p, cc a p, fun a p => if p ∈ A then Rr a p else act g θ p a, ?_,
    fun a p hp => by simp [hp], fun a p hp => by simpa [hp] using hRon a p hp,
    fun hA a => Finset.prod_congr rfl fun p _ => by simp [cc, hA]⟩
  rw [hround]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← prod_ofFn_smul]
  congr 1
  refine List.ofFn_inj.2 (funext fun p => ?_)
  simp only [cc]
  split_ifs with hp
  · rw [one_smul]
  · exact hRoff a p hp

/-- **A round of a fault-tolerant controlled gadget with errors `⨂ N p` on the cat qudits of `S`**
and faults at `T` is a round of the measurement of `Ū` with `#S + #T` faults reporting `∑ m`. -/
theorem IsFTCtrl.round_piKron_catVec_isMeasRound [Nonempty L]
    (hI : IsFTCtrl (r := r) D Ubar In Out g θ locOps) (m : Fin n → ZMod r) {S : Finset (Fin n)}
    (N : Fin n → Matrix (ZMod r) (ZMod r) ℂ) (hN : ∀ p ∉ S, N p = 1) {T : Finset (Fin n)}
    {Λ : Fin n → ZMod r → ZMod r → Matrix (∀ j, Y j) (∀ j, Y j) ℂ}
    (hΛ : ∀ p ∉ T, IsClean g θ p (Λ p)) (hΛT : ∀ p ∈ T, ∀ x y, Λ p x y ∈ locOps p) :
    D.IsMeasRound Ubar (S.card + T.card) (∑ p, m p)
      (Out * round Λ (Matrix.piKron N *ᵥ QuditCat.catVec r (Fin n)) m * In) := by
  obtain ⟨cc, R, hround, hRoff, hRon, hcc⟩ :=
    exists_round_piKron_catVec_eq_sum hI.act_mem m N hN hΛ hΛT
  have hK : Out * round Λ (Matrix.piKron N *ᵥ QuditCat.catVec r (Fin n)) m * In =
      ∑ a, cc a • (Out * (List.ofFn (R a)).prod * In) := by
    rw [hround, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hP : ∀ a c : ZMod r, zpowMod Ubar a * eigProj Ubar c = ω (a * c) • eigProj Ubar c :=
    CliffordMeasurement.zpowMod_mul_eigProj hI.pow_eq_one
  have hcard : (S ∪ T).card ≤ S.card + T.card := Finset.card_union_le _ _
  refine ⟨fun w hw G hG c => ?_, fun hs c hc => ?_⟩
  · choose G' hG' hGR using fun a : ZMod r =>
      (hI.faultProp (S ∪ T) a (R a) (hRoff a) (hRon a)).exists_mul_enc D (by omega) hG
    refine ⟨∑ a, (cc a * ω (a * c)) • G' a, Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (siteErrors_mono (by omega) (hG' a)), ?_⟩
    rw [hK]
    simp only [Matrix.sum_mul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hGR a, Matrix.mul_assoc, hP, Matrix.mul_smul, smul_smul]
  · have hA : S ∪ T = ∅ := by rw [← Finset.card_eq_zero]; omega
    have hR : ∀ a, R a = fun p => act g θ p a := fun a => funext fun p =>
      hRoff a p (by simp [hA])
    have hterm : ∀ a, cc a • (Out * (List.ofFn (R a)).prod * In) * D.enc.toMatrix *
        eigProj Ubar c = ((∏ p, QuditCat.qAmp (m p) a) * ω (a * c)) •
          (D.enc.toMatrix * eigProj Ubar c) := by
      intro a
      rw [hR, hcc hA, Matrix.smul_mul, Matrix.smul_mul, hI.clean, Matrix.mul_assoc, hP,
        Matrix.mul_smul, smul_smul]
    rw [hK, Matrix.sum_mul, Matrix.sum_mul, Finset.sum_congr rfl fun a _ => hterm a,
      ← Finset.sum_smul, sum_prod_qAmp_mul_ω m hc, zero_smul]

/-- **One round of a fault-tolerant controlled gadget with a cat state passing the `s`-filter of
the qudit cat code** and faults at the locations `T` is a round of the measurement of `Ū` with
`s + #T` faults reporting `∑ m`: an error of a cat qudit reaches the block through the gate of
that qudit only, as a fault of that gate would. -/
theorem IsFTCtrl.round_isMeasRound [Nonempty L]
    (hI : IsFTCtrl (r := r) D Ubar In Out g θ locOps) (m : Fin n → ZMod r) {s : ℕ}
    {γ : (Fin n → ZMod r) → ℂ}
    (hγ : γ ∈ filterSpace (X := fun _ : Fin n => ZMod r) (QuditCat.catCode r (Fin n)) s)
    {T : Finset (Fin n)} {Λ : Fin n → ZMod r → ZMod r → Matrix (∀ j, Y j) (∀ j, Y j) ℂ}
    (hΛ : ∀ p ∉ T, IsClean g θ p (Λ p)) (hΛT : ∀ p ∈ T, ∀ x y, Λ p x y ∈ locOps p) :
    D.IsMeasRound Ubar (s + T.card) (∑ p, m p) (Out * round Λ γ m * In) := by
  let K : ((Fin n → ZMod r) → ℂ) →ₗ[ℂ] Matrix (∀ i, X i) (∀ i, X i) ℂ :=
    { toFun := fun γ => Out * round Λ γ m * In
      map_add' := fun γ γ' => by
        rw [← Matrix.add_mul, ← Matrix.mul_add]
        exact congrArg (fun M => Out * M * In) ((roundLin Λ m).map_add γ γ')
      map_smul' := fun c γ => by
        rw [RingHom.id_apply, ← Matrix.smul_mul, ← Matrix.mul_smul]
        exact congrArg (fun M => Out * M * In) ((roundLin Λ m).map_smul c γ) }
  set P := (D.measRoundSpace Ubar (s + T.card) (∑ p, m p)).comap K
  let ev : Matrix (Fin n → ZMod r) (Fin n → ZMod r) ℂ →ₗ[ℂ] ((Fin n → ZMod r) → ℂ) :=
    { toFun := fun E => E *ᵥ QuditCat.catVec r (Fin n)
      map_add' := fun E E' => Matrix.add_mulVec E E' _
      map_smul' := fun c E => Matrix.smul_mulVec c E _ }
  have hgen : siteErrors (fun _ : Fin n => ZMod r) s ≤ P.comap ev := by
    refine iSup_le fun S => ?_
    rw [supportedOperators_eq_span_piKron, Submodule.span_le]
    rintro _ ⟨B, rfl⟩
    exact (hI.round_piKron_catVec_isMeasRound m (S := S.val) (fun p => if p ∈ S.val then B p else 1)
      (fun p hp => by simp [hp]) hΛ hΛT).mono (by have := S.property; omega)
  have hle : filterSpace (X := fun _ : Fin n => ZMod r) (QuditCat.catCode r (Fin n)) s ≤ P := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨E, hE, ψ, hψ, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hψ
    rw [Matrix.mulVec_smul]
    exact P.smul_mem a (hgen hE)
  exact hle hγ

omit [NeZero r] in
/-- **A controlled implementation without scratch systems whose faults are errors of weight
`#A` times a power of the implementation** (`CtrlGadget.IsCtrlImpl`, for example a staircase of
one-qubit gates) **is a fault-tolerant controlled gadget.** -/
theorem IsCtrlImpl.isFTCtrl [Nonempty L] {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hU : D.IsLogicalOrder r U Ubar) {g : Fin n → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {θ : Fin n → ℕ} {locOps : Fin n → Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ)}
    (hI : IsCtrlImpl (r := r) U g θ locOps) :
    IsFTCtrl (r := r) D Ubar 1 1 g θ locOps := by
  refine ⟨hU.pow_eq_one, fun a => ?_, hI.act_mem, fun A a R hR hRA => ?_⟩
  · rw [Matrix.one_mul, Matrix.mul_one, hI.prod_act a, zpowMod, hU.pow_mul_enc, zpowMod]
  · obtain ⟨F, hF, hFR⟩ := hI.faultProp A a R hR hRA
    rw [Matrix.one_mul, Matrix.mul_one, hFR]
    refine D.isFTGate_of_forall_mul_enc fun w hw E hE => ?_
    obtain ⟨E', hE', h⟩ := hU.push_pow (by omega) hE a.val
    refine ⟨F * E', by rw [add_comm]; exact mul_mem_siteErrors hF hE', ?_⟩
    calc F * zpowMod U a * E * D.enc.toMatrix
        = F * (U ^ a.val * E * D.enc.toMatrix) := by rw [zpowMod]; simp only [Matrix.mul_assoc]
      _ = F * E' * D.enc.toMatrix * zpowMod Ubar a := by
          rw [h, zpowMod]; simp only [Matrix.mul_assoc]

/-! ### Lemma 13.5 with verified qudit cat states -/

section Verified

open QuditVerifiedCat

variable {m₀ : ℕ} {g : Fin (m₀ + 1) → Matrix (∀ j, Y j) (∀ j, Y j) ℂ} {θ : Fin (m₀ + 1) → ℕ}
  {locOps : Fin (m₀ + 1) → Submodule ℂ (Matrix (∀ j, Y j) (∀ j, Y j) ℂ)}

/-- **Lemma 13.5 (measurement form) for a fault-tolerant gadget of unitary gates, with verified
cat states.** Let the logical operator `Ū` of order `r` have a fault-tolerant controlled gadget
with `m₀ + 1` gates (`IsFTCtrl`). Run `2 t + 1` rounds (round `i`: the accepted state of a branch
`cb i` of the verified preparation of the cat state of `m₀ + 1` qudits with `tv` rounds of
checks, faults at the locations `T i`, readout record `m i`) interleaved with `2 t` EC branches.
Every Kraus operator satisfies the MCP for the spectral projector of `Ū` for the reported value,
with the total number of faults. -/
theorem IsFTCtrl.rounds_isFTMeas [Nonempty L]
    (hI : IsFTCtrl (r := r) D Ubar In Out g θ locOps) (cb : ℕ → QVerCat r m₀) (tv : ℕ)
    {T : ℕ → Finset (Fin (m₀ + 1))}
    {Λ : ℕ → Fin (m₀ + 1) → ZMod r → ZMod r → Matrix (∀ j, Y j) (∀ j, Y j) ℂ}
    (hΛ : ∀ i, ∀ p ∉ T i, IsClean g θ p (Λ i p))
    (hΛT : ∀ i, ∀ p ∈ T i, ∀ x y, Λ i p x y ∈ locOps p) (m : ℕ → Fin (m₀ + 1) → ZMod r)
    {B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j)) :
    D.IsFTMeas (eigProj Ubar (qmaj t fun i => ∑ p, m i p))
      (repProd (fun i => Out * round (Λ i) ((cb i).state tv) (m i) * In) B (2 * t))
      (∑ i ∈ range (2 * t + 1), ((cb i).faults tv + (T i).card) + ∑ j ∈ range (2 * t), sB j) :=
  IdealDecoder.IsMeasRound.repProd_isFTMeas hI.pow_eq_one
    (fun i _ => hI.round_isMeasRound (m i) ((cb i).mem_filterSpace tv) (hΛ i) (hΛT i)) hB

/-- **Lemma 13.5 (post-selected preparation) for a fault-tolerant gadget of unitary gates, with
verified cat states**: an EC branch on any input, then the rounds of `IsFTCtrl.rounds_isFTMeas`,
kept when the eigenspace of the reported value is spanned by `v`, prepare `v`
fault-tolerantly. -/
theorem IsFTCtrl.rounds_isFTPrep [Nonempty L]
    (hI : IsFTCtrl (r := r) D Ubar In Out g θ locOps) (cb : ℕ → QVerCat r m₀) (tv : ℕ)
    {T : ℕ → Finset (Fin (m₀ + 1))}
    {Λ : ℕ → Fin (m₀ + 1) → ZMod r → ZMod r → Matrix (∀ j, Y j) (∀ j, Y j) ℂ}
    (hΛ : ∀ i, ∀ p ∉ T i, IsClean g θ p (Λ i p))
    (hΛT : ∀ i, ∀ p ∈ T i, ∀ x y, Λ i p x y ∈ locOps p) (m : ℕ → Fin (m₀ + 1) → ZMod r)
    {B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j)) {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ} {f₀ : ℕ}
    (hB₀ : D.IsFTEC B₀ f₀) {v : L → ℂ}
    (hv : ∀ y, ∃ a : ℂ, eigProj Ubar (qmaj t fun i => ∑ p, m i p) *ᵥ y = a • v)
    (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v
      (repProd (fun i => Out * round (Λ i) ((cb i).state tv) (m i) * In) B (2 * t) *ᵥ (B₀ *ᵥ ψ))
      (f₀ + (∑ i ∈ range (2 * t + 1), ((cb i).faults tv + (T i).card) +
        ∑ j ∈ range (2 * t), sB j)) :=
  IdealDecoder.IsMeasRound.repProd_isFTPrep hI.pow_eq_one
    (fun i _ => hI.round_isMeasRound (m i) ((cb i).mem_filterSpace tv) (hΛ i) (hΛT i)) hB hB₀ hv ψ

/-- **Lemma 13.5 (deterministic preparation) for a fault-tolerant gadget of unitary gates, with
verified cat states**: as `IsFTCtrl.rounds_isFTPrep`, with a fault-tolerant gate branch for a
logical correction mapping the eigenspace of the reported value into `ℂ v` in place of the
post-selection. -/
theorem IsFTCtrl.rounds_correct_isFTPrep [Nonempty L]
    (hI : IsFTCtrl (r := r) D Ubar In Out g θ locOps) (cb : ℕ → QVerCat r m₀) (tv : ℕ)
    {T : ℕ → Finset (Fin (m₀ + 1))}
    {Λ : ℕ → Fin (m₀ + 1) → ZMod r → ZMod r → Matrix (∀ j, Y j) (∀ j, Y j) ℂ}
    (hΛ : ∀ i, ∀ p ∉ T i, IsClean g θ p (Λ i p))
    (hΛT : ∀ i, ∀ p ∈ T i, ∀ x y, Λ i p x y ∈ locOps p) (m : ℕ → Fin (m₀ + 1) → ZMod r)
    {B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j)) {Uc : Matrix L L ℂ}
    {Cop : Matrix (∀ i, X i) (∀ i, X i) ℂ} {sC : ℕ} (hC : D.IsFTGate Uc Cop sC)
    {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ} {f₀ : ℕ} (hB₀ : D.IsFTEC B₀ f₀) {v : L → ℂ}
    (hv : ∀ y, ∃ a : ℂ, Uc *ᵥ (eigProj Ubar (qmaj t fun i => ∑ p, m i p) *ᵥ y) = a • v)
    (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v
      (Cop *ᵥ (repProd (fun i => Out * round (Λ i) ((cb i).state tv) (m i) * In) B (2 * t) *ᵥ
        (B₀ *ᵥ ψ)))
      (f₀ + ((∑ i ∈ range (2 * t + 1), ((cb i).faults tv + (T i).card) +
        ∑ j ∈ range (2 * t), sB j) + sC)) :=
  IdealDecoder.IsMeasRound.repProd_correct_isFTPrep hI.pow_eq_one
    (fun i _ => hI.round_isMeasRound (m i) ((cb i).mem_filterSpace tv) (hΛ i) (hΛT i)) hB hC hB₀
    hv ψ

end Verified

end CtrlGadget

/-! ### Transversal implementations of order `r` with verified qudit cat states -/

section Transversal

open QuditCat QuditVerifiedCat

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {r : ℕ} [NeZero r] {m₀ : ℕ}

/-- **Lemma 13.5 (measurement form) for a transversal operator of order `r` of a stabilizer
code, with verified qudit cat states** (Gottesman, Lemma 13.5 and Section 12.1.3). As
`StabCode.Frame.catRoundsQ_isFTMeas`, the cat state of round `i` being the accepted output of a
branch `cb i` of the verified preparation with `tv` rounds of checks, read on the qubits of the
block through `e`. No hypothesis on the cat states remains. -/
theorem StabCode.Frame.catRoundsQ_verified_isFTMeas {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, IsUnit (W i))
    {Ubar : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * Ubar) (hr : Ubar ^ r = 1)
    (e : Fin (m₀ + 1) ≃ ι) (cb : ℕ → QVerCat r m₀) (tv : ℕ)
    {T T' : ℕ → Finset ι} {G : ℕ → ι → Matrix (F2 × ZMod r) (F2 × ZMod r) ℂ}
    (hG : ∀ i, ∀ j ∉ T i, G i j = 1) {M : ℕ → ι → Matrix (ZMod r) (ZMod r) ℂ}
    (hM : ∀ i, ∀ j ∉ T' i, M i j = 1) (m : ℕ → ι → ZMod r)
    {B : ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * t, (F.toIdealDecoder z hMin hd).IsFTEC (B j) (sB j)) :
    (F.toIdealDecoder z hMin hd).IsFTMeas (eigProj Ubar (qmaj t fun i => ∑ j, m i j))
      (repProd (fun i => QuditCat.round W (QuditVerifiedCat.reindex e ((cb i).state tv)) (G i)
        (M i) (m i)) B (2 * t))
      (∑ i ∈ range (2 * t + 1), ((cb i).faults tv + (T i).card + (T' i).card) +
        ∑ j ∈ range (2 * t), sB j) :=
  F.catRoundsQ_isFTMeas z hMin hd hW hU hr
    (fun i => QuditVerifiedCat.reindex_mem_filterSpace e ((cb i).mem_filterSpace tv)) hG hM m hB

/-- **Lemma 13.5 (preparation form) for a transversal operator of order `r` of a stabilizer
code, with verified qudit cat states**: an EC branch on any input, then the rounds of
`StabCode.Frame.catRoundsQ_verified_isFTMeas`, kept when the eigenspace of the reported value is
spanned by `v`, prepare `v` fault-tolerantly. -/
theorem StabCode.Frame.catRoundsQ_verified_isFTPrep {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, IsUnit (W i))
    {Ubar : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * Ubar) (hr : Ubar ^ r = 1)
    (e : Fin (m₀ + 1) ≃ ι) (cb : ℕ → QVerCat r m₀) (tv : ℕ)
    {T T' : ℕ → Finset ι} {G : ℕ → ι → Matrix (F2 × ZMod r) (F2 × ZMod r) ℂ}
    (hG : ∀ i, ∀ j ∉ T i, G i j = 1) {M : ℕ → ι → Matrix (ZMod r) (ZMod r) ℂ}
    (hM : ∀ i, ∀ j ∉ T' i, M i j = 1) (m : ℕ → ι → ZMod r)
    {B : ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * t, (F.toIdealDecoder z hMin hd).IsFTEC (B j) (sB j))
    {B₀ : Matrix (ι → F2) (ι → F2) ℂ} {f₀ : ℕ} (hB₀ : (F.toIdealDecoder z hMin hd).IsFTEC B₀ f₀)
    {v : (lam → F2) → ℂ}
    (hv : ∀ y, ∃ a : ℂ, eigProj Ubar (qmaj t fun i => ∑ j, m i j) *ᵥ y = a • v)
    (ψ : (ι → F2) → ℂ) :
    (F.toIdealDecoder z hMin hd).IsFTPrep v
      (repProd (fun i => QuditCat.round W (QuditVerifiedCat.reindex e ((cb i).state tv)) (G i)
        (M i) (m i)) B (2 * t) *ᵥ (B₀ *ᵥ ψ))
      (f₀ + (∑ i ∈ range (2 * t + 1), ((cb i).faults tv + (T i).card + (T' i).card) +
        ∑ j ∈ range (2 * t), sB j)) :=
  F.catRoundsQ_isFTPrep z hMin hd hW hU hr
    (fun i => QuditVerifiedCat.reindex_mem_filterSpace e ((cb i).mem_filterSpace tv)) hG hM m hB
    hB₀ hv ψ

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- **After the measurements of commuting operators the logical state is a joint eigenvector**
with the reported eigenvalues: `Ū_a Π̄_{k-1} ⋯ Π̄_0 = ω^{c_a} Π̄_{k-1} ⋯ Π̄_0`. -/
theorem QCode.IdealDecoder.mul_blockProjQ {L : Type} [Fintype L] [DecidableEq L]
    {Ubar : ℕ → Matrix L L ℂ} {t k : ℕ} (hr : ∀ a < k, Ubar a ^ r = 1)
    (hcomm : ∀ a < k, ∀ b < k, Commute (Ubar a) (Ubar b)) (oA : ℕ → ℕ → ZMod r) :
    ∀ a < k, Ubar a * IdealDecoder.blockProjQ oA Ubar t k =
      CliffordMeasurement.ω (qmaj t (oA a)) • IdealDecoder.blockProjQ oA Ubar t k := by
  induction k with
  | zero => intro a ha; omega
  | succ k ih =>
    intro a ha
    change Ubar a * (eigProj (Ubar k) (qmaj t (oA k)) * IdealDecoder.blockProjQ oA Ubar t k) =
      _ • (eigProj (Ubar k) (qmaj t (oA k)) * IdealDecoder.blockProjQ oA Ubar t k)
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with hak | rfl
    · have h1 : ∀ b : ZMod r, Commute (Ubar a) (zpowMod (Ubar k) b) := fun b =>
        (hcomm a ha k (by omega)).pow_right _
      have hc : Commute (Ubar a) (eigProj (Ubar k) (qmaj t (oA k))) := by
        rw [eigProj]
        exact (Commute.sum_right _ _ _ fun b _ => (h1 b).smul_right _).smul_right _
      rw [← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc,
        ih (fun b hb => hr b (by omega)) (fun b hb c hc => hcomm b (by omega) c (by omega)) a hak,
        Matrix.mul_smul]
    · rw [← Matrix.mul_assoc, CliffordMeasurement.mul_eigProj (hr a ha), Matrix.smul_mul]

/-- **Lemma 13.5 (Gottesman), post-selected clause, for a stabilizer code with transversal
implementations and verified cat states.** Let `|v⟩` be a logical state determined, up to a
scalar, by its eigenvalues `ω^{c_a}` under the operators `Ū_0, …, Ū_{k-1}` (`Ū_a^r = 1`), which
commute, and let `⨂ W a`, with invertible factors of any order, implement `Ū_a` on a stabilizer
code of distance at least `2 t + 1`. Start from an EC branch on any input and measure
`Ū_0, …, Ū_{k-1}` in sequence, each by `2 t + 1` rounds with verified cat states of order `r`
interleaved with EC branches, with arbitrary gate and readout faults. When the reported values are
`c_0, …, c_{k-1}` the output is a fault-tolerant preparation of `|v⟩`.

**Correction (commuting operators):** the book does not say that the `Ū_a` commute, but its
sequential measurements need it. The state `|00⟩` is the only state fixed by `Z ⊗ 1` and by the
controlled `X` from the second to the first qubit; these do not commute, and the outcomes `+1`,
`+1` of their measurements, in either order, leave other states as well. -/
theorem StabCode.Frame.lemma135_postselected {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t k : ℕ}
    (hd : S.DistGE (2 * t + 1)) {W : ℕ → ι → Matrix F2 F2 ℂ}
    (hW : ∀ a < k, ∀ i, IsUnit (W a i)) {Ubar : ℕ → Matrix (lam → F2) (lam → F2) ℂ}
    (hU : ∀ a < k, Matrix.piKron (W a) * F.encoderMatrix z = F.encoderMatrix z * Ubar a)
    (hr : ∀ a < k, Ubar a ^ r = 1) (hcomm : ∀ a < k, ∀ b < k, Commute (Ubar a) (Ubar b))
    {v : (lam → F2) → ℂ} {c : ℕ → ZMod r}
    (hv : ∀ y, (∀ a < k, Ubar a *ᵥ y = CliffordMeasurement.ω (c a) • y) → ∃ s : ℂ, y = s • v)
    (e : Fin (m₀ + 1) ≃ ι) (cb : ℕ → ℕ → QVerCat r m₀) (tv : ℕ)
    {T T' : ℕ → ℕ → Finset ι} {G : ℕ → ℕ → ι → Matrix (F2 × ZMod r) (F2 × ZMod r) ℂ}
    (hG : ∀ a i, ∀ j ∉ T a i, G a i j = 1) {M : ℕ → ℕ → ι → Matrix (ZMod r) (ZMod r) ℂ}
    (hM : ∀ a i, ∀ j ∉ T' a i, M a i j = 1) {m : ℕ → ℕ → ι → ZMod r}
    (hm : ∀ a < k, (qmaj t fun i => ∑ j, m a i j) = c a)
    {B : ℕ → ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sB : ℕ → ℕ → ℕ}
    (hB : ∀ a < k, ∀ j < 2 * t, (F.toIdealDecoder z hMin hd).IsFTEC (B a j) (sB a j))
    {B₀ : Matrix (ι → F2) (ι → F2) ℂ} {f₀ : ℕ} (hB₀ : (F.toIdealDecoder z hMin hd).IsFTEC B₀ f₀)
    (ψ : (ι → F2) → ℂ) :
    (F.toIdealDecoder z hMin hd).IsFTPrep v
      (IdealDecoder.measBlocks (fun a i => QuditCat.round (W a)
        (QuditVerifiedCat.reindex e ((cb a i).state tv)) (G a i) (M a i) (m a i)) B t k *ᵥ
          (B₀ *ᵥ ψ))
      (f₀ + IdealDecoder.blockFaults
        (fun a i => (cb a i).faults tv + (T a i).card + (T' a i).card) sB t k) := by
  have hL : ∀ a < k, (F.toIdealDecoder z hMin hd).IsLogicalOrder r (Matrix.piKron (W a))
      (Ubar a) := fun a ha => IdealDecoder.isLogicalOrder_piKron
    (D := F.toIdealDecoder z hMin hd) (hW a ha) (hU a ha) (hr a ha)
  refine IdealDecoder.measBlocksQ_isFTPrep (oA := fun a i => ∑ j, m a i j) hL
    (fun a ha i _ => QuditCat.round_isQuditRound (hW a ha) (m a i)
      (QuditVerifiedCat.reindex_mem_filterSpace e ((cb a i).mem_filterSpace tv)) (hG a i)
      (hM a i)) hB hB₀ (fun y => hv _ fun a ha => ?_) ψ
  rw [Matrix.mulVec_mulVec, IdealDecoder.mul_blockProjQ hr hcomm _ a ha, hm a ha,
    Matrix.smul_mulVec]

end Transversal

/-! ### The deterministic form of Lemma 13.5 for rounds of either kind -/

namespace Lemma135Derived

open HierarchyTeleportation

variable {lam : Type} [Fintype lam] [DecidableEq lam] {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ}
  {D : IdealDecoder C t (lam → F2)}

/-- **Lemma 13.5 (Gottesman), deterministic form, for rounds described by their action on
corrupted encoders.** Let `V ∈ C₃`, let `P_0, …, P_{k-1}` be a basis of the stabilizer of a
stabilizer state `|ξ⟩`, and let the code have a fault-tolerant gate branch `gad W` (with `sC`
faults) for every logical Clifford gate `W`. Measure the Clifford operators `U_a = V P_a V†` in
sequence, block `a` consisting of `2 t + 1` rounds of the measurement of `U_a`
(`IdealDecoder.IsMeasRound`: rounds of a transversal implementation, or of a fault-tolerant
controlled gadget by `CtrlGadget.IsFTCtrl.round_isMeasRound`, with verified cat states)
interleaved with EC. Then for the reported values there is a Pauli `Q` with that syndrome, the
correction `V Q V†` is a Clifford gate, and applying its gadget prepares `V |ξ⟩` fault-tolerantly
from any input, whatever the outcomes. -/
theorem lemma135_deterministic_of_isMeasRound {V : Matrix.unitaryGroup (lam → F2) ℂ}
    (hV3 : V ∈ Clifford.hierarchy lam 3) {S : StabCode lam} {k : ℕ} {M : ℕ → Pauli lam}
    (hM : S.IsBasis fun i : Fin k => M i) (hS : S.numLogical = 0) {ξ : (lam → F2) → ℂ}
    (hξ : ξ ∈ S.codeSpace) (hξ0 : ξ ≠ 0)
    (gad : Matrix.unitaryGroup (lam → F2) ℂ → Matrix (∀ i, X i) (∀ i, X i) ℂ) {sC : ℕ}
    (hgad : ∀ W ∈ Clifford lam, D.IsFTGate (W : Matrix (lam → F2) (lam → F2) ℂ) (gad W) sC)
    {A B : ℕ → ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ → ℕ} {oA : ℕ → ℕ → ZMod 2}
    (hA : ∀ a < k, ∀ i ≤ 2 * t, D.IsMeasRound
      (conjOps (V : Matrix (lam → F2) (lam → F2) ℂ) M a) (sA a i) (oA a i) (A a i))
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
  exact IdealDecoder.measBlocks_correct_isFTPrep_of_isMeasRound
    (fun a ha => by
      rw [pow_two, conjOps_mul_self V.property (S.isHermitian (hM.isGeneratedBy.mem ⟨a, ha⟩))])
    hA hB hC hB₀ (fun y => correction_mulVec V.property hM.isGeneratedBy hS hξ hξ0 oA hQ y) ψ

end Lemma135Derived

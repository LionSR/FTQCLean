/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lemma135.ControlledGadget

/-!
# Cat-state measurement rounds of gadgets with selected gates

The last part of the proof of Lemma 13.5 measures a logical operator `Ū` of order `r` that has a
fault-tolerant gadget by attaching one qudit of a verified cat state to each gate of the gadget.
`FTQCLean.FT.Lemma135.ControlledGadget` treats gadgets that are ordered products of gates on one
register, each gate switched on by its cat qudit. Here the gadget is any multilinear function of
the operators of its locations, the locations form two groups whose operators may live in
different spaces (for instance operators on an ancilla register and operators on the blocks of a
teleportation), and the cat qudit of a location *selects* its operator: the value `a` selects
`Γ p a`. Gates that are switched on (`Γ p a = g^a`), gates chosen between two alternatives, and
phases depending on `a` are all of this kind.

* `MuxRound.round₂`: the Kraus operator of one round, for a cat state `γ` and a readout `m`.
* `MuxRound.IsMuxFT`: the hypothesis on the gadget. For every cat value `a`, with arbitrary
  operators of the locations of a set `A` in place of the selected ones, the gadget is a
  fault-tolerant gate gadget for `Ū^a` with `s₀ + #A` faults; and when `s₀ = 0` the fault-free
  gadgets act on the code as `λ Ū^a` with one scalar `λ` for all `a`.
* `MuxRound.IsMuxFT.round₂_isMeasRound`: a round with a cat state passing the `s`-filter of the
  cat code and faults at the locations `T` is a round of the measurement of `Ū`
  (`QCode.IdealDecoder.IsMeasRound`) with `s₀ + s + #T` faults reporting `∑ m`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Lemma 13.5 and its proof (the paragraphs on gadgets that are not transversal),
Section 12.1.3, Definitions 10.10–10.12 and 10.15.
-/

open Finset Matrix QCode
open CliffordMeasurement (ω eigProj zpowMod)

namespace MuxRound

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]
  {r : ℕ} [NeZero r] {Ls Lc : Type} [Fintype Ls] [DecidableEq Ls] [Fintype Lc] [DecidableEq Lc]
  {Vs Vc Ws Wc : Type} [AddCommGroup Vs] [Module ℂ Vs] [AddCommGroup Vc] [Module ℂ Vc]
  [AddCommGroup Ws] [Module ℂ Ws] [AddCommGroup Wc] [Module ℂ Wc]

/-- **The Kraus operator of one round of the cat-state measurement of a gadget with selected
gates**, for the cat state `γ` (one qudit per location) and the readout record `m` (after the
inverse Fourier transforms). The gadget is `B (Ψs Ns) (Ψc Nc)` for the operators `Ns`, `Nc` of
its two groups of locations; location `p` and its cat qudit are described by the cat-basis matrix
elements `Λ p x y`, so the round is `∑_c γ(c) B(Ψs(∑_x ⟨m_p|F†|x⟩ Λs p x (c p)), Ψc(⋯))`. -/
noncomputable def round₂ (B : Ws →ₗ[ℂ] Wc →ₗ[ℂ] Matrix (∀ i, X i) (∀ i, X i) ℂ)
    (Ψs : MultilinearMap (RingHom.id ℂ) (fun _ : Ls => Vs) Ws)
    (Ψc : MultilinearMap (RingHom.id ℂ) (fun _ : Lc => Vc) Wc)
    (Λs : Ls → ZMod r → ZMod r → Vs) (Λc : Lc → ZMod r → ZMod r → Vc)
    (γ : (Ls ⊕ Lc → ZMod r) → ℂ) (m : Ls ⊕ Lc → ZMod r) : Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  ∑ c, γ c • B (Ψs fun p => ∑ x, QuditCat.qAmp (m (Sum.inl p)) x • Λs p x (c (Sum.inl p)))
    (Ψc fun p => ∑ x, QuditCat.qAmp (m (Sum.inr p)) x • Λc p x (c (Sum.inr p)))

/-- A fault-free location with selected operators `Γp`: `Λp x y = δ_{x y} Γp y`. -/
def IsCleanAt {V : Type} [Zero V] (Γp : ZMod r → V) (Λp : ZMod r → ZMod r → V) : Prop :=
  ∀ x y, Λp x y = if x = y then Γp y else 0

/-- **A fault-tolerant gadget for the logical operator `Ū` of order `r` with gates selected by
cat qudits** (Gottesman, proof of Lemma 13.5, last part). `Γs p a`, `Γc p a` are the operators of
the locations at the cat value `a`, and `locS p`, `locC p` the spaces of operators of the
locations. With arbitrary operators of the locations of `As`, `Ac` in place of the selected ones,
the gadget is a fault-tolerant gate gadget for `Ū^a` with `s₀ + #As + #Ac` faults (`s₀` counts
the faults of the parts of the gadget that do not depend on the cat). When `s₀ = 0`, the
fault-free gadgets act on the code as `λ Ū^a`, the scalar `λ` being the same for all `a`. -/
structure IsMuxFT (D : IdealDecoder C t L) (Ubar : Matrix L L ℂ)
    (B : Ws →ₗ[ℂ] Wc →ₗ[ℂ] Matrix (∀ i, X i) (∀ i, X i) ℂ)
    (Ψs : MultilinearMap (RingHom.id ℂ) (fun _ : Ls => Vs) Ws)
    (Ψc : MultilinearMap (RingHom.id ℂ) (fun _ : Lc => Vc) Wc)
    (Γs : Ls → ZMod r → Vs) (Γc : Lc → ZMod r → Vc)
    (locS : Ls → Submodule ℂ Vs) (locC : Lc → Submodule ℂ Vc) (s₀ : ℕ) : Prop where
  pow_eq_one : Ubar ^ r = 1
  mem_s : ∀ p a, Γs p a ∈ locS p
  mem_c : ∀ p a, Γc p a ∈ locC p
  clean : s₀ = 0 → ∃ lam : ℂ, ∀ a : ZMod r,
    B (Ψs fun p => Γs p a) (Ψc fun p => Γc p a) * D.enc.toMatrix =
      lam • (D.enc.toMatrix * zpowMod Ubar a)
  faultProp : ∀ (As : Finset Ls) (Ac : Finset Lc) (a : ZMod r) (Rs : Ls → Vs) (Rc : Lc → Vc),
    (∀ p ∉ As, Rs p = Γs p a) → (∀ p ∈ As, Rs p ∈ locS p) →
    (∀ p ∉ Ac, Rc p = Γc p a) → (∀ p ∈ Ac, Rc p ∈ locC p) →
      D.IsFTGate (zpowMod Ubar a) (B (Ψs Rs) (Ψc Rc)) (s₀ + As.card + Ac.card)

variable {D : IdealDecoder C t L} {Ubar : Matrix L L ℂ}
  {B : Ws →ₗ[ℂ] Wc →ₗ[ℂ] Matrix (∀ i, X i) (∀ i, X i) ℂ}
  {Ψs : MultilinearMap (RingHom.id ℂ) (fun _ : Ls => Vs) Ws}
  {Ψc : MultilinearMap (RingHom.id ℂ) (fun _ : Lc => Vc) Wc}
  {Γs : Ls → ZMod r → Vs} {Γc : Lc → ZMod r → Vc}
  {locS : Ls → Submodule ℂ Vs} {locC : Lc → Submodule ℂ Vc} {s₀ : ℕ}

/-- **The character sum of a fault-free round**: the readout amplitudes `∏_p ⟨m_p|F†|a⟩` of the
cat value `a`, weighted by the eigenvalue `ω^{a c}`, sum to zero over `a` unless `c = ∑ m`. -/
theorem sum_prod_qAmp_mul_ω {P : Type} [Fintype P] (m : P → ZMod r) {c : ZMod r}
    (hc : ∑ p, m p ≠ c) : ∑ a : ZMod r, (∏ p, QuditCat.qAmp (m p) a) * ω (a * c) = 0 := by
  have h : ∀ a : ZMod r, (∏ p, QuditCat.qAmp (m p) a) * ω (a * c) =
      ((Real.sqrt r : ℝ) : ℂ)⁻¹ ^ Fintype.card P * ω (a * (c - ∑ p, m p)) := by
    intro a
    simp only [QuditCat.qAmp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← CliffordMeasurement.addChar_sum, mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring
  rw [Finset.sum_congr rfl fun a _ => h a, ← Finset.mul_sum, CliffordMeasurement.sum_mulShift_ω,
    ite_eq_right_iff.2 fun h => absurd (sub_eq_zero.1 h).symm hc, mul_zero]

omit [DecidableEq ι] [∀ i, DecidableEq (X i)] [Fintype ι] [∀ i, Fintype (X i)] in
/-- **A round with errors `⨂ N p` on the cat qudits, cat value by cat value**: the round is the
sum over the cat values `a` of the gadget with the operator `∑_y N_p(y, a) ∑_x ⟨m_p|F†|x⟩ Λ p x y`
at location `p`. -/
theorem round₂_piKron_catVec (B : Ws →ₗ[ℂ] Wc →ₗ[ℂ] Matrix (∀ i, X i) (∀ i, X i) ℂ)
    (Ψs : MultilinearMap (RingHom.id ℂ) (fun _ : Ls => Vs) Ws)
    (Ψc : MultilinearMap (RingHom.id ℂ) (fun _ : Lc => Vc) Wc)
    (Λs : Ls → ZMod r → ZMod r → Vs) (Λc : Lc → ZMod r → ZMod r → Vc)
    (N : Ls ⊕ Lc → Matrix (ZMod r) (ZMod r) ℂ) (m : Ls ⊕ Lc → ZMod r) :
    round₂ B Ψs Ψc Λs Λc (Matrix.piKron N *ᵥ QuditCat.catVec r (Ls ⊕ Lc)) m =
      ∑ a : ZMod r,
        B (Ψs fun p => ∑ y, N (Sum.inl p) y a •
            ∑ x, QuditCat.qAmp (m (Sum.inl p)) x • Λs p x y)
          (Ψc fun p => ∑ y, N (Sum.inr p) y a •
            ∑ x, QuditCat.qAmp (m (Sum.inr p)) x • Λc p x y) := by
  have hγ : ∀ c, (Matrix.piKron N *ᵥ QuditCat.catVec r (Ls ⊕ Lc)) c =
      ∑ a, ∏ p, N p (c p) a := by
    intro c
    rw [QuditCat.catVec_eq_sum_blockVec, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [piKron_mulVec_blockVec, blockVec_apply]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have key : ∀ (Fs : Ls → ZMod r → Vs) (Fc : Lc → ZMod r → Vc),
      ∑ c : Ls ⊕ Lc → ZMod r, (∑ a, ∏ p, N p (c p) a) •
          B (Ψs fun p => Fs p (c (Sum.inl p))) (Ψc fun p => Fc p (c (Sum.inr p))) =
        ∑ a, B (Ψs fun p => ∑ y, N (Sum.inl p) y a • Fs p y)
          (Ψc fun p => ∑ y, N (Sum.inr p) y a • Fc p y) := by
    intro Fs Fc
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [MultilinearMap.map_sum, MultilinearMap.map_smul_univ, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul, RingHom.id_apply]
    rw [← (Equiv.sumArrowEquivProdArrow Ls Lc (ZMod r)).symm.sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun yc _ => Finset.sum_congr rfl fun ys _ => ?_
    rw [Fintype.prod_sum_type, mul_comm]
    rfl
  simp only [round₂, hγ]
  exact key (fun p y => ∑ x, QuditCat.qAmp (m (Sum.inl p)) x • Λs p x y)
    (fun p y => ∑ x, QuditCat.qAmp (m (Sum.inr p)) x • Λc p x y)

-- SKEL unit=g13.td_round size=M route=as IsFTCtrl.round_piKron_catVec_isMeasRound; kill by clean
/-- **A round of a fault-tolerant gadget with selected gates, with errors `⨂ N p` on the cat
qudits of `S`** and faults at `T`, is a round of the measurement of `Ū` with `s₀ + #S + #T`
faults reporting `∑ m`. -/
theorem IsMuxFT.round₂_piKron_catVec_isMeasRound [Nonempty L]
    (hI : IsMuxFT (r := r) D Ubar B Ψs Ψc Γs Γc locS locC s₀) (m : Ls ⊕ Lc → ZMod r)
    {S : Finset (Ls ⊕ Lc)} (N : Ls ⊕ Lc → Matrix (ZMod r) (ZMod r) ℂ) (hN : ∀ p ∉ S, N p = 1)
    {T : Finset (Ls ⊕ Lc)} {Λs : Ls → ZMod r → ZMod r → Vs} {Λc : Lc → ZMod r → ZMod r → Vc}
    (hΛs : ∀ p, Sum.inl p ∉ T → IsCleanAt (Γs p) (Λs p))
    (hΛsT : ∀ p, Sum.inl p ∈ T → ∀ x y, Λs p x y ∈ locS p)
    (hΛc : ∀ p, Sum.inr p ∉ T → IsCleanAt (Γc p) (Λc p))
    (hΛcT : ∀ p, Sum.inr p ∈ T → ∀ x y, Λc p x y ∈ locC p) :
    D.IsMeasRound Ubar (s₀ + S.card + T.card) (∑ p, m p)
      (round₂ B Ψs Ψc Λs Λc (Matrix.piKron N *ᵥ QuditCat.catVec r (Ls ⊕ Lc)) m) := by
  sorry

-- SKEL unit=g13.td_round size=S route=as IsFTCtrl.round_isMeasRound, linear in γ
/-- **One round of a fault-tolerant gadget with selected gates, with a cat state passing the
`s`-filter of the qudit cat code** (for example a verified cat with `s` faults) and faults at the
locations `T`, is a round of the measurement of `Ū` with `s₀ + s + #T` faults reporting `∑ m`:
an error of a cat qudit reaches the gadget through the location of that qudit only, as a fault
of that location would. -/
theorem IsMuxFT.round₂_isMeasRound [Nonempty L]
    (hI : IsMuxFT (r := r) D Ubar B Ψs Ψc Γs Γc locS locC s₀) (m : Ls ⊕ Lc → ZMod r) {s : ℕ}
    {γ : (Ls ⊕ Lc → ZMod r) → ℂ}
    (hγ : γ ∈ filterSpace (X := fun _ : Ls ⊕ Lc => ZMod r) (QuditCat.catCode r (Ls ⊕ Lc)) s)
    {T : Finset (Ls ⊕ Lc)} {Λs : Ls → ZMod r → ZMod r → Vs} {Λc : Lc → ZMod r → ZMod r → Vc}
    (hΛs : ∀ p, Sum.inl p ∉ T → IsCleanAt (Γs p) (Λs p))
    (hΛsT : ∀ p, Sum.inl p ∈ T → ∀ x y, Λs p x y ∈ locS p)
    (hΛc : ∀ p, Sum.inr p ∉ T → IsCleanAt (Γc p) (Λc p))
    (hΛcT : ∀ p, Sum.inr p ∈ T → ∀ x y, Λc p x y ∈ locC p) :
    D.IsMeasRound Ubar (s₀ + s + T.card) (∑ p, m p) (round₂ B Ψs Ψc Λs Λc γ m) := by
  sorry

end MuxRound

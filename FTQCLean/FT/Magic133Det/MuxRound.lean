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
open CliffordMeasurement (eigProj zpowMod)
open ZMod (stdAddChar)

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

/-- **A fault-tolerant gadget for the powers of the logical operator `Ū` with gates selected by
cat qudits with `r` values** (Gottesman, proof of Lemma 13.5, last part). `Γs p a`, `Γc p a` are
the operators of the locations at the cat value `a`, and `locS p`, `locC p` the spaces of
operators of the locations. With arbitrary operators of the locations of `As`, `Ac` in place of
the selected ones, the gadget is a fault-tolerant gate gadget for `Ū^a` with `s₀ + #As + #Ac`
faults (`s₀` counts the faults of the parts of the gadget that do not depend on the cat). When
`s₀ = 0`, the fault-free gadgets act on the code as `λ Ū^a`, the scalar `λ` being the same for
all `a`. -/
structure IsMuxFT (D : IdealDecoder C t L) (Ubar : Matrix L L ℂ)
    (B : Ws →ₗ[ℂ] Wc →ₗ[ℂ] Matrix (∀ i, X i) (∀ i, X i) ℂ)
    (Ψs : MultilinearMap (RingHom.id ℂ) (fun _ : Ls => Vs) Ws)
    (Ψc : MultilinearMap (RingHom.id ℂ) (fun _ : Lc => Vc) Wc)
    (Γs : Ls → ZMod r → Vs) (Γc : Lc → ZMod r → Vc)
    (locS : Ls → Submodule ℂ Vs) (locC : Lc → Submodule ℂ Vc) (s₀ : ℕ) : Prop where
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
    (hc : ∑ p, m p ≠ c) : ∑ a : ZMod r, (∏ p, QuditCat.qAmp (m p) a) * stdAddChar (a * c) = 0 := by
  have h : ∀ a : ZMod r, (∏ p, QuditCat.qAmp (m p) a) * stdAddChar (a * c) =
      ((Real.sqrt r : ℝ) : ℂ)⁻¹ ^ Fintype.card P * stdAddChar (a * (c - ∑ p, m p)) := by
    intro a
    simp only [QuditCat.qAmp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← AddChar.map_sum_eq_prod, mul_assoc, ← AddChar.map_add_eq_mul]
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

/-- **One group of locations at the cat value `a`**: when the cat errors `N p` are trivial off
`A` and the location operators `Λ p` are fault-free off `A` (and operators of the locations on
`A`), the argument `p ↦ ∑_y N_p(y, a) ∑_x ⟨μ_p|F†|x⟩ Λ p x y` of the multilinear map `Ψ` gives
`∏_{p ∉ A} ⟨μ_p|F†|a⟩` times the value of `Ψ` at an argument equal to the selected operator
`Γ p a` off `A` and lying in the space of operators of location `p` on `A`. -/
theorem exists_map_readout_eq_smul {P V W : Type} [Fintype P] [DecidableEq P] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (Ψ : MultilinearMap (RingHom.id ℂ) (fun _ : P => V) W) {Γ : P → ZMod r → V}
    {loc : P → Submodule ℂ V} (hΓ : ∀ p a, Γ p a ∈ loc p) (μ : P → ZMod r) {A : Finset P}
    {N : P → Matrix (ZMod r) (ZMod r) ℂ} (hN : ∀ p ∉ A, N p = 1)
    {Λ : P → ZMod r → ZMod r → V}
    (hΛ : ∀ p, IsCleanAt (Γ p) (Λ p) ∨ p ∈ A ∧ ∀ x y, Λ p x y ∈ loc p) (a : ZMod r) :
    ∃ R : P → V, Ψ (fun p => ∑ y, N p y a • ∑ x, QuditCat.qAmp (μ p) x • Λ p x y) =
        (∏ p, if p ∈ A then 1 else QuditCat.qAmp (μ p) a) • Ψ R ∧
      (∀ p ∉ A, R p = Γ p a) ∧ ∀ p ∈ A, R p ∈ loc p := by
  have hclean : ∀ p, IsCleanAt (Γ p) (Λ p) → ∀ y,
      ∑ x, QuditCat.qAmp (μ p) x • Λ p x y = QuditCat.qAmp (μ p) y • Γ p y := by
    intro p hp y
    simp only [hp _ y, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hmem : ∀ p ∈ A, ∀ y, ∑ x, QuditCat.qAmp (μ p) x • Λ p x y ∈ loc p := by
    intro p _ y
    rcases hΛ p with hp | ⟨-, hp⟩
    · rw [hclean p hp]
      exact Submodule.smul_mem _ _ (hΓ p y)
    · exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (hp x y)
  refine ⟨fun p => if p ∈ A then ∑ y, N p y a • ∑ x, QuditCat.qAmp (μ p) x • Λ p x y
    else Γ p a, ?_, fun p hp => by simp [hp], fun p hp => ?_⟩
  · have h := Ψ.map_smul_univ (fun p => if p ∈ A then 1 else QuditCat.qAmp (μ p) a)
      (fun p => if p ∈ A then ∑ y, N p y a • ∑ x, QuditCat.qAmp (μ p) x • Λ p x y else Γ p a)
    simp only [RingHom.id_apply] at h
    rw [← h]
    refine congrArg Ψ (funext fun p => ?_)
    split_ifs with hp
    · rw [one_smul]
    · obtain hc | ⟨hpA, -⟩ := hΛ p
      · simp only [hN p hp, Matrix.one_apply, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hclean p hc]
      · exact absurd hpA hp
  · simp only [hp, ↓reduceIte]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (hmem p hp y)

/-- **A round of a fault-tolerant gadget with selected gates, with errors `⨂ N p` on the cat
qudits of `S`** and faults at `T`, is a round of the measurement of `Ū` with `s₀ + #S + #T`
faults reporting `∑ m`. -/
theorem IsMuxFT.round₂_piKron_catVec_isMeasRound [Nonempty L] (hpow : Ubar ^ r = 1)
    (hI : IsMuxFT (r := r) D Ubar B Ψs Ψc Γs Γc locS locC s₀) (m : Ls ⊕ Lc → ZMod r)
    {S : Finset (Ls ⊕ Lc)} (N : Ls ⊕ Lc → Matrix (ZMod r) (ZMod r) ℂ) (hN : ∀ p ∉ S, N p = 1)
    {T : Finset (Ls ⊕ Lc)} {Λs : Ls → ZMod r → ZMod r → Vs} {Λc : Lc → ZMod r → ZMod r → Vc}
    (hΛs : ∀ p, Sum.inl p ∉ T → IsCleanAt (Γs p) (Λs p))
    (hΛsT : ∀ p, Sum.inl p ∈ T → ∀ x y, Λs p x y ∈ locS p)
    (hΛc : ∀ p, Sum.inr p ∉ T → IsCleanAt (Γc p) (Λc p))
    (hΛcT : ∀ p, Sum.inr p ∈ T → ∀ x y, Λc p x y ∈ locC p) :
    D.IsMeasRound Ubar (s₀ + S.card + T.card) (∑ p, m p)
      (round₂ B Ψs Ψc Λs Λc (Matrix.piKron N *ᵥ QuditCat.catVec r (Ls ⊕ Lc)) m) := by
  set As := (S ∪ T).toLeft
  set Ac := (S ∪ T).toRight
  have hNs : ∀ p ∉ As, N (Sum.inl p) = 1 := fun p hp =>
    hN _ fun h => hp (Finset.mem_toLeft.2 (Finset.mem_union_left _ h))
  have hNc : ∀ p ∉ Ac, N (Sum.inr p) = 1 := fun p hp =>
    hN _ fun h => hp (Finset.mem_toRight.2 (Finset.mem_union_left _ h))
  have hΛs' : ∀ p, IsCleanAt (Γs p) (Λs p) ∨ p ∈ As ∧ ∀ x y, Λs p x y ∈ locS p := fun p =>
    if h : Sum.inl p ∈ T then Or.inr ⟨Finset.mem_toLeft.2 (Finset.mem_union_right _ h), hΛsT p h⟩
    else Or.inl (hΛs p h)
  have hΛc' : ∀ p, IsCleanAt (Γc p) (Λc p) ∨ p ∈ Ac ∧ ∀ x y, Λc p x y ∈ locC p := fun p =>
    if h : Sum.inr p ∈ T then Or.inr ⟨Finset.mem_toRight.2 (Finset.mem_union_right _ h), hΛcT p h⟩
    else Or.inl (hΛc p h)
  choose Rs hRs hRsoff hRson using
    exists_map_readout_eq_smul Ψs hI.mem_s (fun p => m (Sum.inl p)) hNs hΛs'
  choose Rc hRc hRcoff hRcon using
    exists_map_readout_eq_smul Ψc hI.mem_c (fun p => m (Sum.inr p)) hNc hΛc'
  set cs : ZMod r → ℂ := fun a => ∏ p, if p ∈ As then 1 else QuditCat.qAmp (m (Sum.inl p)) a
  set cc : ZMod r → ℂ := fun a => ∏ p, if p ∈ Ac then 1 else QuditCat.qAmp (m (Sum.inr p)) a
  have hK : round₂ B Ψs Ψc Λs Λc (Matrix.piKron N *ᵥ QuditCat.catVec r (Ls ⊕ Lc)) m =
      ∑ a, (cs a * cc a) • B (Ψs (Rs a)) (Ψc (Rc a)) := by
    rw [round₂_piKron_catVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hRs a, hRc a, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  have hP : ∀ a c : ZMod r, zpowMod Ubar a * eigProj Ubar c = stdAddChar (a * c) • eigProj Ubar c :=
    CliffordMeasurement.zpowMod_mul_eigProj hpow
  have hcard : As.card + Ac.card ≤ S.card + T.card :=
    (Finset.card_toLeft_add_card_toRight).trans_le (Finset.card_union_le _ _)
  refine ⟨fun w hw G hG c => ?_, fun hs c hc => ?_⟩
  · choose G' hG' hGR using fun a : ZMod r =>
      (hI.faultProp As Ac a (Rs a) (Rc a) (hRsoff a) (hRson a) (hRcoff a)
        (hRcon a)).exists_mul_enc D (by omega) hG
    refine ⟨∑ a, (cs a * cc a * stdAddChar (a * c)) • G' a, Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (siteErrors_mono (by omega) (hG' a)), ?_⟩
    rw [hK]
    simp only [Matrix.sum_mul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hGR a, Matrix.mul_assoc, hP, Matrix.mul_smul, smul_smul]
  · obtain ⟨lam, hlam⟩ := hI.clean (by omega)
    have hA : S ∪ T = ∅ := by
      rw [← Finset.card_eq_zero]
      have := Finset.card_union_le S T
      omega
    have hRs0 : ∀ a, Rs a = fun p => Γs p a := fun a => funext fun p =>
      hRsoff a p (by simp [As, hA])
    have hRc0 : ∀ a, Rc a = fun p => Γc p a := fun a => funext fun p =>
      hRcoff a p (by simp [Ac, hA])
    have hterm : ∀ a, (cs a * cc a) • B (Ψs (Rs a)) (Ψc (Rc a)) * D.enc.toMatrix *
        eigProj Ubar c = (lam * ((∏ p, QuditCat.qAmp (m p) a) * stdAddChar (a * c))) •
          (D.enc.toMatrix * eigProj Ubar c) := by
      intro a
      rw [hRs0, hRc0, Matrix.smul_mul, Matrix.smul_mul, hlam, Matrix.smul_mul, Matrix.mul_assoc,
        hP, Matrix.mul_smul, smul_smul, smul_smul, Fintype.prod_sum_type]
      simp only [cs, cc, As, Ac, hA, mem_toLeft, mem_toRight, notMem_empty, ↓reduceIte]
      refine congrArg (· • (D.enc.toMatrix * eigProj Ubar c)) ?_
      ring
    rw [hK, Matrix.sum_mul, Matrix.sum_mul, Finset.sum_congr rfl fun a _ => hterm a,
      ← Finset.sum_smul, ← Finset.mul_sum, sum_prod_qAmp_mul_ω m hc, mul_zero, zero_smul]

/-- **One round of a fault-tolerant gadget with selected gates, with a cat state passing the
`s`-filter of the qudit cat code** (for example a verified cat with `s` faults) and faults at the
locations `T`, is a round of the measurement of `Ū` with `s₀ + s + #T` faults reporting `∑ m`:
an error of a cat qudit reaches the gadget through the location of that qudit only, as a fault
of that location would. -/
theorem IsMuxFT.round₂_isMeasRound [Nonempty L] (hpow : Ubar ^ r = 1)
    (hI : IsMuxFT (r := r) D Ubar B Ψs Ψc Γs Γc locS locC s₀) (m : Ls ⊕ Lc → ZMod r) {s : ℕ}
    {γ : (Ls ⊕ Lc → ZMod r) → ℂ}
    (hγ : γ ∈ filterSpace (X := fun _ : Ls ⊕ Lc => ZMod r) (QuditCat.catCode r (Ls ⊕ Lc)) s)
    {T : Finset (Ls ⊕ Lc)} {Λs : Ls → ZMod r → ZMod r → Vs} {Λc : Lc → ZMod r → ZMod r → Vc}
    (hΛs : ∀ p, Sum.inl p ∉ T → IsCleanAt (Γs p) (Λs p))
    (hΛsT : ∀ p, Sum.inl p ∈ T → ∀ x y, Λs p x y ∈ locS p)
    (hΛc : ∀ p, Sum.inr p ∉ T → IsCleanAt (Γc p) (Λc p))
    (hΛcT : ∀ p, Sum.inr p ∈ T → ∀ x y, Λc p x y ∈ locC p) :
    D.IsMeasRound Ubar (s₀ + s + T.card) (∑ p, m p) (round₂ B Ψs Ψc Λs Λc γ m) := by
  let K : ((Ls ⊕ Lc → ZMod r) → ℂ) →ₗ[ℂ] Matrix (∀ i, X i) (∀ i, X i) ℂ :=
    { toFun := fun γ => round₂ B Ψs Ψc Λs Λc γ m
      map_add' := fun γ γ' => by
        simp only [round₂, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c γ => by
        simp only [round₂, Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum,
          RingHom.id_apply] }
  set P := (D.measRoundSpace Ubar (s₀ + s + T.card) (∑ p, m p)).comap K
  let ev : Matrix (Ls ⊕ Lc → ZMod r) (Ls ⊕ Lc → ZMod r) ℂ →ₗ[ℂ] ((Ls ⊕ Lc → ZMod r) → ℂ) :=
    { toFun := fun E => E *ᵥ QuditCat.catVec r (Ls ⊕ Lc)
      map_add' := fun E E' => Matrix.add_mulVec E E' _
      map_smul' := fun c E => Matrix.smul_mulVec c E _ }
  have hgen : siteErrors (fun _ : Ls ⊕ Lc => ZMod r) s ≤ P.comap ev := by
    refine iSup_le fun S => ?_
    rw [supportedOperators_eq_span_piKron, Submodule.span_le]
    rintro _ ⟨N, rfl⟩
    exact (hI.round₂_piKron_catVec_isMeasRound hpow m (S := S.val)
      (fun p => if p ∈ S.val then N p else 1) (fun p hp => by simp [hp]) hΛs hΛsT hΛc
      hΛcT).mono (by have := S.property; omega)
  have hle : filterSpace (X := fun _ : Ls ⊕ Lc => ZMod r)
      (QuditCat.catCode r (Ls ⊕ Lc)) s ≤ P := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨E, hE, ψ, hψ, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hψ
    rw [Matrix.mulVec_smul]
    exact P.smul_mem a (hgen hE)
  exact hle hγ

end MuxRound

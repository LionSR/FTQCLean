/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/


import FTQCLean.Machine.Transport.RailProcess
import FTQCLean.Machine.Transport.RailGradient

/-!
# Smooth fields and the per-round residual budget

A time slice can contain a sum of integrated profiles in moving
coordinates. Only their highest horizontal derivative and the
aggregate error of the active stencil are charged. The profile
may depend on the bath state and the trajectory of the primary.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome
open scoped MatrixOrder Kronecker ComplexOrder

namespace AtomArray.Transport.Rail

noncomputable section

open Cat Cat.Contacts

variable {M Q P : Type} [Fintype M] {n s k : ℕ}

namespace Stencil

variable (S : Stencil M n k)

/-- Response to a unit bound on the highest derivative. -/
structure Sensitivity (κ : ℝ) : Prop where
  nonneg : 0 ≤ κ
  bound : ∀ {f : ℝ → ℝ} {C : ℝ}, ContDiff ℝ k f → (∀ x, ‖iteratedDeriv k f x‖ ≤ C) →
    ∀ i : Fin n, ‖f 0 + ∑ b, Collective.spin (S.word b) * f (3 * (S.seat i b : ℝ))‖ ≤ κ * C

theorem taylor_sensitivity (hn : 0 < n) (hk : 0 < k) : S.Sensitivity S.factor := by
  constructor
  · have hm : Nonempty M := by
      by_contra! h
      have he := S.balanced 1 (by simpa using hk) 0 1 ⟨0,hn⟩
      simp at he
    have hr := (S.radius_bounds ⟨0,hn⟩ (Classical.choice hm)).1
    unfold factor
    positivity
  · intro f C hf hm i
    simpa only [zero_add] using S.error hk hf hm 0 i

variable {S : Stencil M (s + 3) k} {κ C D δ ε : ℝ} {t : Fin (s + 3)}

local notation "R" => Stack.Atoms Q P s M
local notation "A" => Q ⊕ W P s

/-- An approximating profile sampled at the active partners of each
primary. The fit is independent across primaries. Parked partners
are unrestricted. The last bound is the total error of the fit. -/
def Smooth (S : Stencil M (s + 3) k) (t : Fin (s + 3)) (C δ : ℝ) (θ : R → ℝ) : Prop :=
  ∀ a : A, ∃ f : ℝ → ℝ, ContDiff ℝ k f ∧ (∀ x, ‖iteratedDeriv k f x‖ ≤ C) ∧
    ‖θ (.inl a) - f 0‖ +
      ∑ b, ‖θ (.inr (b, allocate t a)) - f (3 * (S.seat (level (allocate t a)) b : ℝ))‖ ≤ δ

theorem smooth_sample {p : R → Point} (hp : S.Aligned p) (t : Fin (s + 3))
    {f : ℤ → ℝ → ℝ} (hf : ∀ y, ContDiff ℝ k (f y))
    (hm : ∀ y x, ‖iteratedDeriv k (f y) x‖ ≤ C) :
    S.Smooth t C 0 (sample p f) := by
  intro a
  let u := p (.inl a)
  refine ⟨fun x => f u.2 (u.1 + x), (hf _).comp (contDiff_const.add contDiff_id), ?_, ?_⟩
  · intro x
    rw [iteratedDeriv_comp_const_add]
    exact hm _ _
  · have h (b : M) : p (.inr (b, allocate t a)) =
        p (.inl a) + (3 * (S.seat (level (allocate t a)) b : ℤ), 0) := by
      have he := sub_eq_iff_eq_add.mp (hp b (allocate t a))
      rwa [primaryOf_allocate, add_comm] at he
    simp [u, sample, h]

variable {θ φ : Stack.Atoms Q P s M → ℝ}

private theorem sub_add_le (x y a b : ℝ) :
    ‖x + y - (a + b)‖ ≤ ‖x - a‖ + ‖y - b‖ := by
  rw [add_sub_add_comm]
  exact norm_add_le _ _

theorem Smooth.add (h : S.Smooth t C δ θ) (g : S.Smooth t D ε φ) :
    S.Smooth t (C + D) (δ + ε) (θ + φ) := by
  intro a
  obtain ⟨u,hu,hu',hu''⟩ := h a
  obtain ⟨v,hv,hv',hv''⟩ := g a
  refine ⟨u + v,hu.add hv, ?_, ?_⟩
  · intro x
    rw [iteratedDeriv_add hu.contDiffAt hv.contDiffAt]
    exact (norm_add_le _ _).trans (add_le_add (hu' _) (hv' _))
  · refine le_trans ?_ (add_le_add hu'' hv'')
    rw [add_add_add_comm, ← sum_add_distrib]
    exact add_le_add (sub_add_le _ _ _ _) (sum_le_sum fun _ _ => sub_add_le _ _ _ _)

theorem Smooth.le (h : S.Smooth t C δ θ) (hκ : S.Sensitivity κ) (a : A) :
    ‖S.defect t θ a‖ ≤ κ * C + δ := by
  obtain ⟨f,hf,hm,hfit⟩ := h a
  let i := level (allocate t a)
  let z := f 0 + ∑ b, Collective.spin (S.word b) * f (3 * (S.seat i b : ℝ))
  refine (norm_le_norm_add_norm_sub' (S.defect t θ a) z).trans
    (add_le_add (hκ.bound hf hm i) (le_trans ?_ hfit))
  unfold defect z
  rw [add_sub_add_comm, ← sum_sub_distrib]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
    (sum_le_sum fun b _ => ?_)))
  rw [← mul_sub, norm_mul, show ‖Collective.spin (S.word b)‖ = 1 by
    unfold Collective.spin
    split <;> simp, one_mul]

theorem Smooth.scaled (hκ : S.Sensitivity κ) {ℓ : ℝ} {q : ℕ}
    (hℓ : 2 ^ q ≤ ℓ ^ k) (hC : 0 ≤ C)
    (h : S.Smooth t (C / ℓ ^ k) (δ / 2 ^ q) θ) (a : A) :
    ‖S.defect t θ a‖ ≤ (κ * C + δ) / 2 ^ q := by
  refine (h.le hκ a).trans ?_
  rw [add_div, mul_div_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hC (by positivity) hℓ) hκ.nonneg) _

/-- A sufficient power law for the spatial scale of the field,
including the padding of the dyadic grid. -/
theorem scale {ℓ : ℝ} {e N k : ℕ} (he : 0 < e) (hN : 0 < N) (hℓ : 0 ≤ ℓ)
    (h : (4 : ℝ) ^ e * N ≤ ℓ ^ (k * (2 * e))) :
    (2 : ℝ) ^ Nat.clog (4 ^ e) N ≤ ℓ ^ k := by
  have hh : (2 ^ Nat.clog (4 ^ e) N) ^ (2 * e) ≤ (4 : ℕ) ^ e * N := by
    rw [← pow_mul, show Nat.clog (4 ^ e) N * (2 * e) = 2 * bitsPerSide e N by
      unfold bitsPerSide; ring, pow_mul]
    exact (cells_bound he hN).2
  rw [pow_mul] at h
  refine le_of_pow_le_pow_left₀ (show 2 * e ≠ 0 by omega) (by positivity)
    (le_trans ?_ h)
  exact_mod_cast hh

end Stencil

/-- A smaller sensitivity for the mixed-difference construction,
uniform over all partner classes. -/
theorem Moment.sensitivity (k n : ℕ) :
    (stencil k n).Sensitivity
      ((3 : ℝ) ^ k * ∏ j : Fin k, (stride (n - 1) j : ℝ)) := by
  constructor
  · positivity
  intro f C hf hm i
  have hc : 0 ≤ C := (norm_nonneg _).trans (hm 0)
  have he := Moment.error_le hf hm 0 3 i.val
  simp only [zero_add, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at he
  refine he.trans ?_
  rw [mul_comm _ C, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_) (by positivity)
  intro j _
  unfold stride
  gcongr
  omega

namespace Exposure

variable {E : Type} [Fintype Q] [Fintype E] [DecidableEq Q] [DecidableEq M] [DecidableEq E]

variable {J K V : Type} {nx nz u : ℕ}
  [Fintype J] [Fintype K] [Fintype V] [DecidableEq J] [DecidableEq K] [DecidableEq V]
  {C : CSSCode Q} {D : Quantum.Design C J K V (s + 1)} {v₀ : V}
  {τ : Perm (Fin s)} {cx : Ports D.Aᵀ (Fin nx)} {cz : Ports D.Bᵀ (Fin nz)}
  {params : Params} {F : ℕ → ℕ} {Z : Finset Point}
  {r : Stack.Atoms Q (Tips J K V) s M → Stack.Atoms Q (Tips J K V) s M → Prop}
  {p : Stack.Atoms Q (Tips J K V) s M → Point}
  {S : Stencil M (s + 3) k}


variable {L : Compiled (Stack.scheme Q (Tips J K V) s S.word) D τ cx cz params u F Z r p}
  (P : Exposure S L v₀ E)
  {q : ℕ} {γ δ ι ℓ μ H κ : ℝ}

local notation "tLast" => Fin.last (s + 2)

set_option synthInstance.maxSize 2048

/-- Conditions on the local operations, on all other residual
couplings, and on the field in each occupied bath sector. -/
structure Smooth (q : ℕ) (γ δ ι ℓ μ H : ℝ) : Prop where
  baseline : 0 ≤ γ
  local_rate : 0 ≤ δ
  pulse_rate : 0 ≤ ι
  fit : 0 ≤ μ
  derivative : 0 ≤ H
  length : 2 ^ q ≤ ℓ ^ k
  residual : ∀ i l, P.rate (i,l) ≤ L.profile 0 0 (γ / 2 ^ q) δ ι i
  before : ∀ t i, L.cycle 0 0 (.inl ⟨t, i⟩) = .flight →
    ∀ a, S.Smooth t (H / ℓ ^ k) (μ / 2 ^ q) (P.outbound t i a)
  after : ∀ y i, L.cycle 0 0 (.inr i) = .flight →
    ∀ a, S.Smooth tLast (H / ℓ ^ k) (μ / 2 ^ q) (P.inbound y i a)

variable {P} (h : P.Smooth q γ δ ι ℓ μ H) (hκ : S.Sensitivity κ)

include hκ h in
theorem Smooth.bound : P.Bound (L.profile 0 0 (γ / 2 ^ q) δ ι) ((κ * H + μ) / 2 ^ q) where
  nonneg i := by
    have := h.baseline
    have := h.local_rate
    have := h.pulse_rate
    unfold Compiled.profile
    positivity
  rates := h.residual
  positive := div_nonneg (add_nonneg (mul_nonneg hκ.nonneg h.derivative) h.fit) (by positivity)
  before t i hi a := (h.before t i hi a).scaled hκ h.length h.derivative
  after y i hi a := (h.after y i hi a).scaled hκ h.length h.derivative

include hκ h in
/-- With the stated derivative scale, the sufficient noise inequality
has no grid dimension, code length or bath dimension. -/
theorem Smooth.budget {d e j : ℕ} {η : ℝ}
    (he : 0 < e) (hd : d ≤ e * q + 1) (hd' : 2 ≤ d)
    (hs : L.SizedFor (Transport.ticks e j) (e * q) d)
    (hw : (tickScale params e j s nx nz d (Fintype.card M) : ℝ) *
      (γ + billRate s nx nz (κ * H + μ)) +
      localLimit params (Transport.ticks e j) d s nx nz (Fintype.card M) * δ +
        unitaryCount s nx nz (Fintype.card M) * ι ≤ η) :
    (P.device (h.bound hκ)).Budget η := by
  refine P.fixed (h.bound hκ) he hd hd' hs h.baseline h.local_rate
    (ι := ι) (fun _ => le_rfl) ?_
  rw [show billRate s nx nz ((κ * H + μ) / 2 ^ q) * 2 ^ q = billRate s nx nz (κ * H + μ) by
    unfold billRate
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ q ≠ 0)]]
  exact hw

end Exposure

end

end AtomArray.Transport.Rail

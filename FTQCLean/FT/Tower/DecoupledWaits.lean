/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentAKP
import FTQCLean.FT.RobustSuppression

/-!
# Dynamical decoupling inside the coherent threshold theorem

Gottesman's Section 18.5 lists dynamical decoupling (DD) as a complement to fault tolerance; the
library had the decoupling theorems for one qubit and a bath in isolation
(`EulerianDecoupling.eulerian_decoupling`, `EulerianDecoupling.eulerXZ_decouples`,
`UhrigDecoupling`) and the coherent threshold theorem (`CoherentTower`), but not their
combination. This file implements the wait locations of the concatenated bit circuits of
`FTQCLean.FT.Tower.Coherent` physically by the robust eight-pulse Eulerian sequence
`X Z X Z Z X Z X` (Viola–Knill), **inside the computer** (the state space `ℓ²(St) ⊗ H` of all
bits, the register and a shared Hilbert bath), and shows that the effective coherent amplitude
of such a location is the second-order DD residual, so that the coherent tower threshold
applies with the DD-suppressed amplitude.

## Results

* `bitX`, `bitZ`, `bitX_mul_self`, `bitZ_mul_self`, `bitZ_mul_bitX`: the Pauli operators of one
  bit as unitaries of the C*-algebra of operators on computer and bath.
* `suppBy_add_conj_bitZ`, `twirl_bitFrame`, `suppBy_twirl_bitFrame`: **the Pauli twirl of a bit
  decouples it**: if an operator changes only the bit `q` (and acts arbitrarily on the bath and,
  diagonally, on the other bits), its twirl over `{1, X_q, Z_q, X_q Z_q}` changes no
  configuration.
* `isCayleyFrame_bit`, `frameAfter_eulerXZ_bit`, `norm_pulsed_sub_exp_le`: the Eulerian
  decoupling theorem for the bit `q` inside the computer: the pulsed evolution is the decoupled
  evolution `exp (ddExponent)` up to `ddRes S = 2 (e^S - 1 - S) ≤ 2 S ^ 2`,
  `S = 4 (2 |τ| ‖H‖ + |w| (‖F_X‖ + ‖F_Z‖))` (`ddRes_le_sq`): **second order** in the coupling and
  the pulse errors.
* `suppBy_pulsed`, `norm_pulsed_le`, `suppBy_exp_ddExponent`: the pulsed evolution acts only on
  the waiting bit and the bath and is a contraction; the decoupled evolution acts only on the bath
  (and diagonally), hence performs the ideal wait.
* `PulsedWaits`: the decoupling sequences of the designated waits of a circuit.
* `DDNoise`, `DDNoise.toCoherent`: coherent non-Markovian noise in which the designated waits are
  decoupled is a `CoherentNoise` of amplitude `max q (ddRes S)`.
* `exists_level_wrongProb_dd_three`, `exists_level_wrongProb_dd_three_of_strength`: **the threshold
  with decoupled waits**: for the 3-bit repetition-code tower, gate amplitude `q < 1 / 11232` and
  DD strength `S ≤ 1 / 150` (instead of a first-order wait amplitude `8 |τ| ‖H‖ < 1 / 11232`)
  suffice for every accuracy.
* `bitX_bitZ_couplings`: nontrivial couplings satisfy the hypotheses.

## Restrictions

* Bit circuits (the bit-flip model of `FTQCLean.FT.Tower.Circuit`, with arbitrary coherent noise
  on the support of a location); the quantum Clifford tower (`QCoh`) is not treated: its location
  operators write a register cell (`QCoh.slotOp`), and the decoupled evolution would have to be
  re-expressed in that form.
* The coupling during a decoupled wait acts on the waiting bit and the bath (a `1`-local
  coupling, as in `CoherentNoise`); the bath may correlate all locations, with memory.
* Uhrig decoupling is treated in `FTQCLean.FT.UhrigDecoupling` for a classical field only; the
  Yang–Liu theorem (UDD for a quantum bath) is not formalized, so only the Eulerian sequence is
  combined with the tower.

## References

* L. Viola, E. Knill, *Robust dynamical decoupling of quantum systems with bounded controls*,
  Phys. Rev. Lett. 90, 037901 (2003).
* K. Khodjasteh, D. A. Lidar, *Fault-tolerant quantum dynamical decoupling*, Phys. Rev. Lett. 95,
  180501 (2005); H. K. Ng, D. A. Lidar, J. Preskill, *Combining dynamical decoupling with
  fault-tolerant quantum computation*, Phys. Rev. A 84, 012305 (2011).
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Sections
  15.8 (Theorem 15.5) and 18.5.
-/

open Finset

namespace DecoupledWaits

open CoherentTower BitTower CoherentAKP EulerianDecoupling DynamicalDecoupling

/-! ## Part 1: the Pauli operators `X` and `Z` of one bit, on computer and bath -/

section Pauli

variable {Q K : Type} [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Flipping the bit `q` of a configuration. -/
def flipSt (q : Q) (s : St Q K) : St Q K :=
  ⟨Function.update s.x q (!s.x q), s.r⟩

omit [Fintype Q] [Fintype K] [DecidableEq K] in
theorem flipSt_flipSt (q : Q) (s : St Q K) : flipSt q (flipSt q s) = s := by
  obtain ⟨x, r⟩ := s
  simp only [flipSt, Function.update_self, Bool.not_not, Function.update_idem,
    Function.update_eq_self]

omit [Fintype Q] [Fintype K] [DecidableEq K] in
theorem agreeOff_flipSt (q : Q) (s : St Q K) : AgreeOff {q} (flipSt q s) s :=
  ⟨rfl, fun b hb => Function.update_of_ne (by simpa using hb) _ _⟩

/-- The bit flip as a permutation of the configurations. -/
def flipEquiv (q : Q) : St Q K ≃ St Q K :=
  Function.Involutive.toPerm _ (flipSt_flipSt q)

omit [Fintype Q] [Fintype K] [DecidableEq K] in
theorem flipEquiv_symm_apply (q : Q) (s : St Q K) : (flipEquiv q).symm s = flipSt q s :=
  (Equiv.symm_apply_eq _).mpr (flipSt_flipSt q s).symm

/-- The sign `(-1) ^ (bit q)` of a configuration. -/
def sgn (q : Q) (s : St Q K) : ℂ :=
  if s.x q then -1 else 1

omit [Fintype Q] [Fintype K] [DecidableEq K] in
theorem sgn_flipSt (q : Q) (s : St Q K) : sgn q (flipSt q s) = -sgn q s := by
  unfold sgn flipSt
  cases s.x q <;> simp

omit [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K] in
theorem sgn_mul_self (q : Q) (s : St Q K) : sgn q s * sgn q s = 1 := by
  unfold sgn
  split_ifs <;> norm_num

variable (H) in
/-- The bit flip `X_q` on computer and bath, an isometry. -/
noncomputable def bitXIso (q : Q) : StateSp (St Q K) H ≃ₗᵢ[ℂ] StateSp (St Q K) H :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ H (flipEquiv q)

variable (H) in
/-- The phase flip `Z_q` on computer and bath, an isometry. -/
noncomputable def bitZIso (q : Q) : StateSp (St Q K) H ≃ₗᵢ[ℂ] StateSp (St Q K) H :=
  LinearIsometryEquiv.piLpCongrRight 2 fun s : St Q K =>
    if s.x q then LinearIsometryEquiv.neg ℂ else LinearIsometryEquiv.refl ℂ H

variable (K H) in
/-- **The Pauli operator `X_q`** on computer and bath, a unitary. -/
noncomputable def bitX (q : Q) : unitary (Op (St Q K) H) :=
  Unitary.linearIsometryEquiv.symm (bitXIso H q)

variable (K H) in
/-- **The Pauli operator `Z_q`** on computer and bath, a unitary. -/
noncomputable def bitZ (q : Q) : unitary (Op (St Q K) H) :=
  Unitary.linearIsometryEquiv.symm (bitZIso H q)

theorem bitX_apply (q : Q) (ψ : StateSp (St Q K) H) (s : St Q K) :
    (bitX K H q : Op (St Q K) H) ψ s = ψ (flipSt q s) := by
  simp [bitX, Unitary.coe_symm_linearIsometryEquiv_apply, bitXIso, flipEquiv_symm_apply]

theorem bitZ_apply (q : Q) (ψ : StateSp (St Q K) H) (s : St Q K) :
    (bitZ K H q : Op (St Q K) H) ψ s = sgn q s • ψ s := by
  change (bitZIso H q ψ) s = _
  rw [bitZIso, LinearIsometryEquiv.piLpCongrRight_apply, sgn]
  by_cases h : s.x q <;> simp [h]

omit [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K] [CompleteSpace H] in
theorem op_mul_apply {X : Type} [Fintype X] (f g : Op X H) (ψ : StateSp X H) :
    (f * g) ψ = f (g ψ) := rfl

omit [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K] [CompleteSpace H] in
theorem op_one_apply {X : Type} [Fintype X] (ψ : StateSp X H) : (1 : Op X H) ψ = ψ := rfl

omit [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K] [CompleteSpace H] in
theorem op_neg_apply {X : Type} [Fintype X] (f : Op X H) (ψ : StateSp X H) : (-f) ψ = -f ψ :=
  rfl

omit [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K] [CompleteSpace H] in
theorem op_add_apply {X : Type} [Fintype X] (f g : Op X H) (ψ : StateSp X H) :
    (f + g) ψ = f ψ + g ψ := rfl

theorem bitX_mul_self (q : Q) :
    (bitX K H q : Op (St Q K) H) * (bitX K H q : Op (St Q K) H) = 1 := by
  ext ψ s
  rw [op_mul_apply, bitX_apply, bitX_apply, flipSt_flipSt,
    op_one_apply]

theorem bitZ_mul_self (q : Q) :
    (bitZ K H q : Op (St Q K) H) * (bitZ K H q : Op (St Q K) H) = 1 := by
  ext ψ s
  rw [op_mul_apply, bitZ_apply, bitZ_apply, smul_smul, sgn_mul_self, one_smul,
    op_one_apply]

/-- `Z_q X_q = - X_q Z_q`. -/
theorem bitZ_mul_bitX (q : Q) :
    (bitZ K H q : Op (St Q K) H) * (bitX K H q : Op (St Q K) H) =
      -((bitX K H q : Op (St Q K) H) * (bitZ K H q : Op (St Q K) H)) := by
  ext ψ s
  rw [op_mul_apply, op_neg_apply, op_mul_apply,
    PiLp.neg_apply, bitZ_apply, bitX_apply, bitX_apply, bitZ_apply, sgn_flipSt, neg_smul, neg_neg]

theorem bitX_mul_bitX_mul (q : Q) (M : Op (St Q K) H) :
    (bitX K H q : Op (St Q K) H) * ((bitX K H q : Op (St Q K) H) * M) = M := by
  rw [← mul_assoc, bitX_mul_self, one_mul]

theorem bitZ_mul_bitZ_mul (q : Q) (M : Op (St Q K) H) :
    (bitZ K H q : Op (St Q K) H) * ((bitZ K H q : Op (St Q K) H) * M) = M := by
  rw [← mul_assoc, bitZ_mul_self, one_mul]

theorem bitZ_mul_bitX_mul (q : Q) (M : Op (St Q K) H) :
    (bitZ K H q : Op (St Q K) H) * ((bitX K H q : Op (St Q K) H) * M) =
      -((bitX K H q : Op (St Q K) H) * ((bitZ K H q : Op (St Q K) H) * M)) := by
  rw [← mul_assoc, bitZ_mul_bitX, neg_mul, mul_assoc]

theorem star_bitX (q : Q) : star (bitX K H q : Op (St Q K) H) = bitX K H q :=
  calc star (bitX K H q : Op (St Q K) H)
      = star (bitX K H q : Op (St Q K) H) *
          ((bitX K H q : Op (St Q K) H) * (bitX K H q : Op (St Q K) H)) := by
        rw [bitX_mul_self, mul_one]
    _ = bitX K H q := by
        rw [← mul_assoc, Unitary.star_mul_self_of_mem (bitX K H q).property, one_mul]

theorem star_bitZ (q : Q) : star (bitZ K H q : Op (St Q K) H) = bitZ K H q :=
  calc star (bitZ K H q : Op (St Q K) H)
      = star (bitZ K H q : Op (St Q K) H) *
          ((bitZ K H q : Op (St Q K) H) * (bitZ K H q : Op (St Q K) H)) := by
        rw [bitZ_mul_self, mul_one]
    _ = bitZ K H q := by
        rw [← mul_assoc, Unitary.star_mul_self_of_mem (bitZ K H q).property, one_mul]

/-- `X_q` changes only the bit `q`. -/
theorem suppBy_bitX (q : Q) : SuppBy (AgreeOff {q}) (bitX K H q : Op (St Q K) H) :=
  fun ψ s' h => ⟨flipSt q s', by rwa [bitX_apply] at h, agreeOff_flipSt q s'⟩

/-- `Z_q` changes no configuration. -/
theorem suppBy_bitZ (q : Q) : SuppBy (· = ·) (bitZ K H q : Op (St Q K) H) :=
  fun ψ s' h => ⟨s', fun h0 => h (by rw [bitZ_apply, h0, smul_zero]), rfl⟩

omit [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K] in
theorem eq_of_agreeOff_singleton {q : Q} {s s' : St Q K} (h : AgreeOff {q} s s')
    (hq : s.x q = s'.x q) : s = s' := by
  obtain ⟨x, r⟩ := s
  obtain ⟨x', r'⟩ := s'
  obtain ⟨hr, hx⟩ := h
  have : x = x' := funext fun b => by
    by_cases hb : b = q
    · subst hb
      exact hq
    · exact hx b (by simpa using hb)
  subst this
  subst hr
  rfl

omit [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K] in
theorem sgn_eq_neg_of_ne {q : Q} {s s' : St Q K} (h : s.x q ≠ s'.x q) : sgn q s = -sgn q s' := by
  unfold sgn
  cases hs : s.x q <;> cases hs' : s'.x q <;> simp_all

/-- **Phase averaging removes every change of the bit `q`**: for an operator `y` changing only the
bit `q` (and acting on the bath), `y + Z_q y Z_q` changes no configuration. -/
theorem suppBy_add_conj_bitZ (q : Q) {y : Op (St Q K) H} (hy : SuppBy (AgreeOff {q}) y) :
    SuppBy (· = ·) (y + (bitZ K H q : Op (St Q K) H) * y * (bitZ K H q : Op (St Q K) H)) := by
  rw [suppBy_iff]
  intro ψ s' hψ
  have hψ' : ψ s' = 0 := hψ s' rfl
  have hkey : y ((bitZ K H q : Op (St Q K) H) ψ + sgn q s' • ψ) s' = 0 := by
    refine (suppBy_iff.mp hy) _ s' fun s hs => ?_
    rw [PiLp.add_apply, PiLp.smul_apply, bitZ_apply]
    by_cases hb : s.x q = s'.x q
    · obtain rfl := eq_of_agreeOff_singleton hs hb
      simp [hψ']
    · rw [sgn_eq_neg_of_ne hb, neg_smul, neg_add_cancel]
  rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply] at hkey
  rw [op_add_apply, op_mul_apply,
    op_mul_apply, PiLp.add_apply, bitZ_apply,
    eq_neg_of_add_eq_zero_left hkey, smul_neg, smul_smul, sgn_mul_self, one_smul,
    add_neg_cancel]

omit [CompleteSpace H] in
theorem suppBy_agree_mul {B : Finset Q} {M M' : Op (St Q K) H} (h : SuppBy (AgreeOff B) M)
    (h' : SuppBy (AgreeOff B) M') : SuppBy (AgreeOff B) (M * M') :=
  (h'.mul h).mono fun _ _ ⟨_, h1, h2⟩ => agreeOff_trans_same h1 h2

omit [CompleteSpace H] in
theorem suppBy_agree_of_eq {B : Finset Q} {M : Op (St Q K) H} (h : SuppBy (· = ·) M) :
    SuppBy (AgreeOff B) M :=
  h.mono fun s _ hs => hs ▸ AgreeOff.refl B s

/-! ## Part 2: the decoupling group of one bit and the Eulerian sequence `X Z X Z Z X Z X` -/

variable (K H) in
/-- The frames `X_q ^ a Z_q ^ c`, `(a, c) ∈ ℤ₂ × ℤ₂`: the Pauli group of the bit `q` modulo
phases. -/
noncomputable def bitFrame (q : Q) (g : ZMod 2 × ZMod 2) : unitary (Op (St Q K) H) :=
  (if g.1 = 0 then 1 else bitX K H q) * (if g.2 = 0 then 1 else bitZ K H q)

variable (K H) in
/-- The two ideal pulses on the bit `q`: `X_q` (label `false`) and `Z_q` (label `true`). -/
noncomputable def bitPulse (q : Q) (a : Bool) : unitary (Op (St Q K) H) :=
  if a then bitZ K H q else bitX K H q

theorem coe_bitFrame (q : Q) (g : ZMod 2 × ZMod 2) :
    (bitFrame K H q g : Op (St Q K) H) =
      (if g.1 = 0 then 1 else (bitX K H q : Op (St Q K) H)) *
        (if g.2 = 0 then 1 else (bitZ K H q : Op (St Q K) H)) := by
  rw [bitFrame, Submonoid.coe_mul]
  split_ifs <;> rfl

/-- **The twirl over the frames of the bit `q`**:
`Π(x) = (x + X x X) + Z (x + X x X) Z`. -/
theorem twirl_bitFrame (q : Q) (x : Op (St Q K) H) :
    twirl (bitFrame K H q) x =
      (x + (bitX K H q : Op (St Q K) H) * x * (bitX K H q : Op (St Q K) H)) +
        (bitZ K H q : Op (St Q K) H) *
          (x + (bitX K H q : Op (St Q K) H) * x * (bitX K H q : Op (St Q K) H)) *
          (bitZ K H q : Op (St Q K) H) := by
  rw [twirl, Fintype.sum_prod_type, sum_zmod_two', sum_zmod_two', sum_zmod_two']
  simp only [coe_bitFrame, one_ne_zero, ↓reduceIte, mul_one, one_mul, star_one, star_mul,
    star_bitX, star_bitZ]
  noncomm_ring

/-- **The Pauli twirl decouples the bit `q`**: if `x` changes only the bit `q` (acting arbitrarily
on the bath), its twirl changes no configuration (it acts on the other bits as a diagonal
operator and on the bath: the coupling to `q` is removed). -/
theorem suppBy_twirl_bitFrame (q : Q) {x : Op (St Q K) H} (hx : SuppBy (AgreeOff {q}) x) :
    SuppBy (· = ·) (twirl (bitFrame K H q) x) := by
  rw [twirl_bitFrame]
  refine suppBy_add_conj_bitZ q (hx.add ?_)
  exact suppBy_agree_mul (suppBy_agree_mul (suppBy_bitX q) hx) (suppBy_bitX q)

theorem bitPulse_mul_bitFrame (q : Q) (a : Bool) (g : ZMod 2 × ZMod 2) :
    (bitPulse K H q a : Op (St Q K) H) * bitFrame K H q g =
      (if a = true ∧ g.1 ≠ 0 then -1 else 1 : ℂ) •
        (bitFrame K H q (xzNext a g) : Op (St Q K) H) := by
  obtain ⟨c₁, c₂⟩ := g
  have h2 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases Matrix.zmod_two_cases c₁ with rfl | rfl <;>
    rcases Matrix.zmod_two_cases c₂ with rfl | rfl <;>
    cases a <;>
    simp [bitPulse, coe_bitFrame, xzNext, h2, bitX_mul_self, bitZ_mul_self, bitX_mul_bitX_mul,
      bitZ_mul_bitX, bitZ_mul_bitX_mul]

theorem isCayleyFrame_bit (q : Q) :
    IsCayleyFrame (bitPulse K H q) (bitFrame K H q) xzNext := by
  intro a g x
  rw [bitPulse_mul_bitFrame]
  split_ifs <;> simp

/-- The Eulerian sequence returns to the identity frame: `X Z X Z Z X Z X = 1`. -/
theorem frameAfter_eulerXZ_bit (q : Q) :
    (frameAfter (bitPulse K H q) eulerXZ 1 : Op (St Q K) H) = 1 := by
  simp [frameAfter, eulerXZ, bitPulse, Submonoid.coe_mul, bitX_mul_bitX_mul, bitZ_mul_bitZ_mul,
    bitX_mul_self]

end Pauli

/-! ## Part 3: the residual of the decoupled wait -/

section Residual

/-- **The residual coherent amplitude of a decoupled wait**: `2 (e^S - 1 - S)`, of second order
in the strength `S` (`ddRes_le_sq`). -/
noncomputable def ddRes (S : ℝ) : ℝ :=
  2 * (Real.exp S - 1 - S)

/-- The strength `S = 4 (2 |τ| h + |w| f)` of the eight-pulse sequence `X Z X Z Z X Z X` with free
evolutions of duration `τ` under a coupling of norm `h` and pulses of width `w` with errors of
total norm `f`. -/
noncomputable def ddStrength (τ w h f : ℝ) : ℝ :=
  4 * (2 * (|τ| * h) + |w| * f)

theorem ddRes_nonneg (S : ℝ) : 0 ≤ ddRes S := by
  unfold ddRes
  linarith [Real.add_one_le_exp S]

/-- **The residual is of second order**: `ddRes S ≤ 2 S ^ 2` for `|S| ≤ 1`. -/
theorem ddRes_le_sq {S : ℝ} (hS : |S| ≤ 1) : ddRes S ≤ 2 * S ^ 2 := by
  unfold ddRes
  have h1 := Real.abs_exp_sub_one_sub_id_le hS
  have h2 := le_abs_self (Real.exp S - 1 - S)
  linarith

theorem ddRes_mono {S S' : ℝ} (h0 : 0 ≤ S) (h : S ≤ S') : ddRes S ≤ ddRes S' := by
  unfold ddRes
  have he : Real.exp S' = Real.exp S * Real.exp (S' - S) := by
    rw [← Real.exp_add]
    ring_nf
  have h1 := Real.add_one_le_exp (S' - S)
  have h2 := Real.one_le_exp h0
  have h3 : 0 ≤ (Real.exp S - 1) * (S' - S) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ Real.exp S * (Real.exp (S' - S) - (S' - S + 1)) :=
    mul_nonneg (Real.exp_pos S).le (by linarith)
  nlinarith

theorem ddStrength_nonneg (τ w : ℝ) {h f : ℝ} (hh : 0 ≤ h) (hf : 0 ≤ f) :
    0 ≤ ddStrength τ w h f := by
  unfold ddStrength
  have := abs_nonneg τ
  have := abs_nonneg w
  positivity

theorem ddStrength_mono (τ w : ℝ) {h f h' f' : ℝ} (hh : h ≤ h') (hf : f ≤ f') :
    ddStrength τ w h f ≤ ddStrength τ w h' f' := by
  unfold ddStrength
  have := mul_le_mul_of_nonneg_left hh (abs_nonneg τ)
  have := mul_le_mul_of_nonneg_left hf (abs_nonneg w)
  linarith

end Residual

/-! ## Part 4: a wait location implemented by Eulerian decoupling -/

section Wait

variable {Q K : Type} [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (K H) in
/-- **The decoupled exponent** of the sequence `X Z X Z Z X Z X` on the bit `q`:
`-2 i τ Π(H) - i w ∑_λ Π(F_λ)`, `Π` the twirl over the frames of `q`. -/
noncomputable def ddExponent (q : Q) (F : Bool → Op (St Q K) H) (Hf : Op (St Q K) H)
    (τ w : ℝ) : Op (St Q K) H :=
  (-(Complex.I * τ)) • ((2 : ℂ) • twirl (bitFrame K H q) Hf) +
    (-(Complex.I * w)) • ∑ a, twirl (bitFrame K H q) (F a)

/-- **Robust decoupling of a bit inside the computer** (Viola–Knill 2003, with
`EulerianDecoupling.eulerian_decoupling`): the sequence `X Z X Z Z X Z X` on the bit `q`, with
imperfect pulses `X e^{-iw F_X}`, `Z e^{-iw F_Z}` and free evolutions `e^{-iτH}` (`H` and the
`F_λ` arbitrary operators of computer and bath), is the decoupled evolution `exp (ddExponent)` up
to `ddRes S`, `S = 4 (2 |τ| ‖H‖ + |w| (‖F_X‖ + ‖F_Z‖))`. -/
theorem norm_pulsed_sub_exp_le [Nontrivial H] (q : Q) (F : Bool → Op (St Q K) H)
    (Hf : Op (St Q K) H) (τ w : ℝ) :
    ‖pulsedEvolution (bitPulse K H q) F Hf τ w eulerXZ -
        NormedSpace.exp (ddExponent K H q F Hf τ w)‖ ≤
      ddRes (ddStrength τ w ‖Hf‖ (∑ a, ‖F a‖)) := by
  have h := (eulerian_decoupling (isCayleyFrame_bit q) (g₀ := (0, 0))
    (by rw [coe_bitFrame]; simp) isEulerianCycle_eulerXZ F Hf τ w).1
  rw [frameAfter_eulerXZ_bit, one_mul] at h
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool] at h
  unfold ddRes ddStrength ddExponent
  convert h using 4

theorem suppBy_freeEvolution {B : Finset Q} {M : Op (St Q K) H} (h : SuppBy (AgreeOff B) M)
    (t : ℝ) : SuppBy (AgreeOff B) (freeEvolution M t) :=
  (h.smul _).exp (AgreeOff.refl B) fun _ _ _ => agreeOff_trans_same

/-- **The decoupling sequence acts only on its bit**: if the coupling `H` and the pulse errors
change only the bit `q`, so does the pulsed evolution. -/
theorem suppBy_pulsed (q : Q) {F : Bool → Op (St Q K) H} {Hf : Op (St Q K) H}
    (hF : ∀ a, SuppBy (AgreeOff {q}) (F a)) (hH : SuppBy (AgreeOff {q}) Hf) (τ w : ℝ) :
    ∀ l : List Bool, SuppBy (AgreeOff {q}) (pulsedEvolution (bitPulse K H q) F Hf τ w l)
  | [] => suppBy_agree_of_eq suppBy_one
  | a :: l => by
    have hp : SuppBy (AgreeOff {q}) (bitPulse K H q a : Op (St Q K) H) := by
      cases a
      · exact suppBy_bitX q
      · exact suppBy_agree_of_eq (suppBy_bitZ q)
    exact suppBy_agree_mul (suppBy_pulsed q hF hH τ w l)
      (suppBy_agree_mul (suppBy_agree_mul hp (suppBy_freeEvolution (hF a) w))
        (suppBy_freeEvolution hH τ))

theorem norm_freeEvolution_le_one [Nontrivial H] {M : Op (St Q K) H} (hM : IsSelfAdjoint M)
    (t : ℝ) : ‖freeEvolution M t‖ ≤ 1 := by
  have hx : (-(Complex.I * t)) • M ∈ skewAdjoint (Op (St Q K) H) := by
    rw [skewAdjoint.mem_iff, star_smul, hM.star_eq, ← neg_smul]
    congr 1
    simp
  let _ : NormedAlgebra ℚ (Op (St Q K) H) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [freeEvolution, CStarRing.norm_of_mem_unitary
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hx)]

/-- With self-adjoint coupling and pulse errors, the pulsed evolution is a contraction. -/
theorem norm_pulsed_le [Nontrivial H] (q : Q) {F : Bool → Op (St Q K) H} {Hf : Op (St Q K) H}
    (hF : ∀ a, IsSelfAdjoint (F a)) (hH : IsSelfAdjoint Hf) (τ w : ℝ) :
    ∀ l : List Bool, ‖pulsedEvolution (bitPulse K H q) F Hf τ w l‖ ≤ 1
  | [] => by simp [pulsedEvolution]
  | a :: l => by
    rw [pulsedEvolution]
    have hp : ‖(bitPulse K H q a : Op (St Q K) H)‖ ≤ 1 :=
      (CStarRing.norm_of_mem_unitary (bitPulse K H q a).property).le
    calc _ ≤ ‖pulsedEvolution (bitPulse K H q) F Hf τ w l‖ *
          (‖(bitPulse K H q a : Op (St Q K) H)‖ * ‖freeEvolution (F a) w‖ *
            ‖freeEvolution Hf τ‖) := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
            (norm_nonneg _))
      _ ≤ 1 * (1 * 1 * 1) := by
          gcongr
          · exact norm_pulsed_le q hF hH τ w l
          · exact norm_freeEvolution_le_one (hF a) w
          · exact norm_freeEvolution_le_one hH τ
      _ = 1 := by norm_num

/-- **The decoupled evolution acts only on the bath** (and diagonally on the other bits): if the
coupling and the pulse errors change only the bit `q`, `exp (ddExponent)` changes no
configuration. -/
theorem suppBy_exp_ddExponent (q : Q) {F : Bool → Op (St Q K) H} {Hf : Op (St Q K) H}
    (hF : ∀ a, SuppBy (AgreeOff {q}) (F a)) (hH : SuppBy (AgreeOff {q}) Hf) (τ w : ℝ) :
    SuppBy (· = ·) (NormedSpace.exp (ddExponent K H q F Hf τ w)) := by
  refine SuppBy.exp (fun _ => rfl) (fun _ _ _ h h' => h.trans h') ?_
  refine ((((suppBy_twirl_bitFrame q hH).smul _).smul _).add ?_)
  exact (suppBy_sum _ fun a _ => suppBy_twirl_bitFrame q (hF a)).smul _

omit [Fintype Q] [Fintype K] in
theorem wait_apply_none (b : Q) (s : St Q K) : (Instr.wait b).apply none s = s := by
  obtain ⟨x, r⟩ := s
  change (⟨Function.update x b (x b), r⟩ : St Q K) = ⟨x, r⟩
  rw [Function.update_eq_self]

omit [Fintype Q] [Fintype K] in
theorem faultRel_wait_of_agreeOff {b : Q} {s s' : St Q K} (h : AgreeOff {b} s s') :
    faultRel (Instr.wait b) s s' := by
  refine ⟨(s'.x b, false), ?_⟩
  obtain ⟨x, r⟩ := s
  obtain ⟨x', r'⟩ := s'
  obtain ⟨hr, hx⟩ := h
  change (⟨x', r'⟩ : St Q K) = ⟨Function.update x b (x' b), r⟩
  have : Function.update x b (x' b) = x' := funext fun c => by
    by_cases hc : c = b
    · subst hc
      simp
    · rw [Function.update_of_ne hc]
      exact hx c (by simpa using hc)
  change r = r' at hr
  rw [this, hr]

end Wait

/-! ## Part 5: coherent noise with decoupled waits, and the threshold -/

/-- **Dynamically decoupled wait locations** (Gottesman, Section 18.5) of a circuit with the
locations `L` and the bits or qubits `Q`, on a computer with the configurations `X` and the bath
`H`. The wait at a location `l` with `site l = some b` is implemented physically by the eight-pulse
Eulerian sequence `X Z X Z Z X Z X` on `b`: free evolutions `e^{-iτ H_l}` under a system-bath
coupling `H_l` acting on `b` and the bath (any bath Hamiltonian included), and imperfect pulses
`X e^{-iw F_{l,X}}`, `Z e^{-iw F_{l,Z}}` with pulse errors acting on `b` and the bath. The operators
on `b` and the bath are given by `ActsOn b`. These are the control sequences and couplings of the
waits, not a noise model of the circuit: the noise of the other locations is a `CoherentNoise` or a
`QCoh.QNoise`. -/
structure PulsedWaits (L Q X : Type) [Fintype X] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ActsOn : Q → Op X H → Prop)
    (τ w hmax fmax : ℝ) where
  /-- The bit or qubit of a decoupled wait location (`none` for the other locations). -/
  site : L → Option Q
  /-- The system-bath coupling during a decoupled wait. -/
  Hf : L → Op X H
  /-- The errors of the two pulses of a decoupled wait. -/
  Fe : L → Bool → Op X H
  sa_Hf : ∀ l, IsSelfAdjoint (Hf l)
  sa_Fe : ∀ l a, IsSelfAdjoint (Fe l a)
  local_Hf : ∀ l b, site l = some b → ActsOn b (Hf l)
  local_Fe : ∀ l b a, site l = some b → ActsOn b (Fe l a)
  norm_Hf_le : ∀ l, ‖Hf l‖ ≤ hmax
  norm_Fe_le : ∀ l, ∑ a, ‖Fe l a‖ ≤ fmax

/-- **Coherent non-Markovian noise with dynamically decoupled wait locations** (Gottesman,
Section 18.5 combined with Theorem 15.5): a coherent noise of amplitude `q` on the circuit
(`CoherentNoise`), together with decoupling sequences (`PulsedWaits`) at some of its wait locations,
which replace the operators of the noise there. The bath is shared by all locations, with arbitrary
memory. -/
abbrev DDNoise {Out : Type} (D : BitCircuit Out) [Fintype D.K] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (q τ w hmax fmax : ℝ) :
    Type _ :=
  {N : CoherentNoise D H q × PulsedWaits D.L D.Q (St D.Q D.K) H
      (fun b => SuppBy (AgreeOff {b})) τ w hmax fmax //
    ∀ x ∈ D.prog, ∀ b, N.2.site x.1 = some b → x.2 = Instr.wait b}

namespace DDNoise

variable {Out : Type} {D : BitCircuit Out} [Fintype D.K] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {q τ w hmax fmax : ℝ}

/-- The physical operator of a location: the pulse sequence for a decoupled wait. -/
noncomputable def Vact (Nz : DDNoise D H q τ w hmax fmax) (l : D.L) : Op (St D.Q D.K) H :=
  match Nz.val.2.site l with
  | some b => pulsedEvolution (bitPulse D.K H b) (Nz.val.2.Fe l) (Nz.val.2.Hf l) τ w eulerXZ
  | none => Nz.val.1.V l

/-- The ideal part of a location: the decoupled evolution for a decoupled wait. -/
noncomputable def Gact (Nz : DDNoise D H q τ w hmax fmax) (l : D.L) : Op (St D.Q D.K) H :=
  match Nz.val.2.site l with
  | some b => NormedSpace.exp (ddExponent D.K H b (Nz.val.2.Fe l) (Nz.val.2.Hf l) τ w)
  | none => Nz.val.1.G l

/-- **Decoupled waits are coherent noise of second-order amplitude.** The noise model with
decoupled waits is a `CoherentNoise` of amplitude `max q (ddRes S)`,
`S = 4 (2 |τ| h_max + |w| f_max)`: the ideal part of a decoupled wait is the decoupled evolution,
which acts only on the bath (and diagonally on the other bits), hence performs the ideal wait, and
the deviation, acting only on the waiting bit and the bath, is the DD residual. -/
noncomputable def toCoherent [Nontrivial H] (Nz : DDNoise D H q τ w hmax fmax) :
    CoherentNoise D H (max q (ddRes (ddStrength τ w hmax fmax))) where
  V := Nz.Vact
  G := Nz.Gact
  norm_V_le l := by
    unfold Vact
    cases h : Nz.val.2.site l with
    | none => exact Nz.val.1.norm_V_le l
    | some b => exact norm_pulsed_le b (Nz.val.2.sa_Fe l) (Nz.val.2.sa_Hf l) τ w eulerXZ
  ideal x hx := by
    unfold Gact
    cases h : Nz.val.2.site x.1 with
    | none => exact Nz.val.1.ideal x hx
    | some b =>
      rw [Nz.property x hx b h]
      refine (suppBy_exp_ddExponent b (Nz.val.2.local_Fe x.1 b · h) (Nz.val.2.local_Hf x.1 b h)
        τ w).mono ?_
      rintro s s' rfl
      exact (wait_apply_none b s).symm
  local_fault x hx := by
    unfold Vact Gact
    cases h : Nz.val.2.site x.1 with
    | none => exact Nz.val.1.local_fault x hx
    | some b =>
      rw [Nz.property x hx b h]
      refine ((suppBy_pulsed b (Nz.val.2.local_Fe x.1 b · h) (Nz.val.2.local_Hf x.1 b h)
          τ w eulerXZ).sub
        (suppBy_agree_of_eq (suppBy_exp_ddExponent b (Nz.val.2.local_Fe x.1 b · h)
          (Nz.val.2.local_Hf x.1 b h) τ w))).mono ?_
      intro s s' hs
      exact faultRel_wait_of_agreeOff hs
  norm_sub_le l := by
    unfold Vact Gact
    cases h : Nz.val.2.site l with
    | none => exact (Nz.val.1.norm_sub_le l).trans (le_max_left _ _)
    | some b =>
      refine le_trans ?_ (le_max_right _ _)
      refine (norm_pulsed_sub_exp_le b (Nz.val.2.Fe l) (Nz.val.2.Hf l) τ w).trans (ddRes_mono ?_ ?_)
      · exact ddStrength_nonneg τ w (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)
      · exact ddStrength_mono τ w (Nz.val.2.norm_Hf_le l) (Nz.val.2.norm_Fe_le l)

end DDNoise

section Threshold

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- **Dynamical decoupling inside the threshold theorem** (Gottesman, Sections 18.5 and 15.8):
for the 3-bit repetition-code tower under coherent non-Markovian noise in which every gate has
amplitude `q` and the waits are protected by the Eulerian sequence `X Z X Z Z X Z X`, the
threshold condition is `max q (ddRes S) < 1 / 11232`, `S = 4 (2 |τ| h_max + |w| f_max)`: the
wait locations enter only through the second-order DD residual. For every `ε > 0`, from some
level on, every such simulation outputs a wrong answer with probability at most
`ε ^ 2 ‖ψ₀‖ ^ 2`. -/
theorem exists_level_wrongProb_dd_three (C : BitCircuit Out) {q τ w hmax fmax : ℝ}
    (hq : 0 ≤ q) (hlt : max q (ddRes (ddStrength τ w hmax fmax)) < 1 / 11232) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ [Fintype (tower 1 C L).K] (Nz : DDNoise (tower 1 C L) H q τ w hmax fmax)
      (ψ₀ : StateSp (St (tower 1 C L).Q (tower 1 C L).K) H), (∀ s, ψ₀ s ≠ 0 → s = St.init) →
        wrongProb (tower 1 C L) (C.outcome fun _ => none) (Nz.toCoherent.evolution ψ₀) ≤
          ε ^ 2 * ‖ψ₀‖ ^ 2 := by
  obtain ⟨L₀, hL₀⟩ := exists_level_wrongProb_three (H := H) C (le_max_of_le_left hq) hlt hε
  exact ⟨L₀, fun L hL _ Nz ψ₀ hψ₀ => hL₀ L hL Nz.toCoherent ψ₀ hψ₀⟩

/-- **The decoupled threshold in terms of the bare noise strength.** If the gates have coherent
amplitude `q < 1 / 11232` and the decoupling sequences have strength
`S = 4 (2 |τ| h_max + |w| f_max) ≤ 1 / 150`, the 3-bit tower reaches every accuracy. Without
decoupling, a wait of duration `8 τ` under the coupling `h_max` has first-order amplitude, and
the threshold `8 |τ| h_max ≲ 1 / 11232` would be about a hundred times smaller. -/
theorem exists_level_wrongProb_dd_three_of_strength (C : BitCircuit Out) {q τ w hmax fmax : ℝ}
    (hq : 0 ≤ q) (hqlt : q < 1 / 11232) (hh : 0 ≤ hmax) (hf : 0 ≤ fmax)
    (hS : ddStrength τ w hmax fmax ≤ 1 / 150) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ [Fintype (tower 1 C L).K] (Nz : DDNoise (tower 1 C L) H q τ w hmax fmax)
      (ψ₀ : StateSp (St (tower 1 C L).Q (tower 1 C L).K) H), (∀ s, ψ₀ s ≠ 0 → s = St.init) →
        wrongProb (tower 1 C L) (C.outcome fun _ => none) (Nz.toCoherent.evolution ψ₀) ≤
          ε ^ 2 * ‖ψ₀‖ ^ 2 := by
  refine exists_level_wrongProb_dd_three C hq (max_lt hqlt ?_) hε
  have h0 := ddStrength_nonneg τ w hh hf
  have h1 : |ddStrength τ w hmax fmax| ≤ 1 := by rw [abs_of_nonneg h0]; linarith
  calc ddRes (ddStrength τ w hmax fmax) ≤ 2 * ddStrength τ w hmax fmax ^ 2 := ddRes_le_sq h1
    _ ≤ 2 * (1 / 150) ^ 2 := by gcongr
    _ < 1 / 11232 := by norm_num

end Threshold

/-! ## Part 6: the hypotheses are met by nontrivial couplings -/

section Instances

variable {Q K : Type} [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem isSelfAdjoint_bitX (q : Q) : IsSelfAdjoint (bitX K H q : Op (St Q K) H) :=
  star_bitX q

theorem isSelfAdjoint_bitZ (q : Q) : IsSelfAdjoint (bitZ K H q : Op (St Q K) H) :=
  star_bitZ q

/-- A bit-flip coupling `X_q ⊗ B` with a self-adjoint bath operator `B` (here `B = 1`) and a
dephasing coupling `Z_q` meet the hypotheses of `PulsedWaits` (self-adjoint, acting on `q` and the
bath) and, for a pair `{q, q'}`, those of `CoherentAKP.AKPNoise` (acting on the two coupled bits),
with norm at most `1`. -/
theorem bitX_bitZ_couplings [Nontrivial H] (q q' : Q) :
    SuppBy (AgreeOff {q}) (bitX K H q : Op (St Q K) H) ∧
      SuppBy (AgreeOff {q}) (bitZ K H q : Op (St Q K) H) ∧
      SuppBy (AgreeOff {q, q'}) (bitX K H q : Op (St Q K) H) ∧
      ‖(bitX K H q : Op (St Q K) H)‖ ≤ 1 ∧ ‖(bitZ K H q : Op (St Q K) H)‖ ≤ 1 :=
  ⟨suppBy_bitX q, suppBy_agree_of_eq (suppBy_bitZ q),
    (suppBy_bitX q).mono fun _ _ h => h.mono (by simp),
    (CStarRing.norm_of_mem_unitary (bitX K H q).property).le,
    (CStarRing.norm_of_mem_unitary (bitZ K H q).property).le⟩

end Instances

end DecoupledWaits

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.QuantumRepeaters

/-!
# A remote `CNOT` through a shared Bell pair, and its end-to-end error budget

Gottesman, Section 15.2.1 (2026 draft): to act between distant qubits one may "generate
entangled ancilla pairs `|00⟩ + |11⟩` between the two locations and then teleport qubits around
or do remote CNOT gates", with entanglement swapping in between and, over longer distances,
entanglement distillation (Section 18.2) "to keep the error rate in the entangled pairs under
control". This file proves the remote `CNOT` and its error budget.

## The protocol, in Hilbert space

Alice holds the control `c` and one half `a` of a pair, Bob the target `t` and the other half
`b` (Eisert–Jacobs–Papadopoulos–Plenio 2000). Alice applies `CNOT_{c→a}` and measures `a` in the
`Z` basis (outcome `m`, sent to Bob); Bob applies `X^m` to `b`, then `CNOT_{b→t}`, and measures
`b` in the `X` basis (outcome `k`, sent to Alice); Alice applies `Z^k` to `c`. One Bell pair,
local operations and two classical bits. The states are explicit amplitude functions and every
step is the exact (unnormalized) linear map (`remoteCNOT`).

* `remoteCNOT_eq`: if the pair is `(1 ⊗ X^x Z^z)|Φ⁺⟩`, every outcome `(m, k)` leaves
  `(±1/2) Z_c^z X_t^x CNOT |ψ⟩`: an `X` error of the pair becomes an `X` error on the target, a
  `Z` error a `Z` error on the control. `remoteCNOT_ideal`: a perfect pair gives `CNOT |ψ⟩/2`
  for each of the four outcomes (probability `1/4` each).

## Bell-diagonal pairs

A Bell-diagonal pair is the mixture `∑_l p(l) |Φ_l⟩⟨Φ_l|` of the four labels `l = (x, z)`; its
fidelity with `|Φ⁺⟩` is `p(0)` (twirled pairs, in particular the Werner pairs of
`FTQCLean.Quantum.EntanglementDistillation`, are of this form).

* `outDensity_eq`: summed over the outcomes, the remote `CNOT` maps `|ψ⟩⟨ψ|` to
  `∑_l p(l) E_l CNOT |ψ⟩⟨ψ| CNOT E_l†`, `E_{(x,z)} = Z_c^z X_t^x`;
  `outDensity_eq_ideal_add`: the ideal output with weight `p(0)` plus Pauli errors of total
  weight `1 - p(0)` — the remote `CNOT` is a location of the stochastic error model (Section 14.1)
  that **fails with probability exactly the infidelity of the pair**.
* `fidelity_ge`: the overlap of the output with `CNOT |ψ⟩` is at least `p(0)`.
* `remoteCNOT_werner`: for a Werner pair of fidelity `F`, each of `X_t`, `Z_c`, `Z_c X_t` occurs
  with probability `(1 - F)/3`.

## The end-to-end budget

* `one_sub_walkFidelity_le`: swapping Werner pairs of fidelities `F_e ∈ [1/4, 1]` along a route
  (`Repeater.walkFidelity`, Section 18.2) gives an end-to-end pair of infidelity at most
  `∑_e (1 - F_e)` (from `1 - ∏ w_e ≤ ∑ (1 - w_e)` on the Werner parameters).
* `remoteCNOT_route_budget`: the routed remote `CNOT` is the ideal `CNOT` followed by a Pauli
  error of probability at most `ε` whenever `∑_e (1 - F_e) ≤ ε`.
* `remoteCNOT_nested_budget`: with the nested purify-and-swap repeater
  (`Repeater.nested_repeater_fidelity`), elementary pairs of fidelity `F₀ > (1 + √3)/4` and a
  fixed number of purification rounds per level give a remote `CNOT` over `2^n` segments that
  fails with probability at most `1 - F₀`, **independently of the distance**.

## What is not proved

* The local operations of the protocol (the two `CNOT`s, the measurements, the Pauli
  corrections) are ideal; only the pair is noisy. Faulty local gates would add their own
  location failures to the budget, which is the usual stochastic bookkeeping but is not carried
  out here.
* The pair is assumed Bell-diagonal (for instance twirled); a general noisy pair is not treated
  (its twirl is, by `HermitianErrorBasis.bilateralTwirl_eq_bellDiag`).
* The remote `CNOT` is not inserted into a located fault-tolerant protocol of
  `FTQCLean.FT.GenericThreshold`; the statements give the failure probability of the location.

## References

* J. Eisert, K. Jacobs, P. Papadopoulos, M. B. Plenio, *Optimal local implementation of nonlocal
  quantum gates*, Phys. Rev. A 62, 052317 (2000).
* H.-J. Briegel, W. Dür, J. I. Cirac, P. Zoller, *Quantum repeaters: the role of imperfect local
  operations in quantum communication*, Phys. Rev. Lett. 81, 5932 (1998).
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
  Sections 14.1, 15.2.1 and 18.2.
-/

open Finset Matrix

namespace RemoteCNOT

/-! ### Two-valued amplitudes -/

theorem bit_cases : ∀ a : F2, a = 0 ∨ a = 1 := by decide

theorem bit_one_add_one : (1 : F2) + 1 = 0 := by decide

/-- The sign `(-1)^a` of a bit. -/
def chi (a : F2) : ℂ := if a = 0 then 1 else -1

theorem chi_add (a b : F2) : chi (a + b) = chi a * chi b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [chi, bit_one_add_one]

theorem chi_mul_self (a : F2) : chi a * chi a = 1 := by
  rcases bit_cases a with rfl | rfl <;> simp [chi]

theorem star_chi (a : F2) : star (chi a) = chi a := by
  rcases bit_cases a with rfl | rfl <;> simp [chi]

theorem sum_bit {M : Type*} [AddCommMonoid M] (f : F2 → M) : ∑ x : F2, f x = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- The amplitude `1/√2`. -/
noncomputable def sh : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem sh_mul_sh : sh * sh = 1 / 2 := by
  rw [sh, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

theorem star_sh : star sh = sh := Complex.conj_ofReal _

/-! ### The protocol in Hilbert space -/

/-- **The shared pair with the Pauli error `X^x Z^z` on Bob's half**: the amplitude of
`(1 ⊗ X^x Z^z) |Φ⁺⟩` at `|a b⟩`, with `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`. Every Bell-diagonal pair is a
mixture of these four states. -/
noncomputable def pairState (x z : F2) (a b : F2) : ℂ :=
  if a = b + x then sh * chi (z * (b + x)) else 0

/-- A state of the four qubits: Alice's control `c`, Bob's target `t`, Alice's half `a` and Bob's
half `b` of the shared pair. -/
abbrev State4 := F2 → F2 → F2 → F2 → ℂ

/-- A state of three qubits `c, t, b` after Alice's measurement. -/
abbrev State3 := F2 → F2 → F2 → ℂ

/-- A state of the two data qubits `c, t`. -/
abbrev State2 := F2 → F2 → ℂ

/-- The input: the data state `ψ` and the shared pair with error `X^x Z^z`. -/
noncomputable def input (ψ : State2) (x z : F2) : State4 :=
  fun c t a b => ψ c t * pairState x z a b

/-- Step 1 (Alice): `CNOT` from `c` to `a`. -/
def cnotCA (Ψ : State4) : State4 := fun c t a b => Ψ c t (a + c) b

/-- Step 2 (Alice): measure `a` in the `Z` basis with outcome `m` (one bit sent to Bob); the
unnormalized post-measurement state. -/
def measZA (m : F2) (Ψ : State4) : State3 := fun c t b => Ψ c t m b

/-- Step 3 (Bob): apply `X^m` to `b`. -/
def xB (m : F2) (Ψ : State3) : State3 := fun c t b => Ψ c t (b + m)

/-- Step 4 (Bob): `CNOT` from `b` to `t`. -/
def cnotBT (Ψ : State3) : State3 := fun c t b => Ψ c (t + b) b

/-- Step 5 (Bob): measure `b` in the `X` basis with outcome `k` (one bit sent to Alice). -/
noncomputable def measXB (k : F2) (Ψ : State3) : State2 :=
  fun c t => ∑ b, sh * chi (k * b) * Ψ c t b

/-- Step 6 (Alice): apply `Z^k` to `c`. -/
def zC (k : F2) (Ψ : State2) : State2 := fun c t => chi (k * c) * Ψ c t

/-- **The remote `CNOT`** (Eisert–Jacobs–Papadopoulos–Plenio): the unnormalized output on the data
qubits for the measurement outcomes `m`, `k`, with one shared pair carrying the error
`X^x Z^z`. It uses one Bell pair, local operations and two classical bits. -/
noncomputable def remoteCNOT (ψ : State2) (x z m k : F2) : State2 :=
  zC k (measXB k (cnotBT (xB m (measZA m (cnotCA (input ψ x z))))))

/-- The ideal `CNOT` from `c` to `t`. -/
def cnot (ψ : State2) : State2 := fun c t => ψ c (t + c)

/-- The Pauli error `Z_c^z X_t^x` on the data. -/
def pauliErr (x z : F2) (ψ : State2) : State2 := fun c t => chi (z * c) * ψ c (t + x)

/-- After Alice's measurement and Bob's correction, the pair forces `b = c + x`. -/
theorem pairState_shift (x z m c b : F2) :
    pairState x z (m + c) (b + m) = if b = c + x then sh * chi (z * (c + m)) else 0 := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases z with rfl | rfl <;>
    rcases bit_cases m with rfl | rfl <;> rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;> simp [pairState, chi, bit_one_add_one]

/-- **The remote `CNOT` theorem**: for every outcome `(m, k)` the output is
`(±1/2) Z_c^z X_t^x CNOT |ψ⟩`: the `X` error of the pair becomes an `X` error on the target, its
`Z` error a `Z` error on the control, and each outcome has probability `1/4`. -/
theorem remoteCNOT_eq (ψ : State2) (x z m k : F2) :
    remoteCNOT ψ x z m k =
      fun c t => (chi (k * x + z * m) * (1 / 2)) * pauliErr x z (cnot ψ) c t := by
  funext c t
  have hstep : ∀ b, cnotBT (xB m (measZA m (cnotCA (input ψ x z)))) c t b =
      ψ c (t + b) * (if b = c + x then sh * chi (z * (c + m)) else 0) := by
    intro b
    simp only [cnotBT, xB, measZA, cnotCA, input]
    rw [pairState_shift]
  simp only [remoteCNOT, zC, measXB, hstep, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
    pauliErr, cnot, mul_add, chi_add]
  have ht : t + (c + x) = t + x + c := by abel
  rw [ht]
  calc chi (k * c) * (sh * (chi (k * c) * chi (k * x)) *
        (ψ c (t + x + c) * (sh * (chi (z * c) * chi (z * m)))))
      = (chi (k * c) * chi (k * c)) * (sh * sh) *
        (chi (k * x) * chi (z * m) * chi (z * c) * ψ c (t + x + c)) := by ring
    _ = _ := by rw [chi_mul_self, sh_mul_sh]; ring

/-- **With a perfect pair the remote `CNOT` is exact**: every outcome yields `CNOT |ψ⟩/2`. -/
theorem remoteCNOT_ideal (ψ : State2) (m k : F2) :
    remoteCNOT ψ 0 0 m k = fun c t => (1 / 2) * cnot ψ c t := by
  rw [remoteCNOT_eq]
  funext c t
  simp [pauliErr, chi]

/-! ### Bell-diagonal pairs: the remote `CNOT` as a stochastic Pauli location -/

section Channel

/-- A two-qubit state as a vector on `F2 × F2`. -/
def vec (ψ : State2) : F2 × F2 → ℂ := fun q => ψ q.1 q.2

/-- The projector `|v⟩⟨v|`. -/
def proj (v : F2 × F2 → ℂ) : Matrix (F2 × F2) (F2 × F2) ℂ := vecMulVec v (star v)

/-- **The output of the remote `CNOT` with a Bell-diagonal pair** `∑_l p(l) |Φ_l⟩⟨Φ_l|` (the pair
with Pauli label `l = (x, z)` with probability `p(l)`), summed over the four measurement outcomes,
on the pure input `ψ`. The protocol is linear in the state of the pair, so this is the
(unnormalized-per-outcome, summed) post-protocol state of the data. -/
noncomputable def outDensity (ψ : State2) (p : F2 × F2 → ℝ) : Matrix (F2 × F2) (F2 × F2) ℂ :=
  ∑ l : F2 × F2, ((p l : ℝ) : ℂ) •
    ∑ mk : F2 × F2, proj (vec (remoteCNOT ψ l.1 l.2 mk.1 mk.2))

theorem pauliErr_zero (ψ : State2) : pauliErr 0 0 ψ = ψ := by
  funext c t
  simp [pauliErr, chi]

/-- **The remote `CNOT` is the ideal `CNOT` followed by a Pauli error distributed as the label
of the pair**: `∑_l p(l) E_l CNOT |ψ⟩⟨ψ| CNOT E_l†`, with `E_{(x,z)} = Z_c^z X_t^x`. -/
theorem outDensity_eq (ψ : State2) (p : F2 × F2 → ℝ) :
    outDensity ψ p = ∑ l : F2 × F2, ((p l : ℝ) : ℂ) • proj (vec (pauliErr l.1 l.2 (cnot ψ))) := by
  refine sum_congr rfl fun l _ => ?_
  congr 1
  have hterm : ∀ mk : F2 × F2, proj (vec (remoteCNOT ψ l.1 l.2 mk.1 mk.2)) =
      (1 / 4 : ℂ) • proj (vec (pauliErr l.1 l.2 (cnot ψ))) := by
    intro mk
    ext i j
    simp only [proj, vec, remoteCNOT_eq, vecMulVec_apply, Pi.star_apply, star_mul', star_chi,
      Matrix.smul_apply, smul_eq_mul]
    have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [h2]
    calc chi (mk.2 * l.1 + l.2 * mk.1) * (1 / 2) * pauliErr l.1 l.2 (cnot ψ) i.1 i.2 *
          (chi (mk.2 * l.1 + l.2 * mk.1) * (1 / 2) * star (pauliErr l.1 l.2 (cnot ψ) j.1 j.2))
        = (chi (mk.2 * l.1 + l.2 * mk.1) * chi (mk.2 * l.1 + l.2 * mk.1)) * (1 / 4) *
          (pauliErr l.1 l.2 (cnot ψ) i.1 i.2 * star (pauliErr l.1 l.2 (cnot ψ) j.1 j.2)) := by
          ring
      _ = 1 / 4 * (pauliErr l.1 l.2 (cnot ψ) i.1 i.2 *
          star (pauliErr l.1 l.2 (cnot ψ) j.1 j.2)) := by rw [chi_mul_self]; ring
  rw [sum_congr rfl fun mk _ => hterm mk, sum_const, card_univ, Fintype.card_prod, ZMod.card,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-- With a perfect pair the remote `CNOT` is exactly the `CNOT`. -/
theorem outDensity_perfect (ψ : State2) :
    outDensity ψ (fun l => if l = 0 then 1 else 0) = proj (vec (cnot ψ)) := by
  rw [outDensity_eq, sum_eq_single (0 : F2 × F2)]
  · simp [pauliErr_zero]
  · intro l _ hl
    simp [hl]
  · simp

/-- **Stochastic-location form** (Gottesman, Section 14.1): the remote `CNOT` is the ideal `CNOT`
with weight `p(0)` plus a mixture of the three Pauli errors `X_t`, `Z_c`, `Z_c X_t` with total
weight `∑_{l ≠ 0} p(l) = 1 - p(0)`: it fails with probability exactly the infidelity of the
pair. -/
theorem outDensity_eq_ideal_add (ψ : State2) (p : F2 × F2 → ℝ) :
    outDensity ψ p = ((p 0 : ℝ) : ℂ) • proj (vec (cnot ψ)) +
      ∑ l ∈ univ.erase (0 : F2 × F2), ((p l : ℝ) : ℂ) • proj (vec (pauliErr l.1 l.2 (cnot ψ))) := by
  rw [outDensity_eq, ← add_sum_erase _ _ (mem_univ (0 : F2 × F2))]
  simp [pauliErr_zero]

theorem sum_erase_eq_one_sub {p : F2 × F2 → ℝ} (hp : ∑ l, p l = 1) :
    ∑ l ∈ univ.erase (0 : F2 × F2), p l = 1 - p 0 := by
  rw [← hp, ← add_sum_erase _ _ (mem_univ (0 : F2 × F2))]
  ring

theorem star_dotProduct_proj_mulVec (u v : F2 × F2 → ℂ) :
    star u ⬝ᵥ (proj v *ᵥ u) = ((Complex.normSq (star u ⬝ᵥ v) : ℝ) : ℂ) := by
  rw [proj, vecMulVec_mulVec, dotProduct_smul, Complex.normSq_eq_conj_mul_self]
  simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  rw [mul_comm]
  congr 1
  simp only [dotProduct, map_sum, map_mul, Pi.star_apply, Complex.star_def, Complex.conj_conj]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem star_vec_cnot_dotProduct (ψ : State2) :
    star (vec (cnot ψ)) ⬝ᵥ vec (cnot ψ) = star (vec ψ) ⬝ᵥ vec ψ := by
  simp only [dotProduct, vec, cnot, Pi.star_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  exact Fintype.sum_equiv (Equiv.addRight c) _ _ fun t => rfl

/-- **The fidelity of the remote `CNOT` is at least that of the pair**: for a normalized input
`ψ` and a Bell-diagonal pair of label distribution `p ≥ 0`, the overlap of the output with the
ideal output `CNOT |ψ⟩` is at least `p(0)`, the fidelity of the pair with `|Φ⁺⟩`. -/
theorem fidelity_ge (ψ : State2) (hψ : star (vec ψ) ⬝ᵥ vec ψ = 1) {p : F2 × F2 → ℝ}
    (hp : ∀ l, 0 ≤ p l) :
    p 0 ≤ (star (vec (cnot ψ)) ⬝ᵥ (outDensity ψ p *ᵥ vec (cnot ψ))).re := by
  rw [outDensity_eq, sum_mulVec, dotProduct_sum, Complex.re_sum]
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, star_dotProduct_proj_mulVec]
  have hterm : ∀ l : F2 × F2, 0 ≤ (((p l : ℝ) : ℂ) * ((Complex.normSq (star (vec (cnot ψ)) ⬝ᵥ
      vec (pauliErr l.1 l.2 (cnot ψ))) : ℝ) : ℂ)).re := by
    intro l
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (hp l) (Complex.normSq_nonneg _)
  calc p 0 = (((p 0 : ℝ) : ℂ) * ((Complex.normSq (star (vec (cnot ψ)) ⬝ᵥ
        vec (pauliErr (0 : F2 × F2).1 (0 : F2 × F2).2 (cnot ψ))) : ℝ) : ℂ)).re := by
        simp only [Prod.fst_zero, Prod.snd_zero, pauliErr_zero, star_vec_cnot_dotProduct, hψ,
          map_one, Complex.ofReal_one, mul_one, Complex.ofReal_re]
    _ ≤ _ := single_le_sum (fun l _ => hterm l) (mem_univ _)

end Channel

/-! ### The end-to-end error budget -/

section Budget

open Recurrence Repeater

/-- A label distribution is a probability distribution. -/
structure IsLabelDist (p : F2 × F2 → ℝ) : Prop where
  nonneg : ∀ l, 0 ≤ p l
  sum_eq_one : ∑ l, p l = 1

theorem isLabelDist_werner {F : ℝ} (h0 : 0 ≤ F) (h1 : F ≤ 1) : IsLabelDist (werner F) where
  nonneg l := by
    unfold werner StabCode.depolarizingDist
    split_ifs <;> linarith
  sum_eq_one := StabCode.sum_depolarizingDist _

@[simp] theorem werner_zero (F : ℝ) : werner F 0 = F := by
  simp [werner, StabCode.depolarizingDist]

/-- **A Werner pair gives a remote `CNOT` failing with probability `1 - F`**: the output is the
ideal output with weight `F`, plus each of the Pauli errors `X_t`, `Z_c`, `Z_c X_t` with weight
`(1 - F)/3`, and the fidelity is at least `F`. -/
theorem remoteCNOT_werner (ψ : State2) {F : ℝ} (h0 : 0 ≤ F) (h1 : F ≤ 1) :
    outDensity ψ (werner F) = ((F : ℝ) : ℂ) • proj (vec (cnot ψ)) +
      ∑ l ∈ univ.erase (0 : F2 × F2), ((werner F l : ℝ) : ℂ) •
        proj (vec (pauliErr l.1 l.2 (cnot ψ))) ∧
    ∑ l ∈ univ.erase (0 : F2 × F2), werner F l = 1 - F ∧
    (star (vec ψ) ⬝ᵥ vec ψ = 1 →
      F ≤ (star (vec (cnot ψ)) ⬝ᵥ (outDensity ψ (werner F) *ᵥ vec (cnot ψ))).re) := by
  refine ⟨by rw [outDensity_eq_ideal_add, werner_zero], ?_, fun hψ => ?_⟩
  · rw [sum_erase_eq_one_sub (isLabelDist_werner h0 h1).sum_eq_one, werner_zero]
  · have := fidelity_ge ψ hψ (isLabelDist_werner h0 h1).nonneg
    rwa [werner_zero] at this

theorem prod_mem_unit (l : List ℝ) (hl : ∀ w ∈ l, 0 ≤ w ∧ w ≤ 1) :
    0 ≤ l.prod ∧ l.prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    obtain ⟨h0, h1⟩ := ih fun w hw => hl w (by simp [hw])
    rw [List.prod_cons]
    exact ⟨mul_nonneg ha.1 h0, by nlinarith [ha.1, ha.2]⟩

/-- `1 - ∏ w ≤ ∑ (1 - w)` for factors in `[0, 1]`. -/
theorem one_sub_prod_le_sum (l : List ℝ) (hl : ∀ w ∈ l, 0 ≤ w ∧ w ≤ 1) :
    1 - l.prod ≤ (l.map fun w => 1 - w).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    have hl' : ∀ w ∈ l, 0 ≤ w ∧ w ≤ 1 := fun w hw => hl w (by simp [hw])
    have hP := prod_mem_unit l hl'
    have := ih hl'
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    nlinarith [ha.1, ha.2, hP.1, hP.2]

variable {V : Type*} {G : SimpleGraph V}

/-- **Routing**: the end-to-end pair obtained by swapping Werner pairs of fidelities
`F_e ∈ [1/4, 1]` along a route has infidelity at most the sum of the link infidelities. -/
theorem one_sub_walkFidelity_le (F : Sym2 V → ℝ) {u v : V} (p : G.Walk u v)
    (hF : ∀ e ∈ p.edges, 1 / 4 ≤ F e ∧ F e ≤ 1) :
    1 - walkFidelity F p ≤ (p.edges.map fun e => 1 - F e).sum := by
  rw [walkFidelity_eq]
  have hmem : ∀ w ∈ p.edges.map fun e => wernerParam (F e), 0 ≤ w ∧ w ≤ 1 := by
    intro w hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
    have := hF e he
    unfold wernerParam
    constructor <;> linarith
  have h := one_sub_prod_le_sum _ hmem
  rw [List.map_map] at h
  have hsum : (p.edges.map fun e => 1 - F e).sum =
      3 / 4 * (p.edges.map ((fun w => 1 - w) ∘ fun e => wernerParam (F e))).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp, wernerParam]
    ring
  rw [hsum]
  linarith

theorem walkFidelity_mem (F : Sym2 V → ℝ) {u v : V} (p : G.Walk u v)
    (hF : ∀ e ∈ p.edges, 1 / 4 ≤ F e ∧ F e ≤ 1) :
    0 ≤ walkFidelity F p ∧ walkFidelity F p ≤ 1 := by
  have h := prod_wernerParam_mem (l := p.edges.map F) fun f hf => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf
    exact hF e he
  rw [List.map_map] at h
  simp only [Function.comp_def] at h
  rw [walkFidelity_eq]
  constructor <;> nlinarith [h.1, h.2]

/-- **The end-to-end error budget of a routed remote `CNOT`** (Gottesman, Section 14.6 and
Section 18.2): swapping Werner pairs along a route and using the resulting pair for a remote
`CNOT` gives the ideal `CNOT` followed by a Pauli error with probability at most
`∑_e (1 - F_e)`; so the remote `CNOT` fits a stochastic fault-tolerance budget `ε` (a location
of failure probability at most `ε`) as soon as the link infidelities sum to at most `ε`. -/
theorem remoteCNOT_route_budget (ψ : State2) (F : Sym2 V → ℝ) {u v : V} (p : G.Walk u v)
    (hF : ∀ e ∈ p.edges, 1 / 4 ≤ F e ∧ F e ≤ 1) {ε : ℝ}
    (hε : (p.edges.map fun e => 1 - F e).sum ≤ ε) :
    outDensity ψ (walkLabel F p) = ((walkFidelity F p : ℝ) : ℂ) • proj (vec (cnot ψ)) +
      ∑ l ∈ univ.erase (0 : F2 × F2), ((walkLabel F p l : ℝ) : ℂ) •
        proj (vec (pauliErr l.1 l.2 (cnot ψ))) ∧
    IsLabelDist (walkLabel F p) ∧
    ∑ l ∈ univ.erase (0 : F2 × F2), walkLabel F p l ≤ ε := by
  have hm := walkFidelity_mem F p hF
  rw [walkLabel_eq]
  obtain ⟨h1, h2, -⟩ := remoteCNOT_werner ψ hm.1 hm.2
  exact ⟨h1, isLabelDist_werner hm.1 hm.2, h2 ▸ (one_sub_walkFidelity_le F p hF).trans hε⟩

/-- **Distance-independent budget with nested repeaters** (Briegel–Dür–Cirac–Zoller): if the
elementary Werner pairs have fidelity `F₀ > (1 + √3)/4` (`1/2 < swapFidelity F₀ F₀`), some fixed
number `r` of purification rounds per nesting level makes the remote `CNOT` over `2^n` segments
fail with probability at most `1 - F₀`, for every `n`. -/
theorem remoteCNOT_nested_budget {F₀ : ℝ} (h0 : 0 ≤ F₀) (h1 : F₀ ≤ 1)
    (hthr : 1 / 2 < swapFidelity F₀ F₀) :
    ∃ r : ℕ, ∀ (n : ℕ) (ψ : State2), IsLabelDist (nestedLabel F₀ r n) ∧
      ∑ l ∈ univ.erase (0 : F2 × F2), nestedLabel F₀ r n l ≤ 1 - F₀ ∧
      outDensity ψ (nestedLabel F₀ r n) =
        ((nestedFidelity F₀ r n : ℝ) : ℂ) • proj (vec (cnot ψ)) +
        ∑ l ∈ univ.erase (0 : F2 × F2), ((nestedLabel F₀ r n l : ℝ) : ℂ) •
          proj (vec (pauliErr l.1 l.2 (cnot ψ))) := by
  obtain ⟨r, hr⟩ := nested_repeater_fidelity h0 h1 hthr
  have hq : 1 / 4 ≤ F₀ := by
    rw [swapFidelity_self] at hthr
    nlinarith
  refine ⟨r, fun n ψ => ?_⟩
  have hm := nestedFidelity_mem hq h1 r n
  rw [nestedLabel_eq_werner]
  obtain ⟨h1', h2', -⟩ := remoteCNOT_werner ψ (by linarith [hm.1]) hm.2
  refine ⟨isLabelDist_werner (by linarith [hm.1]) hm.2, ?_, h1'⟩
  rw [h2']
  linarith [(hr n).1]

end Budget

end RemoteCNOT

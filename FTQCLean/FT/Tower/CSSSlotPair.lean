/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSChoiPair
import FTQCLean.FT.Tower.SlotCode

/-!
# The encoded magic pair from a CSS state and a non-Clifford measurement of the slots

Gottesman (`arXiv:1310.2984v3`) takes gates, preparations and measurements from a finite
universal set (l.95) and teleports a logical gate `U` through the ancilla `(1 ⊗ U)|Φ⟩`
(Section 6, l.441–449); for the `π/8` gate this ancilla is not a stabilizer state. This file
gives the state-level identity behind this library's preparation of that ancilla, which is not
the source's: a CSS state on the qubits `R` and on the slots `S` of a slot code `A`, a code on
which the `π/8` gate is transversal, followed by one non-Clifford one-qubit measurement on every
slot.

Let `ζ = e^{iπ/4}` and `φ = ζ^k`, where `k` represents the inverse of the unit `A.a` of
`ZMod 8`. Since `|c| ≡ a · (λ · c) (mod 8)` on the slot code, `φ^{|c|} = ζ^{λ · c}` for every
codeword `c`. Each slot is measured in the eigenbasis of `D† X D`, `D = diag(1, φ)`; the outcome
`σ_i` labels the eigenvector `D† Z^{σ_i}|+⟩` of eigenvalue `(-1)^{σ_i}`. For `A.a = 1` this is the
measurement of `T† X T`, for `A.a = 7` that of `T X T†`. The state left on `R` at the outcomes
`σ : S → F2` is the partial matrix element of `⟨+|^S Z^σ D^{⊗S}` (`slotProj`), unnormalized: its
trace is the probability of `σ`.

For the CSS state `∑_{c ∈ A.code} G|λ · c⟩ ⊗ |c⟩` of `slotChoiCode V w A`, where `G|y⟩` is the
uniform superposition of the words `u ∈ V` with `w · u = y`:
* with no error, the outcomes `σ` orthogonal to the codewords of class `0` leave
  `|C₀| / 2^{|S|}` times the encoded state `G T|+⟩` up to the Pauli operator `Z^{(one · σ) w}`,
  and the others leave `0` (`slotProj_cssRho`, `slotProj_cssRho_eq_zero`);
* with a Pauli error `X^e Z^f` on the slots whose support contains no bad set of `A`, every
  outcome leaves a nonnegative multiple of the encoded state up to `Z^{(dec σ) w}`
  (`slotProj_pauli_conj_cssRho`), and, when `w · ℓ = 1` for some `ℓ ∈ V`, the outcomes of each
  decoded class have total weight exactly `1/2` (`sum_slotProj_pauli_conj_cssRho`). The law of
  the outcomes inside a class is in general not uniform. A Pauli operator on `R` is carried
  along as a conjugation.

The proof expands the phase of an `X` error on a slot,
`φ^{|c + e|} = φ^{|c|} ∑_u ĥ_e(u) (-1)^{u · c}`, where `ĥ_e(u)` vanishes unless the support
of `u` lies in that of `e`. Every term with `σ + f + u` orthogonal to the codewords of class `0`
then carries the logical bit `one · (σ + f + u)`, which is `dec σ` when the support of `e` and
`f` avoids the bad sets.

For the encoded Bell pairs of a CSS code, `V = bellXCode C` and `w = pairLogZ C q`, the encoded
state is the encoded `T` pair `cssPairInRho C (teleState T_q)` (`cssPairInRho_teleState_tGate`).
For the one-slot code the CSS code is the Choi code (`slotChoiCode_unit`), and the measurement is
the single measurement of `T† X T` on the extra qubit.

## Main definitions

* `FTQCLean.Tower.zeta8`: the eighth root of unity `e^{iπ/4}`.
* `FTQCLean.Tower.SlotCode.slotPhase`: the phase `φ` of a slot code.
* `FTQCLean.Tower.SlotCode.classZeroCode`: the codewords of class `0`.
* `FTQCLean.Tower.SlotCode.slotProj`: the state left on `R` by the slot measurement.
* `FTQCLean.Tower.SlotCode.slotScale`: the amplitude of the outcome of the slot measurement.

## Main statements

* `FTQCLean.Tower.SlotCode.slotProj_pauli_conj_cssRho_eq`: the state left at every outcome,
  with an explicit coefficient.
* `FTQCLean.Tower.SlotCode.slotProj_cssRho`, `FTQCLean.Tower.SlotCode.slotProj_cssRho_eq_zero`:
  no error.
* `FTQCLean.Tower.SlotCode.slotProj_pauli_conj_cssRho`,
  `FTQCLean.Tower.SlotCode.sum_slotProj_pauli_conj_cssRho`: a Pauli error whose support on the
  slots avoids the bad sets.
* `FTQCLean.Tower.SlotCode.sum_slotProj_apply`: the outcomes sum to the partial trace.
* `FTQCLean.Tower.SlotCode.slotProj_pmat_conj_zero`: a `Z` operator on the slots flips the
  outcomes.
* `FTQCLean.Tower.slotChoiCode_unit` and the specializations to the encoded `T` pair.
-/

open Matrix Finset CSSTower CSSInput PhaseTeleport CircuitMemory

namespace FTQCLean.Tower

/-! ### Phases -/

/-- **The eighth root of unity** `ζ = e^{iπ/4}`, the ratio of the two phases of the `π/8`
gate. -/
noncomputable def zeta8 : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)

theorem norm_zeta8 : ‖zeta8‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem zeta8_pow_eight : zeta8 ^ 8 = 1 := by
  rw [zeta8, ← Complex.exp_natCast_mul]
  have h : ((8 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

/-- A complex number of norm `1` times its conjugate is `1`. -/
private theorem star_mul_self_of_norm {z : ℂ} (h : ‖z‖ = 1) : star z * z = 1 := by
  have := Complex.conj_mul' z
  rw [h] at this
  simpa using this

/-- **The phases of the raw magic state**: `magicRho y y' = ζ^y conj(ζ^{y'}) / 2`. -/
theorem magicRho_apply_zeta8 (y y' : Unit → F2) :
    magicRho y y' = 2⁻¹ * (zeta8 ^ (y ()).val * star (zeta8 ^ (y' ()).val)) := by
  set t0 : ℂ := Complex.exp ((-1 : ℂ) * ((Real.pi / 8 : ℝ) : ℂ) * Complex.I) with ht0_def
  have ht : ∀ b : F2,
      Complex.exp ((-1 : ℂ) ^ (b.val + 1) * ((Real.pi / 8 : ℝ) : ℂ) * Complex.I) =
        t0 * zeta8 ^ b.val := by
    intro b
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · simp [t0]
    · rw [show (1 : F2).val = 1 from rfl, pow_one, ht0_def, zeta8, ← Complex.exp_add]
      congr 1
      push_cast
      ring
  have ht0 : t0 * star t0 = 1 := by
    rw [mul_comm]
    refine star_mul_self_of_norm ?_
    have : (-1 : ℂ) * ((Real.pi / 8 : ℝ) : ℂ) * Complex.I = ((-(Real.pi / 8) : ℝ) : ℂ) *
        Complex.I := by
      push_cast
      ring
    rw [ht0_def, this]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [magicRho_apply, ht, ht, star_mul]
  linear_combination (2⁻¹ * (zeta8 ^ (y ()).val * star (zeta8 ^ (y' ()).val))) * ht0

/-- A sum over `F2` is the sum of its two terms. -/
private theorem sum_F2_eq {M : Type} [AddCommMonoid M] (g : F2 → M) : ∑ j, g j = g 0 + g 1 := by
  rw [show (univ : Finset F2) = {0, 1} by decide, sum_pair (by decide)]

/-- Adding words on `R ⊕ S` blockwise. -/
private theorem elim_add_elim_F2 {R S : Type} (u eR : R → F2) (c eS : S → F2) :
    Sum.elim u c + Sum.elim eR eS = Sum.elim (u + eR) (c + eS) := by
  funext x
  rcases x with r | s <;> rfl

/-- The dot product on `R ⊕ S` blockwise. -/
private theorem elim_dotProduct_elim_F2 {R S : Type} [Fintype R] [Fintype S]
    (a b : R → F2) (c d : S → F2) : Sum.elim a c ⬝ᵥ Sum.elim b d = a ⬝ᵥ b + c ⬝ᵥ d := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- `X^0 Z^0` is the identity. -/
private theorem pmat_zero_zero {Q : Type} [Fintype Q] [DecidableEq Q] :
    pmat (0 : Q → F2) 0 = 1 := by
  ext t s
  simp [pmat_apply, Matrix.one_apply]

open scoped Classical in
/-- **The entries of a Pauli conjugate of a CSS state**: `|K|⁻¹ ψ(x) conj ψ(y)` with
`ψ(x) = (-1)^{f · (x + e)}` for `x + e ∈ K` and `0` otherwise. -/
private theorem pmat_conj_cssRho_apply {Q : Type} [Fintype Q] [DecidableEq Q]
    (K : LinearCode F2 Q) (e f x y : Q → F2) :
    (pmat e f * cssRho K * (pmat e f)ᴴ) x y = (Nat.card K : ℂ)⁻¹ *
      ((if x + e ∈ K then sg (f ⬝ᵥ (x + e)) else 0) *
        star (if y + e ∈ K then sg (f ⬝ᵥ (y + e)) else 0)) := by
  rw [mul_pmat_conjTranspose_apply, pmat_mul_apply, cssRho_apply]
  by_cases hx : x + e ∈ K <;> by_cases hy : y + e ∈ K <;> simp [hx, hy]
  ring

open scoped Classical in
/-- **The entries of a Pauli conjugate of the encoded magic state**: `|V|⁻¹ Ψ(u) conj Ψ(v)` with
`Ψ(u) = (-1)^{b · (u + a)} ζ^{w · (u + a)}` for `u + a ∈ V` and `0` otherwise. -/
theorem pmat_conj_cosetRho_apply {R : Type} [Fintype R] [DecidableEq R] (V : LinearCode F2 R)
    (w a b u v : R → F2) :
    (pmat a b * cosetRho V w magicRho * (pmat a b)ᴴ) u v = (Nat.card V : ℂ)⁻¹ *
      ((if u + a ∈ V then sg (b ⬝ᵥ (u + a)) * zeta8 ^ (w ⬝ᵥ (u + a)).val else 0) *
        star (if v + a ∈ V then sg (b ⬝ᵥ (v + a)) * zeta8 ^ (w ⬝ᵥ (v + a)).val else 0)) := by
  rw [mul_pmat_conjTranspose_apply, pmat_mul_apply, cosetRho_apply, magicRho_apply_zeta8]
  by_cases hx : u + a ∈ V <;> by_cases hy : v + a ∈ V <;> simp [hx, hy]
  ring

/-! ### The phase and the classes of a slot code -/

namespace SlotCode

variable {S : Type} [Fintype S] [DecidableEq S]

/-- **The phase of a slot code** `φ = ζ^k`, with `k` representing the inverse of the unit `a`
of `ZMod 8`, so that `φ^{|c|} = ζ^{λ · c}` on the code (`slotPhase_pow_hammingNorm`). -/
noncomputable def slotPhase (A : SlotCode S) : ℂ :=
  zeta8 ^ ((A.isUnit_a.unit⁻¹ : (ZMod 8)ˣ) : ZMod 8).val

omit [DecidableEq S] in
theorem norm_slotPhase (A : SlotCode S) : ‖A.slotPhase‖ = 1 := by
  rw [slotPhase, norm_pow, norm_zeta8, one_pow]

omit [DecidableEq S] in
theorem slotPhase_ne_zero (A : SlotCode S) : A.slotPhase ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_slotPhase]; exact one_ne_zero)

omit [DecidableEq S] in
/-- **The phase of a codeword is fixed by its class**: `φ^{|c|} = ζ^{λ · c}` for `c ∈ A.code`,
from `|c| ≡ a · (λ · c) (mod 8)`: the `π/8` gate is transversal on the slot code. -/
theorem slotPhase_pow_hammingNorm (A : SlotCode S) {c : S → F2} (hc : c ∈ A.code) :
    A.slotPhase ^ hammingNorm c = zeta8 ^ (A.cls ⬝ᵥ c).val := by
  set k := ((A.isUnit_a.unit⁻¹ : (ZMod 8)ˣ) : ZMod 8).val with hk_def
  have hk : ((k * hammingNorm c : ℕ) : ZMod 8) = ((A.cls ⬝ᵥ c).val : ZMod 8) := by
    rw [Nat.cast_mul, hk_def, ZMod.natCast_zmod_val, A.weight c hc, ← mul_assoc,
      A.isUnit_a.val_inv_mul, one_mul]
  have hlt : (A.cls ⬝ᵥ c).val < 8 := (ZMod.val_lt _).trans (by norm_num)
  rw [slotPhase, ← pow_mul, pow_eq_pow_mod _ zeta8_pow_eight,
    ← ZMod.val_natCast (n := 8) (k * hammingNorm c), hk, ZMod.val_natCast,
    Nat.mod_eq_of_lt hlt]

omit [DecidableEq S] in
/-- The weight of a binary word as the sum of the values of its letters. -/
private theorem hammingNorm_eq_sum_val (v : S → F2) : hammingNorm v = ∑ i, (v i).val := by
  rw [hammingNorm, card_filter]
  refine sum_congr rfl fun i _ => ?_
  rcases F2.eq_zero_or_eq_one (v i) with h | h
  · simp [h]
  · simp [h, show (1 : F2).val = 1 from rfl]

/-- **The codewords of class `0`** of a slot code. -/
def classZeroCode (A : SlotCode S) : LinearCode F2 S where
  carrier := {c | c ∈ A.code ∧ A.cls ⬝ᵥ c = 0}
  add_mem' hu hv := ⟨A.code.add_mem hu.1 hv.1, by rw [dotProduct_add, hu.2, hv.2, add_zero]⟩
  zero_mem' := ⟨A.code.zero_mem, dotProduct_zero _⟩
  smul_mem' c v hv := ⟨A.code.smul_mem c hv.1, by rw [dotProduct_smul, hv.2, smul_zero]⟩

omit [DecidableEq S] in
theorem mem_classZeroCode {A : SlotCode S} {c : S → F2} :
    c ∈ A.classZeroCode ↔ c ∈ A.code ∧ A.cls ⬝ᵥ c = 0 :=
  Iff.rfl

open scoped Classical in
/-- **The character sum over a class**: the sum of `(-1)^{v · c}` over the codewords `c` of
class `y` is `|C₀| (-1)^{y (one · v)}` if `v` is orthogonal to the codewords `C₀` of class `0`,
and `0` otherwise. -/
theorem sum_class_sg (A : SlotCode S) (y : F2) (v : S → F2) :
    ∑ c : S → F2, (if c ∈ A.code ∧ A.cls ⬝ᵥ c = y then sg (v ⬝ᵥ c) else 0) =
      if v ∈ A.classZeroCode.dual then (Nat.card A.classZeroCode : ℂ) * sg (y * (A.one ⬝ᵥ v))
      else 0 := by
  rw [← Equiv.sum_comp (Equiv.addRight (y • A.one))]
  have hterm : ∀ c : S → F2,
      (if c + y • A.one ∈ A.code ∧ A.cls ⬝ᵥ (c + y • A.one) = y then
        sg (v ⬝ᵥ (c + y • A.one)) else 0) =
      (if c ∈ A.classZeroCode then sg (v ⬝ᵥ c) else 0) * sg (y * (A.one ⬝ᵥ v)) := by
    intro c
    have h1 : c + y • A.one ∈ A.code ↔ c ∈ A.code :=
      A.code.add_mem_iff_left (A.code.smul_mem _ A.one_mem)
    have h2 : A.cls ⬝ᵥ (c + y • A.one) = A.cls ⬝ᵥ c + y := by
      rw [dotProduct_add, dotProduct_smul, A.cls_one, smul_eq_mul, mul_one]
    by_cases hc : c ∈ A.classZeroCode
    · rw [ite_eq_left ⟨h1.2 hc.1, by rw [h2, hc.2, zero_add]⟩, ite_eq_left hc, dotProduct_add,
        dotProduct_smul, smul_eq_mul, sg_add, dotProduct_comm v A.one]
    · rw [ite_eq_right fun h => hc (mem_classZeroCode.2 ⟨h1.1 h.1, by
          rw [h2] at h; exact add_eq_right.1 h.2⟩),
        ite_eq_right hc, zero_mul]
  refine (Fintype.sum_congr _ _ hterm).trans ?_
  rw [← sum_mul, sum_code_sg]
  split_ifs <;> simp

end SlotCode

/-- A sum over the words of `R ⊕ S` as a double sum over the blocks. -/
private theorem sum_sumElim {R S : Type} [Fintype R] [DecidableEq R] [Fintype S]
    [DecidableEq S] (g : (R ⊕ S → F2) → ℂ) :
    ∑ x, g x = ∑ u : R → F2, ∑ c : S → F2, g (Sum.elim u c) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow R S F2).symm _ _ fun _ => rfl).symm

open scoped Classical in
/-- **The number of words of the CSS code of the pair and the slots**: `|V| |C₀|`. -/
theorem natCard_slotChoiCode {R S : Type} [Fintype R] [Fintype S] (V : LinearCode F2 R)
    (w : R → F2) (A : SlotCode S) :
    (Nat.card (slotChoiCode V w A) : ℂ) = Nat.card V * Nat.card A.classZeroCode := by
  classical
  rw [natCard_code_eq_sum, sum_sumElim, natCard_code_eq_sum V, sum_mul]
  refine Fintype.sum_congr (M := ℂ) _ _ fun u => ?_
  by_cases hu : u ∈ V
  · rw [ite_eq_left hu, one_mul]
    have h := A.sum_class_sg (w ⬝ᵥ u) 0
    rw [ite_eq_left (zero_mem _), dotProduct_zero, mul_zero, sg_zero, mul_one] at h
    rw [← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c ∈ A.code ∧ A.cls ⬝ᵥ c = w ⬝ᵥ u
    · rw [ite_eq_left (mem_slotChoiCode.2 ⟨hu, hc.1, hc.2.symm⟩), ite_eq_left hc,
        zero_dotProduct, sg_zero]
    · rw [ite_eq_right fun h => hc ⟨(mem_slotChoiCode.1 h).2.1, (mem_slotChoiCode.1 h).2.2.symm⟩,
        ite_eq_right hc]
  · rw [ite_eq_right hu, zero_mul]
    exact sum_eq_zero fun c _ => ite_eq_right fun h => hu (mem_slotChoiCode.1 h).1

/-! ### The measurement of the slots -/

namespace SlotCode

variable {S : Type} [Fintype S] [DecidableEq S]

/-- **The amplitude of the slot measurement**: `⟨+|^S Z^σ D |c⟩ = 2^{-|S|/2} (-1)^{σ · c} φ^{|c|}`
without the factor `2^{-|S|/2}`, with `D = diag(1, φ)` on every slot. -/
noncomputable def slotAmp (A : SlotCode S) (σ c : S → F2) : ℂ :=
  sg (σ ⬝ᵥ c) * A.slotPhase ^ hammingNorm c

/-- **The state left on `R` by the measurement of the slots** (this library's preparation of the
ancilla of Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–449, by a one-qubit measurement
from a finite universal set, l.95). Every slot `i` of a state `ρ` of `R ⊕ S` is measured in the
eigenbasis of `D† X D`, `D = diag(1, φ)` with `φ = A.slotPhase`, and the outcome `σ i` labels the
eigenvector `D† Z^{σ i}|+⟩`; for `A.a = 1` this is the measurement of `T† X T`. The unnormalized
state left on `R` at the outcomes `σ` has the entry
`2^{-|S|} ∑_{c, c'} (-1)^{σ · (c + c')} φ^{|c|} conj(φ^{|c'|}) ρ(u ⊕ c, v ⊕ c')` at `(u, v)`; its
trace is the probability of `σ`. -/
noncomputable def slotProj {R : Type} (A : SlotCode S) (σ : S → F2)
    (ρ : Matrix (R ⊕ S → F2) (R ⊕ S → F2) ℂ) : Matrix (R → F2) (R → F2) ℂ :=
  Matrix.of fun u v => ((2 : ℂ) ^ Fintype.card S)⁻¹ * ∑ c : S → F2, ∑ c' : S → F2,
    A.slotAmp σ c * ρ (Sum.elim u c) (Sum.elim v c') * star (A.slotAmp σ c')

theorem slotProj_apply {R : Type} (A : SlotCode S) (σ : S → F2)
    (ρ : Matrix (R ⊕ S → F2) (R ⊕ S → F2) ℂ) (u v : R → F2) :
    A.slotProj σ ρ u v = ((2 : ℂ) ^ Fintype.card S)⁻¹ * ∑ c : S → F2, ∑ c' : S → F2,
      A.slotAmp σ c * ρ (Sum.elim u c) (Sum.elim v c') * star (A.slotAmp σ c') :=
  rfl

/-- The orthogonality of the slot bases: `∑_σ (-1)^{σ · c} (-1)^{σ · c'}` is `2^{|S|}` for
`c = c'` and `0` otherwise. -/
private theorem sum_sg_mul_sg (c c' : S → F2) :
    ∑ σ : S → F2, sg (σ ⬝ᵥ c) * sg (σ ⬝ᵥ c') =
      if c = c' then (2 : ℂ) ^ Fintype.card S else 0 := by
  simp_rw [← sg_add, ← dotProduct_add, dotProduct_comm _ (c + c')]
  rw [sum_sg_dot_F2]
  refine if_congr ⟨fun h => ?_, fun h => by rw [h, F2.vec_add_self]⟩ rfl rfl
  rw [← zero_add c', ← h, add_assoc, F2.vec_add_self, add_zero]

/-- **The measurement of the slots is complete**: the states left at all outcomes sum to the
partial trace over the slots. -/
theorem sum_slotProj_apply {R : Type} (A : SlotCode S) (ρ : Matrix (R ⊕ S → F2) (R ⊕ S → F2) ℂ)
    (u v : R → F2) :
    (∑ σ : S → F2, A.slotProj σ ρ) u v = ∑ c : S → F2, ρ (Sum.elim u c) (Sum.elim v c) := by
  have hφ : ∀ c : S → F2, A.slotPhase ^ hammingNorm c * star (A.slotPhase ^ hammingNorm c) = 1 :=
    fun c => by
      rw [mul_comm]
      exact star_mul_self_of_norm (by rw [norm_pow, norm_slotPhase, one_pow])
  have h2 : ((2 : ℂ) ^ Fintype.card S) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hinner : ∀ c c' : S → F2, ∑ σ : S → F2, A.slotAmp σ c * ρ (Sum.elim u c) (Sum.elim v c') *
      star (A.slotAmp σ c') = if c = c' then (2 : ℂ) ^ Fintype.card S *
        ρ (Sum.elim u c) (Sum.elim v c) else 0 := by
    intro c c'
    have : ∀ σ : S → F2, A.slotAmp σ c * ρ (Sum.elim u c) (Sum.elim v c') *
        star (A.slotAmp σ c') = (sg (σ ⬝ᵥ c) * sg (σ ⬝ᵥ c')) *
          (ρ (Sum.elim u c) (Sum.elim v c') *
            (A.slotPhase ^ hammingNorm c * star (A.slotPhase ^ hammingNorm c'))) := by
      intro σ
      rw [slotAmp, slotAmp, star_mul', star_sg]
      ring
    rw [Finset.sum_congr rfl fun σ _ => this σ, ← sum_mul, sum_sg_mul_sg]
    split_ifs with h
    · rw [h, hφ, mul_one]
    · rw [zero_mul]
  rw [Matrix.sum_apply]
  simp only [slotProj_apply]
  rw [← mul_sum, sum_comm, Finset.sum_congr rfl fun c _ => sum_comm]
  simp only [hinner, sum_ite_eq, mem_univ, ite_true, ← mul_sum]
  field_simp

/-- **A `Z` operator on the slots flips the outcomes**: measuring the slots of `Z^f ρ Z^f` at the
outcomes `σ` leaves what measuring the slots of `ρ` leaves at `σ + f`, since `Z` commutes with
`D` and `Z D† Z^{σ_i}|+⟩ = D† Z^{σ_i + 1}|+⟩`. -/
theorem slotProj_pmat_conj_zero {R : Type} [Fintype R] [DecidableEq R] (A : SlotCode S)
    (σ f : S → F2) (ρ : Matrix (R ⊕ S → F2) (R ⊕ S → F2) ℂ) :
    A.slotProj σ (pmat 0 (Sum.elim 0 f) * ρ * (pmat 0 (Sum.elim 0 f))ᴴ) = A.slotProj (σ + f) ρ := by
  refine Matrix.ext fun u v => ?_
  rw [slotProj_apply, slotProj_apply]
  congr 1
  refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => ?_
  rw [mul_pmat_conjTranspose_apply, pmat_mul_apply, add_zero, add_zero, elim_dotProduct_elim_F2,
    elim_dotProduct_elim_F2, zero_dotProduct, zero_dotProduct, zero_add, zero_add, slotAmp,
    slotAmp, slotAmp, slotAmp, add_dotProduct, add_dotProduct, dotProduct_comm f c,
    dotProduct_comm f c', sg_add, sg_add, star_mul', star_mul', star_mul', star_sg, star_sg]
  ring

/-! ### The phase of an `X` error on the slots -/

/-- **The coefficients of the phase of an `X` error on one slot**: with
`h_b(x) = φ^{|x + b| - |x|}`, `ĥ_b(y) = (h_b(0) + (-1)^y h_b(1)) / 2`, so that
`h_b(x) = ∑_y ĥ_b(y) (-1)^{y x}`. For `b = 0` this is `1` at `y = 0` and `0` at `y = 1`;
for `b = 1` it is `(φ ± φ⁻¹) / 2`. -/
noncomputable def slotTwistCoef (A : SlotCode S) (b y : F2) : ℂ :=
  2⁻¹ * (A.slotPhase ^ b.val + sg y * (A.slotPhase ^ (1 + b).val * A.slotPhase⁻¹))

omit [DecidableEq S] in
theorem slotTwistCoef_zero (A : SlotCode S) (y : F2) :
    A.slotTwistCoef 0 y = if y = 0 then 1 else 0 := by
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    simp only [slotTwistCoef, add_zero, ZMod.val_zero, pow_zero, show (1 : F2).val = 1 from rfl,
      pow_one, mul_inv_cancel₀ A.slotPhase_ne_zero, sg_zero, sg_one] <;> norm_num

omit [DecidableEq S] in
/-- The one-slot identity `∑_y ĥ_b(y) (-1)^{y x} φ^x = φ^{x + b}`. -/
private theorem sum_slotTwistCoef (A : SlotCode S) (b x : F2) :
    (∑ y : F2, A.slotTwistCoef b y * sg (y * x)) * A.slotPhase ^ x.val =
      A.slotPhase ^ (x + b).val := by
  have hφ := A.slotPhase_ne_zero
  rw [sum_F2_eq]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    simp [slotTwistCoef, show (1 : F2).val = 1 from rfl, show (1 : F2) + 1 = 0 from rfl] <;>
    field_simp <;> ring

/-- **The phase of a word shifted by `e`**: `φ^{|c + e|} = φ^{|c|} ∑_u ĥ_e(u) (-1)^{u · c}`, with
`ĥ_e(u) = ∏_i ĥ_{e_i}(u_i)`, which vanishes unless the support of `u` lies in that of `e`. -/
theorem slotPhase_pow_hammingNorm_add (A : SlotCode S) (c e : S → F2) :
    A.slotPhase ^ hammingNorm (c + e) = A.slotPhase ^ hammingNorm c *
      ∑ u : S → F2, (∏ i, A.slotTwistCoef (e i) (u i)) * sg (u ⬝ᵥ c) := by
  have hexp : ∑ u : S → F2, (∏ i, A.slotTwistCoef (e i) (u i)) * sg (u ⬝ᵥ c) =
      ∏ i, ∑ y : F2, A.slotTwistCoef (e i) y * sg (y * c i) := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun u _ => ?_
    rw [dotProduct, sg_sum, ← prod_mul_distrib]
  rw [hexp, hammingNorm_eq_sum_val, hammingNorm_eq_sum_val, ← prod_pow_eq_pow_sum,
    ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, mul_comm, sum_slotTwistCoef]

open scoped Classical in
/-- **The amplitude of the slot outcomes** for the bit vector `τ` and an `X` error `e` on the
slots: `|C₀| ∑_u ĥ_e(u)` over the `u` with `τ + u` orthogonal to the codewords `C₀` of
class `0`. -/
noncomputable def slotScale (A : SlotCode S) (τ e : S → F2) : ℂ :=
  Nat.card A.classZeroCode * ∑ u : S → F2,
    if τ + u ∈ A.classZeroCode.dual then ∏ i, A.slotTwistCoef (e i) (u i) else 0

open scoped Classical in
/-- **The amplitude of a class**: if every `u` with `ĥ_e(u) ≠ 0` and `τ + u` orthogonal to the
codewords of class `0` has the logical bit `one · (τ + u) = d`, then the sum over the codewords
`c` of class `y` of `(-1)^{τ · c} φ^{|c + e|}` is `slotScale τ e · ζ^y (-1)^{y d}`. -/
theorem sum_class_slotPhase (A : SlotCode S) (τ e : S → F2) (y d : F2)
    (hd : ∀ u : S → F2, ∏ i, A.slotTwistCoef (e i) (u i) ≠ 0 →
      τ + u ∈ A.classZeroCode.dual → A.one ⬝ᵥ (τ + u) = d) :
    ∑ c : S → F2, (if c ∈ A.code ∧ A.cls ⬝ᵥ c = y then
        sg (τ ⬝ᵥ c) * A.slotPhase ^ hammingNorm (c + e) else 0) =
      A.slotScale τ e * zeta8 ^ y.val * sg (y * d) := by
  have hterm : ∀ c : S → F2, (if c ∈ A.code ∧ A.cls ⬝ᵥ c = y then
        sg (τ ⬝ᵥ c) * A.slotPhase ^ hammingNorm (c + e) else 0) =
      zeta8 ^ y.val * ∑ u : S → F2, (∏ i, A.slotTwistCoef (e i) (u i)) *
        (if c ∈ A.code ∧ A.cls ⬝ᵥ c = y then sg ((τ + u) ⬝ᵥ c) else 0) := by
    intro c
    by_cases hc : c ∈ A.code ∧ A.cls ⬝ᵥ c = y
    · simp only [hc, and_self, ite_true]
      rw [slotPhase_pow_hammingNorm_add, A.slotPhase_pow_hammingNorm hc.1, hc.2, mul_sum,
        mul_sum, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [add_dotProduct, sg_add]
      ring
    · simp [hc]
  rw [Finset.sum_congr rfl fun c _ => hterm c, ← mul_sum, sum_comm]
  simp only [← mul_sum, sum_class_sg]
  simp only [slotScale, mul_sum, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  by_cases h0 : ∏ i, A.slotTwistCoef (e i) (u i) = 0
  · simp [h0]
  · by_cases hu : τ + u ∈ A.classZeroCode.dual
    · rw [ite_eq_left hu, ite_eq_left hu, hd u h0 hu]
      ring
    · rw [ite_eq_right hu, ite_eq_right hu]
      ring

end SlotCode

/-! ### The state left by the measurement of the slots of the CSS state -/

namespace SlotCode

variable {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

open scoped Classical in
/-- **The state left by the slot measurement, with an explicit coefficient** (this library's
preparation of the ancilla `(1 ⊗ T)|Φ⟩` of Gottesman `arXiv:1310.2984v3`, Section 6,
lines 441–449, by a one-qubit measurement from a finite universal set, l.95). Let the CSS state
of `slotChoiCode V w A` carry the Pauli error `X^e Z^f`, `e = eR ⊕ eS`, `f = fR ⊕ fS`, and measure
the slots with outcomes `σ`. If every `u` with `ĥ_{eS}(u) ≠ 0` and `σ + fS + u` orthogonal to the
codewords of class `0` has the logical bit `one · (σ + fS + u) = d`, the state left on `R` is
`|slotScale (σ + fS) eS|² / (2^{|S|} |C₀|)` times the encoded magic state `cosetRho V w magicRho`
conjugated by the Pauli operator `X^{eR} Z^{fR + d w}`. -/
theorem slotProj_pauli_conj_cssRho_eq (V : LinearCode F2 R) (w : R → F2) (A : SlotCode S)
    (eR fR : R → F2) (eS fS σ : S → F2) (d : F2)
    (hd : ∀ u : S → F2, ∏ i, A.slotTwistCoef (eS i) (u i) ≠ 0 →
      σ + fS + u ∈ A.classZeroCode.dual → A.one ⬝ᵥ (σ + fS + u) = d) :
    A.slotProj σ (pmat (Sum.elim eR eS) (Sum.elim fR fS) * cssRho (slotChoiCode V w A) *
        (pmat (Sum.elim eR eS) (Sum.elim fR fS))ᴴ) =
      ((Complex.normSq (A.slotScale (σ + fS) eS) /
          (2 ^ Fintype.card S * Nat.card A.classZeroCode) : ℝ) : ℂ) •
        (pmat eR (fR + d • w) * cosetRho V w magicRho * (pmat eR (fR + d • w))ᴴ) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (R ⊕ S → F2) → ℂ, ψ = fun x =>
      if x + Sum.elim eR eS ∈ slotChoiCode V w A then
        sg (Sum.elim fR fS ⬝ᵥ (x + Sum.elim eR eS)) else 0 := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (R → F2) → ℂ, Ψ = fun x => if x + eR ∈ V then
      sg ((fR + d • w) ⬝ᵥ (x + eR)) * zeta8 ^ (w ⬝ᵥ (x + eR)).val else 0 := ⟨_, rfl⟩
  -- the amplitude of the vector left on `R`
  have hΦ : ∀ x : R → F2, ∑ c : S → F2, A.slotAmp σ c * ψ (Sum.elim x c) =
      sg (σ ⬝ᵥ eS) * A.slotScale (σ + fS) eS * Ψ x := by
    intro x
    by_cases hx : x + eR ∈ V
    · rw [← Equiv.sum_comp (Equiv.addRight eS)]
      have hterm : ∀ c : S → F2,
          A.slotAmp σ ((Equiv.addRight eS) c) * ψ (Sum.elim x ((Equiv.addRight eS) c)) =
            sg (σ ⬝ᵥ eS) * sg (fR ⬝ᵥ (x + eR)) *
              (if c ∈ A.code ∧ A.cls ⬝ᵥ c = w ⬝ᵥ (x + eR) then
                sg ((σ + fS) ⬝ᵥ c) * A.slotPhase ^ hammingNorm (c + eS) else 0) := by
        intro c
        have hc' : c + eS + eS = c := by rw [add_assoc, F2.vec_add_self, add_zero]
        simp only [Equiv.coe_addRight, hψ, slotAmp, elim_add_elim_F2, hc',
          elim_dotProduct_elim_F2]
        by_cases hc : c ∈ A.code ∧ A.cls ⬝ᵥ c = w ⬝ᵥ (x + eR)
        · rw [ite_eq_left (mem_slotChoiCode.2 ⟨hx, hc.1, hc.2.symm⟩), ite_eq_left hc,
            dotProduct_add, add_dotProduct, sg_add, sg_add, sg_add]
          ring
        · rw [ite_eq_right fun h => hc ⟨(mem_slotChoiCode.1 h).2.1,
            (mem_slotChoiCode.1 h).2.2.symm⟩, ite_eq_right hc, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl fun c _ => hterm c, ← mul_sum,
        A.sum_class_slotPhase (σ + fS) eS (w ⬝ᵥ (x + eR)) d hd, hΨ]
      simp only [hx, ite_true]
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, sg_add, mul_comm d]
      ring
    · have h0 : ∀ c, ψ (Sum.elim x c) = 0 := fun c => by
        simp only [hψ, elim_add_elim_F2]
        exact ite_eq_right fun h => hx (mem_slotChoiCode.1 h).1
      simp only [h0, mul_zero, sum_const_zero, hΨ, hx, ite_false]
  have hρ : ∀ x y, (pmat (Sum.elim eR eS) (Sum.elim fR fS) * cssRho (slotChoiCode V w A) *
      (pmat (Sum.elim eR eS) (Sum.elim fR fS))ᴴ) x y =
        (Nat.card (slotChoiCode V w A) : ℂ)⁻¹ * (ψ x * star (ψ y)) := by
    intro x y
    rw [hψ]
    exact pmat_conj_cssRho_apply _ _ _ x y
  have hT : ∀ x y, (pmat eR (fR + d • w) * cosetRho V w magicRho * (pmat eR (fR + d • w))ᴴ) x y =
      (Nat.card V : ℂ)⁻¹ * (Ψ x * star (Ψ y)) := by
    intro x y
    rw [hΨ]
    exact pmat_conj_cosetRho_apply V w eR (fR + d • w) x y
  refine Matrix.ext fun u v => ?_
  rw [slotProj_apply, Matrix.smul_apply, hT, smul_eq_mul]
  simp only [hρ]
  have hsum : ∑ c : S → F2, ∑ c' : S → F2, A.slotAmp σ c *
      ((Nat.card (slotChoiCode V w A) : ℂ)⁻¹ * (ψ (Sum.elim u c) * star (ψ (Sum.elim v c')))) *
        star (A.slotAmp σ c') = (Nat.card (slotChoiCode V w A) : ℂ)⁻¹ *
          ((∑ c : S → F2, A.slotAmp σ c * ψ (Sum.elim u c)) *
            star (∑ c' : S → F2, A.slotAmp σ c' * ψ (Sum.elim v c'))) := by
    rw [star_sum, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun c' _ => ?_
    rw [star_mul']
    ring
  rw [hsum, hΦ, hΦ, natCard_slotChoiCode, star_mul', star_mul', star_sg]
  have hk : (Complex.normSq (A.slotScale (σ + fS) eS) : ℂ) =
      A.slotScale (σ + fS) eS * star (A.slotScale (σ + fS) eS) :=
    (Complex.mul_conj _).symm
  have hs := sg_mul_self (σ ⬝ᵥ eS)
  have hV := natCard_code_ne_zero V
  have hC := natCard_code_ne_zero A.classZeroCode
  push_cast
  rw [hk]
  field_simp
  linear_combination (A.slotScale (σ + fS) eS * star (A.slotScale (σ + fS) eS) *
    (Ψ u * star (Ψ v))) * hs

omit [Fintype R] [DecidableEq R] [DecidableEq S] in
/-- With no `X` error, `ĥ_0(u)` is `1` at `u = 0` and `0` elsewhere. -/
private theorem prod_slotTwistCoef_zero (A : SlotCode S) (u : S → F2) :
    ∏ i, A.slotTwistCoef ((0 : S → F2) i) (u i) = if u = 0 then 1 else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp [slotTwistCoef_zero]
  · obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra h
      exact hu (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
    rw [ite_eq_right hu]
    exact prod_eq_zero (mem_univ i) (by rw [Pi.zero_apply, slotTwistCoef_zero, ite_eq_right hi])

omit [Fintype R] [DecidableEq R] in
open scoped Classical in
private theorem slotScale_zero (A : SlotCode S) (σ : S → F2) :
    A.slotScale σ 0 =
      if σ ∈ A.classZeroCode.dual then (Nat.card A.classZeroCode : ℂ) else 0 := by
  rw [slotScale, Fintype.sum_eq_single 0 fun u hu => ?_]
  · rw [prod_slotTwistCoef_zero, ite_eq_left rfl, add_zero]
    split_ifs <;> simp
  · rw [prod_slotTwistCoef_zero, ite_eq_right hu, ite_self]

omit [Fintype R] [DecidableEq R] [DecidableEq S] in
/-- With no error, the logical bit of every contributing term is `one · σ`. -/
private theorem logical_bit_zero (A : SlotCode S) (u : S → F2)
    (hu : ∏ i, A.slotTwistCoef ((0 : S → F2) i) (u i) ≠ 0) : u = 0 := by
  rw [prod_slotTwistCoef_zero] at hu
  by_contra h
  exact hu (ite_eq_right h)

open scoped Classical in
/-- **The slot measurement of the CSS state, no error, a contributing outcome** (this library's
preparation of the ancilla `(1 ⊗ T)|Φ⟩` of Gottesman `arXiv:1310.2984v3`, Section 6,
lines 441–449, by a one-qubit measurement from a finite universal set, l.95): if `σ` is
orthogonal to the codewords `C₀` of class `0`, the state left on `R` is `|C₀| / 2^{|S|}` times the
encoded magic state `cosetRho V w magicRho` conjugated by the Pauli operator `Z^{(one · σ) w}`. -/
theorem slotProj_cssRho (V : LinearCode F2 R) (w : R → F2) (A : SlotCode S) {σ : S → F2}
    (hσ : σ ∈ A.classZeroCode.dual) :
    A.slotProj σ (cssRho (slotChoiCode V w A)) =
      ((Nat.card A.classZeroCode : ℂ) / 2 ^ Fintype.card S) •
        (pmat 0 ((A.one ⬝ᵥ σ) • w) * cosetRho V w magicRho * (pmat 0 ((A.one ⬝ᵥ σ) • w))ᴴ) := by
  have h := slotProj_pauli_conj_cssRho_eq V w A 0 0 0 0 σ (A.one ⬝ᵥ σ) fun u hu _ => by
    rw [logical_bit_zero A u hu, add_zero, add_zero]
  rw [Sum.elim_zero_zero, pmat_zero_zero, Matrix.one_mul, conjTranspose_one,
    Matrix.mul_one, zero_add, add_zero, slotScale_zero, ite_eq_left hσ, Complex.normSq_natCast]
    at h
  rw [h]
  congr 1
  have hC := natCard_code_ne_zero A.classZeroCode
  push_cast
  field_simp

omit [DecidableEq R] in
open scoped Classical in
/-- **The slot measurement of the CSS state, no error, other outcomes**: if `σ` is not
orthogonal to the codewords of class `0`, the outcome `σ` has probability `0`. -/
theorem slotProj_cssRho_eq_zero (V : LinearCode F2 R) (w : R → F2) (A : SlotCode S)
    {σ : S → F2} (hσ : σ ∉ A.classZeroCode.dual) :
    A.slotProj σ (cssRho (slotChoiCode V w A)) = 0 := by
  classical
  have h := slotProj_pauli_conj_cssRho_eq V w A 0 0 0 0 σ 0 fun u hu hdual => by
    rw [logical_bit_zero A u hu, add_zero, add_zero] at hdual
    exact absurd hdual hσ
  rw [Sum.elim_zero_zero, pmat_zero_zero, Matrix.one_mul, conjTranspose_one,
    Matrix.mul_one, add_zero, slotScale_zero, ite_eq_right hσ, map_zero, zero_div,
    Complex.ofReal_zero, zero_smul] at h
  exact h

/-- **The slot measurement of the CSS state with a Pauli error** (this library's preparation of
the ancilla `(1 ⊗ T)|Φ⟩` of Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–449, by a
one-qubit measurement from a finite universal set, l.95). Let the CSS state of
`slotChoiCode V w A` carry the Pauli error `X^e Z^f`, `e = eR ⊕ eS`, `f = fR ⊕ fS`, such that the
slots `i` with `eS i ≠ 0` or `fS i ≠ 0` contain no bad set of `A`. Then at every outcome `σ` the
state left on `R` is a nonnegative multiple of the encoded magic state `cosetRho V w magicRho`
conjugated by the Pauli operator `X^{eR} Z^{fR + (dec σ) w}`. -/
theorem slotProj_pauli_conj_cssRho (V : LinearCode F2 R) (w : R → F2) (A : SlotCode S)
    (eR fR : R → F2) (eS fS σ : S → F2)
    (h : A.mal.Avoiding (univ.filter fun i => eS i ≠ 0 ∨ fS i ≠ 0)) :
    ∃ c : ℝ, 0 ≤ c ∧
      A.slotProj σ (pmat (Sum.elim eR eS) (Sum.elim fR fS) * cssRho (slotChoiCode V w A) *
          (pmat (Sum.elim eR eS) (Sum.elim fR fS))ᴴ) =
        (c : ℂ) • (pmat eR (fR + A.dec σ • w) * cosetRho V w magicRho *
          (pmat eR (fR + A.dec σ • w))ᴴ) := by
  refine ⟨_, div_nonneg (Complex.normSq_nonneg _) (by positivity),
    slotProj_pauli_conj_cssRho_eq V w A eR fR eS fS σ (A.dec σ) fun u hu hdual => ?_⟩
  have hsupp : ∀ i, u i ≠ 0 → eS i ≠ 0 := by
    intro i hui hei
    apply hu
    refine prod_eq_zero (mem_univ i) ?_
    rw [hei, slotTwistCoef_zero, ite_eq_right hui]
  have hdec := A.dec_add (σ + fS + u)
    (fun c hc hc0 => LinearCode.mem_dual.1 hdual c ⟨hc, hc0⟩) (fS + u) (h.mono fun i hi => ?_)
  · have hσ' : σ + fS + u + (fS + u) = σ := by rw [add_assoc σ fS u, add_assoc, F2.vec_add_self,
      add_zero]
    rw [hσ'] at hdec
    exact hdec.symm
  · rw [mem_filter] at hi ⊢
    refine ⟨mem_univ _, ?_⟩
    by_cases hf : fS i = 0
    · left
      exact hsupp i (by simpa [hf] using hi.2)
    · exact Or.inr hf

open scoped Classical in
/-- **Each decoded class of slot outcomes has weight `1/2`** (this library's preparation of the
ancilla `(1 ⊗ T)|Φ⟩` of Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–449, by a one-qubit
measurement from a finite universal set, l.95). Let `ℓ ∈ V` with `w · ℓ = 1`, and let the CSS
state of `slotChoiCode V w A` carry the Pauli error `X^e Z^f`, `e = eR ⊕ eS`, `f = fR ⊕ fS`, such
that the slots `i` with `eS i ≠ 0` or `fS i ≠ 0` contain no bad set of `A`. The states left on `R`
at the outcomes `σ` with `dec σ = j` sum to `1/2` times the encoded magic state
`cosetRho V w magicRho` conjugated by `X^{eR} Z^{fR + j w}`. -/
theorem sum_slotProj_pauli_conj_cssRho (V : LinearCode F2 R) (w : R → F2) (A : SlotCode S)
    {ℓ : R → F2} (hℓ : ℓ ∈ V) (hwℓ : w ⬝ᵥ ℓ = 1) (eR fR : R → F2) (eS fS : S → F2)
    (h : A.mal.Avoiding (univ.filter fun i => eS i ≠ 0 ∨ fS i ≠ 0)) (j : F2) :
    ∑ σ with A.dec σ = j,
        A.slotProj σ (pmat (Sum.elim eR eS) (Sum.elim fR fS) * cssRho (slotChoiCode V w A) *
          (pmat (Sum.elim eR eS) (Sum.elim fR fS))ᴴ) =
      (2⁻¹ : ℂ) • (pmat eR (fR + j • w) * cosetRho V w magicRho * (pmat eR (fR + j • w))ᴴ) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = pmat (Sum.elim eR eS) (Sum.elim fR fS) * cssRho (slotChoiCode V w A) *
      (pmat (Sum.elim eR eS) (Sum.elim fR fS))ᴴ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : F2 → Matrix (R → F2) (R → F2) ℂ, T = fun j =>
      pmat eR (fR + j • w) * cosetRho V w magicRho * (pmat eR (fR + j • w))ᴴ := ⟨_, rfl⟩
  have hT' : ∀ j, pmat eR (fR + j • w) * cosetRho V w magicRho * (pmat eR (fR + j • w))ᴴ = T j :=
    fun j => by rw [hT]
  rw [← hρ, hT']
  choose c _ hc using fun σ => slotProj_pauli_conj_cssRho V w A eR fR eS fS σ h
  obtain ⟨s, hs⟩ : ∃ s : F2 → ℂ, s = fun j => ∑ σ with A.dec σ = j, (c σ : ℂ) := ⟨_, rfl⟩
  have hcls : ∀ j, ∑ σ with A.dec σ = j, A.slotProj σ ρ = s j • T j := by
    intro j
    rw [hs, sum_smul]
    refine sum_congr rfl fun σ hσ => ?_
    rw [hρ, hc σ, (mem_filter.1 hσ).2, hT']
  have htot : ∑ σ, A.slotProj σ ρ = s 0 • T 0 + s 1 • T 1 := by
    rw [← sum_fiberwise univ A.dec, sum_F2_eq, hcls, hcls]
  have hV := natCard_code_ne_zero V
  have hC := natCard_code_ne_zero A.classZeroCode
  have hK := natCard_slotChoiCode V w A
  have hρe : ∀ x y, ρ x y = (Nat.card (slotChoiCode V w A) : ℂ)⁻¹ *
      ((if x + Sum.elim eR eS ∈ slotChoiCode V w A then
          sg (Sum.elim fR fS ⬝ᵥ (x + Sum.elim eR eS)) else 0) *
        star (if y + Sum.elim eR eS ∈ slotChoiCode V w A then
          sg (Sum.elim fR fS ⬝ᵥ (y + Sum.elim eR eS)) else 0)) :=
    fun x y => by rw [hρ, pmat_conj_cssRho_apply]
  have hℓ' : eR + ℓ + eR = ℓ := by rw [add_right_comm, F2.vec_add_self, zero_add]
  -- the diagonal entry at `eR`
  have e1 : (∑ σ, A.slotProj σ ρ) eR eR = (Nat.card V : ℂ)⁻¹ := by
    rw [sum_slotProj_apply, ← Equiv.sum_comp (Equiv.addRight eS)]
    have hterm : ∀ c : S → F2, ρ (Sum.elim eR ((Equiv.addRight eS) c))
        (Sum.elim eR ((Equiv.addRight eS) c)) = (Nat.card (slotChoiCode V w A) : ℂ)⁻¹ *
          (if c ∈ A.code ∧ A.cls ⬝ᵥ c = 0 then sg (0 ⬝ᵥ c) else 0) := by
      intro c
      have hc' : c + eS + eS = c := by rw [add_assoc, F2.vec_add_self, add_zero]
      rw [hρe]
      simp only [Equiv.coe_addRight, elim_add_elim_F2, hc', F2.vec_add_self]
      by_cases hc : c ∈ A.code ∧ A.cls ⬝ᵥ c = 0
      · rw [ite_eq_left (mem_slotChoiCode.2 ⟨zero_mem V, hc.1,
          (dotProduct_zero w).trans hc.2.symm⟩),
          ite_eq_left hc, star_sg, sg_mul_self, zero_dotProduct, sg_zero]
      · rw [ite_eq_right fun h => hc ⟨(mem_slotChoiCode.1 h).2.1,
          (mem_slotChoiCode.1 h).2.2.symm.trans (dotProduct_zero w)⟩, ite_eq_right hc,
          zero_mul, mul_zero]
    rw [Finset.sum_congr rfl fun c _ => hterm c, ← mul_sum, sum_class_sg, ite_eq_left (zero_mem _),
      zero_mul, sg_zero, mul_one, hK]
    field_simp
  -- the entry at `(eR, eR + ℓ)`
  have e2 : (∑ σ, A.slotProj σ ρ) eR (eR + ℓ) = 0 := by
    rw [sum_slotProj_apply]
    refine sum_eq_zero fun c _ => ?_
    rw [hρe]
    by_cases h1 : Sum.elim eR c + Sum.elim eR eS ∈ slotChoiCode V w A
    · have h2 : Sum.elim (eR + ℓ) c + Sum.elim eR eS ∉ slotChoiCode V w A := by
        intro h2
        rw [elim_add_elim_F2] at h1 h2
        have a := (mem_slotChoiCode.1 h1).2.2
        have b := (mem_slotChoiCode.1 h2).2.2
        simp only [Sum.elim_inl, Sum.elim_inr] at a b
        rw [F2.vec_add_self, dotProduct_zero] at a
        rw [hℓ', hwℓ, ← a] at b
        exact absurd b (by decide)
      rw [ite_eq_right h2, star_zero, mul_zero, mul_zero]
    · rw [ite_eq_right h1, zero_mul, mul_zero]
  -- the entries of the two encoded states
  have hT1 : ∀ j, T j eR eR = (Nat.card V : ℂ)⁻¹ := by
    intro j
    rw [hT]
    simp only
    rw [pmat_conj_cosetRho_apply, F2.vec_add_self, ite_eq_left (zero_mem _), dotProduct_zero,
      dotProduct_zero, sg_zero, ZMod.val_zero, pow_zero, one_mul, star_one, mul_one, mul_one]
  have hT2 : ∀ j, T j eR (eR + ℓ) =
      (Nat.card V : ℂ)⁻¹ * star (sg (fR ⬝ᵥ ℓ + j) * zeta8) := by
    intro j
    rw [hT]
    simp only
    rw [pmat_conj_cosetRho_apply, F2.vec_add_self, hℓ', ite_eq_left (zero_mem _),
      ite_eq_left hℓ, dotProduct_zero, dotProduct_zero, sg_zero, ZMod.val_zero, pow_zero,
      one_mul, one_mul, add_dotProduct, smul_dotProduct, hwℓ, smul_eq_mul, mul_one,
      show (1 : F2).val = 1 from rfl, pow_one]
  have E1 := congrArg (fun M => M eR eR) htot
  have E2 := congrArg (fun M => M eR (eR + ℓ)) htot
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e1, e2, hT1, hT2] at E1 E2
  have hζ : zeta8 ≠ 0 := Complex.exp_ne_zero _
  have hsum : s 0 + s 1 = 1 := by
    field_simp at E1
    linear_combination -E1
  have hne : (Nat.card V : ℂ)⁻¹ * star (sg (fR ⬝ᵥ ℓ) * zeta8) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hV) (star_ne_zero.2 (mul_ne_zero (sg_ne_zero _) hζ))
  have hdiff : s 0 = s 1 := by
    rw [add_zero, sg_add, sg_one, star_mul', star_mul', star_mul', star_neg, star_one] at E2
    have : (s 0 - s 1) * ((Nat.card V : ℂ)⁻¹ * star (sg (fR ⬝ᵥ ℓ) * zeta8)) = 0 := by
      rw [star_mul']
      linear_combination -E2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)
  rw [hcls j]
  congr 1
  rcases F2.eq_zero_or_eq_one j with rfl | rfl
  · linear_combination (2⁻¹ : ℂ) * hsum + (2⁻¹ : ℂ) * hdiff
  · linear_combination (2⁻¹ : ℂ) * hsum - (2⁻¹ : ℂ) * hdiff

end SlotCode

/-! ### The one-slot code and the encoded `T` pair -/

/-- **The one-slot code gives the Choi code**: for `SlotCode.unit` the CSS code of the pair and
the slots is `choiCode V w`, and the slot measurement is the measurement of `T† X T` on the extra
qubit of the Choi state. -/
theorem slotChoiCode_unit {R : Type} [Fintype R] (V : LinearCode F2 R) (w : R → F2) :
    slotChoiCode V w SlotCode.unit = choiCode V w := by
  ext v
  rw [mem_slotChoiCode, mem_choiCode]
  have h1 : ((1 : Unit → F2) ⬝ᵥ fun s => v (Sum.inr s)) = v (Sum.inr ()) := by
    simp [dotProduct]
  simp only [SlotCode.unit, Submodule.mem_top, true_and, h1]
  exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩

section Pair

variable {Q S : Type} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S] (C : CSSCode Q)
  (q : cssLogPiv C) (A : SlotCode S)

open scoped Classical in
/-- **The slot measurement for the encoded `T` pair, no error** (this library's preparation of
the ancilla `(1 ⊗ T_q)|Φ⟩` of Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–449, by a
one-qubit measurement from a finite universal set, l.95): for the encoded Bell pairs of `C` and
the logical `Z` of the second block at `q`, an outcome `σ` orthogonal to the codewords `C₀` of
class `0` leaves `|C₀| / 2^{|S|}` times the encoded `T` pair conjugated by `Z^{(one · σ) Z̄}`. -/
theorem slotProj_cssRho_magicPair {σ : S → F2} (hσ : σ ∈ A.classZeroCode.dual) :
    A.slotProj σ (cssRho (slotChoiCode (bellXCode C) (pairLogZ C q) A)) =
      ((Nat.card A.classZeroCode : ℂ) / 2 ^ Fintype.card S) •
        (pmat 0 ((A.one ⬝ᵥ σ) • pairLogZ C q) * cssPairInRho C (teleState (Clifford.tGate q)) *
          (pmat 0 ((A.one ⬝ᵥ σ) • pairLogZ C q))ᴴ) := by
  rw [cssPairInRho_teleState_tGate]
  exact SlotCode.slotProj_cssRho _ _ A hσ

/-- **The slot measurement for the encoded `T` pair with a Pauli error** (this library's
preparation of the ancilla `(1 ⊗ T_q)|Φ⟩` of Gottesman `arXiv:1310.2984v3`, Section 6,
lines 441–449): if the slots `i` with `eS i ≠ 0` or `fS i ≠ 0` contain no bad set of `A`, every
outcome `σ` leaves a nonnegative multiple of the encoded `T` pair conjugated by
`X^{eR} Z^{fR + (dec σ) Z̄}`. -/
theorem slotProj_pauli_conj_cssRho_magicPair (eR fR : Q ⊕ Q → F2) (eS fS σ : S → F2)
    (h : A.mal.Avoiding (univ.filter fun i => eS i ≠ 0 ∨ fS i ≠ 0)) :
    ∃ c : ℝ, 0 ≤ c ∧
      A.slotProj σ (pmat (Sum.elim eR eS) (Sum.elim fR fS) *
          cssRho (slotChoiCode (bellXCode C) (pairLogZ C q) A) *
          (pmat (Sum.elim eR eS) (Sum.elim fR fS))ᴴ) =
        (c : ℂ) • (pmat eR (fR + A.dec σ • pairLogZ C q) *
          cssPairInRho C (teleState (Clifford.tGate q)) *
          (pmat eR (fR + A.dec σ • pairLogZ C q))ᴴ) := by
  rw [cssPairInRho_teleState_tGate]
  exact SlotCode.slotProj_pauli_conj_cssRho _ _ A eR fR eS fS σ h

/-- **Each decoded class of slot outcomes for the encoded `T` pair has weight `1/2`** (this
library's preparation of the ancilla `(1 ⊗ T_q)|Φ⟩` of Gottesman `arXiv:1310.2984v3`, Section 6,
lines 441–449): if the slots `i` with `eS i ≠ 0` or `fS i ≠ 0` contain no bad set of `A`, the
outcomes with `dec σ = j` leave in total `1/2` times the encoded `T` pair conjugated by
`X^{eR} Z^{fR + j Z̄}`. -/
theorem sum_slotProj_pauli_conj_cssRho_magicPair (eR fR : Q ⊕ Q → F2) (eS fS : S → F2)
    (h : A.mal.Avoiding (univ.filter fun i => eS i ≠ 0 ∨ fS i ≠ 0)) (j : F2) :
    ∑ σ with A.dec σ = j,
        A.slotProj σ (pmat (Sum.elim eR eS) (Sum.elim fR fS) *
          cssRho (slotChoiCode (bellXCode C) (pairLogZ C q) A) *
          (pmat (Sum.elim eR eS) (Sum.elim fR fS))ᴴ) =
      (2⁻¹ : ℂ) • (pmat eR (fR + j • pairLogZ C q) * cssPairInRho C (teleState (Clifford.tGate q)) *
        (pmat eR (fR + j • pairLogZ C q))ᴴ) := by
  rw [cssPairInRho_teleState_tGate]
  exact SlotCode.sum_slotProj_pauli_conj_cssRho _ _ A (pairLogX_mem C q)
    (pairLogZ_dotProduct_pairLogX C q) eR fR eS fS h j

end Pair

end FTQCLean.Tower

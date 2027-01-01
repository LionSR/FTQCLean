/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.BaconShor.BaconShor5Universal
import FTQCLean.FT.Tower.Magic.Realize
import FTQCLean.FT.Tower.Magic.DistillCircuit

/-!
# Compiling Clifford + `T` circuits into the universal class of the `[[25, 1, 5]]` line tower

`FTQCLean.FT.Tower.Codes.BaconShor.BaconShor5Universal` proves the single-line threshold theorem for
the class `BS5Tower.UCirc`: CSS circuits (preparations, `CNOT`s, waits, `Z`/`X` measurements) whose
bases are chosen by causal classical feed-forward, on an input density matrix holding the magic
states `|A⟩ = T|+⟩` and `|Y⟩ = S|+⟩`. Its docstring argued that this class is universal. This file
proves it: every Clifford + `T` circuit is a `UCirc` with the same ideal Born law (Gottesman,
Section 13.2), and hence runs fault-tolerantly on a single line (Section 15.2.2).

## The compilation

A word `g : Fin k → CTGate ι` of gates `H`, `S = diag(1, i)`, `T = diag(1, e^{iπ/4})`, `CNOT` on a
register `ι`, applied to `ψ` and measured in the `Z` basis, becomes the circuit `circ g` on the
register and three ancillas per gate, six locations per gate (`CTGate.ops`) and a final `Z`
measurement per register qubit:

* `S`: a `|Y⟩` gadget — `CNOT` from the qubit to the ancilla `|Y⟩`, `Z` measurement with outcome
  `y`: it applies `S` up to `Z^{y + x_q}` (`dgZ_pst`, `sZ_fr`); measured in the `X` basis instead,
  the same gadget applies the identity up to `Z^y` (`dgX_pst`, `sX_fr`);
* `V = (1 + iX)/√2`: a `CNOT` from the ancilla `|Y⟩` to the qubit, `X` measurement
  (`vx_pst`, `v_fr`), up to `X^{y + z_q}`;
* `H = - X Z · S V S` (`svs_fr`): three `|Y⟩` gadgets;
* `T`: the injection of `|A⟩` (`tZ_fr`) applies `T` or `T†` according to its outcome plus the
  `X` frame of the qubit, followed by a `|Y⟩` gadget measured in the `Z` basis (the correction
  `S`, since `S T† = T`) or in the `X` basis (no correction): **the feed-forward**
  (`CTGate.xb`, `bas`);
* `CNOT`: applied directly, the frame propagated exactly (`cnot_fr`).

No Hadamard, phase gate or Pauli correction is ever applied: the Pauli frame `X^x Z^z` (`fr`) is
tracked classically (`CTGate.gupd`, `frN`), read by the feed-forward and by the readout
(`ro`: the final `Z` outcomes plus the `X` frame). The frame before a gate is a function of the
records of the earlier gates (`frN_congr`), so the bases are causal (`causal_bas`).

## Main statements

* `gate_step` (**one gate**): the six locations of a gadget, on a product state with the register
  in the frame `F` and the ancillas in their input states, apply the gate up to the new frame,
  with a scalar of squared norm `∏ nrm` (`1/2` per measurement).
* `kfold_spec`, `krausOf_mulVec`: every branch of the circuit maps the input to the frame of its
  record applied to `g_k ⋯ g_1 ψ`, times a scalar, the register projected on the final outcomes.
* `bornLaw_ucirc` (**the compilation theorem**): the ideal adaptive Born law
  (`BS5Tower.UCirc.bornLaw`) of `ucirc g ψ` is `y ↦ |(g_k ⋯ g_1 ψ)(y)|²`.
* `word_line_toleratesRate` (**every Clifford + `T` circuit on a single line**, with
  `BS5Tower.uline_localize_toleratesRate`): for `p ≤ 10⁻²⁷` and every `ε > 0`, the high levels of
  the universal line tower of the compiled circuit reproduce `|(g_k ⋯ g_1 ψ)(y)|²` within `ε`.
* `bornLaw_exW` (example with feed-forward): `H, T, S, H` on `|0⟩` gives `0` with probability
  `(2 - √2)/4`; `tg_uncorrected` and `wrong_word`: without the feed-forward (the `|Y⟩` of the
  `T` gadget always measured in the `X` basis), the branches on which the injection applied `T†`
  apply `T†`, and `H S T† H |0⟩` gives `0` with probability `(2 + √2)/4` instead.

## Restrictions

* The magic states `|A⟩`, `|Y⟩` are an input of the circuit (one ancilla each); in the tower they
  are encoded noiselessly once per level (`BS5Tower.ULevel.lnext`). Injection and distillation
  inside the `[[25, 1, 5]]` tower are not done here.
* The circuit measures the whole register in the `Z` basis at the end; intermediate
  measurements with classically controlled gates are not part of the word model.
* Six locations and three ancillas per gate (idle padding for `S`, `T` and `CNOT`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 6.1 (Clifford gates), 13.2 (magic states, injection, classically controlled
corrections), 15.2.2 (a single line, a distance-5 code).
-/

open Matrix Finset

open scoped ComplexOrder

namespace BS5Compile

open CSSTower CSSInput MagicRealize

/-! ### Scalars and one-qubit matrices -/

section Scalars

/-- `1 / √2`. -/
noncomputable def is2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- `ω = e^{iπ/4}`. -/
noncomputable def om : ℂ := Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)

theorem is2_sq : is2 * is2 = 1 / 2 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  rw [is2, ← mul_inv, h, one_div]

theorem norm_is2_sq : ‖is2‖ ^ 2 = 1 / 2 := by
  rw [is2, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

theorem norm_om : ‖om‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem om_mul_star : om * star om = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_om]
  norm_num

/-- `I · ω̄ = ω`. -/
theorem I_mul_star_om : Complex.I * star om = om := by
  have h : om * om = Complex.I := by
    rw [om, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring, Complex.exp_mul_I]
    rw [show (((Real.pi / 2 : ℝ) : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [← h, mul_assoc, om_mul_star, mul_one]

/-- **The state `|Y⟩ = S |+⟩ = (|0⟩ + i |1⟩) / √2`.** -/
noncomputable def magY (a : F2) : ℂ := is2 * (if a = 0 then 1 else Complex.I)

theorem magA_eq (a : F2) : magA a = is2 * (if a = 0 then 1 else om) := rfl



theorem sum_norm_magY_sq : ∑ a : F2, ‖magY a‖ ^ 2 = 1 := by
  rw [F2.sum_eq]
  simp only [magY, norm_mul, mul_pow, norm_is2_sq]
  simp
  norm_num

/-- The phase gate `S = diag(1, i)`. -/
noncomputable def sD (a : F2) : ℂ := if a = 0 then 1 else Complex.I

/-- The gate `T = diag(1, ω)`. -/
noncomputable def tD (a : F2) : ℂ := if a = 0 then 1 else om

/-- `T` (`e = 0`) or `T† = diag(1, ω̄)` (`e = 1`). -/
noncomputable def teD (e a : F2) : ℂ := if a = 0 then 1 else if e = 0 then om else star om

/-- **`V = (1 + i X) / √2`**, a square root of `X` up to a phase. -/
noncomputable def vM : Matrix F2 F2 ℂ := Matrix.of fun a b => is2 * (if a = b then 1 else Complex.I)

/-- The Hadamard gate `H = (1/√2) [[1, 1], [1, -1]]`. -/
noncomputable def hM : Matrix F2 F2 ℂ := Qubit.hadamard

theorem hM_apply (a b : F2) : hM a b = is2 * F2.sign ℂ (a * b) := by
  simp only [hM, Qubit.hadamard, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, is2, F2.sign]
  rw [ZMod.val_mul]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> rfl

end Scalars

/-! ### Pauli frames on a register -/

section Frame

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The Pauli frame** `X^x Z^z` applied to a register vector:
`(X^x Z^z φ)(s) = (-1)^{z · (s + x)} φ(s + x)`. -/
noncomputable def fr (x z : ι → F2) (φ : (ι → F2) → ℂ) : (ι → F2) → ℂ :=
  fun s => F2.sign ℂ (z ⬝ᵥ (s + x)) * φ (s + x)

omit [DecidableEq ι] in
theorem norm_fr (x z : ι → F2) (φ : (ι → F2) → ℂ) (s : ι → F2) :
    ‖fr x z φ s‖ = ‖φ (s + x)‖ := by
  rw [fr, norm_mul, F2.norm_sign, one_mul]

omit [DecidableEq ι] in
theorem fr_zero (φ : (ι → F2) → ℂ) : fr 0 0 φ = φ := by
  funext s
  simp [fr]

theorem single_dot (q : ι) (c : F2) (v : ι → F2) : Pi.single q c ⬝ᵥ v = c * v q := by
  simp [dotProduct, Pi.single_apply]

theorem dot_single (q : ι) (c : F2) (v : ι → F2) : v ⬝ᵥ Pi.single q c = v q * c := by
  simp [dotProduct, Pi.single_apply]

omit [Fintype ι] in
theorem update_add_eq (s x : ι → F2) (q : ι) (a : F2) :
    Function.update s q (a + x q) + x = Function.update (s + x) q a := by
  funext i
  by_cases h : i = q
  · subst h
    simp only [Pi.add_apply, Function.update_self]
    rw [add_assoc, F2.add_self, add_zero]
  · simp [Function.update_of_ne h]

theorem dot_update (z u : ι → F2) (q : ι) (a : F2) :
    z ⬝ᵥ Function.update u q a = z ⬝ᵥ u + z q * (a + u q) := by
  have e : Function.update u q a = u + Pi.single q (a + u q) := by
    funext i
    by_cases h : i = q
    · subst h
      simp only [Function.update_self, Pi.add_apply, Pi.single_eq_same]
      rw [add_comm a, ← add_assoc, F2.add_self, zero_add]
    · simp [h]
  rw [e, dotProduct_add, dot_single]

omit [Fintype ι] in
theorem single_add_apply (t x : ι → F2) (q : ι) (dx : F2) :
    (t + (x + Pi.single q dx) : ι → F2) q = t q + x q + dx := by
  simp [add_assoc]

omit [Fintype ι] in
theorem update_single (t x : ι → F2) (q : ι) (dx a : F2) :
    Function.update (t + (x + Pi.single q dx)) q a = Function.update (t + x) q a := by
  funext i
  by_cases h : i = q
  · subst h; simp
  · simp [h]

theorem dot_single_add (z t x : ι → F2) (q : ι) (dx dz : F2) :
    (z + Pi.single q dz) ⬝ᵥ (t + (x + Pi.single q dx)) =
      z ⬝ᵥ (t + x) + (z q * dx + dz * (t q + x q + dx)) := by
  rw [add_dotProduct, single_dot, single_add_apply, ← add_assoc t x, dotProduct_add, dot_single]
  ring

/-- **A one-qubit operator through a Pauli frame**: if the kernels `K` (actual) and `G` (ideal)
satisfy the scalar identity `hK`, then `K (X^x Z^z φ) = c X^{x'} Z^{z'} (G φ)`, the frame
changed on the qubit `q` only. -/
theorem onSite_fr (q : ι) (K G : Matrix F2 F2 ℂ) (c : ℂ) (dx dz : F2) (x z : ι → F2)
    (hK : ∀ b a, K b (a + x q) * F2.sign ℂ (z q * (a + x q + b)) =
      c * F2.sign ℂ (z q * dx + dz * (b + x q + dx)) * G (b + x q + dx) a)
    (φ : (ι → F2) → ℂ) :
    Qubit.onSite q K *ᵥ fr x z φ =
      c • fr (x + Pi.single q dx) (z + Pi.single q dz) (Qubit.onSite q G *ᵥ φ) := by
  funext t
  rw [Qubit.onSite_mulVec, Pi.smul_apply, smul_eq_mul, fr,
    Qubit.onSite_mulVec]
  have hre : ∑ a : F2, K (t q) a * fr x z φ (Function.update t q a) =
      ∑ a : F2, K (t q) (a + x q) * fr x z φ (Function.update t q (a + x q)) :=
    (Fintype.sum_equiv (Equiv.addRight (x q)) _ _ fun a => rfl).symm
  rw [hre, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fr, update_add_eq, dot_update, dot_single_add, single_add_apply, update_single, F2.sign_add,
    F2.sign_add]
  have h := hK (t q) a
  have hz : z q * (a + (t + x) q) = z q * (a + x q + t q) := by simp only [Pi.add_apply]; ring
  rw [hz]
  linear_combination (F2.sign ℂ (z ⬝ᵥ (t + x)) * φ (Function.update (t + x) q a)) * h

/-- **A one-qubit operator after a Pauli frame**: `X^x Z^z (K ψ) = c X^{x'} Z^{z'} (G ψ)` when
`K b a = c (-1)^{…} G (b + dx) a`. -/
theorem fr_onSite (q : ι) (K G : Matrix F2 F2 ℂ) (c : ℂ) (dx dz : F2) (x z : ι → F2)
    (hK : ∀ b a, K b a = c * F2.sign ℂ (z q * dx + dz * (b + dx)) * G (b + dx) a)
    (ψ : (ι → F2) → ℂ) :
    fr x z (Qubit.onSite q K *ᵥ ψ) =
      c • fr (x + Pi.single q dx) (z + Pi.single q dz) (Qubit.onSite q G *ᵥ ψ) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  simp only [fr, Qubit.onSite_mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dot_single_add, single_add_apply, update_single, F2.sign_add, hK]
  have e : (t + x) q = t q + x q := rfl
  rw [e, show t q + x q + dx = t q + x q + dx from rfl]
  ring

/-- **A diagonal one-qubit operator through a Pauli frame**: if `k b = c (-1)^{dz (b + x q)}
g (b + x q)`, then `diag(k) (X^x Z^z φ) = c X^x Z^{z + dz e_q} (diag(g) φ)`. -/
theorem diag_fr (q : ι) (k g : F2 → ℂ) (c : ℂ) (dz : F2) (x z : ι → F2)
    (hk : ∀ b, k b = c * F2.sign ℂ (dz * (b + x q)) * g (b + x q)) (φ : (ι → F2) → ℂ) :
    Qubit.onSite q (Matrix.diagonal k) *ᵥ fr x z φ =
      c • fr x (z + Pi.single q dz) (Qubit.onSite q (Matrix.diagonal g) *ᵥ φ) := by
  funext t
  rw [onSite_diagonal_mulVec, Pi.smul_apply, smul_eq_mul, fr, fr, onSite_diagonal_mulVec,
    add_dotProduct, single_dot, F2.sign_add, hk]
  simp only [Pi.add_apply]
  ring

/-- **A `CNOT` through a Pauli frame** (exactly): `CNOT (X^x Z^z φ) = X^{x'} Z^{z'} (CNOT φ)`,
the `X` frame of the control copied onto the target, the `Z` frame of the target onto the
control. -/
theorem cnot_fr {a b : ι} (hab : a ≠ b) (x z : ι → F2) (φ : (ι → F2) → ℂ) :
    Clifford.cnot a b *ᵥ fr x z φ =
      fr (x + Pi.single b (x a)) (z + Pi.single a (z b)) (Clifford.cnot a b *ᵥ φ) := by
  funext s
  rw [Clifford.cnot_mulVec_apply hab, fr, fr, Clifford.cnot_mulVec_apply hab]
  have hxa : (x + Pi.single b (x a) : ι → F2) a = x a := by simp [hab]
  have hupd : Function.update (s + (x + Pi.single b (x a))) b
      ((s + (x + Pi.single b (x a)) : ι → F2) b + (s + (x + Pi.single b (x a)) : ι → F2) a) =
      Function.update s b (s b + s a) + x := by
    funext i
    by_cases h : i = b
    · subst h
      simp only [Function.update_self, Pi.add_apply, Pi.single_eq_same, hxa]
      grind
    · simp [h]
  rw [hupd]
  congr 1
  have e1 : Function.update s b (s b + s a) = s + Pi.single b (s a) := by
    funext i
    by_cases h : i = b
    · subst h; simp
    · simp [h]
  rw [e1]
  congr 1
  simp only [dotProduct_add, add_dotProduct, single_dot, dot_single, Pi.single_apply,
    ite_false, Ne.symm hab]
  grind

end Frame

/-! ### One-qubit gadgets on product states -/

section Gadget

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The register part of a basis word of `ι ⊕ α`. -/
def rg (s : ι ⊕ α → F2) : ι → F2 := fun q => s (.inl q)

omit [Fintype ι] [Fintype α] in
theorem rg_update_inr (s : ι ⊕ α → F2) (i : α) (z : F2) :
    rg (Function.update s (.inr i) z) = rg s :=
  funext fun _ => Function.update_of_ne Sum.inl_ne_inr _ _

omit [Fintype ι] [Fintype α] in
theorem rg_update_inl (s : ι ⊕ α → F2) (q : ι) (z : F2) :
    rg (Function.update s (.inl q) z) = Function.update (rg s) q z := by
  funext q'
  by_cases h : q' = q
  · subst h; simp [rg]
  · simp only [rg, Function.update_of_ne h]
    exact Function.update_of_ne (fun e => h (Sum.inl_injective e)) _ _

omit [Fintype ι] in
theorem prod_update_inl (ν : α → F2 → ℂ) (s : ι ⊕ α → F2) (q : ι) (z : F2) :
    ∏ i', ν i' (Function.update s (.inl q) z (.inr i')) = ∏ i', ν i' (s (.inr i')) :=
  Finset.prod_congr rfl fun _ _ => by rw [Function.update_of_ne Sum.inr_ne_inl]

theorem measX_mulVec {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q) (y : F2)
    (v : (Q → F2) → ℂ) (s : Q → F2) :
    (Pauli.measProj (Pauli.X q) y *ᵥ v) s =
      (1 / 2 : ℂ) * (v s + F2.sign ℂ y * v (Function.update s q (s q + 1))) := by
  rw [measProj_X, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, pmat_zero_mulVec_apply]
  congr 3
  congr 1
  funext i
  by_cases h : i = q
  · subst h; simp
  · simp [h]

omit [Fintype ι] [DecidableEq ι] [DecidableEq α] in
theorem pst_apply (φ : (ι → F2) → ℂ) (ν : α → F2 → ℂ) (s : ι ⊕ α → F2) :
    pst φ ν s = φ (rg s) * ∏ i, ν i (s (.inr i)) := rfl

/-- `Ŵ_y = w 0 + (-1)^y w 1`. -/
noncomputable def hatW (w : F2 → ℂ) (y : F2) : ℂ := w 0 + F2.sign ℂ y * w 1

/-- The state `|±⟩` left by an `X` measurement with outcome `y`. -/
noncomputable def pmY (y : F2) (a : F2) : ℂ := is2 * F2.sign ℂ (y * a)

/-- The state `|y⟩` left by a `Z` measurement. -/
def dlt (y : F2) (a : F2) : ℂ := if a = y then 1 else 0

theorem hatW_spec (w : F2 → ℂ) (y a d : F2) :
    (1 / 2 : ℂ) * (w (a + d) + F2.sign ℂ y * w (a + 1 + d)) =
      is2 * hatW w y * F2.sign ℂ (y * d) * (is2 * F2.sign ℂ (y * a)) := by
  rw [show is2 * hatW w y * F2.sign ℂ (y * d) * (is2 * F2.sign ℂ (y * a)) =
    (is2 * is2) * (hatW w y * F2.sign ℂ (y * d) * F2.sign ℂ (y * a)) by ring, is2_sq]
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
    simp only [hatW, F2.sign_zero, F2.sign_one, mul_zero, mul_one, zero_add, add_zero,
      show (1 : F2) + 1 = 0 from rfl] <;> ring

/-- **`CNOT` from the register qubit `q` to the ancilla `i`, then the `Z` measurement of the
ancilla with outcome `y`**: the diagonal operator `diag(w (y + d))` on `q`, the ancilla left in
`|y⟩`. -/
theorem dgZ_pst (q : ι) (i : α) (y : F2) (φ : (ι → F2) → ℂ) (ν : α → F2 → ℂ) :
    Pauli.measProj (Pauli.Z (Sum.inr i)) y *ᵥ
        (Clifford.cnot (Sum.inl q) (Sum.inr i) *ᵥ pst φ ν) =
      pst (Qubit.onSite q (Matrix.diagonal fun d => ν i (y + d)) *ᵥ φ)
        (Function.update ν i (dlt y)) := by
  funext s
  rw [measZ_mulVec, Clifford.cnot_mulVec_apply Sum.inl_ne_inr]
  simp only [pst]
  rw [prod_update_fun, onSite_diagonal_mulVec, prod_update_inr]
  have hu : (fun q' => Function.update s (Sum.inr i) (s (.inr i) + s (.inl q)) (Sum.inl q')) =
      fun q' => s (.inl q') := funext fun q' => Function.update_of_ne Sum.inl_ne_inr _ _
  rw [hu]
  split_ifs with hy
  · simp only [dlt, hy, ite_true]
    ring
  · simp only [dlt, hy, ite_false]
    ring

/-- **`CNOT` from `q` to the ancilla `i`, then the `X` measurement of the ancilla**: the
diagonal operator `diag(Ŵ_y (-1)^{y d} / √2)` on `q`, the ancilla left in `|±⟩`. -/
theorem dgX_pst (q : ι) (i : α) (y : F2) (φ : (ι → F2) → ℂ) (ν : α → F2 → ℂ) :
    Pauli.measProj (Pauli.X (Sum.inr i)) y *ᵥ
        (Clifford.cnot (Sum.inl q) (Sum.inr i) *ᵥ pst φ ν) =
      pst (Qubit.onSite q (Matrix.diagonal fun d => is2 * hatW (ν i) y * F2.sign ℂ (y * d)) *ᵥ φ)
        (Function.update ν i (pmY y)) := by
  funext s
  rw [measX_mulVec, Clifford.cnot_mulVec_apply Sum.inl_ne_inr, Clifford.cnot_mulVec_apply
      Sum.inl_ne_inr]
  simp only [pst]
  rw [prod_update_fun, onSite_diagonal_mulVec, prod_update_inr, prod_update_inr]
  have hu : ∀ c, (fun q' => Function.update s (Sum.inr i) c (Sum.inl q')) =
      fun q' => s (.inl q') := fun c => funext fun q' => Function.update_of_ne Sum.inl_ne_inr _ _
  have hr : ∀ c, ∏ i' ∈ {i}ᶜ, ν i' (Function.update s (Sum.inr i) c (Sum.inr i')) =
      ∏ i' ∈ {i}ᶜ, ν i' (s (.inr i')) := fun c => Finset.prod_congr rfl fun i' hi' => by
    rw [Function.update_of_ne fun e => (Finset.mem_compl.mp hi')
      (Finset.mem_singleton.mpr (Sum.inr_injective e))]
  have hq' : ∀ c, Function.update s (Sum.inr i) c (Sum.inl q) = s (.inl q) :=
    fun c => Function.update_of_ne Sum.inl_ne_inr _ _
  simp only [Function.update_self, Function.update_idem, hu, hr, hq']
  have h := hatW_spec (ν i) y (s (.inr i)) (s (.inl q))
  rw [pmY]
  linear_combination (φ (fun q' => s (.inl q')) * ∏ i' ∈ {i}ᶜ, ν i' (s (.inr i'))) * h

/-- The kernel of the `X`-type gadget: `(w 0 + (-1)^y w 1 X) / √2`. -/
noncomputable def kV (w : F2 → ℂ) (y : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun b d => is2 * (if d = b then w 0 else F2.sign ℂ y * w 1)

/-- **`CNOT` from the ancilla `i` to the register qubit `q`, then the `X` measurement of the
ancilla with outcome `y`**: the operator `(w 0 + (-1)^y w 1 X) / √2` on `q`, the ancilla left in
`|±⟩`. -/
theorem vx_pst (q : ι) (i : α) (y : F2) (φ : (ι → F2) → ℂ) (ν : α → F2 → ℂ) :
    Pauli.measProj (Pauli.X (Sum.inr i)) y *ᵥ
        (Clifford.cnot (Sum.inr i) (Sum.inl q) *ᵥ pst φ ν) =
      pst (Qubit.onSite q (kV (ν i) y) *ᵥ φ) (Function.update ν i (pmY y)) := by
  funext s
  rw [measX_mulVec, Clifford.cnot_mulVec_apply Sum.inr_ne_inl, Clifford.cnot_mulVec_apply
      Sum.inr_ne_inl]
  simp only [pst_apply]
  rw [Qubit.onSite_mulVec, prod_update_fun, F2.sum_eq, rg_update_inl, rg_update_inl,
    rg_update_inr, prod_update_inl, prod_update_inl, prod_update_inr,
    Fintype.prod_eq_mul_prod_compl i]
  simp only [Function.update_self, Function.update_of_ne (Sum.inl_ne_inr (a := q) (b := i))]
  rw [show rg s q = s (Sum.inl q) from rfl]
  have h2' : is2 ^ 2 = 1 / 2 := by rw [sq, is2_sq]
  have hsg : F2.sign ℂ y ^ 2 = 1 := by rw [sq, F2.sign_mul_self]
  generalize s (Sum.inr i) = a, s (Sum.inl q) = b at *
  simp only [kV, pmY, Matrix.of_apply]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp only [F2.sign_zero, mul_zero, mul_one, zero_add, add_zero,
      show (1 : F2) + 1 = 0 from rfl, ite_true, show (1 : F2) ≠ 0 by decide,
      show (0 : F2) ≠ 1 by decide, ite_false] <;>
    ring_nf <;> simp only [h2', hsg] <;> ring

end Gadget

/-! ### The gadgets through the Pauli frame -/

section Frames

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The `S` gadget, `Z` basis**: `S` up to the frame, which gains `Z^{y + x_q}` on `q`. -/
theorem sZ_fr (q : ι) (y : F2) (x z : ι → F2) (φ : (ι → F2) → ℂ) :
    Qubit.onSite q (Matrix.diagonal fun d => magY (y + d)) *ᵥ fr x z φ =
      magY (y + x q) • fr x (z + Pi.single q (y + x q))
        (Qubit.onSite q (Matrix.diagonal sD) *ᵥ φ) := by
  refine diag_fr q _ _ _ _ x z (fun b => ?_) φ
  generalize x q = c
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    simp [magY, sD, show (1 : F2) + 1 = 0 from rfl] <;> ring_nf <;>
    simp [Complex.I_sq]

/-- **The `S` gadget, `X` basis**: the identity up to the frame, which gains `Z^y` on `q`. -/
theorem sX_fr (q : ι) (w : F2 → ℂ) (y : F2) (x z : ι → F2) (φ : (ι → F2) → ℂ) :
    Qubit.onSite q (Matrix.diagonal fun d => is2 * hatW w y * F2.sign ℂ (y * d)) *ᵥ fr x z φ =
      (is2 * hatW w y * F2.sign ℂ (y * x q)) • fr x (z + Pi.single q y) φ := by
  have h := diag_fr q (fun d => is2 * hatW w y * F2.sign ℂ (y * d)) (fun _ => 1)
    (is2 * hatW w y * F2.sign ℂ (y * x q)) y x z (fun b => by
      rw [mul_one, mul_assoc (is2 * hatW w y), ← F2.sign_add,
        show y * x q + y * (b + x q) = y * b + (x q + x q) * y by ring, F2.add_self, zero_mul,
        add_zero, mul_assoc]) φ
  rw [h, show (Matrix.diagonal fun _ : F2 => (1 : ℂ)) = 1 from Matrix.diagonal_one,
    Qubit.onSite_one, Matrix.one_mulVec]

/-- **The `T` injection**: `T` (if `y + x_q = 0`) or `T†` up to the frame, which is unchanged. -/
theorem tZ_fr (q : ι) (y : F2) (x z : ι → F2) (φ : (ι → F2) → ℂ) :
    Qubit.onSite q (Matrix.diagonal fun d => magA (y + d)) *ᵥ fr x z φ =
      magA (y + x q) • fr x z (Qubit.onSite q (Matrix.diagonal (teD (y + x q))) *ᵥ φ) := by
  have h := diag_fr q (fun d => magA (y + d)) (teD (y + x q)) (magA (y + x q)) 0 x z
    (fun b => ?_) φ
  · rwa [Pi.single_zero, add_zero] at h
  have hs : om * (starRingEnd ℂ) om = 1 := om_mul_star
  generalize x q = c
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    simp [magA_eq, teD, show (1 : F2) + 1 = 0 from rfl] <;>
    linear_combination (-is2) * hs

/-- The scalar of the `V` gadget. -/
noncomputable def cV (y zq : F2) : ℂ := is2 * (if y + zq =
  0 then 1 else -(Complex.I * F2.sign ℂ zq))

/-- **The `V` gadget**: `V = (1 + i X)/√2` up to the frame, which gains `X^{y + z_q}`. -/
theorem v_fr (q : ι) (y : F2) (x z : ι → F2) (φ : (ι → F2) → ℂ) :
    Qubit.onSite q (kV magY y) *ᵥ fr x z φ =
      cV y (z q) • fr (x + Pi.single q (y + z q)) z (Qubit.onSite q vM *ᵥ φ) := by
  have h := onSite_fr q (kV magY y) vM (cV y (z q)) (y + z q) 0 x z (fun b a => ?_) φ
  · rwa [Pi.single_zero, add_zero] at h
  have h2 := is2_sq
  generalize x q = c, z q = d
  simp only [kV, vM, cV, magY, Matrix.of_apply]
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 from rfl] <;> ring_nf <;> simp [Complex.I_sq]

/-- **`S V S = - X Z H`**: after three steps the Hadamard gate is applied up to the frame. -/
theorem svs_fr (q : ι) (x z : ι → F2) (ψ : (ι → F2) → ℂ) :
    fr x z (Qubit.onSite q (Matrix.diagonal sD * vM * Matrix.diagonal sD) *ᵥ ψ) =
      (-F2.sign ℂ (z q)) • fr (x + Pi.single q 1) (z + Pi.single q 1) (Qubit.onSite q hM *ᵥ ψ) := by
  refine fr_onSite q _ _ _ 1 1 x z (fun b a => ?_) ψ
  generalize z q = d
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, vM, Matrix.of_apply, hM_apply, sD]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 from rfl] <;> ring_nf <;> simp [Complex.I_sq]

end Frames

/-! ### Clifford + `T` gates and their gadgets -/

/-- **A Clifford + `T` gate** on the register `ι`: Hadamard, `S = diag(1, i)`,
`T = diag(1, e^{iπ/4})` on a qubit, or a `CNOT` from `a` to `b`. -/
inductive CTGate (ι : Type) where
  /-- The Hadamard gate on `q`. -/
  | had (q : ι)
  /-- The phase gate `S` on `q`. -/
  | ph (q : ι)
  /-- The gate `T` on `q`. -/
  | tg (q : ι)
  /-- The `CNOT` with control `a` and target `b`. -/
  | cx (a b : ι) (h : a ≠ b)
  /-- The identity on `q`, run as the gadget of `S` with its ancilla measured in the `X` basis: a
  phase gate `S` that a classical control has switched off. -/
  | idl (q : ι)

namespace CTGate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The matrix of a gate on the register. -/
noncomputable def mat : CTGate ι → Matrix (ι → F2) (ι → F2) ℂ
  | had q => Qubit.onSite q hM
  | ph q => Qubit.onSite q (Matrix.diagonal sD)
  | tg q => Qubit.onSite q (Matrix.diagonal tD)
  | cx a b _ => Clifford.cnot a b
  | idl _ => 1

/-- The measurement locations of the gadget of a gate. -/
def isMeas : CTGate ι → Fin 6 → Bool
  | had _, j => j == 1 || j == 3 || j == 5
  | ph _, j => j == 1
  | tg _, j => j == 1 || j == 3
  | cx _ _ _, _ => false
  | idl _, j => j == 1

/-- The ancilla `a` of the gate `i`. -/
abbrev anc (i : Fin k) (a : Fin 3) : ι ⊕ Fin k × Fin 3 := .inr (i, a)

/-- **The six locations of the gadget of a gate** (in time order). The Hadamard gate is three
`|Y⟩` gadgets `S`, `V`, `S` (`CNOT` and measurement each); `S` is one `|Y⟩` gadget; `T` is the
`|A⟩` injection followed by a `|Y⟩` gadget (`S` or the identity, by the basis of its
measurement); a `CNOT` is applied directly; the identity has the locations of `S`. The unused
ancillas idle. -/
def ops (i : Fin k) : CTGate ι → Fin 6 → Op (ι ⊕ Fin k × Fin 3)
  | had q => ![.cnot (.inl q) (anc i 0) Sum.inl_ne_inr, .meas (anc i 0),
      .cnot (anc i 1) (.inl q) Sum.inr_ne_inl, .meas (anc i 1),
      .cnot (.inl q) (anc i 2) Sum.inl_ne_inr, .meas (anc i 2)]
  | ph q => ![.cnot (.inl q) (anc i 0) Sum.inl_ne_inr, .meas (anc i 0), .wait (anc i 1),
      .wait (anc i 1), .wait (anc i 2), .wait (anc i 2)]
  | tg q => ![.cnot (.inl q) (anc i 0) Sum.inl_ne_inr, .meas (anc i 0),
      .cnot (.inl q) (anc i 1) Sum.inl_ne_inr, .meas (anc i 1), .wait (anc i 2), .wait (anc i 2)]
  | cx a b h => ![.cnot (.inl a) (.inl b) fun e => h (Sum.inl_injective e), .wait (anc i 0),
      .wait (anc i 1), .wait (anc i 1), .wait (anc i 2), .wait (anc i 2)]
  | idl q => ![.cnot (.inl q) (anc i 0) Sum.inl_ne_inr, .meas (anc i 0), .wait (anc i 1),
      .wait (anc i 1), .wait (anc i 2), .wait (anc i 2)]

/-- **The input states of the ancillas** of a gate: `|Y⟩` for the `S` and `V` gadgets, `|A⟩`
for the injection, `|0⟩` otherwise. -/
noncomputable def nu0 : CTGate ι → Fin 3 → F2 → ℂ
  | had _, _ => magY
  | ph _, a => if a = 0 then magY else dlt 0
  | tg _, a => if a = 0 then magA else if a = 1 then magY else dlt 0
  | cx _ _ _, _ => dlt 0
  | idl _, a => if a = 0 then magY else dlt 0

/-- **The feed-forward** of a `T` gate: its `|Y⟩` gadget is measured in the `X` basis (no
correction) when the injection applied `T`, i.e. when the outcome `rr 1` plus the `X` frame of the
qubit is `0`; in the `Z` basis (the correction `S`) otherwise. -/
def xb : CTGate ι → (ι → F2) × (ι → F2) → (Fin 6 → Bool) → Bool
  | tg q, F, rr => decide (F2.ofBool (rr 1) + F.1 q = 0)
  | _, _, _ => false

/-- The bases of the locations of a gadget (`true`: `X` measurement). -/
def bs : CTGate ι → Bool → Fin 6 → Bool
  | had _, _, j => j == 3
  | tg _, b, j => j == 3 && b
  | idl _, _, j => j == 1
  | _, _, _ => false

/-- **The Pauli frame after a gate**, from the frame `F = (x, z)` before it and the record `rr`
of its gadget. -/
def gupd : CTGate ι → (ι → F2) × (ι → F2) → (Fin 6 → Bool) → (ι → F2) × (ι → F2)
  | had q, F, rr =>
    let z1 := F.2 + Pi.single q (F2.ofBool (rr 1) + F.1 q)
    let x2 := F.1 + Pi.single q (F2.ofBool (rr 3) + z1 q)
    let z3 := z1 + Pi.single q (F2.ofBool (rr 5) + x2 q)
    (x2 + Pi.single q 1, z3 + Pi.single q 1)
  | ph q, F, rr => (F.1, F.2 + Pi.single q (F2.ofBool (rr 1) + F.1 q))
  | tg q, F, rr =>
    (F.1, F.2 + Pi.single q (F2.ofBool (rr 3) + if F2.ofBool (rr 1) + F.1 q = 0 then 0 else F.1 q))
  | cx a b _, F, _ => (F.1 + Pi.single b (F.1 a), F.2 + Pi.single a (F.2 b))
  | idl q, F, rr => (F.1, F.2 + Pi.single q (F2.ofBool (rr 1)))

/-- The weight of the outcome `b` at a location: `1/2` at a measurement, `1` for `b = 0` and
`0` for `b = 1` elsewhere. -/
noncomputable def nrm (G : CTGate ι) (j : Fin 6) (b : Bool) : ℝ :=
  if G.isMeas j then 1 / 2 else if b then 0 else 1

omit [Fintype ι] [DecidableEq ι] in
theorem sum_nrm (G : CTGate ι) (j : Fin 6) : ∑ b : Bool, G.nrm j b = 1 := by
  rw [Fintype.sum_bool]
  simp only [nrm]
  by_cases h : G.isMeas j <;> simp [h]
  norm_num

end CTGate

section Kraus

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- `1` for the outcome `0` of a unitary location, `0` for the outcome `1`. -/
def bz (b : Bool) : ℂ := if b then 0 else 1

theorem norm_bz_sq (b : Bool) : ‖bz b‖ ^ 2 = if b then 0 else 1 := by
  cases b <;> simp [bz]

theorem k_cnot {a c : Q} (h : a ≠ c) (m : Bool) (v : (Q → F2) → ℂ) :
    kraus false (.cnot a c h) 0 m *ᵥ v = bz m • (Clifford.cnot a c *ᵥ v) := by
  cases m <;> simp [kraus, baseKraus, STower.faultX_zero, STower.faultZ_zero, pmat_zero_zero, bz]

theorem k_wait (β : Bool) (q : Q) (m : Bool) (v : (Q → F2) → ℂ) :
    kraus β (.wait q) 0 m *ᵥ v = bz m • v := by
  cases m <;> simp [kraus, baseKraus, STower.faultX_zero, STower.faultZ_zero, pmat_zero_zero, bz]

theorem k_measZ (q : Q) (m : Bool) (v : (Q → F2) → ℂ) :
    kraus false (.meas q) 0 m *ᵥ v = Pauli.measProj (Pauli.Z q) (F2.ofBool m) *ᵥ v := by
  simp [kraus, baseKraus, STower.faultX_zero, STower.faultZ_zero, pmat_zero_zero]

theorem k_measX (q : Q) (m : Bool) (v : (Q → F2) → ℂ) :
    kraus true (.meas q) 0 m *ᵥ v = Pauli.measProj (Pauli.X q) (F2.ofBool m) *ᵥ v := by
  simp [kraus, baseKraus, STower.faultX_zero, STower.faultZ_zero, pmat_zero_zero]

end Kraus

/-! ### One gate -/

section GateStep

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

theorem norm_magY_sq (a : F2) : ‖magY a‖ ^ 2 = 1 / 2 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp [magY, norm_is2_sq]

theorem norm_magA_sq (a : F2) : ‖magA a‖ ^ 2 = 1 / 2 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    simp [magA_eq, norm_is2_sq, norm_om]

theorem norm_cV_sq (y zq : F2) : ‖cV y zq‖ ^ 2 = 1 / 2 := by
  simp only [cV, norm_mul, mul_pow, norm_is2_sq]
  split_ifs <;> simp [F2.norm_sign]

theorem norm_sXc_sq (y d : F2) : ‖is2 * hatW magY y * F2.sign ℂ (y * d)‖ ^ 2 = 1 / 2 := by
  have h : ‖hatW magY y‖ ^ 2 = 1 := by
    rw [Complex.sq_norm]
    rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
      simp [hatW, magY, is2, Complex.normSq_apply] <;> ring_nf <;>
      simp [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_is2_sq, h, F2.norm_sign]
  norm_num

theorem norm_hatW_magY_sq (y : F2) : ‖hatW magY y‖ ^ 2 = 1 := by
  have h := norm_sXc_sq y 0
  rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_is2_sq, F2.norm_sign, one_pow, mul_one] at h
  linarith

theorem sum_norm_dlt (y : F2) : ∑ a, ‖dlt y a‖ ^ 2 = 1 := sum_norm_delta y

theorem sum_norm_pmY (y : F2) : ∑ a, ‖pmY y a‖ ^ 2 = 1 := by
  rw [F2.sum_eq]
  simp only [pmY, norm_mul, mul_pow, norm_is2_sq, F2.norm_sign]
  norm_num

omit [Fintype ι] [DecidableEq ι] in
theorem pst_smul {α : Type} [Fintype α] (c : ℂ) (φ : (ι → F2) → ℂ)
    (ν : α → F2 → ℂ) : pst (c • φ) ν = c • pst φ ν := by
  funext s
  simp [pst, mul_assoc]

/-- A location of the gadget of the gate `G` (index `i`), with the bases `β` and the outcomes
`mm`, on a vector. -/
noncomputable def kst (G : CTGate ι) (i : Fin k) (β mm : Fin 6 → Bool) (j : Fin 6)
    (v : (ι ⊕ Fin k × Fin 3 → F2) → ℂ) : (ι ⊕ Fin k × Fin 3 → F2) → ℂ :=
  kraus (β j) (G.ops i j) 0 (mm j) *ᵥ v

/-- The six locations of the gadget of a gate, in order. -/
noncomputable def gfold (G : CTGate ι) (i : Fin k) (β mm : Fin 6 → Bool)
    (v : (ι ⊕ Fin k × Fin 3 → F2) → ℂ) : (ι ⊕ Fin k × Fin 3 → F2) → ℂ :=
  kst G i β mm 5 (kst G i β mm 4 (kst G i β mm 3 (kst G i β mm 2 (kst G i β mm 1
    (kst G i β mm 0 v)))))

/-- The conclusion of `gate_step`. -/
def GateOut (G : CTGate ι) (i : Fin k) (F : (ι → F2) × (ι → F2)) (rr mm : Fin 6 → Bool)
    (φ : (ι → F2) → ℂ) (ν : Fin k × Fin 3 → F2 → ℂ) : Prop :=
  ∃ (c : ℂ) (ν' : Fin k × Fin 3 → F2 → ℂ), ‖c‖ ^ 2 = ∏ j, G.nrm j (mm j) ∧
    (∀ p, p.1 ≠ i → ν' p = ν p) ∧ (∀ a, ∑ b, ‖ν' (i, a) b‖ ^ 2 = 1) ∧
    gfold G i (G.bs (G.xb F rr)) mm (pst (fr F.1 F.2 φ) ν) =
      c • pst (fr (G.gupd F rr).1 (G.gupd F rr).2 (G.mat *ᵥ φ)) ν'

theorem b03 : ((0 : Fin 6) == 3) = false := rfl
theorem b13 : ((1 : Fin 6) == 3) = false := rfl
theorem b23 : ((2 : Fin 6) == 3) = false := rfl
theorem b33 : ((3 : Fin 6) == 3) = true := rfl
theorem b43 : ((4 : Fin 6) == 3) = false := rfl
theorem b53 : ((5 : Fin 6) == 3) = false := rfl

theorem gate_had (q : ι) (i : Fin k) (F : (ι → F2) × (ι → F2)) (rr mm : Fin 6 → Bool)
    (hrr : ∀ j, (CTGate.had q).isMeas j → rr j = mm j) (φ : (ι → F2) → ℂ)
    (ν : Fin k × Fin 3 → F2 → ℂ) (hν : ∀ a, ν (i, a) = magY) :
    GateOut (.had q) i F rr mm φ ν := by
  obtain ⟨x, z⟩ := F
  have h1 : rr 1 = mm 1 := hrr 1 rfl
  have h3 : rr 3 = mm 3 := hrr 3 rfl
  have h5 : rr 5 = mm 5 := hrr 5 rfl
  simp only [GateOut, gfold, kst, CTGate.ops, CTGate.bs, CTGate.gupd, CTGate.mat]
  simp only [Matrix.cons_val, b03, b13, b23, b33, b43, b53, k_cnot, k_measZ, k_measX,
    Matrix.mulVec_smul]
  rw [dgZ_pst, hν 0, sZ_fr]
  simp only [pst_smul, Matrix.mulVec_smul]
  rw [vx_pst, Function.update_of_ne (by simp), hν 1, v_fr]
  simp only [pst_smul, Matrix.mulVec_smul]
  rw [dgZ_pst, Function.update_of_ne (by simp), Function.update_of_ne (by simp), hν 2, sZ_fr]
  simp only [pst_smul, smul_smul]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Qubit.onSite_mul, Qubit.onSite_mul,
    svs_fr, pst_smul, smul_smul, h1, h3, h5]
  refine ⟨_, _, ?_, ?_, ?_, rfl⟩
  · simp only [norm_mul, mul_pow, norm_neg, F2.norm_sign, norm_bz_sq, norm_magY_sq, norm_cV_sq,
      Fin.prod_univ_six]
    simp (config := {decide := true}) only [CTGate.nrm, CTGate.isMeas]
    cases mm 0 <;> cases mm 2 <;> cases mm 4 <;> norm_num
  · intro p hp
    rw [Function.update_of_ne, Function.update_of_ne, Function.update_of_ne] <;>
      rintro rfl <;> exact hp rfl
  · intro a
    fin_cases a <;> simp [sum_norm_dlt, sum_norm_pmY]

theorem gate_ph (q : ι) (i : Fin k) (F : (ι → F2) × (ι → F2)) (rr mm : Fin 6 → Bool)
    (hrr : ∀ j, (CTGate.ph q).isMeas j → rr j = mm j) (φ : (ι → F2) → ℂ)
    (ν : Fin k × Fin 3 → F2 → ℂ) (hν : ∀ a, ν (i, a) = (CTGate.ph q).nu0 a) :
    GateOut (.ph q) i F rr mm φ ν := by
  obtain ⟨x, z⟩ := F
  have h1 : rr 1 = mm 1 := hrr 1 rfl
  simp only [GateOut, gfold, kst, CTGate.ops, CTGate.bs, CTGate.gupd, CTGate.mat]
  simp only [Matrix.cons_val, k_cnot, k_measZ, k_wait, Matrix.mulVec_smul]
  rw [dgZ_pst, hν 0, show (CTGate.ph q).nu0 0 = magY from rfl, sZ_fr]
  simp only [pst_smul, smul_smul]
  rw [h1]
  refine ⟨_, _, ?_, ?_, ?_, rfl⟩
  · simp only [norm_mul, mul_pow, norm_bz_sq, norm_magY_sq, Fin.prod_univ_six]
    simp (config := {decide := true}) only [CTGate.nrm, CTGate.isMeas]
    cases mm 0 <;> cases mm 2 <;> cases mm 3 <;> cases mm 4 <;> cases mm 5 <;> norm_num
  · intro p hp
    rw [Function.update_of_ne]
    rintro rfl
    exact hp rfl
  · intro a
    fin_cases a
    · simp [sum_norm_dlt]
    · simp [hν, CTGate.nu0, sum_norm_dlt]
    · simp [hν, CTGate.nu0, sum_norm_dlt]

theorem teD_zero : teD 0 = tD := by
  funext a
  simp [teD, tD]

theorem sD_teD_one : Matrix.diagonal sD * Matrix.diagonal (teD 1) = Matrix.diagonal tD := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp [sD, teD, tD]
  · simp only [sD, teD, tD, one_ne_zero, ite_false]
    exact I_mul_star_om

theorem gate_tg (q : ι) (i : Fin k) (F : (ι → F2) × (ι → F2)) (rr mm : Fin 6 → Bool)
    (hrr : ∀ j, (CTGate.tg q).isMeas j → rr j = mm j) (φ : (ι → F2) → ℂ)
    (ν : Fin k × Fin 3 → F2 → ℂ) (hν : ∀ a, ν (i, a) = (CTGate.tg q).nu0 a) :
    GateOut (.tg q) i F rr mm φ ν := by
  obtain ⟨x, z⟩ := F
  have h1 : rr 1 = mm 1 := hrr 1 rfl
  have h3 : rr 3 = mm 3 := hrr 3 rfl
  have hA : ν (i, 0) = magA := hν 0
  have hY : ν (i, 1) = magY := hν 1
  have h2 : ν (i, 2) = dlt 0 := hν 2
  simp only [GateOut, gfold, kst, CTGate.ops, CTGate.bs, CTGate.gupd, CTGate.mat, CTGate.xb, h1,
    h3]
  simp only [Matrix.cons_val, b03, b13, b23, b33, b43, b53, Bool.false_and, Bool.true_and,
    k_cnot, k_measZ, k_wait, Matrix.mulVec_smul]
  rw [dgZ_pst, hA, tZ_fr]
  simp only [pst_smul, Matrix.mulVec_smul, smul_smul]
  by_cases he : F2.ofBool (mm 1) + x q = 0
  · simp only [he, decide_true, k_measX, ite_true, add_zero]
    rw [dgX_pst, Function.update_of_ne (by simp), hY, sX_fr, teD_zero]
    simp only [pst_smul, smul_smul]
    refine ⟨_, _, ?_, ?_, ?_, rfl⟩
    · simp only [norm_mul, mul_pow, norm_bz_sq, norm_magA_sq, Fin.prod_univ_six]
      rw [show ‖is2‖ ^ 2 * ‖hatW magY (F2.ofBool (mm 3))‖ ^ 2 * ‖F2.sign ℂ (F2.ofBool (mm 3) * x q)‖
        ^ 2 = 1 / 2 by
        rw [← mul_pow, ← mul_pow, ← norm_mul, ← norm_mul]; exact norm_sXc_sq _ _]
      simp (config := {decide := true}) only [CTGate.nrm, CTGate.isMeas]
      cases mm 0 <;> cases mm 2 <;> cases mm 4 <;> cases mm 5 <;> norm_num
    · intro p hp
      rw [Function.update_of_ne, Function.update_of_ne] <;> rintro rfl <;> exact hp rfl
    · intro a
      fin_cases a <;> simp [h2, sum_norm_dlt, sum_norm_pmY]
  · simp only [he, decide_false, k_measZ, ite_false]
    rw [dgZ_pst, Function.update_of_ne (by simp), hY, sZ_fr]
    simp only [pst_smul, smul_smul]
    have he1 : F2.ofBool (mm 1) + x q = 1 := by
      rcases F2.eq_zero_or_eq_one (F2.ofBool (mm 1) + x q) with h | h
      · exact absurd h he
      · exact h
    rw [Matrix.mulVec_mulVec, Qubit.onSite_mul, he1, sD_teD_one]
    refine ⟨_, _, ?_, ?_, ?_, rfl⟩
    · simp only [norm_mul, mul_pow, norm_bz_sq, norm_magA_sq, norm_magY_sq, Fin.prod_univ_six]
      simp (config := {decide := true}) only [CTGate.nrm, CTGate.isMeas]
      cases mm 0 <;> cases mm 2 <;> cases mm 4 <;> cases mm 5 <;> norm_num
    · intro p hp
      rw [Function.update_of_ne, Function.update_of_ne] <;> rintro rfl <;> exact hp rfl
    · intro a
      fin_cases a <;> simp [h2, sum_norm_dlt]

theorem cnot_pst (a b : ι) (φ : (ι → F2) → ℂ) (ν : Fin k × Fin 3 → F2 → ℂ) :
    Clifford.cnot (Sum.inl a : ι ⊕ Fin k × Fin 3) (Sum.inl b) *ᵥ pst φ ν =
      pst (Clifford.cnot a b *ᵥ φ) ν := by
  rw [cnot_inl, liftR_mulVec_pst]

theorem gate_cx (a b : ι) (hab : a ≠ b) (i : Fin k) (F : (ι → F2) × (ι → F2))
    (rr mm : Fin 6 → Bool) (φ : (ι → F2) → ℂ) (ν : Fin k × Fin 3 → F2 → ℂ)
    (hν : ∀ a', ν (i, a') = (CTGate.cx a b hab).nu0 a') :
    GateOut (.cx a b hab) i F rr mm φ ν := by
  obtain ⟨x, z⟩ := F
  simp only [GateOut, gfold, kst, CTGate.ops, CTGate.bs, CTGate.gupd, CTGate.mat]
  simp only [Matrix.cons_val, k_cnot, k_wait, Matrix.mulVec_smul]
  rw [cnot_pst, cnot_fr hab]
  simp only [smul_smul]
  refine ⟨_, ν, ?_, fun _ _ => rfl, fun a' => by rw [hν]; exact sum_norm_dlt 0, rfl⟩
  simp only [norm_mul, mul_pow, norm_bz_sq, Fin.prod_univ_six]
  simp only [CTGate.nrm, CTGate.isMeas]
  cases mm 0 <;> cases mm 1 <;> cases mm 2 <;> cases mm 3 <;> cases mm 4 <;> cases mm 5 <;>
    norm_num

/-- The gadget of the identity: that of `S`, its ancilla measured in the `X` basis. The norm of the
ancilla's coefficient at the outcome is a hypothesis, so that the lemma also serves an ancilla in
`Z|Y⟩`. -/
theorem gate_idl (q : ι) (i : Fin k) (F : (ι → F2) × (ι → F2)) (rr mm : Fin 6 → Bool)
    (hrr : ∀ j, (CTGate.idl q).isMeas j → rr j = mm j) (φ : (ι → F2) → ℂ)
    (ν : Fin k × Fin 3 → F2 → ℂ) (h0 : ∀ y, ‖hatW (ν (i, 0)) y‖ ^ 2 = 1)
    (h1 : ν (i, 1) = dlt 0) (h2 : ν (i, 2) = dlt 0) :
    GateOut (.idl q) i F rr mm φ ν := by
  obtain ⟨x, z⟩ := F
  simp only [GateOut, gfold, kst, CTGate.ops, CTGate.bs, CTGate.gupd, CTGate.mat, hrr 1 rfl]
  simp only [Matrix.cons_val, show ((0 : Fin 6) == 1) = false from rfl,
    show ((1 : Fin 6) == 1) = true from rfl, k_cnot, k_measX, k_wait, Matrix.mulVec_smul,
    Matrix.one_mulVec]
  rw [dgX_pst, sX_fr]
  simp only [pst_smul, smul_smul]
  refine ⟨_, _, ?_, ?_, ?_, rfl⟩
  · simp only [norm_mul, mul_pow, norm_bz_sq, h0, F2.norm_sign, norm_is2_sq, mul_one,
      Fin.prod_univ_six]
    simp (config := {decide := true}) only [CTGate.nrm, CTGate.isMeas]
    cases mm 0 <;> cases mm 2 <;> cases mm 3 <;> cases mm 4 <;> cases mm 5 <;> norm_num
  · intro p hp
    rw [Function.update_of_ne]
    rintro rfl
    exact hp rfl
  · intro a
    fin_cases a <;> simp [h1, h2, sum_norm_dlt, sum_norm_pmY]

/-- **One gate through its gadget**: on a product state with the register in the frame `F` and
the ancillas of the gate in their input states, the six locations (with the bases chosen on the
record `rr`, which agrees with the outcomes `mm` at the measurements) apply the gate up to the
new frame `gupd`, with a scalar of squared norm `∏ nrm` and the ancillas of the gate left in unit
states. -/
theorem gate_step (G : CTGate ι) (i : Fin k) (F : (ι → F2) × (ι → F2)) (rr mm : Fin 6 → Bool)
    (hrr : ∀ j, G.isMeas j → rr j = mm j) (φ : (ι → F2) → ℂ) (ν : Fin k × Fin 3 → F2 → ℂ)
    (hν : ∀ a, ν (i, a) = G.nu0 a) : GateOut G i F rr mm φ ν := by
  cases G with
  | had q => exact gate_had q i F rr mm hrr φ ν hν
  | ph q => exact gate_ph q i F rr mm hrr φ ν hν
  | tg q => exact gate_tg q i F rr mm hrr φ ν hν
  | cx a b h => exact gate_cx a b h i F rr mm φ ν hν
  | idl q =>
    refine gate_idl q i F rr mm hrr φ ν (fun y => ?_) (hν 1) (hν 2)
    rw [hν 0]
    exact norm_hatW_magY_sq y

end GateStep

/-! ### The circuit of a Clifford + `T` word -/

section Circuit

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → CTGate ι)

/-- The gadget locations, gate by gate. -/
def progG : List ((Fin k × Fin 6 ⊕ ι) × Op (ι ⊕ Fin k × Fin 3)) :=
  (List.finRange k ×ˢ List.finRange 6).map fun p => (.inl p, (g p.1).ops p.1 p.2)

/-- The final `Z` measurements of the register. -/
noncomputable def progM : List ((Fin k × Fin 6 ⊕ ι) × Op (ι ⊕ Fin k × Fin 3)) :=
  (Finset.univ : Finset ι).toList.map fun q => (.inr q, .meas (.inl q))

/-- The record of the gadget of the gate `i`. -/
def grec (r : Fin k × Fin 6 ⊕ ι → Bool) (i : Fin k) : Fin 6 → Bool := fun j => r (.inl (i, j))

/-- **The Pauli frame before the gate `n`**, a function of the records of the earlier gates. -/
def frN (r : Fin k × Fin 6 ⊕ ι → Bool) (n : ℕ) : (ι → F2) × (ι → F2) :=
  ((List.finRange k).take n).foldl (fun F i => (g i).gupd F (grec r i)) (0, 0)

/-- **The bases chosen on the record**: the bases of every gadget, with the `|Y⟩` correction of
a `T` gate in the `X` basis exactly when its injection applied `T` (`CTGate.xb`). -/
def bas (r : Fin k × Fin 6 ⊕ ι → Bool) : Fin k × Fin 6 ⊕ ι → Bool
  | .inl (i, j) => (g i).bs ((g i).xb (frN g r i.val) (grec r i)) j
  | .inr _ => false

/-- The time order of the decisions. -/
def rkL : Fin k × Fin 6 ⊕ ι → ℕ
  | .inl (i, j) => 6 * i.val + j.val
  | .inr _ => 6 * k

/-- **The readout**: the final `Z` outcomes corrected by the `X` frame. -/
def ro (r : Fin k × Fin 6 ⊕ ι → Bool) : ι → F2 := fun q => F2.ofBool (r (.inr q)) + (frN g r k).1 q

omit [Fintype ι] [DecidableEq ι] in
theorem map_fst_progG :
    (progG g).map Prod.fst = (List.finRange k ×ˢ List.finRange 6).map .inl := by
  simp [progG, Function.comp_def]

omit [Fintype ι] [DecidableEq ι] in
theorem progG_eq : progG g = (List.finRange k).flatMap fun i =>
    (List.finRange 6).map fun j => (.inl (i, j), (g i).ops i j) := by
  rw [progG, show (List.finRange k ×ˢ List.finRange 6) = (List.finRange k).flatMap
    (fun a => (List.finRange 6).map (Prod.mk a)) from rfl, List.map_flatMap]
  simp [Function.comp_def]

omit [DecidableEq ι] in
theorem nodup_prog : ((progG g ++ progM).map Prod.fst).Nodup := by
  rw [List.map_append, List.nodup_append, map_fst_progG]
  refine ⟨((List.nodup_finRange k).product (List.nodup_finRange 6)).map Sum.inl_injective, ?_, ?_⟩
  · simp only [progM, List.map_map]
    exact (Finset.nodup_toList _).map fun a b h => Sum.inr_injective h
  · intro a ha b hb
    simp only [List.mem_map] at ha
    simp only [progM, List.map_map, List.mem_map, Function.comp_apply] at hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, rfl⟩ := hb
    exact Sum.inl_ne_inr

omit [DecidableEq ι] in
theorem complete_prog (l : Fin k × Fin 6 ⊕ ι) : l ∈ (progG g ++ progM).map Prod.fst := by
  rw [List.map_append, List.mem_append, map_fst_progG]
  rcases l with ⟨i, j⟩ | q
  · exact Or.inl (List.mem_map.mpr ⟨(i, j), List.mem_product.mpr
      ⟨List.mem_finRange i, List.mem_finRange j⟩, rfl⟩)
  · refine Or.inr (List.mem_map.mpr ⟨(.inr q, .meas (.inl q)), ?_, rfl⟩)
    simp [progM]

omit [DecidableEq ι] in
theorem sorted_prog : (progG g ++ progM).Pairwise
    fun (x y : (Fin k × Fin 6 ⊕ ι) × Op (ι ⊕ Fin k × Fin 3)) => rkL x.1 ≤ rkL y.1 := by
  rw [List.pairwise_append, progG_eq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.pairwise_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange 6).imp fun h => by
        simp only [Fin.lt_def] at h
        simp only [rkL]
        omega
    · refine (List.pairwise_lt_finRange k).imp fun {i i'} h => ?_
      intro x hx y hy
      simp only [List.mem_map] at hx hy
      obtain ⟨j, _, rfl⟩ := hx
      obtain ⟨j', _, rfl⟩ := hy
      simp only [Fin.lt_def] at h
      simp only [rkL]
      omega
  · simp only [progM, List.pairwise_map, rkL]
    exact List.pairwise_of_forall fun _ _ => le_rfl
  · intro x hx y hy
    simp only [List.mem_flatMap, List.mem_map] at hx
    simp only [progM, List.mem_map] at hy
    obtain ⟨i, _, j, _, rfl⟩ := hx
    obtain ⟨q, _, rfl⟩ := hy
    simp only [rkL]
    omega

omit [Fintype ι] in
theorem gupd_congr (G : CTGate ι) (F : (ι → F2) × (ι → F2)) {rr rr' : Fin 6 → Bool}
    (h : ∀ j, G.isMeas j → rr j = rr' j) : G.gupd F rr = G.gupd F rr' := by
  cases G with
  | had q => simp only [CTGate.gupd, h 1 rfl, h 3 rfl, h 5 rfl]
  | ph q => simp only [CTGate.gupd, h 1 rfl]
  | tg q => simp only [CTGate.gupd, h 1 rfl, h 3 rfl]
  | cx a b _ => rfl
  | idl q => simp only [CTGate.gupd, h 1 rfl]

omit [Fintype ι] in
/-- **The frame is causal**: the frame before the gate `n` reads the records of the
measurements of the gates before `n` only. -/
theorem frN_congr {r r' : Fin k × Fin 6 ⊕ ι → Bool} (n : ℕ)
    (h : ∀ i : Fin k, i.val < n → ∀ j, (g i).isMeas j → r (.inl (i, j)) = r' (.inl (i, j))) :
    frN g r n = frN g r' n := by
  unfold frN
  refine foldl_congr_mem (fun i hi F => gupd_congr _ _ fun j hj => h i ?_ j hj) _
  rw [List.mem_iff_getElem] at hi
  obtain ⟨t, ht, rfl⟩ := hi
  simp only [List.length_take, List.length_finRange, lt_min_iff] at ht
  simp [ht.1]

omit [Fintype ι] [DecidableEq ι] in
theorem bs_congr (G : CTGate ι) {b b' : Bool} (j : Fin 6) (h : j = 3 → b = b') :
    G.bs b j = G.bs b' j := by
  cases G with
  | tg q =>
    simp only [CTGate.bs]
    by_cases hj : j = 3
    · rw [h hj]
    · simp only [beq_eq_false_iff_ne.mpr hj, Bool.false_and]
  | _ => rfl

omit [Fintype ι] in
theorem causal_bas (r r' : Fin k × Fin 6 ⊕ ι → Bool) (s : Fin k × Fin 6 ⊕ ι)
    (h : ∀ j, rkL j < rkL s → r j = r' j) : bas g r s = bas g r' s := by
  rcases s with ⟨i, j⟩ | q
  · simp only [bas]
    refine bs_congr _ j fun hj => ?_
    subst hj
    have hF : frN g r i.val = frN g r' i.val := frN_congr g _ fun i' hi' j' _ =>
      h _ (by simp only [rkL]; omega)
    have h1 : grec r i 1 = grec r' i 1 := h _ (by simp [rkL])
    cases g i with
    | tg q => simp only [CTGate.xb, hF, h1]
    | _ => rfl
  · rfl

/-- **The circuit of a Clifford + `T` word** `g` (gate `g i` at time `i`): register `ι`, three
ancillas per gate, six locations per gate (`CTGate.ops`) and a final `Z` measurement of every
register qubit. Its static bases are irrelevant (`bas` chooses them). -/
noncomputable def circ : Circuit (ι → F2) where
  Q := ι ⊕ Fin k × Fin 3
  L := Fin k × Fin 6 ⊕ ι
  prog := progG g ++ progM
  nodup := nodup_prog g
  complete := complete_prog g
  basis _ := false
  readout := ro g

/-- The ancilla input states. -/
noncomputable def nuIn : Fin k × Fin 3 → F2 → ℂ := fun p => (g p.1).nu0 p.2

/-- **The input vector**: `ψ` on the register and the magic states `|A⟩`, `|Y⟩` (or `|0⟩`) on
the ancillas. -/
noncomputable def psiIn (ψ : (ι → F2) → ℂ) : (ι ⊕ Fin k × Fin 3 → F2) → ℂ := pst ψ (nuIn g)

/-- The input density matrix. -/
noncomputable def rhoIn (ψ : (ι → F2) → ℂ) : Matrix (ι ⊕ Fin k × Fin 3 → F2)
    (ι ⊕ Fin k × Fin 3 → F2) ℂ :=
  vecMulVec (psiIn g ψ) (star (psiIn g ψ))

omit [Fintype ι] [DecidableEq ι] in
theorem sum_norm_nu0 (G : CTGate ι) (a : Fin 3) : ∑ b, ‖G.nu0 a b‖ ^ 2 = 1 := by
  cases G with
  | had q => exact sum_norm_magY_sq
  | ph q => simp only [CTGate.nu0]; split_ifs; exacts [sum_norm_magY_sq, sum_norm_dlt 0]
  | tg q =>
    simp only [CTGate.nu0]
    split_ifs
    exacts [sum_norm_magA_sq, sum_norm_magY_sq, sum_norm_dlt 0]
  | cx a b _ => exact sum_norm_dlt 0
  | idl q => simp only [CTGate.nu0]; split_ifs; exacts [sum_norm_magY_sq, sum_norm_dlt 0]

theorem isDensity_rhoIn (ψ : (ι → F2) → ℂ) (hψ : ∑ u, ‖ψ u‖ ^ 2 = 1) :
    MTower.IsDensity (rhoIn g ψ) where
  psd := Matrix.posSemidef_vecMulVec_self_star _
  trace_eq := by
    rw [rhoIn, Matrix.trace_vecMulVec, dotProduct_star_self, psiIn, sum_norm_pst, hψ]
    simp only [nuIn, sum_norm_nu0, Finset.prod_const_one, mul_one, Complex.ofReal_one]

/-- **The Clifford + `T` word as a universal circuit** of `BS5Tower`: CSS locations with bases
chosen by causal feed-forward, on the input `ψ ⊗ |A⟩, |Y⟩, |0⟩`. -/
noncomputable def ucirc (ψ : (ι → F2) → ℂ) (hψ : ∑ u, ‖ψ u‖ ^ 2 = 1) :
    BS5Tower.UCirc (ι → F2) where
  C := circ g
  bas := bas g
  rk := rkL
  causal :=
    { sorted := sorted_prog g
      bas := causal_bas g }
  ρ := rhoIn g ψ
  hρ := isDensity_rhoIn g ψ hψ

end Circuit

/-! ### The Born rule of the circuit -/

section Born

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → CTGate ι)

/-- **The word applied to `ψ`**, its first `n` gates. -/
noncomputable def wv (n : ℕ) (ψ : (ι → F2) → ℂ) : (ι → F2) → ℂ :=
  ((List.finRange k).take n).foldl (fun φ i => (g i).mat *ᵥ φ) ψ

/-- The gadgets of the first `n` gates, with the bases chosen on `r` and the outcomes `m`. -/
noncomputable def kfold (r m : Fin k × Fin 6 ⊕ ι → Bool) (n : ℕ)
    (v : (ι ⊕ Fin k × Fin 3 → F2) → ℂ) : (ι ⊕ Fin k × Fin 3 → F2) → ℂ :=
  ((List.finRange k).take n).foldl
    (fun v i => gfold (g i) i (fun j => bas g r (.inl (i, j))) (grec m i) v) v

theorem take_finRange_succ {n : ℕ} (h : n < k) :
    (List.finRange k).take (n + 1) = (List.finRange k).take n ++ [⟨n, h⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using h)]
  simp

theorem gfold_smul (G : CTGate ι) (i : Fin k) (β mm : Fin 6 → Bool) (c : ℂ)
    (v : (ι ⊕ Fin k × Fin 3 → F2) → ℂ) : gfold G i β mm (c • v) = c • gfold G i β mm v := by
  simp only [gfold, kst, Matrix.mulVec_smul]

theorem prod_ite_succ (f : Fin k × Fin 6 → ℝ) {n : ℕ} (h : n < k) :
    ∏ p : Fin k × Fin 6, (if p.1.val < n + 1 then f p else 1) =
      (∏ p : Fin k × Fin 6, (if p.1.val < n then f p else 1)) * ∏ j, f (⟨n, h⟩, j) := by
  have e : ∏ j, f (⟨n, h⟩, j) = ∏ p : Fin k × Fin 6, (if p.1 = ⟨n, h⟩ then f p else 1) := by
    rw [Fintype.prod_prod_type, Finset.prod_eq_single (⟨n, h⟩ : Fin k)]
    · simp
    · intro b _ hb
      exact Finset.prod_eq_one fun j _ => ite_eq_right_iff.mpr fun h' => absurd h' hb
    · simp
  rw [e, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases h1 : p.1.val < n
  · have h2 : p.1 ≠ ⟨n, h⟩ := fun e => by rw [e] at h1; exact lt_irrefl _ h1
    simp [h1, h2, Nat.lt_succ_of_lt h1]
  · by_cases h2 : p.1 = ⟨n, h⟩
    · simp [h2]
    · have h3 : ¬ p.1.val < n + 1 := fun h3 => h2 (Fin.ext (by simp only; omega))
      simp [h1, h2, h3]

/-- **The gadgets of the first `n` gates on the input** (the bases chosen on a record `r` that
agrees with the outcomes `m` at the measurements): the word applied up to the frame of `r`, with
a scalar of squared norm the product of the weights, the ancillas of the later gates untouched,
all ancillas in unit states. -/
theorem kfold_spec (r m : Fin k × Fin 6 ⊕ ι → Bool)
    (hr : ∀ i j, (g i).isMeas j → r (.inl (i, j)) = m (.inl (i, j))) (ψ : (ι → F2) → ℂ) :
    ∀ n, n ≤ k → ∃ (C : ℂ) (ν' : Fin k × Fin 3 → F2 → ℂ),
      ‖C‖ ^ 2 = ∏ p : Fin k × Fin 6, (if p.1.val < n then (g p.1).nrm p.2 (m (.inl p)) else 1) ∧
      (∀ p, n ≤ p.1.val → ν' p = nuIn g p) ∧ (∀ p, ∑ b, ‖ν' p b‖ ^ 2 = 1) ∧
      kfold g r m n (pst ψ (nuIn g)) =
        C • pst (fr (frN g r n).1 (frN g r n).2 (wv g n ψ)) ν'
  | 0, _ => ⟨1, nuIn g, by simp, fun _ _ => rfl, fun p => sum_norm_nu0 _ _, by
      simp [kfold, frN, wv, fr_zero]⟩
  | n + 1, hn => by
    obtain ⟨C, ν', hC, hν', hu, he⟩ := kfold_spec r m hr ψ n (Nat.le_of_succ_le hn)
    have hlt : n < k := hn
    set i : Fin k := ⟨n, hlt⟩
    obtain ⟨C', ν'', hC', hν1, hν2, he'⟩ := gate_step (g i) i (frN g r n) (grec r i) (grec m i)
      (fun j hj => hr i j hj) (wv g n ψ) ν' (fun a => hν' (i, a) le_rfl)
    refine ⟨C * C', ν'', ?_, ?_, ?_, ?_⟩
    · rw [norm_mul, mul_pow, hC, hC', prod_ite_succ _ hlt]
      rfl
    · intro p hp
      have hpi : p.1 ≠ i := fun e => by
        have := congrArg Fin.val e
        simp only [i] at this
        omega
      rw [hν1 p hpi, hν' p (by omega)]
    · intro p
      by_cases hpi : p.1 = i
      · obtain ⟨p1, p2⟩ := p
        simp only at hpi
        subst hpi
        exact hν2 p2
      · rw [hν1 p hpi]
        exact hu p
    · have hk : kfold g r m (n + 1) (pst ψ (nuIn g)) =
          gfold (g i) i ((g i).bs ((g i).xb (frN g r n) (grec r i))) (grec m i)
            (kfold g r m n (pst ψ (nuIn g))) := by
        rw [kfold, take_finRange_succ hlt, List.foldl_append]
        rfl
      have hf : frN g r (n + 1) = (g i).gupd (frN g r n) (grec r i) := by
        rw [frN, take_finRange_succ hlt, List.foldl_append]
        rfl
      have hw : wv g (n + 1) ψ = (g i).mat *ᵥ wv g n ψ := by
        rw [wv, take_finRange_succ hlt, List.foldl_append]
        rfl
      rw [hk, he, gfold_smul, he', smul_smul, hf, hw]

omit [Fintype ι] [DecidableEq ι] in
theorem ops_meas (G : CTGate ι) (i : Fin k) (j : Fin 6) (h : G.isMeas j) :
    ∃ q, G.ops i j = .meas q := by
  cases G <;> fin_cases j <;> simp_all [CTGate.isMeas, CTGate.ops]

omit [Fintype ι] in
/-- Without faults the record does not depend on the bases. -/
theorem qrec_basis {Q L : Type} [DecidableEq L] (β β' : L → Bool) (P : List (L × Op Q))
    (m : L → Bool) : qrec β 0 P m = qrec β' 0 P m := by
  unfold qrec
  simp only [Pi.zero_apply, CSSTower.flipOf_zero]

/-- The record of the branch `m` (no faults). -/
noncomputable def qr (m : Fin k × Fin 6 ⊕ ι → Bool) : Fin k × Fin 6 ⊕ ι → Bool :=
  qrec (fun _ => false) 0 (progG g ++ progM) m

theorem qr_inr (m : Fin k × Fin 6 ⊕ ι → Bool) (q : ι) : qr g m (.inr q) = m (.inr q) :=
  qrec_meas (fun _ => false) m (.inr q) (.inl q) _ 0 (nodup_prog g)
    (List.mem_append_right _ (List.mem_map.mpr ⟨q, by simp, rfl⟩))

theorem qr_inl (m : Fin k × Fin 6 ⊕ ι → Bool) (i : Fin k) (j : Fin 6) (h : (g i).isMeas j) :
    qr g m (.inl (i, j)) = m (.inl (i, j)) := by
  obtain ⟨q, hq⟩ := ops_meas (g i) i j h
  refine qrec_meas (fun _ => false) m (.inl (i, j)) q _ 0 (nodup_prog g)
    (List.mem_append_left _ (List.mem_map.mpr ⟨(i, j), List.mem_product.mpr
      ⟨List.mem_finRange i, List.mem_finRange j⟩, ?_⟩))
  rw [hq]

theorem foldl_progM' (r m : Fin k × Fin 6 ⊕ ι → Bool) :
    ∀ (l : List ι) (v : (ι ⊕ Fin k × Fin 3 → F2) → ℂ),
    (l.map fun q => ((.inr q : Fin k × Fin 6 ⊕ ι),
      (Op.meas (.inl q) : Op (ι ⊕ Fin k × Fin 3)))).foldl
      (fun v x => kraus (bas g r x.1) x.2 ((0 : Fin k × Fin 6 ⊕ ι → Fault) x.1) (m x.1) *ᵥ v) v =
      fun s => if ∀ q ∈ l, s (.inl q) = F2.ofBool (m (.inr q)) then v s else 0
  | [], v => by simp
  | q :: l, v => by
    rw [List.map_cons, List.foldl_cons, foldl_progM' r m l]
    funext s
    simp only [Pi.zero_apply, bas, k_measZ, measZ_mulVec, List.forall_mem_cons]
    by_cases h1 : s (.inl q) = F2.ofBool (m (.inr q)) <;>
      by_cases h2 : ∀ q' ∈ l, s (.inl q') = F2.ofBool (m (.inr q')) <;> simp [h1, h2]

/-- **The Kraus operator of a branch on the input**: the gadgets, then the projection of the
register on the final outcomes. -/
theorem krausOf_mulVec (r m : Fin k × Fin 6 ⊕ ι → Bool) (v : (ι ⊕ Fin k × Fin 3 → F2) → ℂ) :
    (rebase (circ g) (bas g r)).krausOf 0 m *ᵥ v =
      fun s => if ∀ q, s (.inl q) = F2.ofBool (m (.inr q)) then kfold g r m k v s else 0 := by
  change kprod (bas g r) 0 (progG g ++ progM) m *ᵥ v = _
  rw [kprod, foldl_mul_mulVec, Matrix.one_mulVec, List.foldl_append, progG_eq,
    List.foldl_flatMap, progM, foldl_progM']
  funext s
  simp only [Finset.mem_toList, Finset.mem_univ, forall_const]
  congr 2
  rw [kfold, List.take_of_length_le (by simp)]
  rfl

/-- **The Clifford + `T` word applied to `ψ`** (`g 0` first). -/
noncomputable def word (ψ : (ι → F2) → ℂ) : (ι → F2) → ℂ :=
  (List.finRange k).foldl (fun φ i => (g i).mat *ᵥ φ) ψ

theorem wv_k (ψ : (ι → F2) → ℂ) : wv g k ψ = word g ψ := by
  rw [wv, List.take_of_length_le (by simp)]
  rfl

theorem recDistI_pure {Out : Type} (C : Circuit Out) (v : (C.Q → F2) → ℂ) (r : C.L → Bool) :
    recDistI C (vecMulVec v (star v)) 0 r =
      ∑ m, if C.qrecord 0 m = r then ∑ s, ‖(C.krausOf 0 m *ᵥ v) s‖ ^ 2 else 0 := by
  rw [recDistI, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · exact Matrix.re_trace_mul_vecMulVec_mul_conjTranspose _ _
  · simp

/-- The weights of the branches sum to one over the outcomes, the register outcomes being
corrected by the frame. -/
theorem sum_weights (y : ι → F2) :
    ∑ m : Fin k × Fin 6 ⊕ ι → Bool, (if (fun q => F2.ofBool (m (.inr q))) + (frN g m k).1 = y then
      ∏ p : Fin k × Fin 6, (g p.1).nrm p.2 (m (.inl p)) else 0) = 1 := by
  rw [sum_sumArrow]
  have hX : ∀ (u : Fin k × Fin 6 → Bool) (v : ι → Bool),
      frN g (Sum.elim u v) k = frN g (Sum.elim u fun _ => false) k :=
    fun u v => frN_congr g k fun _ _ _ _ => rfl
  have e : ∀ u : Fin k × Fin 6 → Bool, ∑ v : ι → Bool,
      (if (fun q => F2.ofBool (Sum.elim u v (.inr q))) + (frN g (Sum.elim u v) k).1 = y then
        ∏ p : Fin k × Fin 6, (g p.1).nrm p.2 (Sum.elim u v (.inl p)) else 0) =
      ∏ p : Fin k × Fin 6, (g p.1).nrm p.2 (u p) := by
    intro u
    simp only [Sum.elim_inl, Sum.elim_inr, hX]
    set X := (frN g (Sum.elim u fun _ => false) k).1
    have h : ∀ v : ι → Bool, (if (fun q => F2.ofBool (v q)) + X = y then
        ∏ p : Fin k × Fin 6, (g p.1).nrm p.2 (u p) else 0) =
        (∏ p : Fin k × Fin 6, (g p.1).nrm p.2 (u p)) *
          (if (fun q => F2.ofBool (v q)) = y + X then 1 else 0) := by
      intro v
      have hiff : (fun q => F2.ofBool (v q)) + X = y ↔ (fun q => F2.ofBool (v q)) = y + X := by
        constructor
        · intro h; rw [← h, add_assoc, F2.vec_add_self, add_zero]
        · intro h; rw [h, add_assoc, F2.vec_add_self, add_zero]
      by_cases hv : (fun q => F2.ofBool (v q)) = y + X
      · rw [ite_eq_left (hiff.mpr hv), ite_eq_left hv, mul_one]
      · rw [ite_eq_right fun h => hv (hiff.mp h), ite_eq_right hv, mul_zero]
    rw [Finset.sum_congr rfl fun v _ => h v, ← Finset.mul_sum, sum_bf_eq, mul_one]
  rw [Finset.sum_congr rfl fun u _ => e u,
    ← Fintype.prod_sum (κ := fun _ => Bool) (fun (p : Fin k × Fin 6) (b : Bool) =>
      (g p.1).nrm p.2 b),
    Finset.prod_eq_one fun p _ => CTGate.sum_nrm _ _]

theorem bornLaw_aux (ψ : (ι → F2) → ℂ) (y : ι → F2) :
    ∑ r : Fin k × Fin 6 ⊕ ι → Bool, (if ro g r = y then ∑ m, (if qr g m = r then
      ∑ s, ‖((rebase (circ g) (bas g r)).krausOf 0 m *ᵥ psiIn g ψ) s‖ ^ 2 else 0) else 0) =
      ‖word g ψ y‖ ^ 2 := by
  rw [sum_record_swap (ro g) (qr g) (fun r m => ∑ s, ‖((rebase (circ g) (bas g r)).krausOf 0 m *ᵥ
    psiIn g ψ) s‖ ^ 2) y]
  have key : ∀ m : Fin k × Fin 6 ⊕ ι → Bool,
      (if ro g (qr g m) = y then ∑ s, ‖((rebase (circ g) (bas g (qr g m))).krausOf 0 m *ᵥ
        psiIn g ψ) s‖ ^ 2 else 0) =
      (if (fun q => F2.ofBool (m (.inr q))) + (frN g m k).1 = y then
        ∏ p : Fin k × Fin 6, (g p.1).nrm p.2 (m (.inl p)) else 0) * ‖word g ψ y‖ ^ 2 := by
    intro m
    have hF : frN g (qr g m) k = frN g m k :=
      frN_congr g k fun i _ j hj => qr_inl g m i j hj
    have hro : ro g (qr g m) = (fun q => F2.ofBool (m (.inr q))) + (frN g m k).1 := by
      funext q
      simp [ro, qr_inr, hF]
    rw [hro]
    split_ifs with hy
    · obtain ⟨C, ν', hC, -, hu, he⟩ := kfold_spec g (qr g m) m (fun i j hj => qr_inl g m i j hj)
        ψ k le_rfl
      have hs : ∑ s, ‖((rebase (circ g) (bas g (qr g m))).krausOf 0 m *ᵥ psiIn g ψ) s‖ ^ 2 =
          ∑ s : ι ⊕ Fin k × Fin 3 → F2, ‖(if ∀ q, s (.inl q) = F2.ofBool (m (.inr q)) then
            (C • pst (fr (frN g (qr g m) k).1 (frN g (qr g m) k).2 (wv g k ψ)) ν') s
            else 0)‖ ^ 2 := by
        rw [krausOf_mulVec, psiIn, he]
        rfl
      rw [hs, sum_norm_proj_pst, Finset.prod_eq_one fun p _ => hu p, mul_one, hC, hF, norm_fr,
        wv_k, hy]
      congr 1
      exact Finset.prod_congr rfl fun p _ => ite_eq_left p.1.isLt
    · rw [zero_mul]
  rw [Finset.sum_congr rfl fun m _ => key m, ← Finset.sum_mul, sum_weights, one_mul]

/-- **Every Clifford + `T` circuit is a universal circuit of `BS5Tower`** (Gottesman,
Section 13.2): the circuit `ucirc g ψ` — `CNOT`s, waits and `Z`/`X` measurements only, the bases
of the `|Y⟩` corrections of the `T` gates chosen by causal feed-forward, on the input
`ψ ⊗ |A⟩, |Y⟩, |0⟩` — has the ideal adaptive Born law of the word: the register outcome `y` (the
final `Z` outcomes corrected by the classically tracked Pauli frame) has probability
`|(g_k ⋯ g_1 ψ)(y)|²`. -/
theorem bornLaw_ucirc (ψ : (ι → F2) → ℂ) (hψ : ∑ u, ‖ψ u‖ ^ 2 = 1) :
    (ucirc g ψ hψ).bornLaw = fun y => ‖word g ψ y‖ ^ 2 := by
  funext y
  unfold BS5Tower.UCirc.bornLaw
  have e1 : ∀ r : Fin k × Fin 6 ⊕ ι → Bool,
      (if (ucirc g ψ hψ).C.readout r = y then
        recDistI (rebase (ucirc g ψ hψ).C ((ucirc g ψ hψ).bas r)) (ucirc g ψ hψ).ρ 0 r else 0) =
      (if ro g r = y then ∑ m, (if qr g m = r then
        ∑ s, ‖((rebase (circ g) (bas g r)).krausOf 0 m *ᵥ psiIn g ψ) s‖ ^ 2 else 0) else 0) := by
    intro r
    refine if_congr Iff.rfl ((recDistI_pure (rebase (circ g) (bas g r)) (psiIn g ψ) r).trans
      (Finset.sum_congr rfl fun m _ => ?_)) rfl
    have hq : (rebase (circ g) (bas g r)).qrecord 0 m = qr g m := qrec_basis _ _ _ _
    by_cases h : qr g m = r
    · rw [ite_eq_left (hq.trans h), ite_eq_left h]
    · rw [ite_eq_right fun h' => h (hq.symm.trans h'), ite_eq_right h]
  exact (Finset.sum_congr rfl fun r _ => e1 r).trans (bornLaw_aux g ψ y)

end Born

/-! ### Every Clifford + `T` circuit on a single line -/

section Line

open BS5Tower

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {I : Type} [Fintype I]

/-- **Fault tolerance of every Clifford + `T` circuit on a single line of qubits** (Gottesman,
Section 15.2.2, the `[[25, 1, 5]]` Bacon–Shor code; with `BS5Tower.uline_localize_toleratesRate`):
compile the word `g` into the universal circuit `ucirc g ψ` (`bornLaw_ucirc`), lay it out on a
line by SWAP gates (any enumeration `e` of its qubits) and build the universal line tower on it.
For every rate `p ≤ 10⁻²⁷` and every `ε > 0`, all high enough levels, under every adversarial
local stochastic Pauli noise of rate at most `p`, have an outcome distribution within `ε` of the
measurement distribution `y ↦ |(g_k ⋯ g_1 ψ)(y)|²` of the word. The magic states `|A⟩`, `|Y⟩`
enter as a noiseless input encoded once per level (`BS5Tower.ULevel.lnext`). -/
theorem word_line_toleratesRate (g : Fin k → CTGate ι) (ψ : (ι → F2) → ℂ)
    (hψ : ∑ u, ‖ψ u‖ ^ 2 = 1) {N : ℕ} (e : (ucirc g ψ hψ).C.Q ≃ Fin N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 10 ^ 27) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (unoisy (ultower ((ucirc g ψ hψ).loc e) e l).lv
          (ugood_ultower (A := (ucirc g ψ hψ).loc e) e l)) I,
        (∀ L, ν.rate L ≤ p) → statDist ν.out (fun y => ‖word g ψ y‖ ^ 2) ≤ ε := by
  rw [← bornLaw_ucirc g ψ hψ]
  exact uline_localize_toleratesRate (ucirc g ψ hψ) e hp0 hp

end Line

/-! ### An example with feed-forward: `H S T H |0⟩` -/

section Example

/-- The word `H, T, S, H` on one qubit (`H` first). -/
def exW : Fin 4 → CTGate (Fin 1) := ![.had 0, .tg 0, .ph 0, .had 0]

theorem onSite1_mulVec (K : Matrix F2 F2 ℂ) (v : (Fin 1 → F2) → ℂ) (s : Fin 1 → F2) :
    (Qubit.onSite (0 : Fin 1) K *ᵥ v) s = K (s 0) 0 * v 0 + K (s 0) 1 * v (fun _ => 1) := by
  rw [Qubit.onSite_mulVec, F2.sum_eq]
  have h0 : Function.update s 0 (0 : F2) = 0 := funext fun i => by fin_cases i; simp
  have h1 : Function.update s 0 (1 : F2) = fun _ => 1 := funext fun i => by fin_cases i; simp
  rw [h0, h1]

theorem om_eq : om = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [om, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]

/-- `H D H |0⟩` at `0`, for `D = diag(1, d)`: `(1 + d) / 2`. -/
theorem hdh_zero (d : ℂ) :
    (Qubit.onSite (0 : Fin 1) hM *ᵥ (Qubit.onSite (0 : Fin 1)
      (Matrix.diagonal fun a : F2 => if a = 0 then 1 else d) *ᵥ
        (Qubit.onSite (0 : Fin 1) hM *ᵥ e0))) 0 = (1 + d) / 2 := by
  simp only [onSite1_mulVec, hM_apply, Matrix.diagonal_apply]
  have h1 : (fun _ : Fin 1 => (1 : F2)) ≠ 0 := fun h => by
    have := congrFun h 0
    exact absurd this (by decide)
  simp [e0, h1, show (1 : F2) ≠ 0 by decide, show (1 : F2) * 1 = 1 from rfl]
  have h2 := is2_sq
  linear_combination (1 + d) * h2

theorem word_exW : word exW e0 = Qubit.onSite (0 : Fin 1) hM *ᵥ (Qubit.onSite (0 : Fin 1)
    (Matrix.diagonal fun a : F2 => if a = 0 then 1 else Complex.I * om) *ᵥ
      (Qubit.onSite (0 : Fin 1) hM *ᵥ e0)) := by
  have h : word exW e0 = Qubit.onSite (0 : Fin 1) hM *ᵥ (Qubit.onSite (0 : Fin 1)
      (Matrix.diagonal sD) *ᵥ (Qubit.onSite (0 : Fin 1) (Matrix.diagonal tD) *ᵥ
        (Qubit.onSite (0 : Fin 1) hM *ᵥ e0))) := rfl
  rw [h, Matrix.mulVec_mulVec (M := Qubit.onSite (0 : Fin 1) (Matrix.diagonal sD)),
    Qubit.onSite_mul, Matrix.diagonal_mul_diagonal]
  congr 4
  funext a
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp [sD, tD]

/-- **The example realized** (with feed-forward): the compiled circuit of `H, T, S, H` on `|0⟩`
gives the outcome `0` with probability `(2 - √2) / 4 = cos²(3π/8)`. -/
theorem bornLaw_exW :
    (ucirc exW e0 MagicRealize.sum_norm_e0).bornLaw 0 = (2 - Real.sqrt 2) / 4 := by
  rw [bornLaw_ucirc, word_exW]
  simp only
  rw [hdh_zero, om_eq]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_apply,
    show ‖(2 : ℂ)‖ = 2 by simp]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring_nf
  nlinarith [h2]

/-- **Without the feed-forward the `T` gadget applies `T†` on half of the branches**: if the
`|Y⟩` of the gadget is measured in the `X` basis regardless of the injection outcome (bases
`(tg q).bs true`), then on a branch where the injection applied `T†` (`y₁ + x_q = 1`) the gadget
applies `T† = diag(1, ω̄)`, not `T`. -/
theorem tg_uncorrected {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (q : ι) (i : Fin k)
    (x z : ι → F2) (mm : Fin 6 → Bool) (he : F2.ofBool (mm 1) + x q = 1) (φ : (ι → F2) → ℂ)
    (ν : Fin k × Fin 3 → F2 → ℂ) (hν : ∀ a, ν (i, a) = (CTGate.tg q).nu0 a) :
    ∃ (c : ℂ) (ν' : Fin k × Fin 3 → F2 → ℂ), ‖c‖ ^ 2 = ∏ j, (CTGate.tg q).nrm j (mm j) ∧
      gfold (CTGate.tg q) i ((CTGate.tg q).bs true) mm (pst (fr x z φ) ν) =
        c • pst (fr x (z + Pi.single q (F2.ofBool (mm 3)))
          (Qubit.onSite q (Matrix.diagonal (teD 1)) *ᵥ φ)) ν' := by
  have hA : ν (i, 0) = magA := hν 0
  have hY : ν (i, 1) = magY := hν 1
  simp only [gfold, kst, CTGate.ops, CTGate.bs]
  simp only [Matrix.cons_val, b03, b13, b23, b33, b43, b53, Bool.false_and, Bool.true_and,
    k_cnot, k_measZ, k_measX, k_wait, Matrix.mulVec_smul]
  rw [dgZ_pst, hA, tZ_fr]
  simp only [pst_smul, Matrix.mulVec_smul, smul_smul]
  rw [dgX_pst, Function.update_of_ne (by simp), hY, sX_fr, he]
  simp only [pst_smul, smul_smul]
  refine ⟨_, _, ?_, rfl⟩
  simp only [norm_mul, mul_pow, norm_bz_sq, norm_magA_sq, Fin.prod_univ_six]
  rw [show ‖is2‖ ^ 2 * ‖hatW magY (F2.ofBool (mm 3))‖ ^ 2 * ‖F2.sign ℂ (F2.ofBool (mm 3) * x q)‖ ^ 2
    = 1 / 2 by
    rw [← mul_pow, ← mul_pow, ← norm_mul, ← norm_mul]; exact norm_sXc_sq _ _]
  simp (config := {decide := true}) only [CTGate.nrm, CTGate.isMeas]
  cases mm 0 <;> cases mm 2 <;> cases mm 4 <;> cases mm 5 <;> norm_num

/-- `H S T† H |0⟩` gives `0` with probability `(2 + √2)/4` (since `S T† = T`). -/
theorem wrong_word :
    ‖(Qubit.onSite (0 : Fin 1) hM *ᵥ (Qubit.onSite (0 : Fin 1)
      (Matrix.diagonal fun a : F2 => if a = 0 then 1 else Complex.I * star om) *ᵥ
        (Qubit.onSite (0 : Fin 1) hM *ᵥ e0))) 0‖ ^ 2 = (2 + Real.sqrt 2) / 4 := by
  rw [hdh_zero, I_mul_star_om, om_eq]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_apply,
    show ‖(2 : ℂ)‖ = 2 by simp]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring_nf
  nlinarith [h2]

end Example

end BS5Compile

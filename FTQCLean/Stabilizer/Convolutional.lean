/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Convolutional
import FTQCLean.Stabilizer.CSS
import FTQCLean.Symplectic.Reindex

/-!
# Quantum convolutional codes

A shift-invariant stabilizer convolutional code with finite-weight generators (Gottesman,
Section 9.2.1) has `r` qubits per block and `r - s` generators `M_j`, repeated on every block
by the shift `D` by `r` qubits. A Pauli of finite support on the infinite chain of blocks is a
polynomial symplectic vector `v_P(D) ∈ Symp ι F2[D, D⁻¹]` (eqs. (9.13)–(9.18)), and the
commutation of all shifts is decided by the polynomial symplectic product
`v_P(D) ⊙ v_Q(D⁻¹) = x_P(D) · z_Q(D⁻¹) + z_P(D) · x_Q(D⁻¹)` (eq. (9.19)), whose coefficient
of `D ^ k` is the symplectic product `c(P, D^k Q)` (eq. (9.22)) — Proposition 9.2.

This file proves Proposition 9.2 in three forms: for the infinite chain (as a statement about
the finite sums `c(D^i P, D^j Q)`), for genuine Paulis on every finite window of blocks, and for
the tail-biting Paulis on a periodic chain of `N` blocks (where the converse needs `N` at least
the combined extent of `P` and `Q`). It then builds, from a convolutional code, two genuine
stabilizer codes in the sense of `StabCode`: the terminated code on a window of blocks (spanned
by the shifted generators lying in the window) and the tail-biting code on `N` blocks, which,
when the generators have a polynomial left inverse, has `N (r - s)` independent generators and
encodes `N s` qubits, so that its rate is exactly `s / r`. CSS convolutional codes come from
check matrices with `HX(D) HZ(D⁻¹)ᵀ = 0`, in particular from a self-orthogonal classical
convolutional code, and their tail-biting versions are `CSSCode`s. Finally the two examples of
Tables 9.2 and 9.3 are verified: their generators and logical operators have the stated
commutation relations, and their rates are `1/5` and `1/3`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 9.2.1, Definition 9.3, eqs. (9.4) and (9.13)–(9.22), Proposition 9.2, Tables 9.2
and 9.3, pp. 146–149.

## Main definitions

* `Convolutional.polyForm`: the polynomial symplectic product (9.19).
* `Convolutional.pairing`: the symplectic product `c(P, Q)` on the infinite chain of blocks.
* `Convolutional.flatSymp`, `Convolutional.windowSymp`, `Convolutional.tbPauli`: polynomial
  Paulis read on a finite periodic chain, on a window of blocks, and as tail-biting Paulis.
* `Convolutional.QConvCode`: a shift-invariant stabilizer convolutional code;
  `QConvCode.rate` (`s / r`), `QConvCode.stabModule` (the elements (9.4)),
  `QConvCode.IsLogical`.
* `QConvCode.truncated`, `QConvCode.tailBiting`: the terminated and tail-biting stabilizer
  codes.
* `Convolutional.HasLeftInverse`: polynomial generators with a left inverse.
* `Convolutional.cssGen`, `QConvCode.ofCSS`, `QConvCode.ofSelfOrthogonal`,
  `Convolutional.tailBitingCSS`: CSS convolutional codes.
* `Convolutional.stabOfIsotropic`: a stabilizer with a given isotropic space of classes.
* `Convolutional.Table92.code`, `Convolutional.Table93.code`: the codes of Tables 9.2, 9.3.

## Main statements

* `Convolutional.coeff_polyForm`: the coefficient of `D ^ k` is `c(P, D^k Q)` (eq. (9.22)).
* `Convolutional.polyForm_eq_zero_iff`: Proposition 9.2.
* `Convolutional.polyForm_eq_zero_iff_commute_window`: Proposition 9.2 for genuine Paulis on
  windows of blocks.
* `Convolutional.forall_commute_herm_flatSymp_iff`, `Convolutional.forall_commute_tailBiting_iff`:
  Proposition 9.2 on periodic chains and for tail-biting codes.
* `Convolutional.polyForm_eq_zero_of_mem_span`: the elements (9.4) commute.
* `QConvCode.hat_truncated`, `QConvCode.herm_truncGen_mem`: the terminated code is a stabilizer
  code containing the shifted generators lying in the window (up to sign).
* `QConvCode.isBasis_tailBiting`, `QConvCode.rank_tailBiting`,
  `QConvCode.numLogical_tailBiting`, `QConvCode.numLogical_div_card_tailBiting`: the tail-biting
  code encodes `N s` qubits in `N r`, at rate `s / r`.
* `Convolutional.HasLeftInverse.linearIndependent_flatSymp`: independence of the shifts.
* `Convolutional.polyForm_cssGen_eq_zero_iff`, `Convolutional.ofX_mem_tailBitingCSS`,
  `Convolutional.ofZ_mem_tailBitingCSS`: CSS convolutional codes.
* `Convolutional.commute_tbPauli_iff_ne_of_polyForm_eq_one`: conjugate logical pairs.
* `Convolutional.Table92.polyForm_gen`, `Table92.numLogical_tailBiting`, `Table92.rate_code`,
  `Table92.commute_logX_logZ_iff`, and the same for `Table93`.

## Not formalized

The encoding circuits of Definition 9.3 (the unitaries `U_i`, `V_i`, `W` and the memory `t`),
the quantum Viterbi algorithm (Algorithm 9.2), the bound of Proposition 9.3 on the distance of
quantum convolutional codes, and catastrophic decoders (Definition 9.4) are not formalized; nor
are the distance-3 claims for Tables 9.2 and 9.3.
-/

open Finset Matrix Module
open scoped AddMonoidAlgebra

noncomputable section

namespace Convolutional

/-! ### More on the polynomial inner product -/

section DotBar

variable {G ι : Type*} [AddCommGroup G] [Fintype ι]

@[simp] theorem dotBar_zero_right (c : ι → F2[G]) : dotBar c 0 = 0 := by simp [dotBar]

theorem dotBar_add_right (c d d' : ι → F2[G]) : dotBar c (d + d') = dotBar c d + dotBar c d' := by
  simp [dotBar, mul_add, Finset.sum_add_distrib]

theorem dotBar_smul_right (f : F2[G]) (c d : ι → F2[G]) :
    dotBar c (f • d) = bar f * dotBar c d := by
  simp [dotBar, Finset.mul_sum, mul_left_comm]

theorem fold_dotBar (N : ℕ) (c d : ι → F2[ℤ]) :
    fold N (dotBar c d) = dotBar (foldVec N c) (foldVec N d) := by
  simp [dotBar, map_sum, fold_bar]

theorem PolySupportedIn.add {f f' : F2[ℤ]} {a : ℤ} {W : ℕ} (h : PolySupportedIn f a W)
    (h' : PolySupportedIn f' a W) : PolySupportedIn (f + f') a W := by
  intro k hk
  by_cases h0 : f.coeff k = 0
  · exact h' k (by simpa [h0] using hk)
  · exact h k h0

/-- Support of `c(D) · d(D⁻¹)`: if `c` lives in `[a, a + L)` and `d` in `[b, b + M)`, the
product lives in `[a - b - M + 1, a - b + L)`. -/
theorem polySupportedIn_dotBar {c d : ι → F2[ℤ]} {a b : ℤ} {L M : ℕ} (hc : SupportedIn c a L)
    (hd : SupportedIn d b M) : PolySupportedIn (dotBar c d) (a - b - M + 1) (L + M - 1) := by
  classical
  intro k hk
  rw [coeff_dotBar, seqPairing_eq_sum_of_subset (subset_refl (supp c))] at hk
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  simp only [blk_apply, Pi.smul_apply, smul_eq_mul, coeff_delay_mul] at hs
  have h1 := hc s g (left_ne_zero_of_mul hs)
  have h2 := hd s (g - k) (right_ne_zero_of_mul hs)
  omega

end DotBar

/-! ### Polynomial Paulis and the polynomial symplectic product -/

section PolyForm

variable {G ι : Type*} [AddCommGroup G] [Fintype ι]

/-- The polynomial symplectic product of two shift-invariant Paulis given by their polynomial
symplectic vectors (Gottesman, eq. (9.19), p. 149):
`v_P(D) ⊙ v_Q(D⁻¹) = x_P(D) · z_Q(D⁻¹) + z_P(D) · x_Q(D⁻¹)`. -/
def polyForm (v w : Symp ι F2[G]) : F2[G] :=
  dotBar (Symp.x v) (Symp.z w) + dotBar (Symp.z v) (Symp.x w)

/-- The symplectic product `c(P, Q) = ∑_g v_{P,g} ⊙ v_{Q,g}` of two Paulis on the infinite
chain of blocks; the sum is finite since `P` has finite support. -/
def pairing (v w : Symp ι F2[G]) : F2 := ∑ᶠ g, Symp.form (blk v g) (blk w g)

theorem form_blk (v w : Symp ι F2[G]) (g : G) :
    Symp.form (blk v g) (blk w g) =
      blk (Symp.x v) g ⬝ᵥ blk (Symp.z w) g + blk (Symp.z v) g ⬝ᵥ blk (Symp.x w) g := by
  rw [Symp.form_apply, sub_eq_add_neg, F2.neg_eq, add_comm]
  rfl

theorem supp_x_subset [DecidableEq G] (v : Symp ι F2[G]) : supp (Symp.x v) ⊆ supp v := by
  intro g hg
  rw [mem_supp] at hg ⊢
  intro h0
  exact hg (funext fun s => by simpa using congrFun h0 (Sum.inl s))

theorem supp_z_subset [DecidableEq G] (v : Symp ι F2[G]) : supp (Symp.z v) ⊆ supp v := by
  intro g hg
  rw [mem_supp] at hg ⊢
  intro h0
  exact hg (funext fun s => by simpa using congrFun h0 (Sum.inr s))

omit [AddCommGroup G] in
theorem pairing_eq_sum_of_subset [DecidableEq G] {v w : Symp ι F2[G]} {S : Finset G}
    (h : supp v ⊆ S) : pairing v w = ∑ g ∈ S, Symp.form (blk v g) (blk w g) := by
  refine finsum_eq_sum_of_support_subset _ fun g hg => ?_
  rw [Function.mem_support] at hg
  by_contra hgS
  exact hg (by rw [blk_eq_zero_of_notMem_supp fun h' => hgS (h h')]; simp)

/-- `c(P, Q)` splits into the two halves of the symplectic product. -/
theorem pairing_eq (v w : Symp ι F2[G]) :
    pairing v w = seqPairing (Symp.x v) (Symp.z w) + seqPairing (Symp.z v) (Symp.x w) := by
  classical
  rw [pairing_eq_sum_of_subset (subset_refl _), seqPairing_eq_sum_of_subset (supp_x_subset v),
    seqPairing_eq_sum_of_subset (supp_z_subset v), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ => form_blk v w g

/-- The coefficient of `D ^ k` in `v_P(D) ⊙ v_Q(D⁻¹)` is `c(P, D ^ k Q)`
(Gottesman, eqs. (9.20)–(9.22), p. 149). -/
theorem coeff_polyForm (v w : Symp ι F2[G]) (k : G) :
    (polyForm v w).coeff k = pairing v (delay k • w) := by
  rw [pairing_eq, polyForm, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_dotBar,
    coeff_dotBar, map_smul, map_smul]

/-- `c(D^i P, D^j Q) = c(P, D^(j-i) Q)` (Gottesman, proof of Proposition 9.2, p. 149). -/
theorem pairing_delay_smul (v w : Symp ι F2[G]) (i j : G) :
    pairing (delay i • v) (delay j • w) = pairing v (delay (j - i) • w) := by
  simp only [pairing_eq, map_smul, seqPairing_delay_smul]

/-- **Proposition 9.2** (Gottesman, p. 149). The shifts `D^i P` and `D^j Q` have vanishing
symplectic product for all `i, j` if and only if `v_P(D) ⊙ v_Q(D⁻¹) = 0`. -/
theorem polyForm_eq_zero_iff {v w : Symp ι F2[G]} :
    polyForm v w = 0 ↔ ∀ i j : G, pairing (delay i • v) (delay j • w) = 0 := by
  constructor
  · intro h i j
    rw [pairing_delay_smul, ← coeff_polyForm, h]
    rfl
  · intro h
    refine ext_coeff fun k => ?_
    rw [coeff_polyForm]
    simpa using h 0 k

/-- The polynomial symplectic product of `Q` with `P` is the time reversal of that of `P`
with `Q`. -/
theorem bar_polyForm (v w : Symp ι F2[G]) : bar (polyForm v w) = polyForm w v := by
  rw [polyForm, polyForm, map_add, bar_dotBar, bar_dotBar, add_comm]

theorem polyForm_eq_zero_comm {v w : Symp ι F2[G]} : polyForm v w = 0 ↔ polyForm w v = 0 := by
  constructor
  · intro h; rw [← bar_polyForm v w, h, map_zero]
  · intro h; rw [← bar_polyForm w v, h, map_zero]

theorem polyForm_add_left (v v' w : Symp ι F2[G]) :
    polyForm (v + v') w = polyForm v w + polyForm v' w := by
  simp only [polyForm, map_add, dotBar_add_left]
  abel

theorem polyForm_add_right (v w w' : Symp ι F2[G]) :
    polyForm v (w + w') = polyForm v w + polyForm v w' := by
  simp only [polyForm, map_add, dotBar_add_right]
  abel

theorem polyForm_smul_left (f : F2[G]) (v w : Symp ι F2[G]) :
    polyForm (f • v) w = f * polyForm v w := by
  simp only [polyForm, map_smul, dotBar_smul_left, mul_add]

theorem polyForm_smul_right (f : F2[G]) (v w : Symp ι F2[G]) :
    polyForm v (f • w) = bar f * polyForm v w := by
  simp only [polyForm, map_smul, dotBar_smul_right, mul_add]

@[simp] theorem polyForm_zero_left (w : Symp ι F2[G]) : polyForm 0 w = 0 := by simp [polyForm]

@[simp] theorem polyForm_zero_right (v : Symp ι F2[G]) : polyForm v 0 = 0 := by simp [polyForm]

/-- If the generators have pairwise vanishing polynomial symplectic products, so do all the
polynomial combinations `∑_i α_i(D) M_i` of them (the elements (9.4) of the stabilizer). -/
theorem polyForm_eq_zero_of_mem_span {κ : Type*} {M : κ → Symp ι F2[G]}
    (hM : ∀ i j, polyForm (M i) (M j) = 0) {v w : Symp ι F2[G]}
    (hv : v ∈ Submodule.span F2[G] (Set.range M)) (hw : w ∈ Submodule.span F2[G] (Set.range M)) :
    polyForm v w = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hw using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hM i j
    | zero => exact polyForm_zero_right _
    | add y y' _ _ hy hy' => rw [polyForm_add_right, hy, hy', add_zero]
    | smul a y _ hy => rw [polyForm_smul_right, hy, mul_zero]
  | zero => exact polyForm_zero_left _
  | add x x' _ _ hx hx' => rw [polyForm_add_left, hx, hx', add_zero]
  | smul a x _ hx => rw [polyForm_smul_left, hx, mul_zero]

end PolyForm

/-! ### Finite time groups: the Paulis of a finite chain of blocks -/

section FiniteChain

variable {G ι : Type*} [AddCommGroup G]

/-- A polynomial Pauli over a finite time group `G`, read as a Pauli on the qubits `G × ι`. -/
def flatSymp : Symp ι F2[G] →ₗ[F2] Symp (G × ι) F2 where
  toFun v u := (v (Sum.map Prod.snd Prod.snd u)).coeff (Sum.elim Prod.fst Prod.fst u)
  map_add' _ _ := by ext u; cases u <;> simp
  map_smul' _ _ := by ext u; cases u <;> simp

omit [AddCommGroup G] in
@[simp] theorem block_flatSymp (v : Symp ι F2[G]) (g : G) :
    Symp.block g (flatSymp v) = blk v g := by
  ext u; cases u <;> rfl

omit [AddCommGroup G] in
theorem flatSymp_injective : Function.Injective (flatSymp : Symp ι F2[G] → Symp (G × ι) F2) := by
  intro v w h
  funext u
  refine ext_coeff fun g => ?_
  have := congrArg (Symp.block g) h
  rw [block_flatSymp, block_flatSymp] at this
  exact congrFun this u

variable [Fintype G] [Fintype ι]

omit [AddCommGroup G] in
/-- On a finite chain of blocks, the symplectic form of the flattened Paulis is `c(P, Q)`. -/
theorem form_flatSymp (v w : Symp ι F2[G]) :
    Symp.form (flatSymp v) (flatSymp w) = pairing v w := by
  classical
  rw [Symp.form_eq_sum_block, pairing_eq_sum_of_subset (subset_univ _)]
  simp only [block_flatSymp]

omit [AddCommGroup G] in
/-- The Hermitian Paulis on `G × ι` of two polynomial Paulis commute exactly when `c(P, Q) = 0`. -/
theorem commute_herm_flatSymp_iff (v w : Symp ι F2[G]) :
    Commute (Pauli.herm (flatSymp v)) (Pauli.herm (flatSymp w)) ↔ pairing v w = 0 := by
  rw [Pauli.commute_iff, Pauli.toSymp_herm, Pauli.toSymp_herm, form_flatSymp]

/-- **Proposition 9.2 on a finite chain** (Gottesman, p. 149, for a periodic chain of blocks):
all cyclic shifts of `P` and `Q` commute if and only if `v_P(D) ⊙ v_Q(D⁻¹) = 0` in `F2[G]`. -/
theorem forall_commute_herm_flatSymp_iff (v w : Symp ι F2[G]) :
    (∀ g h : G, Commute (Pauli.herm (flatSymp (delay g • v)))
      (Pauli.herm (flatSymp (delay h • w)))) ↔ polyForm v w = 0 := by
  simp only [commute_herm_flatSymp_iff, polyForm_eq_zero_iff]

end FiniteChain

/-! ### Termination to a window of blocks (`G = ℤ`) -/

section WindowSymp

variable {ι : Type*}

/-- The Pauli on the blocks `a, …, a + W - 1` read off a polynomial Pauli. -/
def windowSymp (a : ℤ) (W : ℕ) : Symp ι F2[ℤ] →ₗ[F2] Symp (Fin W × ι) F2 where
  toFun v u := (v (Sum.map Prod.snd Prod.snd u)).coeff (a + (Sum.elim Prod.fst Prod.fst u : Fin W))
  map_add' _ _ := by ext u; cases u <;> simp
  map_smul' _ _ := by ext u; cases u <;> simp

@[simp] theorem block_windowSymp (a : ℤ) (W : ℕ) (v : Symp ι F2[ℤ]) (t : Fin W) :
    Symp.block t (windowSymp a W v) = blk v (a + t) := by
  ext u; cases u <;> rfl

variable [Fintype ι]

/-- For a Pauli supported in the window, the symplectic form of the windowed Paulis is
`c(P, Q)`. -/
theorem form_windowSymp {v : Symp ι F2[ℤ]} {a : ℤ} {W : ℕ} (hv : SupportedIn v a W)
    (w : Symp ι F2[ℤ]) : Symp.form (windowSymp a W v) (windowSymp a W w) = pairing v w := by
  classical
  rw [Symp.form_eq_sum_block, pairing_eq_sum_of_subset (supp_subset_Ico hv), ← image_window_eq,
    Finset.sum_image (fun t _ t' _ htt' => Fin.ext (by simpa using htt'))]
  simp only [block_windowSymp]

theorem commute_herm_windowSymp_iff {v w : Symp ι F2[ℤ]} {a : ℤ} {W : ℕ}
    (hv : SupportedIn v a W) :
    Commute (Pauli.herm (windowSymp a W v)) (Pauli.herm (windowSymp a W w)) ↔
      pairing v w = 0 := by
  rw [Pauli.commute_iff, Pauli.toSymp_herm, Pauli.toSymp_herm, form_windowSymp hv]

theorem SupportedIn.widen {ι' : Type*} {c : ι' → F2[ℤ]} {a a' : ℤ} {W W' : ℕ}
    (h : SupportedIn c a W) (ha : a' ≤ a) (hW : a + W ≤ a' + W') : SupportedIn c a' W' :=
  fun s k hk => by have := h s k hk; omega

/-- Any two words fit in a common window. -/
theorem exists_common_window {ι' : Type*} [Finite ι'] (c d : ι' → F2[ℤ]) :
    ∃ a : ℤ, ∃ W : ℕ, SupportedIn c a W ∧ SupportedIn d a W := by
  obtain ⟨a, W, hc⟩ := exists_supportedIn c
  obtain ⟨b, M, hd⟩ := exists_supportedIn d
  refine ⟨min a b, (max (a + W) (b + M) - min a b).toNat, hc.widen (min_le_left _ _) ?_,
    hd.widen (min_le_right _ _) ?_⟩ <;> omega

/-- **Proposition 9.2 for genuine Paulis on finite stretches of the chain** (Gottesman,
p. 149): `v_P(D) ⊙ v_Q(D⁻¹) = 0` if and only if, in every window of blocks containing both
`D^i P` and `D^j Q`, the corresponding Hermitian Paulis commute. -/
theorem polyForm_eq_zero_iff_commute_window {v w : Symp ι F2[ℤ]} :
    polyForm v w = 0 ↔ ∀ (a : ℤ) (W : ℕ) (i j : ℤ), SupportedIn (delay i • v) a W →
      SupportedIn (delay j • w) a W →
        Commute (Pauli.herm (windowSymp a W (delay i • v)))
          (Pauli.herm (windowSymp a W (delay j • w))) := by
  rw [polyForm_eq_zero_iff]
  constructor
  · intro h a W i j hv _
    exact (commute_herm_windowSymp_iff hv).2 (h i j)
  · intro h i j
    obtain ⟨a, W, hv, hw⟩ := exists_common_window (delay i • v) (delay j • w)
    exact (commute_herm_windowSymp_iff hv).1 (h a W i j hv hw)

end WindowSymp

/-! ### Tail-biting Paulis -/

section TailBiting

variable {ι : Type*} [Fintype ι]

theorem polyForm_foldVec (N : ℕ) (v w : Symp ι F2[ℤ]) :
    polyForm (foldVec N v) (foldVec N w) = fold N (polyForm v w) := by
  rw [polyForm, polyForm, map_add, fold_dotBar, fold_dotBar]
  rfl

omit [Fintype ι] in
theorem SupportedIn.x {v : Symp ι F2[ℤ]} {a : ℤ} {W : ℕ} (h : SupportedIn v a W) :
    SupportedIn (Symp.x v) a W := fun s => h (Sum.inl s)

omit [Fintype ι] in
theorem SupportedIn.z {v : Symp ι F2[ℤ]} {a : ℤ} {W : ℕ} (h : SupportedIn v a W) :
    SupportedIn (Symp.z v) a W := fun s => h (Sum.inr s)

theorem polySupportedIn_polyForm {v w : Symp ι F2[ℤ]} {a b : ℤ} {L M : ℕ}
    (hv : SupportedIn v a L) (hw : SupportedIn w b M) :
    PolySupportedIn (polyForm v w) (a - b - M + 1) (L + M - 1) :=
  (polySupportedIn_dotBar hv.x hw.z).add (polySupportedIn_dotBar hv.z hw.x)

/-- Tail-biting is faithful on polynomials supported in a window of length at most `N`. -/
theorem fold_eq_zero_iff {N : ℕ} {f : F2[ℤ]} {a : ℤ} (hf : PolySupportedIn f a N) :
    fold N f = 0 ↔ f = 0 := by
  refine ⟨fun h => ext_coeff fun k => ?_, fun h => by rw [h, map_zero]⟩
  by_cases hk : a ≤ k ∧ k < a + N
  · rw [← coeff_fold_of_polySupportedIn hf hk, h]; rfl
  · rw [hf.coeff_eq_zero hk]; rfl

/-- **Proposition 9.2 for tail-biting codes.** Let `P` be supported in `L` consecutive blocks
and `Q` in `M` consecutive blocks, and let `L + M - 1 ≤ N`. Then all cyclic shifts of the
tail-biting versions of `P` and `Q` on `N` blocks commute if and only if
`v_P(D) ⊙ v_Q(D⁻¹) = 0`. -/
theorem forall_commute_tailBiting_iff {v w : Symp ι F2[ℤ]} {a b : ℤ} {L M N : ℕ} [NeZero N]
    (hv : SupportedIn v a L) (hw : SupportedIn w b M) (hN : L + M - 1 ≤ N) :
    (∀ g h : ZMod N, Commute (Pauli.herm (flatSymp (delay g • foldVec N v)))
      (Pauli.herm (flatSymp (delay h • foldVec N w)))) ↔ polyForm v w = 0 := by
  rw [forall_commute_herm_flatSymp_iff, polyForm_foldVec,
    fold_eq_zero_iff ((polySupportedIn_polyForm hv hw).mono hN)]

/-- If `v_P(D) ⊙ v_Q(D⁻¹) = 0`, all cyclic shifts of the tail-biting versions of `P` and `Q`
commute, for every number `N` of blocks. -/
theorem commute_tailBiting {v w : Symp ι F2[ℤ]} (h : polyForm v w = 0) (N : ℕ) [NeZero N]
    (g g' : ZMod N) : Commute (Pauli.herm (flatSymp (delay g • foldVec N v)))
      (Pauli.herm (flatSymp (delay g' • foldVec N w))) :=
  (forall_commute_herm_flatSymp_iff _ _).2 (by rw [polyForm_foldVec, h, map_zero]) g g'

end TailBiting

/-! ### Stabilizers with a given isotropic space of classes -/

section Isotropic

variable {ν κ : Type*} [Fintype ν]

/-- Every isotropic subspace of the symplectic space is the space of classes of some
stabilizer: choose a basis and lift it to commuting Hermitian Paulis. -/
theorem exists_stabCode_hat_eq {V : Submodule F2 (Symp ν F2)} (hV : Symp.IsIsotropic V) :
    ∃ S : StabCode ν, S.hat = V := by
  let b := Module.finBasis F2 V
  let M : Fin (Module.finrank F2 V) → Pauli ν := fun i => Pauli.herm (b i).val
  have hH : ∀ i, (M i).IsHermitian := fun i => Pauli.isHermitian_herm _
  have hc : ∀ i j, Commute (M i) (M j) := fun i j => by
    rw [Pauli.commute_iff, Pauli.toSymp_herm, Pauli.toSymp_herm]
    exact Symp.isIsotropic_iff.1 hV _ (b i).property _ (b j).property
  have hfun : (fun i => (M i).toSymp) = V.subtype ∘ b := funext fun i => Pauli.toSymp_herm _
  have hi : GenPauli.IsIndependent M := by
    rw [GenPauli.isIndependent_iff, hfun]
    exact b.linearIndependent.map' V.subtype V.ker_subtype
  refine ⟨StabCode.ofGenerators M hH hc hi, ?_⟩
  rw [(StabCode.ofGenerators_isBasis M hH hc hi).isGeneratedBy.hat_eq, hfun, Set.range_comp,
    Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- A stabilizer whose space of classes is the given isotropic subspace. -/
def stabOfIsotropic (V : Submodule F2 (Symp ν F2)) (hV : Symp.IsIsotropic V) : StabCode ν :=
  (exists_stabCode_hat_eq hV).choose

@[simp] theorem hat_stabOfIsotropic (V : Submodule F2 (Symp ν F2)) (hV : Symp.IsIsotropic V) :
    (stabOfIsotropic V hV).hat = V :=
  (exists_stabCode_hat_eq hV).choose_spec

/-- The span of pairwise orthogonal vectors is isotropic. -/
theorem isIsotropic_span {g : κ → Symp ν F2} (h : ∀ i j, Symp.form (g i) (g j) = 0) :
    Symp.IsIsotropic (Submodule.span F2 (Set.range g)) := by
  rw [Symp.IsIsotropic, LinearMap.BilinForm.isTotallyIsotropic_span_iff]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact h i j

end Isotropic

/-! ### Linear independence of the shifted generators -/

section LeftInverse

variable {G ι κ : Type*} [AddCommGroup G] [Fintype ι] [DecidableEq κ]

/-- The polynomial generators `M_j(D)` have a left inverse over `F2[G]`: there are polynomial
vectors `B_j(D)` with `M_i ⬝ B_j = δ_ij`. This makes all the shifted generators independent. -/
def HasLeftInverse (M : κ → Symp ι F2[G]) : Prop :=
  ∃ B : κ → Symp ι F2[G], ∀ i j, M i ⬝ᵥ B j = if i = j then 1 else 0

/-- A left inverse survives tail-biting. -/
theorem HasLeftInverse.foldVec {M : κ → Symp ι F2[ℤ]} (h : HasLeftInverse M) (N : ℕ) :
    HasLeftInverse fun i => Convolutional.foldVec N (M i) := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun j => Convolutional.foldVec N (B j), fun i j => ?_⟩
  have := congrArg (fold N) (hB i j)
  simpa [dotProduct, map_sum, apply_ite] using this

/-- Over a finite time group, the cyclic shifts `D^g M_j` of generators with a left inverse are
linearly independent. -/
theorem HasLeftInverse.linearIndependent_flatSymp [Finite G] [Finite κ]
    {M : κ → Symp ι F2[G]} (h : HasLeftInverse M) :
    LinearIndependent F2 fun p : G × κ => flatSymp (delay p.1 • M p.2) := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite κ
  obtain ⟨B, hB⟩ := h
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  let a : κ → F2[G] := fun j => ∑ g, c (g, j) • delay g
  have h1 : flatSymp (∑ j, a j • M j) = 0 := by
    rw [← hc, Fintype.sum_prod_type, Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [a, Finset.sum_smul, map_sum, smul_assoc, map_smul]
  have h2 : ∑ j, a j • M j = 0 := flatSymp_injective (by rw [h1, map_zero])
  have h3 : ∀ j, a j = 0 := by
    intro j
    have := congrArg (· ⬝ᵥ B j) h2
    simpa [sum_dotProduct, smul_dotProduct, hB] using this
  have := congrArg (fun f : F2[G] => f.coeff p.1) (h3 p.2)
  simpa [a, coeff_delay] using this

end LeftInverse

/-! ### Tail-biting versions of polynomial Paulis -/

section TbPauli

variable {ι : Type*} [Fintype ι]

/-- The Pauli on the periodic chain of `N` blocks given by the polynomial Pauli `v` reduced
modulo `D^N - 1` and shifted by `g` blocks. -/
def tbPauli (N : ℕ) [NeZero N] (v : Symp ι F2[ℤ]) (g : ZMod N) : Pauli (ZMod N × ι) :=
  Pauli.herm (flatSymp (delay g • foldVec N v))

/-- On the periodic chain, the shifts by `g` and `h` blocks of two polynomial Paulis commute
exactly when the coefficient of `D^(h - g)` in `v_P(D) ⊙ v_Q(D⁻¹)`, reduced modulo `D^N - 1`,
vanishes. -/
theorem commute_tbPauli_iff (N : ℕ) [NeZero N] (v w : Symp ι F2[ℤ]) (g h : ZMod N) :
    Commute (tbPauli N v g) (tbPauli N w h) ↔ (fold N (polyForm v w)).coeff (h - g) = 0 := by
  rw [tbPauli, tbPauli, commute_herm_flatSymp_iff, pairing_delay_smul, ← coeff_polyForm,
    polyForm_foldVec]

/-- If `v_P(D) ⊙ v_Q(D⁻¹) = 1`, the shifts of `P` and `Q` on the periodic chain anticommute
exactly when they sit on the same block: a family of conjugate pairs of logical operators. -/
theorem commute_tbPauli_iff_ne_of_polyForm_eq_one {N : ℕ} [NeZero N] {v w : Symp ι F2[ℤ]}
    (h1 : polyForm v w = 1) (g h : ZMod N) :
    Commute (tbPauli N v g) (tbPauli N w h) ↔ g ≠ h := by
  classical
  rw [commute_tbPauli_iff, h1, map_one, ← delay_zero, coeff_delay, ite_eq_right_iff,
    eq_comm, sub_eq_zero, eq_comm]
  constructor
  · intro h' hgh
    exact zero_ne_one (h' hgh).symm
  · intro h' hgh
    exact absurd hgh h'

end TbPauli

/-! ### Shift-invariant stabilizer convolutional codes -/

/-- A shift-invariant stabilizer convolutional code with finite-weight generators
(Gottesman, Section 9.2.1, pp. 146–149): `|ι| = r` qubits per block and `|κ| = r - s`
generators `M_j(D)` given by their polynomial symplectic vectors, all of whose shifts `D^i M_j`
commute, i.e. `M_i(D) ⊙ M_j(D⁻¹) = 0` (Proposition 9.2).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_convolutional> -/
structure QConvCode (ι κ : Type*) [Fintype ι] where
  /-- The polynomial generators `M_j(D)`. -/
  gen : κ → Symp ι F2[ℤ]
  /-- All shifts of all generators commute (Proposition 9.2). -/
  polyForm_gen : ∀ i j, polyForm (gen i) (gen j) = 0

namespace QConvCode

variable {ι κ : Type*} [Fintype ι] (Q : QConvCode ι κ)

/-- The rate `s / r` of the code (Gottesman, Definition 9.3, p. 146), with `r = |ι|` and
`r - s = |κ|`. -/
def rate (_ : QConvCode ι κ) [Fintype κ] : ℚ :=
  ((Fintype.card ι : ℚ) - Fintype.card κ) / Fintype.card ι

/-- The shifts `D^a M_i` and `D^b M_j` have vanishing symplectic product. -/
theorem pairing_delay_gen (i j : κ) (a b : ℤ) :
    pairing (delay a • Q.gen i) (delay b • Q.gen j) = 0 :=
  polyForm_eq_zero_iff.1 (Q.polyForm_gen i j) a b

/-- The products `∏ M_{i+1,j} ^ α_i` of eq. (9.4): the polynomial combinations of the
generators, which form the stabilizer of the infinite code. -/
def stabModule : Submodule F2[ℤ] (Symp ι F2[ℤ]) := Submodule.span F2[ℤ] (Set.range Q.gen)

/-- All elements (9.4) of the stabilizer of the infinite code commute with all shifts of each
other. -/
theorem polyForm_eq_zero_of_mem_stabModule {v w : Symp ι F2[ℤ]} (hv : v ∈ Q.stabModule)
    (hw : w ∈ Q.stabModule) : polyForm v w = 0 :=
  polyForm_eq_zero_of_mem_span Q.polyForm_gen hv hw

/-! #### Termination: the code on a finite window of blocks -/

/-- The shifted generators `D^i M_j` that fit in the window of blocks `[a, a + W)`. -/
abbrev FitsIn (a : ℤ) (W : ℕ) : Type _ := {p : ℤ × κ // SupportedIn (delay p.1 • Q.gen p.2) a W}

/-- The shifted generators fitting in the window, as symplectic vectors on its qubits. -/
def truncGen (a : ℤ) (W : ℕ) (p : Q.FitsIn a W) : Symp (Fin W × ι) F2 :=
  windowSymp a W (delay p.val.1 • Q.gen p.val.2)

theorem form_truncGen (a : ℤ) (W : ℕ) (p q : Q.FitsIn a W) :
    Symp.form (Q.truncGen a W p) (Q.truncGen a W q) = 0 := by
  rw [truncGen, truncGen, form_windowSymp p.property, Q.pairing_delay_gen]

/-- The terminated code on the blocks `[a, a + W)` (Gottesman, Section 9.2.1, ignoring the
terminating unitaries `W` and `V_i`): the stabilizer generated, up to signs, by the shifted
generators lying entirely in the window. It is a genuine stabilizer code on `W · r` qubits. -/
def truncated (a : ℤ) (W : ℕ) : StabCode (Fin W × ι) :=
  stabOfIsotropic (Submodule.span F2 (Set.range (Q.truncGen a W)))
    (isIsotropic_span (Q.form_truncGen a W))

theorem hat_truncated (a : ℤ) (W : ℕ) :
    (Q.truncated a W).hat = Submodule.span F2 (Set.range (Q.truncGen a W)) :=
  hat_stabOfIsotropic _ _

/-- Each shifted generator lying in the window is, up to sign, an element of the terminated
stabilizer. -/
theorem herm_truncGen_mem (a : ℤ) (W : ℕ) (p : Q.FitsIn a W) :
    Pauli.herm (Q.truncGen a W p) ∈ Q.truncated a W ∨
      -Pauli.herm (Q.truncGen a W p) ∈ Q.truncated a W :=
  StabCode.mem_or_neg_mem_of_isHermitian (Pauli.isHermitian_herm _)
    (by rw [Pauli.toSymp_herm, hat_truncated]; exact Submodule.subset_span ⟨p, rfl⟩)

/-! #### Tail-biting: the code on a periodic chain of `N` blocks -/

/-- The tail-biting generators on `N` blocks: the Hermitian Paulis of the cyclic shifts
`D^g M_j` reduced modulo `D^N - 1`. -/
def tbGen (N : ℕ) [NeZero N] (p : ZMod N × κ) : Pauli (ZMod N × ι) :=
  tbPauli N (Q.gen p.2) p.1

theorem tbGen_commute (N : ℕ) [NeZero N] (p q : ZMod N × κ) :
    Commute (Q.tbGen N p) (Q.tbGen N q) :=
  commute_tailBiting (Q.polyForm_gen _ _) N _ _

/-- A logical operator of the infinite code: a polynomial Pauli commuting with all shifts of all
generators. -/
def IsLogical (v : Symp ι F2[ℤ]) : Prop := ∀ j, polyForm v (Q.gen j) = 0

/-- The logical operators of a convolutional code give operators commuting with every
generator of each tail-biting code. -/
theorem commute_tbPauli_tbGen {v : Symp ι F2[ℤ]} (hv : Q.IsLogical v) (N : ℕ) [NeZero N]
    (g : ZMod N) (p : ZMod N × κ) : Commute (tbPauli N v g) (Q.tbGen N p) :=
  commute_tailBiting (hv p.2) N g p.1

variable [DecidableEq κ]

theorem tbGen_isIndependent [Finite κ] (hQ : HasLeftInverse Q.gen) (N : ℕ) [NeZero N] :
    GenPauli.IsIndependent (Q.tbGen N) := by
  rw [GenPauli.isIndependent_iff]
  simp only [tbGen, tbPauli, Pauli.toSymp_herm]
  exact (hQ.foldVec N).linearIndependent_flatSymp

variable [Fintype κ]

/-- The tail-biting stabilizer code on `N` blocks, a stabilizer code on `N · r` qubits with the
`N · (r - s)` independent commuting generators `tbGen`. -/
def tailBiting (hQ : HasLeftInverse Q.gen) (N : ℕ) [NeZero N] : StabCode (ZMod N × ι) :=
  StabCode.ofGenerators (Q.tbGen N) (fun _ => Pauli.isHermitian_herm _) (Q.tbGen_commute N)
    (Q.tbGen_isIndependent hQ N)

theorem isBasis_tailBiting (hQ : HasLeftInverse Q.gen) (N : ℕ) [NeZero N] :
    (Q.tailBiting hQ N).IsBasis (Q.tbGen N) :=
  StabCode.ofGenerators_isBasis _ _ _ _

/-- The tail-biting code on `N` blocks has `N · (r - s)` independent generators. -/
theorem rank_tailBiting (hQ : HasLeftInverse Q.gen) (N : ℕ) [NeZero N] :
    (Q.tailBiting hQ N).rank = N * Fintype.card κ := by
  rw [← (Q.isBasis_tailBiting hQ N).card_eq, Fintype.card_prod, ZMod.card]

/-- The tail-biting code on `N` blocks encodes `N · s` logical qubits. -/
theorem numLogical_tailBiting (hQ : HasLeftInverse Q.gen) (N : ℕ) [NeZero N] :
    (Q.tailBiting hQ N).numLogical = N * (Fintype.card ι - Fintype.card κ) := by
  rw [StabCode.numLogical, rank_tailBiting, Fintype.card_prod, ZMod.card, Nat.mul_sub]

/-- Generators with a left inverse are at most as many as the qubits of a block (`s ≥ 0`). -/
theorem card_le (hQ : HasLeftInverse Q.gen) : Fintype.card κ ≤ Fintype.card ι := by
  have h := (Q.tailBiting hQ 1).rank_le_card
  rwa [rank_tailBiting, Fintype.card_prod, ZMod.card, one_mul, one_mul] at h

/-- The tail-biting code on `N` blocks has rate exactly `s / r`. -/
theorem numLogical_div_card_tailBiting (hQ : HasLeftInverse Q.gen) (N : ℕ) [NeZero N] :
    ((Q.tailBiting hQ N).numLogical : ℚ) / Fintype.card (ZMod N × ι) = Q.rate := by
  rw [numLogical_tailBiting, Fintype.card_prod, ZMod.card, rate, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (Q.card_le hQ)]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (NeZero.ne N))

end QConvCode

/-! ### CSS convolutional codes -/

section CSS

variable {G ι κX κZ : Type*} [AddCommGroup G] [Fintype ι]

/-- The polynomial generators of the CSS code with `X`-checks `HX(D)` and `Z`-checks `HZ(D)`. -/
def cssGen (HX : Matrix κX ι F2[G]) (HZ : Matrix κZ ι F2[G]) : κX ⊕ κZ → Symp ι F2[G]
  | .inl j => Symp.mk (HX j) 0
  | .inr j => Symp.mk 0 (HZ j)

/-- All shifts of the CSS generators commute exactly when `HX(D) HZ(D⁻¹)ᵀ = 0`. -/
theorem polyForm_cssGen_eq_zero_iff {HX : Matrix κX ι F2[G]} {HZ : Matrix κZ ι F2[G]} :
    (∀ a b, polyForm (cssGen HX HZ a) (cssGen HX HZ b) = 0) ↔
      HX * (HZ.map bar).transpose = 0 := by
  have key : ∀ i j, (HX * (HZ.map bar).transpose) i j = dotBar (HX i) (HZ j) := by
    intro i j
    simp [Matrix.mul_apply, dotBar]
  constructor
  · intro h
    refine Matrix.ext fun i j => ?_
    have := h (.inl i) (.inr j)
    simp only [cssGen, polyForm, Symp.x_mk, Symp.z_mk, dotBar_zero_left, add_zero] at this
    rw [key, this]
    rfl
  · intro h
    have h' : ∀ i j, dotBar (HX i) (HZ j) = 0 := fun i j => by
      rw [← key, h]; rfl
    rintro (i | j) (i' | j')
    · simp [cssGen, polyForm]
    · simp [cssGen, polyForm, h']
    · simp [cssGen, polyForm, ← bar_dotBar (HX i') (HZ j), h']
    · simp [cssGen, polyForm]

/-- The CSS convolutional code with `X`-checks `HX(D)` and `Z`-checks `HZ(D)` satisfying
`HX(D) HZ(D⁻¹)ᵀ = 0`. -/
def QConvCode.ofCSS (HX : Matrix κX ι F2[ℤ]) (HZ : Matrix κZ ι F2[ℤ])
    (h : HX * (HZ.map bar).transpose = 0) : QConvCode ι (κX ⊕ κZ) :=
  ⟨cssGen HX HZ, polyForm_cssGen_eq_zero_iff.2 h⟩

/-- The CSS convolutional code of a self-orthogonal classical convolutional code: if the code
`C` generated by `H(D)` is contained in its dual `C^⊥ = ofCheck H(D⁻¹)` (so that `C^⊥` is a
dual-containing classical convolutional code), the rows of `H(D)` used both as `X`-checks and as
`Z`-checks give a quantum convolutional code. -/
def QConvCode.ofSelfOrthogonal {κ : Type*} (H : Matrix κ ι F2[ℤ])
    (h : (ofGenerator H).restrictScalars F2 ≤ seqDual ((ofGenerator H).restrictScalars F2)) :
    QConvCode ι (κ ⊕ κ) :=
  QConvCode.ofCSS H H ((le_seqDual_ofGenerator_iff H).1 h)

/-- The product of two quasi-cyclic check matrices is the quasi-cyclic matrix of
`A(D) B(D⁻¹)ᵀ`. -/
theorem cyclicCheck_mul_transpose [Fintype G] {κ κ' : Type*} (A : Matrix κ ι F2[G])
    (B : Matrix κ' ι F2[G]) (r : κ × G) (r' : κ' × G) :
    (cyclicCheck A * (cyclicCheck B).transpose) r r' =
      ((A * (B.map bar).transpose) r.1 r'.1).coeff (r.2 - r'.2) := by
  classical
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cyclicCheck, Fintype.sum_prod_type,
    Matrix.map_apply, coeff_finset_sum, coeff_mul_bar]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [finsum_eq_sum_of_support_subset _ (s := univ) (by simp)]
  exact Fintype.sum_equiv (Equiv.subLeft r.2) _ _ fun h => by
    simp only [Equiv.subLeft_apply]
    rw [show r.2 - h - (r.2 - r'.2) = r'.2 - h by abel]

/-- The tail-biting CSS code on `N` blocks of the convolutional CSS code with checks `HX(D)`,
`HZ(D)`: a genuine CSS code on `N · |ι|` qubits whose `X`- and `Z`-stabilizers are spanned by
the cyclic shifts of the rows of `HX` and `HZ` reduced modulo `D^N - 1`. -/
def tailBitingCSS [Fintype κX] [Fintype κZ] (HX : Matrix κX ι F2[ℤ]) (HZ : Matrix κZ ι F2[ℤ])
    (h : HX * (HZ.map bar).transpose = 0) (N : ℕ) [NeZero N] : CSSCode (ZMod N × ι) :=
  CSSCode.ofCheck (cyclicGen (HX.map (fold N))) (cyclicGen (HZ.map (fold N))) (by
    refine Matrix.ext fun r r' => ?_
    rw [cyclicGen_eq_cyclicCheck, cyclicGen_eq_cyclicCheck, cyclicCheck_mul_transpose]
    have hmap : (HX.map (fold N)).map bar * (((HZ.map (fold N)).map bar).map bar).transpose =
        ((HX * (HZ.map bar).transpose).map (fold N)).map bar := by
      refine Matrix.ext fun i j => ?_
      simp [Matrix.mul_apply, map_sum, fold_bar]
    rw [hmap, h]
    simp)

/-- The cyclic shifts of the `X`-checks are `X`-type stabilizers of the tail-biting CSS code. -/
theorem ofX_mem_tailBitingCSS [Fintype κX] [Fintype κZ] (HX : Matrix κX ι F2[ℤ])
    (HZ : Matrix κZ ι F2[ℤ]) (h : HX * (HZ.map bar).transpose = 0) (N : ℕ) [NeZero N] (j : κX)
    (g : ZMod N) :
    (Pauli.ofX (flat (delay g • foldVec N (HX j))) : Pauli (ZMod N × ι)) ∈
      (tailBitingCSS HX HZ h N).toStabCode := by
  refine CSSCode.ofX_mem_toStabCode ?_
  have := LinearCode.row_mem_ofGenerator (cyclicGen (HX.map (fold N))) (j, g)
  rw [cyclicGen_row] at this
  exact this

/-- The cyclic shifts of the `Z`-checks are `Z`-type stabilizers of the tail-biting CSS code. -/
theorem ofZ_mem_tailBitingCSS [Fintype κX] [Fintype κZ] (HX : Matrix κX ι F2[ℤ])
    (HZ : Matrix κZ ι F2[ℤ]) (h : HX * (HZ.map bar).transpose = 0) (N : ℕ) [NeZero N] (j : κZ)
    (g : ZMod N) :
    (Pauli.ofZ (flat (delay g • foldVec N (HZ j))) : Pauli (ZMod N × ι)) ∈
      (tailBitingCSS HX HZ h N).toStabCode := by
  refine CSSCode.ofZ_mem_toStabCode ?_
  have := LinearCode.row_mem_ofGenerator (cyclicGen (HZ.map (fold N))) (j, g)
  rw [cyclicGen_row] at this
  exact this

end CSS

/-! ### The examples of Tables 9.2 and 9.3 -/

theorem add_add_self_left {G : Type*} [AddCommGroup G] (f g : F2[G]) : f + (f + g) = g := by
  rw [← add_assoc, add_self, zero_add]

/-! #### Table 9.2

The convolutional code of Gottesman, Table 9.2 (p. 148), based on the five-qubit code:
period `r = 5`, one logical qubit per block (`s = 1`), rate `1/5`. Its generators are
eqs. (9.13)–(9.16): `M₁ = X ⊗ Z ⊗ Z ⊗ X ⊗ I`, `M₂ = I ⊗ X ⊗ Z ⊗ Z ⊗ X`,
`M₃ = XD ⊗ I ⊗ X ⊗ Z ⊗ Z`, `M₄ = ZD ⊗ XD ⊗ I ⊗ X ⊗ Z`. -/

namespace Table92

/-- The generators (9.13)–(9.16). -/
def gen : Fin 4 → Symp (Fin 5) F2[ℤ] :=
  ![Symp.mk ![1, 0, 0, 1, 0] ![0, 1, 1, 0, 0],
    Symp.mk ![0, 1, 0, 0, 1] ![0, 0, 1, 1, 0],
    Symp.mk ![delay 1, 0, 1, 0, 0] ![0, 0, 0, 1, 1],
    Symp.mk ![0, delay 1, 0, 1, 0] ![delay 1, 0, 0, 0, 1]]

/-- The logical `X̄₁ = X X X X X` on qubits `2, …, 6`. -/
def logX : Symp (Fin 5) F2[ℤ] := Symp.mk ![delay 1, 1, 1, 1, 1] 0

/-- The logical `Z̄₁ = X I Z I X` on qubits `2, …, 6`. -/
def logZ : Symp (Fin 5) F2[ℤ] := Symp.mk ![delay 1, 1, 0, 0, 0] ![0, 0, 0, 1, 0]

/-- All shifts of the generators of Table 9.2 commute. -/
theorem polyForm_gen (i j : Fin 4) : polyForm (gen i) (gen j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [gen, polyForm, dotBar, Fin.sum_univ_five, ← delay_add, add_comm]

/-- The code of Table 9.2. -/
def code : QConvCode (Fin 5) (Fin 4) := ⟨gen, polyForm_gen⟩

/-- The logical operators commute with all shifts of all generators. -/
theorem polyForm_logX_gen (j : Fin 4) : polyForm logX (gen j) = 0 := by
  fin_cases j <;>
    simp [gen, logX, polyForm, dotBar, Fin.sum_univ_five, ← delay_add, add_comm]

theorem polyForm_logZ_gen (j : Fin 4) : polyForm logZ (gen j) = 0 := by
  fin_cases j <;>
    simp [gen, logZ, polyForm, dotBar, Fin.sum_univ_five, ← delay_add, add_comm]

/-- `X̄ᵢ` and `Z̄ⱼ` anticommute exactly when `i = j`; the `X̄`'s commute among themselves and so
do the `Z̄`'s. -/
theorem polyForm_logX_logZ : polyForm logX logZ = 1 := by
  simp [logX, logZ, polyForm, dotBar, Fin.sum_univ_five]

theorem polyForm_logX_logX : polyForm logX logX = 0 := by
  simp [logX, polyForm, dotBar]

theorem polyForm_logZ_logZ : polyForm logZ logZ = 0 := by
  simp [logZ, polyForm, dotBar, Fin.sum_univ_five]

/-- The generators have a left inverse: `M₁, M₂, M₃` are the only generators with `Z` on qubit
2, `X` on qubit 5, `X` on qubit 3 respectively, and `M₄` is the only one with `Z` on qubit 1. -/
theorem hasLeftInverse : HasLeftInverse code.gen := by
  refine ⟨![Symp.mk 0 ![0, 1, 0, 0, 0], Symp.mk ![0, 0, 0, 0, 1] 0, Symp.mk ![0, 0, 1, 0, 0] 0,
    Symp.mk 0 ![delay (-1), 0, 0, 0, 0]], fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [code, gen, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_five, Symp.mk, ← delay_add]

/-- The tail-biting code of Table 9.2 on `N` blocks encodes `N` qubits into `5 N`. -/
theorem numLogical_tailBiting (N : ℕ) [NeZero N] :
    (code.tailBiting hasLeftInverse N).numLogical = N := by
  rw [QConvCode.numLogical_tailBiting]
  simp

/-- The rate of the code of Table 9.2 is `1/5`. -/
theorem rate_code : code.rate = 1 / 5 := by
  norm_num [QConvCode.rate]

theorem isLogical_logX : code.IsLogical logX := polyForm_logX_gen

theorem isLogical_logZ : code.IsLogical logZ := polyForm_logZ_gen

/-- On the periodic chain of `N` blocks, the shifted logical operators `X̄_g`, `Z̄_h` form `N`
conjugate pairs: `X̄_g` and `Z̄_h` anticommute exactly when `g = h`, while the `X̄`'s commute
with each other and so do the `Z̄`'s. -/
theorem commute_logX_logZ_iff (N : ℕ) [NeZero N] (g h : ZMod N) :
    Commute (tbPauli N logX g) (tbPauli N logZ h) ↔ g ≠ h :=
  commute_tbPauli_iff_ne_of_polyForm_eq_one polyForm_logX_logZ g h

theorem commute_logX_logX (N : ℕ) [NeZero N] (g h : ZMod N) :
    Commute (tbPauli N logX g) (tbPauli N logX h) := by
  rw [commute_tbPauli_iff, polyForm_logX_logX, map_zero]
  rfl

theorem commute_logZ_logZ (N : ℕ) [NeZero N] (g h : ZMod N) :
    Commute (tbPauli N logZ g) (tbPauli N logZ h) := by
  rw [commute_tbPauli_iff, polyForm_logZ_logZ, map_zero]
  rfl

end Table92

/-! #### Table 9.3

The convolutional code of Gottesman, Table 9.3 (p. 148): period `r = 3`, `s = 1`, rate
`1/3`. The generators `M₁ = X X X X Z Y` and `M₂ = Z Z Z Z Y X` act on two consecutive
blocks; as polynomial Paulis on one block they are `M₁(D) = X(1 + D) ⊗ (X + ZD) ⊗ (X + YD)` and
`M₂(D) = Z(1 + D) ⊗ (Z + YD) ⊗ (Z + XD)`. (The book's display (9.17)–(9.18) of these
polynomials is garbled; the generators here are read off Table 9.3.) -/

namespace Table93

/-- The generators `M₁`, `M₂`. -/
def gen : Fin 2 → Symp (Fin 3) F2[ℤ] :=
  ![Symp.mk ![1 + delay 1, 1, 1 + delay 1] ![0, delay 1, delay 1],
    Symp.mk ![0, delay 1, delay 1] ![1 + delay 1, 1 + delay 1, 1]]

/-- The logical `X̄₁ = X Y Z`. -/
def logX : Symp (Fin 3) F2[ℤ] := Symp.mk ![1, 1, 0] ![0, 1, 1]

/-- The logical `Z̄₁ = Z X Y`. -/
def logZ : Symp (Fin 3) F2[ℤ] := Symp.mk ![0, 1, 1] ![1, 0, 1]

theorem polyForm_gen (i j : Fin 2) : polyForm (gen i) (gen j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [gen, polyForm, dotBar, Fin.sum_univ_three, ← delay_add, mul_add, add_mul,
      add_add_self_left, add_comm, add_left_comm]

/-- The code of Table 9.3. -/
def code : QConvCode (Fin 3) (Fin 2) := ⟨gen, polyForm_gen⟩

theorem polyForm_logX_gen (j : Fin 2) : polyForm logX (gen j) = 0 := by
  fin_cases j <;>
    simp [gen, logX, polyForm, dotBar, Fin.sum_univ_three, mul_add,
      add_comm, add_left_comm]

theorem polyForm_logZ_gen (j : Fin 2) : polyForm logZ (gen j) = 0 := by
  fin_cases j <;>
    simp [gen, logZ, polyForm, dotBar, Fin.sum_univ_three, mul_add,
      add_comm, add_left_comm]

theorem polyForm_logX_logZ : polyForm logX logZ = 1 := by
  simp [logX, logZ, polyForm, dotBar, Fin.sum_univ_three, add_comm]

theorem polyForm_logX_logX : polyForm logX logX = 0 := by
  simp [logX, polyForm, dotBar, Fin.sum_univ_three, add_comm]

theorem polyForm_logZ_logZ : polyForm logZ logZ = 0 := by
  simp [logZ, polyForm, dotBar, Fin.sum_univ_three]

/-- A left inverse: on the `X` part of qubit 3 and the `Z` part of qubit 2 the generators form
the matrix `[[1 + D, D], [D, 1 + D]]`, which is its own inverse since `(1 + D)² + D² = 1`. -/
theorem hasLeftInverse : HasLeftInverse code.gen := by
  refine ⟨![Symp.mk ![0, 0, 1 + delay 1] ![0, delay 1, 0],
    Symp.mk ![0, 0, delay 1] ![0, 1 + delay 1, 0]], fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [code, gen, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, Symp.mk, ← delay_add,
      mul_add, add_mul, add_add_self_left, add_assoc, add_comm, add_left_comm]

theorem numLogical_tailBiting (N : ℕ) [NeZero N] :
    (code.tailBiting hasLeftInverse N).numLogical = N := by
  rw [QConvCode.numLogical_tailBiting]
  simp

/-- The rate of the code of Table 9.3 is `1/3`. -/
theorem rate_code : code.rate = 1 / 3 := by
  norm_num [QConvCode.rate]

theorem isLogical_logX : code.IsLogical logX := polyForm_logX_gen

theorem isLogical_logZ : code.IsLogical logZ := polyForm_logZ_gen

/-- On the periodic chain of `N` blocks, the shifted logical operators `X̄_g`, `Z̄_h` form `N`
conjugate pairs: `X̄_g` and `Z̄_h` anticommute exactly when `g = h`, while the `X̄`'s commute
with each other and so do the `Z̄`'s. -/
theorem commute_logX_logZ_iff (N : ℕ) [NeZero N] (g h : ZMod N) :
    Commute (tbPauli N logX g) (tbPauli N logZ h) ↔ g ≠ h :=
  commute_tbPauli_iff_ne_of_polyForm_eq_one polyForm_logX_logZ g h

theorem commute_logX_logX (N : ℕ) [NeZero N] (g h : ZMod N) :
    Commute (tbPauli N logX g) (tbPauli N logX h) := by
  rw [commute_tbPauli_iff, polyForm_logX_logX, map_zero]
  rfl

theorem commute_logZ_logZ (N : ℕ) [NeZero N] (g h : ZMod N) :
    Commute (tbPauli N logZ g) (tbPauli N logZ h) := by
  rw [commute_tbPauli_iff, polyForm_logZ_logZ, map_zero]
  rfl

end Table93

end Convolutional

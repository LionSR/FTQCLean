/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordPolylog
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The threshold for independent non-stochastic noise on the quantum Clifford tower

Gottesman's independent error model (Section 15.8.2) attaches to every location `L` a quantum
operation `ℰ_L` of its own, close to the ideal operation (eq. (15.31)), and states that the
threshold theorem holds for every such model: each operation is purified with its own
environment (eq. (15.33)), and the purified circuit is expanded in fault paths
(eqs. (15.34)-(15.38)). This file carries out this reduction for the quantum Clifford circuits of
`FTQCLean.FT.Tower.PhaseCircuit` and their concatenated Steane tower, on top of the coherent
threshold theorem `QCoh.exists_level_statDist_le_clifford`.

## The model

* `QCoh.ChanNoise`: every location `l` is an instrument with Kraus operators `M l k b` on the
  qubits of the location (`k` the Kraus label, `b` the recorded bit), trace preserving, and within
  `q` of the ideal instrument in the Kraus form of eq. (15.33): for amplitudes `c l k` with
  `∑_k |c l k|² = 1`, `∑_{k, b} (M l k b - c l k K_b)ᴴ (M l k b - c l k K_b) ≤ q²`. Measurement
  and preparation locations are included (a wrong record is part of the instrument).
* `QCoh.ChanNoise.law`: the outcome distribution of the circuit with this noise, by the Born rule
  over Kraus labels and records; `QCoh.ChanNoise.law_ideal`: for the ideal noise it is the Born
  law `STower.Circuit.bornLaw` of the circuit.

## The purification

* `QCoh.Bath K`: the Hilbert space `ℓ²` of the finite words of Kraus labels, with the isometries
  `QCoh.bathS k` (prepend `k`) of pairwise orthogonal ranges (`QCoh.inner_bathS`).
* `QCoh.ChanNoise.toQNoise`: every location writes its Kraus label into the bath; its ideal part
  is the ideal location with the bath operator `∑_k c l k S_k`. This is coherent noise
  (`QCoh.QNoise`) of amplitude `q`, isometric (`toQNoise_isIsometric`) and with outcome-independent
  ideal bath dynamics (`toQNoise_bathIndep`).
* `QCoh.ChanNoise.outDistQ_toQNoise`: tracing out the bath gives back the outcome law of the
  independent noise, since the bath states of distinct label sequences are orthogonal.

## Main statements

* `QCoh.exists_level_statDist_chan_le` (**Theorem 15.5 for independent noise**): for a Clifford
  circuit acting on prepared qubits and every amplitude `q₀ < 1 / 10484640`, the outcome
  distribution of a high enough level of the tower is within `ε` of the ideal one.
* `QCoh.exists_level_polylog_statDist_chan`: the same with the polylogarithmic size bound.
* `QCoh.ampDamp`, `QCoh.exists_level_statDist_ampDamp_le` (the book's example): amplitude damping
  of strength `γ` after every location is independent noise of amplitude
  `√(2 - 2 √(1 - γ)) ≤ √(2 γ)`, below threshold when `2 γ < (1 / 10484640) ^ 2`.

The closeness of a location is given in the amplitude form of eq. (15.33);
`StinespringContinuity.exists_kraus_close` derives it from the diamond-norm bound (15.31) at a
unitary location of dimension `d`, with the amplitude `√(d ε)`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2, eqs. (15.31)-(15.38), Theorem 15.5.
-/

open Matrix Finset
open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace QCoh

open CSSTower HTower STower CoherentTower

/-! ### The bath: a Hilbert space with isometries of orthogonal ranges -/

section Bath

/-- **The bath** of independent noise with Kraus labels in `K`: the Hilbert space `ℓ²(K*)` of
the finite words of labels, the record of the Kraus labels of the locations so far. -/
abbrev Bath (K : Type) : Type := lp (fun _ : List K => ℂ) 2

/-- The bath is not trivial: it contains the empty word. -/
instance (K : Type) : Nontrivial (Bath K) := by
  classical
  exact ⟨⟨lp.single 2 [] 1, 0, fun h => by
    have := congrArg (fun f : Bath K => f []) h
    simp at this⟩⟩

variable {K : Type} [DecidableEq K]

/-- Prepending the label `k` to the words: `(consFun k f) (k w) = f w`, zero elsewhere. -/
def consFun (k : K) (f : List K → ℂ) : List K → ℂ
  | [] => 0
  | k' :: w => if k' = k then f w else 0

/-- Prepending `k` and reading the word `k w` gives back the value at `w`. -/
theorem consFun_cons (k : K) (f : List K → ℂ) (w : List K) : consFun k f (k :: w) = f w := by
  simp [consFun]

/-- Prepending `k` gives zero on the words that do not start with `k`. -/
theorem consFun_eq_zero (k : K) (f : List K → ℂ) {w : List K}
    (hw : w ∉ Set.range (List.cons k)) :
    consFun k f w = 0 := by
  cases w with
  | nil => rfl
  | cons k' w =>
    have : k' ≠ k := fun h => hw ⟨w, by rw [h]⟩
    simp [consFun, this]

/-- Prepending a label keeps a square-summable family square summable. -/
theorem memℓp_consFun (k : K) (f : Bath K) : Memℓp (consFun k f) 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  have h := (memℓp_gen_iff hp).mp f.property
  refine ((List.cons_injective (a := k)).summable_iff fun w hw => ?_).mp ?_
  · rw [consFun_eq_zero k f hw]; simp
  · convert h using 1
    funext w
    simp [consFun_cons]

/-- The isometry `|w⟩ ↦ |k w⟩` of the bath. -/
noncomputable def consL (k : K) : Bath K →ₗ[ℂ] Bath K where
  toFun f := ⟨consFun k f, memℓp_consFun k f⟩
  map_add' f g := by
    ext w
    change consFun k (⇑(f + g)) w = consFun k f w + consFun k g w
    rw [lp.coeFn_add]
    cases w with
    | nil => simp [consFun]
    | cons k' w => by_cases h : k' = k <;> simp [consFun, h]
  map_smul' c f := by
    ext w
    change consFun k (⇑(c • f)) w = c • consFun k f w
    rw [lp.coeFn_smul]
    cases w with
    | nil => simp [consFun]
    | cons k' w => by_cases h : k' = k <;> simp [consFun, h]

/-- The values of the prepending map. -/
theorem consL_apply (k : K) (f : Bath K) (w : List K) : consL k f w = consFun k f w := rfl

/-- Prepending a label preserves inner products, and prepending distinct labels gives
orthogonal vectors. -/
theorem inner_consL (k k' : K) (f g : Bath K) :
    ⟪consL k f, consL k' g⟫_ℂ = if k = k' then ⟪f, g⟫_ℂ else 0 := by
  rw [lp.inner_eq_tsum]
  split_ifs with h
  · subst h
    rw [lp.inner_eq_tsum, ← (List.cons_injective (a := k)).tsum_eq]
    · simp [consL_apply, consFun_cons]
    · intro w hw
      by_contra hr
      exact hw (by dsimp only; rw [consL_apply, consFun_eq_zero k f hr, inner_zero_left])
  · convert tsum_zero with w
    cases w with
    | nil => simp [consL_apply, consFun]
    | cons a w =>
      by_cases ha : a = k
      · subst ha; simp [consL_apply, consFun, h]
      · simp [consL_apply, consFun, ha]

/-- The isometries `S k` of the bath, with pairwise orthogonal ranges. -/
noncomputable def bathS (k : K) : Bath K →ₗᵢ[ℂ] Bath K :=
  (consL k).isometryOfInner fun f g => by simp [inner_consL]

/-- **The isometries of the bath have pairwise orthogonal ranges.** -/
theorem inner_bathS (k k' : K) (f g : Bath K) :
    ⟪bathS k f, bathS k' g⟫_ℂ = if k = k' then ⟪f, g⟫_ℂ else 0 :=
  inner_consL k k' f g

end Bath

/-! ### Gram identities -/

section Gram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The inner product of two combinations of the same vectors. -/
theorem inner_sum_smul_sum_smul {n : Type} [Fintype n] (a a' : n → ℂ) (v : n → H) :
    ⟪∑ y, a y • v y, ∑ y', a' y' • v y'⟫_ℂ =
      ∑ y, ∑ y', star (a y) * a' y' * ⟪v y, v y'⟫_ℂ := by
  rw [sum_inner]
  refine sum_congr rfl fun y _ => ?_
  rw [inner_smul_left, inner_sum, mul_sum]
  refine sum_congr rfl fun y' _ => ?_
  rw [inner_smul_right, ← mul_assoc]
  rfl

/-- **The Gram identity of a Kraus family on vectors of a Hilbert space**: if
`∑_j X_jᴴ X_j = c`, then `∑_j ∑_x ‖∑_y (X_j)_{xy} v_y‖² = c ∑_y ‖v_y‖²`. -/
theorem sum_norm_sq_sum_smul_eq {J n : Type} [Fintype J] [Fintype n] [DecidableEq n]
    {X : J → Matrix n n ℂ} {c : ℝ} (hX : ∑ j, (X j)ᴴ * X j = (c : ℂ) • 1) (v : n → H) :
    ∑ j, ∑ x, ‖∑ y, X j x y • v y‖ ^ 2 = c * ∑ y, ‖v y‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have e : ∀ w : H, ((‖w‖ : ℂ)) ^ 2 = ⟪w, w⟫_ℂ := fun w =>
    (inner_self_eq_norm_sq_to_K w).symm
  simp only [e, inner_sum_smul_sum_smul]
  have hent : ∀ y y', ∑ j, ∑ x, star (X j x y) * X j x y' = if y = y' then (c : ℂ) else 0 := by
    intro y y'
    have := congrFun (congrFun hX y) y'
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    exact this
  have hswap : ∀ f : J → n → n → n → ℂ,
      ∑ j, ∑ x, ∑ y, ∑ y', f j x y y' = ∑ y, ∑ y', ∑ j, ∑ x, f j x y y' := by
    intro f
    have h1 : ∀ j, ∑ x, ∑ y, ∑ y', f j x y y' = ∑ y, ∑ y', ∑ x, f j x y y' := fun j => by
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_comm
    simp only [h1]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_comm
  rw [hswap]
  simp only [← sum_mul, hent, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_sum]

/-- **The Gram inequality of a sub-normalized Kraus family**: if `c - ∑_j X_jᴴ X_j` is positive
semidefinite, then `∑_j ∑_x ‖∑_y (X_j)_{xy} v_y‖² ≤ c ∑_y ‖v_y‖²`. -/
theorem sum_norm_sq_sum_smul_le {J n : Type} [Fintype J] [Fintype n] [DecidableEq n]
    {X : J → Matrix n n ℂ} {c : ℝ} (hX : ((c : ℂ) • 1 - ∑ j, (X j)ᴴ * X j).PosSemidef)
    (v : n → H) :
    ∑ j, ∑ x, ‖∑ y, X j x y • v y‖ ^ 2 ≤ c * ∑ y, ‖v y‖ ^ 2 := by
  obtain ⟨R, hR⟩ : ∃ R : Matrix n n ℂ, (c : ℂ) • 1 - ∑ j, (X j)ᴴ * X j = Rᴴ * R := by
    refine ⟨CFC.sqrt ((c : ℂ) • 1 - ∑ j, (X j)ᴴ * X j), ?_⟩
    have hs := (CFC.sqrt_nonneg ((c : ℂ) • 1 - ∑ j, (X j)ᴴ * X j)).posSemidef.isHermitian.eq
    rw [hs, CFC.sqrt_mul_sqrt_self _ hX.nonneg]
  have h := sum_norm_sq_sum_smul_eq (X := fun o : Option J => o.elim R X) (c := c) (by
    rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [← hR]
    abel) v
  rw [Fintype.sum_option] at h
  have h0 : 0 ≤ ∑ x, ‖∑ y, R x y • v y‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  simp only [Option.elim] at h
  linarith

/-- The squared norm of a sum of images under isometries with pairwise orthogonal ranges. -/
theorem norm_sq_sum_isometry {J : Type} [Fintype J] (S : J → H →ₗᵢ[ℂ] H)
    (horth : ∀ j j', j ≠ j' → ∀ u u', ⟪S j u, S j' u'⟫_ℂ = 0) (w : J → H) :
    ‖∑ j, S j (w j)‖ ^ 2 = ∑ j, ‖w j‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have e : ∀ w : H, ((‖w‖ : ℂ)) ^ 2 = ⟪w, w⟫_ℂ := fun w =>
    (inner_self_eq_norm_sq_to_K w).symm
  simp only [e]
  rw [sum_inner]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_sum, sum_eq_single j (fun j' _ hj' => horth j j' (Ne.symm hj') _ _)
    (fun h => absurd (mem_univ j) h), LinearIsometry.inner_map_map]

end Gram

section Slot

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {J : Type} [Fintype J]

/-- A location whose Kraus operators carry a label `j`, the label being recorded in the bath by
the isometry `S j`: `∑_j slotOp l (X j) (S j)`. -/
noncomputable def slotSum (l : L) (X : J → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (S : J → H →ₗᵢ[ℂ] H) : CoherentTower.Op (Cfg L Q) H :=
  ∑ j, slotOp l (X j) fun _ => (S j).toContinuousLinearMap

/-- The components of a labelled location. -/
theorem slotSum_apply (l : L) (X : J → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (S : J → H →ₗᵢ[ℂ] H) (Ψ : StateSp (Cfg L Q) H) (p : Cfg L Q) :
    slotSum l X S Ψ p =
      ∑ j, S j (∑ y, X j (p.1 l) p.2 y • Ψ (Function.update p.1 l false, y)) := by
  rw [slotSum, _root_.sum_apply, sum_apply']
  refine sum_congr rfl fun j _ => ?_
  rw [slotOp_apply, map_sum]
  simp only [map_smul, LinearIsometry.coe_toContinuousLinearMap]

/-- Regrouping a triple sum over bits, configurations and labels by label-bit pairs. -/
theorem sum_bool_sum_sum_comm {n : Type} [Fintype n] (f : J → Bool → n → ℝ) :
    ∑ b : Bool, ∑ x : n, ∑ j : J, f j b x = ∑ p : J × Bool, ∑ x : n, f p.1 p.2 x := by
  rw [Fintype.sum_prod_type]
  calc ∑ b : Bool, ∑ x : n, ∑ j : J, f j b x = ∑ b : Bool, ∑ j : J, ∑ x : n, f j b x :=
        sum_congr rfl fun b _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The squared norm of a labelled location, register by register. -/
theorem norm_sq_slotSum (l : L) (X : J → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (S : J → H →ₗᵢ[ℂ] H) (horth : ∀ j j', j ≠ j' → ∀ u u', ⟪S j u, S j' u'⟫_ℂ = 0)
    (Ψ : StateSp (Cfg L Q) H) :
    ‖slotSum l X S Ψ‖ ^ 2 = ∑ s, if s l = false then
      ∑ p : J × Bool, ∑ x, ‖∑ y, X p.1 p.2 x y • Ψ (s, y)‖ ^ 2 else 0 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, sum_update_split l]
  refine sum_congr rfl fun s _ => ?_
  split_ifs with hs
  · have e : ∀ b, Function.update (Function.update s l b) l false = s := fun b => by
      rw [Function.update_idem, ← hs, Function.update_eq_self]
    simp only [slotSum_apply, Function.update_self, e, norm_sq_sum_isometry S horth]
    exact sum_bool_sum_sum_comm _
  · rfl

/-- **A sub-normalized labelled location has norm at most `√c`**: if
`c - ∑_{j, b} X_{j b}ᴴ X_{j b}` is positive semidefinite. -/
theorem norm_slotSum_le (l : L) {X : J → Bool → Matrix (Q → F2) (Q → F2) ℂ}
    {S : J → H →ₗᵢ[ℂ] H} (horth : ∀ j j', j ≠ j' → ∀ u u', ⟪S j u, S j' u'⟫_ℂ = 0) {c : ℝ}
    (hc : 0 ≤ c) (hX : ((c : ℂ) • 1 - ∑ j, ∑ b, (X j b)ᴴ * X j b).PosSemidef) :
    ‖slotSum l X S‖ ≤ Real.sqrt c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c) fun Ψ => ?_
  have hX' : ((c : ℂ) • 1 - ∑ p : J × Bool, (X p.1 p.2)ᴴ * X p.1 p.2).PosSemidef := by
    rwa [Fintype.sum_prod_type]
  have hsq : ‖slotSum l X S Ψ‖ ^ 2 ≤ c * ‖Ψ‖ ^ 2 := by
    rw [norm_sq_slotSum l X S horth, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun s _ => ?_
    split_ifs
    · exact sum_norm_sq_sum_smul_le hX' _
    · exact mul_nonneg hc (sum_nonneg fun _ _ => by positivity)
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

/-- **A normalized labelled location is isometric on the states whose cell is clear.** -/
theorem norm_slotSum_eq (l : L) {X : J → Bool → Matrix (Q → F2) (Q → F2) ℂ}
    {S : J → H →ₗᵢ[ℂ] H} (horth : ∀ j j', j ≠ j' → ∀ u u', ⟪S j u, S j' u'⟫_ℂ = 0)
    (hX : ∑ j, ∑ b, (X j b)ᴴ * X j b = 1) {Ψ : StateSp (Cfg L Q) H}
    (hΨ : ∀ p : Cfg L Q, p.1 l = true → Ψ p = 0) :
    ‖slotSum l X S Ψ‖ = ‖Ψ‖ := by
  have hX' : ∑ p : J × Bool, (X p.1 p.2)ᴴ * X p.1 p.2 = ((1 : ℝ) : ℂ) • 1 := by
    rw [Fintype.sum_prod_type, hX, Complex.ofReal_one, one_smul]
  have hsq : ‖slotSum l X S Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
    rw [norm_sq_slotSum l X S horth, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
      sum_update_split l (fun s => ∑ y, ‖Ψ (s, y)‖ ^ 2)]
    refine sum_congr rfl fun s _ => ?_
    split_ifs with hs
    · rw [sum_norm_sq_sum_smul_eq hX', one_mul, Fintype.sum_bool]
      have h0 : ∑ y, ‖Ψ (Function.update s l true, y)‖ ^ 2 = 0 :=
        sum_eq_zero fun y _ => by
          rw [hΨ _ (Function.update_self _ _ _), norm_zero]
          norm_num
      rw [h0, zero_add, ← hs, Function.update_eq_self]
    · rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

end Slot

/-! ### The expansion of the evolution in Kraus labels -/

section Expansion

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type}

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
/-- A function of the records of the locations of `P` does not see the cell of a label outside
`P`. -/
theorem map_update_of_notMem {α : Type*} (f : L × Op Q → Bool → α) {P : List (L × Op Q)}
    {l : L} (hl : l ∉ P.map Prod.fst) (s : L → Bool) (b : Bool) :
    P.map (fun x => f x (Function.update s l b x.1)) = P.map fun x => f x (s x.1) :=
  List.map_congr_left fun x hx => by rw [Function.update_of_ne (ne_of_not_mem_fst hl hx)]

omit [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] in
/-- The time-ordered product of a program with one more location. -/
theorem prod_map_snoc {α : Type*} [Monoid α] (f : L × Op Q → α) (P : List (L × Op Q))
    (x : L × Op Q) : ((P ++ [x]).map f).reverse.prod = f x * (P.map f).reverse.prod := by
  simp

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
/-- A register is clear outside `P` and its last location exactly when, with the cell of that
location cleared, it is clear outside `P`. -/
theorem forall_notMem_snoc_iff {P : List (L × Op Q)} {x : L × Op Q} (s : L → Bool) :
    (∀ l, l ∉ (P ++ [x]).map Prod.fst → s l = false) ↔
      ∀ l, l ∉ P.map Prod.fst → Function.update s x.1 false l = false := by
  simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, not_or]
  constructor
  · intro h l hl
    by_cases hlx : l = x.1
    · rw [hlx, Function.update_self]
    · rw [Function.update_of_ne hlx]
      exact h l ⟨hl, hlx⟩
  · intro h l hl
    have := h l hl.1
    rwa [Function.update_of_ne hl.2] at this

omit [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] in
/-- The product of two operators is their composition. -/
theorem clm_mul_apply (f g : H →L[ℂ] H) (v : H) : (f * g) v = f (g v) := rfl

/-- **The evolution with fixed Kraus labels**: along a program `P` of distinct locations, every
location `x` acting with the Kraus operators `M x.1 (κ x.1)` and the bath operator `E (κ x.1)`,
the initial state is sent to the vector whose component at a register clear outside `P` is
`(K_{κ, s} |0…0⟩)_y E_κ h₀`, `K_{κ, s}` the time-ordered product of the Kraus operators and
`E_κ` that of the bath operators. -/
theorem prod_slotOp_initVec_apply (M : L → K → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (E : K → H →L[ℂ] H) (κ : L → K) (h₀ : H) :
    ∀ P : List (L × Op Q), (P.map Prod.fst).Nodup → ∀ p : Cfg L Q,
      ((P.map fun x => slotOp x.1 (M x.1 (κ x.1)) fun _ => E (κ x.1)).reverse.prod
          (initVec L Q h₀)) p =
        if ∀ l, l ∉ P.map Prod.fst → p.1 l = false then
          ((P.map fun x => M x.1 (κ x.1) (p.1 x.1)).reverse.prod *ᵥ
              fun u => if u = 0 then 1 else 0) p.2 •
            (P.map fun x => E (κ x.1)).reverse.prod h₀
        else 0 := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro _ p
    simp only [List.map_nil, List.reverse_nil, List.prod_nil, List.not_mem_nil,
      not_false_eq_true, forall_const, one_mulVec, one_apply_eq_self]
    rw [initVec, vec_apply]
    have e : (p.1 = 0) ↔ ∀ l, p.1 l = false := funext_iff
    by_cases h : p.1 = 0
    · rw [ite_eq_left h, ite_eq_left (e.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.mpr h'))]
  | append_singleton P x ih =>
    intro hnd p
    have hnd' : (P.map Prod.fst).Nodup := by
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).1
    have hx : x.1 ∉ P.map Prod.fst := by
      rw [List.map_append] at hnd
      intro h
      exact (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_singleton_self _) rfl
    rw [prod_map_snoc, clm_mul_apply, slotOp_apply]
    simp only [ih hnd', map_update_of_notMem (fun x b => M x.1 (κ x.1) b) hx]
    have hiff := forall_notMem_snoc_iff (P := P) (x := x) p.1
    split_ifs with h1 h2 h2
    · rw [prod_map_snoc, prod_map_snoc, clm_mul_apply, ← mulVec_mulVec]
      simp only [map_smul, smul_smul, ← sum_smul]
      rfl
    · exact absurd (hiff.mpr h1) h2
    · exact absurd (hiff.mp h2) h1
    · simp

omit [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] in
/-- **The bath vectors of distinct label sequences are orthogonal**: if the bath operators are
isometries with pairwise orthogonal ranges, the bath vectors `E_κ h` and `E_κ' h` along `P` are
orthogonal unless `κ` and `κ'` agree on `P`. -/
theorem inner_prod_bath [DecidableEq K] (E : K → H →L[ℂ] H)
    (hE : ∀ k k' u u', ⟪E k u, E k' u'⟫_ℂ = if k = k' then ⟪u, u'⟫_ℂ else 0) (κ κ' : L → K)
    (h : H) : ∀ P : List (L × Op Q),
      ⟪(P.map fun x => E (κ x.1)).reverse.prod h, (P.map fun x => E (κ' x.1)).reverse.prod h⟫_ℂ =
        if ∀ x ∈ P, κ x.1 = κ' x.1 then ⟪h, h⟫_ℂ else 0 := by
  intro P
  induction P using List.reverseRecOn with
  | nil => simp
  | append_singleton P x ih =>
    rw [prod_map_snoc, prod_map_snoc, clm_mul_apply, clm_mul_apply, hE, ih]
    have hiff : (∀ y ∈ P ++ [x], κ y.1 = κ' y.1) ↔ (∀ y ∈ P, κ y.1 = κ' y.1) ∧ κ x.1 = κ' x.1 :=
      by simp only [List.forall_mem_append, List.forall_mem_singleton]
    by_cases hx : κ x.1 = κ' x.1
    · by_cases hP : ∀ y ∈ P, κ y.1 = κ' y.1
      · rw [ite_eq_left hx, ite_eq_left hP, ite_eq_left (hiff.mpr ⟨hP, hx⟩)]
      · rw [ite_eq_left hx, ite_eq_right hP, ite_eq_right fun h => hP (hiff.mp h).1]
    · rw [ite_eq_right hx, ite_eq_right fun h => hx (hiff.mp h).2]

/-- The squared norm of a combination of orthonormal vectors. -/
theorem norm_sq_sum_smul_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℂ)
    (v : ι → H) (hv : ∀ i j, ⟪v i, v j⟫_ℂ = if i = j then 1 else 0) :
    ‖∑ i, a i • v i‖ ^ 2 = ∑ i, Complex.normSq (a i) := by
  apply Complex.ofReal_injective
  push_cast
  have e : ∀ w : H, ((‖w‖ : ℂ)) ^ 2 = ⟪w, w⟫_ℂ := fun w =>
    (inner_self_eq_norm_sq_to_K w).symm
  rw [e, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  simp only [inner_sum, inner_smul_left, inner_smul_right, hv, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, ite_true, Complex.normSq_eq_conj_mul_self]
  ring

end Expansion

/-! ### Labelled locations with a common ideal part -/

section SlotSub

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {J : Type} [Fintype J]

/-- **The faulty part of a labelled location**: subtracting the ideal location with the bath
operator `∑_j c_j S_j` leaves the labelled location of the Kraus operators `X_{j b} - c_j K_b`. -/
theorem slotSum_sub_slotOp (l : L) (X : J → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (Kb : Bool → Matrix (Q → F2) (Q → F2) ℂ) (c : J → ℂ) (S : J → H →ₗᵢ[ℂ] H) :
    slotSum l X S - slotOp l Kb (fun _ => ∑ j, c j • (S j).toContinuousLinearMap) =
      slotSum l (fun j b => X j b - c j • Kb b) S := by
  ext Ψ p
  rw [_root_.sub_apply, PiLp.sub_apply, slotSum_apply, slotSum_apply, slotOp_apply]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_smul, sum_sub_distrib,
    map_sub, _root_.sum_apply, _root_.smul_apply,
    LinearIsometry.coe_toContinuousLinearMap, smul_sum, map_sum, map_smul, mul_smul]
  rw [sum_comm (s := univ) (t := univ) (f := fun y j => Kb (p.1 l) p.2 y • c j • _)]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
  rw [smul_comm]

end SlotSub

/-! ### Independent channel noise -/

section Model

variable {Out : Type}

/-- **Independent noise on a Clifford circuit** (Gottesman §15.8.2, eqs. (15.31)-(15.33)): every
location `l` performs a quantum operation of its own, an instrument with the Kraus operators
`M l k b` on the qubits of the location (`k` a Kraus label, `b` the recorded bit), close to the
ideal instrument `idealK`: there are amplitudes `c l k` with `∑_k |c l k|² = 1` such that
`∑_{k, b} (M l k b - c l k K_b)ᴴ (M l k b - c l k K_b) ≤ q²`. This is eq. (15.33) in Kraus form:
the columns of the Stinespring isometry `V_L = ∑_k M_k ⊗ |k⟩` and of the purification
`U_L ⊗ |c⟩` of the ideal location are within `q` in operator norm.

**Restriction:** the closeness is given in this amplitude form, not as the diamond-norm bound
(15.31); `StinespringContinuity.exists_kraus_close` derives it from (15.31) at a unitary
location of dimension `d`, with `q = √(d ε)`. -/
structure ChanNoise (D : STower.Circuit Out) (K : Type) [Fintype K] (q : ℝ) where
  /-- The Kraus operators of every location, with their label and recorded bit. -/
  M : D.L → K → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ
  /-- The amplitudes of the purification of the ideal location in the environment. -/
  c : D.L → K → ℂ
  /-- Every location acts on its own qubits only. -/
  isLocal : ∀ x ∈ D.prog, ∀ k b, IsLocalMat (opSupp x.2) (M x.1 k b)
  /-- Every location is trace preserving. -/
  sum_conj : ∀ l, ∑ k, ∑ b, (M l k b)ᴴ * M l k b = 1
  /-- The environment state of the ideal location is normalized. -/
  norm_c : ∀ l, ∑ k, ‖c l k‖ ^ 2 = 1
  /-- Every location is within `q` of the ideal one (eq. (15.33) in Kraus form). -/
  close : ∀ x ∈ D.prog, (((q ^ 2 : ℝ) : ℂ) • (1 : Matrix (D.Q → F2) (D.Q → F2) ℂ) -
    ∑ k, ∑ b, (M x.1 k b - c x.1 k • idealK D x b)ᴴ *
      (M x.1 k b - c x.1 k • idealK D x b)).PosSemidef

namespace ChanNoise

variable {D : STower.Circuit Out} {K : Type} [Fintype K] {q : ℝ}

/-- The Kraus operator of a run of the noisy circuit with the Kraus labels `κ` and the records
`s`: the time-ordered product of the Kraus operators of the locations. -/
noncomputable def kraus (N : ChanNoise D K q) (κ : D.L → K) (s : D.L → Bool) :
    Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  (D.prog.map fun x => N.M x.1 (κ x.1) (s x.1)).reverse.prod

/-- **The outcome distribution of the circuit with independent noise** (the Born rule): the
probability of the outcome `o` is the total weight `‖K_{κ, s} |0…0⟩‖²` of the runs whose record
`s` is read out as `o`, summed over the Kraus labels `κ`. -/
noncomputable def law [DecidableEq Out] (N : ChanNoise D K q) (o : Out) : ℝ :=
  ∑ κ : D.L → K, ∑ s with D.readout (regRec D.prog s) = o, ∑ y,
    Complex.normSq ((N.kraus κ s *ᵥ fun u => if u = 0 then 1 else 0) y)

/-- The ideal circuit as independent noise: every location performs its ideal instrument, with a
single Kraus label. -/
noncomputable def ideal (D : STower.Circuit Out) : ChanNoise D Unit 0 where
  M l _ b := idealK D (l, opOf D l) b
  c _ _ := 1
  isLocal x hx _ b := by
    rw [opOf_eq' D hx]
    exact isLocalMat_skraus _ _ _ _ _ _
  sum_conj l := by
    have h := sum_idealK_conj D (l, opOf D l)
    rw [Complex.ofReal_one, one_smul] at h
    rw [Fintype.sum_unique]
    exact h
  norm_c _ := by simp
  close x hx := by
    simp only [opOf_eq D hx, one_smul, sub_self, conjTranspose_zero, Matrix.zero_mul,
      sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Complex.ofReal_zero, zero_smul]
    exact PosSemidef.zero

/-- A left fold multiplying on the left is the reversed product. -/
theorem foldl_mul_eq {α β : Type*} [Monoid α] (f : β → α) (P : List β) (A : α) :
    P.foldl (fun M x => f x * M) A = (P.map f).reverse.prod * A := by
  induction P generalizing A with
  | nil => simp
  | cons x P ih => simp [ih, List.prod_append, mul_assoc]

/-- The Kraus operators of the ideal noise are those of the circuit without faults. -/
theorem kraus_ideal (D : STower.Circuit Out) (κ : D.L → Unit) (s : D.L → Bool) :
    (ideal D).kraus κ s = D.krausOf 0 s := by
  rw [kraus, STower.Circuit.krausOf, skprod, foldl_mul_eq, mul_one]
  congr 2
  refine List.map_congr_left fun x hx => ?_
  change idealK D (x.1, opOf D x.1) (s x.1) = _
  rw [opOf_eq D hx]
  rfl

/-- The record read from the register is the record of the branch without faults. -/
theorem regRec_eq_qrecord (D : STower.Circuit Out) (s : D.L → Bool) :
    regRec D.prog s = D.qrecord 0 s :=
  foldl_congr_mem (fun x _ _ => by
    rw [Pi.zero_apply, flipOf_zero, bool_add_false]) 0

/-- A matrix applied to the first basis vector gives its first column. -/
theorem mulVec_vac_apply {n : Type} [Fintype n] [DecidableEq n] [Zero n]
    (A : Matrix n n ℂ) (y : n) : (A *ᵥ fun u => if u = 0 then 1 else 0) y = A y 0 := by
  simp [mulVec, dotProduct]

/-- **The outcome distribution of the ideal noise is the Born law of the circuit.** -/
theorem law_ideal [DecidableEq Out] (D : STower.Circuit Out) :
    (ideal D).law = D.bornLaw 0 := by
  funext o
  rw [law, Fintype.sum_unique, STower.Circuit.bornLaw]
  have h1 : ∀ r, (if D.readout r = o then D.recDist 0 r else 0) =
      ∑ m, if D.qrecord 0 m = r then (if D.readout r = o then D.branchProb 0 m else 0) else 0 :=
    fun r => by
      rw [STower.Circuit.recDist]
      split_ifs with h
      · rfl
      · simp
  simp only [h1]
  conv_rhs => rw [sum_comm]
  rw [sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_univ _), regRec_eq_qrecord, STower.Circuit.branchProb]
  simp only [kraus_ideal, mulVec_vac_apply]

/-- Distinct labels give orthogonal bath vectors. -/
theorem bathS_orth {K : Type} [DecidableEq K] (k k' : K) (hk : k ≠ k') (u u' : Bath K) :
    ⟪bathS k u, bathS k' u'⟫_ℂ = 0 := by
  rw [inner_bathS, ite_eq_right hk]

/-- Every label is the label of a location of the program. -/
theorem exists_mem_prog (D : STower.Circuit Out) (l : D.L) : ∃ x ∈ D.prog, x.1 = l := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete l)
  exact ⟨x, hx, rfl⟩

variable [DecidableEq K]

/-- **The purification of independent noise** (eq. (15.33)): the location `l` acts on register,
qubits and the bath `Bath K` by `V_l = ∑_k slotOp l (M l k) (S k)`, writing its Kraus label into
the bath with the isometry `S k`; its ideal part is the ideal location with the bath operator
`∑_k c l k S k`, the purification of the ideal location. This is coherent noise of amplitude
`q`. -/
noncomputable def toQNoise (N : ChanNoise D K q) (hq : 0 ≤ q) : QNoise D (Bath K) q where
  V l := slotSum l (N.M l) bathS
  G l := slotOp l (idealK D (l, opOf D l))
    fun _ => ∑ k, N.c l k • (bathS k).toContinuousLinearMap
  norm_V_le l := by
    have h := norm_slotSum_le l bathS_orth (c := 1) zero_le_one (by
      rw [N.sum_conj l, Complex.ofReal_one, one_smul, sub_self]
      exact PosSemidef.zero)
    rwa [Real.sqrt_one] at h
  ideal x hx := ⟨_, by rw [opOf_eq D hx]⟩
  local_fault x hx := by
    let e := (Fintype.equivFin K).symm
    refine ⟨Fintype.card K, fun i b => N.M x.1 (e i) b - N.c x.1 (e i) • idealK D x b,
      fun i _ => (bathS (e i)).toContinuousLinearMap, fun i b =>
        (N.isLocal x hx (e i) b).sub ((isLocalMat_skraus _ _ _ _ _ _).smul _), ?_⟩
    change slotSum x.1 (N.M x.1) bathS - slotOp x.1 (idealK D (x.1, opOf D x.1)) _ = _
    rw [slotSum_sub_slotOp, opOf_eq D hx, slotSum]
    exact (e.sum_comp fun k => slotOp x.1 _ fun _ => (bathS k).toContinuousLinearMap).symm
  norm_sub_le l := by
    obtain ⟨x, hx, rfl⟩ := exists_mem_prog D l
    rw [slotSum_sub_slotOp, opOf_eq D hx]
    have h := norm_slotSum_le x.1 bathS_orth (sq_nonneg q) (N.close x hx)
    rwa [Real.sqrt_sq hq] at h

/-- The ideal part of a purified location. -/
theorem toQNoise_G (N : ChanNoise D K q) (hq : 0 ≤ q) (l : D.L) :
    (N.toQNoise hq).G l = slotOp l (idealK D (l, opOf D l))
      fun _ => ∑ k, N.c l k • (bathS k).toContinuousLinearMap := rfl

/-- **The purified noise is isometric**: every location preserves the norm of the states whose
cell is clear. -/
theorem toQNoise_isIsometric (N : ChanNoise D K q) (hq : 0 ≤ q) :
    (N.toQNoise hq).IsIsometric :=
  fun l _ hΨ => norm_slotSum_eq l bathS_orth (N.sum_conj l) hΨ

/-- **The ideal parts of the purified noise act on the bath independently of the outcome.** -/
theorem toQNoise_bathIndep (N : ChanNoise D K q) (hq : 0 ≤ q) :
    (N.toQNoise hq).BathIndep := fun x hx =>
  ⟨∑ k, N.c x.1 k • (bathS k).toContinuousLinearMap, by rw [toQNoise_G, opOf_eq D hx]⟩

/-- The evolution of the purified noise, expanded in the Kraus labels of all locations. -/
theorem toQNoise_evolution (N : ChanNoise D K q) (hq : 0 ≤ q) :
    (N.toQNoise hq).evolution = ∑ κ : D.L → K,
      (D.prog.map fun x => slotOp x.1 (N.M x.1 (κ x.1))
        fun _ => (bathS (κ x.1)).toContinuousLinearMap).reverse.prod := by
  change evolS D _ (fun l => ∑ k, slotOp l (N.M l k) fun _ => (bathS k).toContinuousLinearMap) = _
  rw [MultilinearMap.map_sum]
  simp only [evolS_apply]

/-- **The final state of the purified noise**: its component at the configuration `p` is
`∑_κ (K_{κ, s} |0…0⟩)_y S_κ h₀`, `S_κ` the bath isometries along the run. -/
theorem toQNoise_evolution_apply (N : ChanNoise D K q) (hq : 0 ≤ q) (h₀ : Bath K)
    (p : Cfg D.L D.Q) :
    (N.toQNoise hq).evolution (initVec _ _ h₀) p = ∑ κ : D.L → K,
      (N.kraus κ p.1 *ᵥ fun u => if u = 0 then 1 else 0) p.2 •
        (D.prog.map fun x => (bathS (κ x.1)).toContinuousLinearMap).reverse.prod h₀ := by
  rw [toQNoise_evolution, _root_.sum_apply, sum_apply']
  refine sum_congr rfl fun κ _ => ?_
  rw [prod_slotOp_initVec_apply N.M (fun k => (bathS k).toContinuousLinearMap) κ h₀ D.prog
      D.nodup p,
    ite_eq_left (fun l hl => absurd (D.complete l) hl)]
  rfl

/-- **The outcome distribution of the purified noise is the outcome law of the independent
noise**: tracing out the bath, which has recorded the Kraus labels in orthogonal states, gives
the Born rule over Kraus labels and records. -/
theorem outDistQ_toQNoise [DecidableEq Out] (N : ChanNoise D K q) (hq : 0 ≤ q) {h₀ : Bath K}
    (hn : ‖h₀‖ = 1) :
    outDistQ (readQ D) ((N.toQNoise hq).evolution (initVec _ _ h₀)) = N.law := by
  have hE : ∀ (k k' : K) (u u' : Bath K), ⟪(bathS k).toContinuousLinearMap u,
      (bathS k').toContinuousLinearMap u'⟫_ℂ = if k = k' then ⟪u, u'⟫_ℂ else 0 :=
    fun k k' u u' => inner_bathS k k' u u'
  have hnorm : ∀ p, ‖(N.toQNoise hq).evolution (initVec _ _ h₀) p‖ ^ 2 =
      ∑ κ : D.L → K, Complex.normSq ((N.kraus κ p.1 *ᵥ fun u => if u = 0 then 1 else 0) p.2) := by
    intro p
    rw [toQNoise_evolution_apply]
    refine norm_sq_sum_smul_orthonormal _ _ fun κ κ' => ?_
    rw [inner_prod_bath _ hE κ κ' h₀ D.prog]
    have hiff : (∀ x ∈ D.prog, κ x.1 = κ' x.1) ↔ κ = κ' :=
      ⟨fun h => funext fun l => by
        obtain ⟨x, hx, rfl⟩ := exists_mem_prog D l
        exact h x hx, fun h _ _ => h ▸ rfl⟩
    by_cases h : κ = κ'
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, inner_self_eq_norm_sq_to_K, hn]
      simp
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  funext o
  rw [outDistQ, law]
  simp only [hnorm]
  rw [sum_comm]
  refine sum_congr rfl fun κ _ => ?_
  rw [sum_filter, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : D.readout (regRec D.prog s) = o
  · rw [ite_eq_left h]
    exact sum_congr rfl fun y _ => ite_eq_left h
  · rw [ite_eq_right h]
    exact sum_eq_zero fun y _ => ite_eq_right h

end ChanNoise

end Model

/-! ### The threshold -/

section Threshold

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- A normalized state of the bath. -/
noncomputable def bathVac (K : Type) [DecidableEq K] : Bath K := lp.single 2 [] 1

/-- The vacuum of the bath is normalized. -/
theorem norm_bathVac (K : Type) [DecidableEq K] : ‖bathVac K‖ = 1 := by
  rw [bathVac, lp.norm_single (by norm_num), norm_one]

/-- **Theorem 15.5 for independent noise** (Gottesman §15.8.2: "the threshold theorem holds for
all independent error models"), on the concatenated Steane tower of a Clifford circuit `C` whose
locations act on prepared qubits: for every amplitude `q₀ < 1 / 10484640` and every `ε > 0`, from
some level on, every independent noise whose locations are within `q₀` of the ideal ones (in the
Kraus form of eq. (15.33)) gives an outcome distribution within statistical distance `ε` of the
ideal one. -/
theorem exists_level_statDist_chan_le (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {K : Type} [Fintype K] {q₀ : ℝ}
    (hq₀ : 0 ≤ q₀) (hlt : q₀ < 1 / 10484640) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ N : ChanNoise (towerS C L) K q₀, statDist N.law (C.bornLaw 0) ≤ ε := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_level_statDist_le_clifford (H := Bath K) C hC hq₀ hlt hε
  refine ⟨L₀, fun L hL N => ?_⟩
  have h := hL₀ L hL (N.toQNoise hq₀) (N.toQNoise_isIsometric hq₀) (N.toQNoise_bathIndep hq₀)
    (bathVac K) (norm_bathVac K)
  rwa [N.outDistQ_toQNoise hq₀ (norm_bathVac K)] at h

/-- **Theorem 15.5 for independent noise, with its overhead**: for a Clifford circuit `C` of `T`
locations acting on prepared qubits, every amplitude `0 < q < 1 / 10484640` and every accuracy
`0 < δ ≤ 1`, there is a level `L` at which every independent noise of amplitude `q` gives an
outcome distribution within statistical distance `5 δ` of the ideal one, and the level-`L`
circuit has at most `450 x ^ (log₂ 450) T` locations,
`x = max 1 (log (e T / (c δ)) / log (1 / (c q)))`, `c = 10484640`. -/
theorem exists_level_polylog_statDist_chan (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {K : Type} [Fintype K] {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ N : ChanNoise (towerS C L) K q, statDist N.law (C.bornLaw 0) ≤ 5 * δ) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * q))) ^ Real.logb 2 450 * Fintype.card C.L := by
  classical
  obtain ⟨L, hL, hcard⟩ := exists_level_polylog_statDist_clifford (H := Bath K) C hC hq hq1 hδ hδ1
  refine ⟨L, fun N => ?_, hcard⟩
  have h := hL (N.toQNoise hq.le) (N.toQNoise_isIsometric hq.le) (N.toQNoise_bathIndep hq.le)
    (bathVac K) (norm_bathVac K)
  rwa [N.outDistQ_toQNoise hq.le (norm_bathVac K)] at h

end Threshold

/-! ### The book's example: amplitude damping -/

section Damping

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The Kraus operators of amplitude damping of strength `γ` on a qubit, written with the Pauli
matrices `X`, `Z` of the qubit: `N₀ = diag (1, √(1 - γ))`, `N₁ = √γ |0⟩⟨1|`. -/
noncomputable def dampOp (γ : ℝ) (X Z : Matrix (Q → F2) (Q → F2) ℂ) :
    Bool → Matrix (Q → F2) (Q → F2) ℂ
  | false => (((1 + Real.sqrt (1 - γ)) / 2 : ℝ) : ℂ) • 1 +
      (((1 - Real.sqrt (1 - γ)) / 2 : ℝ) : ℂ) • Z
  | true => ((Real.sqrt γ / 2 : ℝ) : ℂ) • (X * ((1 : ℂ) • 1 + (-1 : ℂ) • Z))

variable {X Z : Matrix (Q → F2) (Q → F2) ℂ}

omit [DecidableEq Q] in
/-- Scaling a combination of `1` and `Z`. -/
theorem pauli_smul (Z : Matrix (Q → F2) (Q → F2) ℂ) (r α β : ℂ) :
    r • (α • (1 : Matrix (Q → F2) (Q → F2) ℂ) + β • Z) = (r * α) • 1 + (r * β) • Z := by
  rw [smul_add, smul_smul, smul_smul]

omit [DecidableEq Q] in
/-- Adding two combinations of `1` and `Z`. -/
theorem pauli_add (Z : Matrix (Q → F2) (Q → F2) ℂ) (α β α' β' : ℂ) :
    (α • (1 : Matrix (Q → F2) (Q → F2) ℂ) + β • Z) + (α' • 1 + β' • Z) =
      (α + α') • 1 + (β + β') • Z := by
  rw [add_smul, add_smul]
  abel

omit [DecidableEq Q] in
/-- Two combinations of `1` and `Z` with equal coefficients are equal. -/
theorem pauli_congr (Z : Matrix (Q → F2) (Q → F2) ℂ) {α β α' β' : ℂ} (h1 : α = α')
    (h2 : β = β') : α • (1 : Matrix (Q → F2) (Q → F2) ℂ) + β • Z = α' • 1 + β' • Z := by
  rw [h1, h2]

omit [DecidableEq Q] in
/-- A combination of `1` and `Z` with coefficients `1` and `0` is `1`. -/
theorem pauli_eq_one (Z : Matrix (Q → F2) (Q → F2) ℂ) {α β : ℂ} (h1 : α = 1) (h2 : β = 0) :
    α • (1 : Matrix (Q → F2) (Q → F2) ℂ) + β • Z = 1 := by
  rw [h1, h2, one_smul, zero_smul, add_zero]

/-- `(a + b Z)ᴴ (a + b Z) = a² + b² + 2 a b Z` for real `a`, `b` and a Hermitian involution `Z`. -/
theorem conj_mul_pauli_real (hZ : Zᴴ = Z) (hZZ : Z * Z = 1) (a b : ℝ) :
    ((a : ℂ) • (1 : Matrix (Q → F2) (Q → F2) ℂ) + (b : ℂ) • Z)ᴴ * ((a : ℂ) • 1 + (b : ℂ) • Z) =
      ((a : ℂ) * a + b * b) • 1 + (2 * (a : ℂ) * b) • Z := by
  rw [conj_mul_pauli Z hZ hZZ]
  simp only [Complex.star_def, Complex.conj_ofReal]
  congr 2
  ring

/-- `N₁ᴴ N₁ = (γ / 2) (1 - Z)`, in the combination form. -/
theorem dampOp_true_conj (hZ : Zᴴ = Z) (hZZ : Z * Z = 1) (hX : Xᴴ * X = 1) (γ : ℝ) :
    (dampOp γ X Z true)ᴴ * dampOp γ X Z true =
      ((Real.sqrt γ / 2 : ℝ) * (Real.sqrt γ / 2 : ℝ) * 2 : ℂ) • 1 +
        ((Real.sqrt γ / 2 : ℝ) * (Real.sqrt γ / 2 : ℝ) * (-2) : ℂ) • Z := by
  simp only [dampOp]
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hX, Matrix.one_mul]
  have h := conj_mul_pauli_real hZ hZZ 1 (-1)
  push_cast at h
  rw [h, pauli_smul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  congr 2 <;> ring

/-- `N₀ - 1` as a combination of `1` and `Z`. -/
theorem dampOp_false_sub_one (γ : ℝ) :
    dampOp γ X Z false - 1 = (((1 + Real.sqrt (1 - γ)) / 2 - 1 : ℝ) : ℂ) • 1 +
      (((1 - Real.sqrt (1 - γ)) / 2 : ℝ) : ℂ) • Z := by
  simp only [dampOp, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  abel

/-- The square of the complex coercion of a real square root. -/
theorem sq_sqrt_C {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x : ℂ) ^ 2 = x := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt hx]

/-- **Amplitude damping is a channel**: `N₀ᴴ N₀ + N₁ᴴ N₁ = 1`. -/
theorem sum_dampOp_conj (hZ : Zᴴ = Z) (hZZ : Z * Z = 1) (hX : Xᴴ * X = 1) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ k, (dampOp γ X Z k)ᴴ * dampOp γ X Z k = 1 := by
  rw [Fintype.sum_bool, dampOp_true_conj hZ hZZ hX]
  change _ + (_ • 1 + _ • Z)ᴴ * (_ • 1 + _ • Z) = _
  rw [conj_mul_pauli_real hZ hZZ, pauli_add]
  have hs := sq_sqrt_C (by linarith : 0 ≤ 1 - γ)
  have hr := sq_sqrt_C hγ0
  push_cast at hs hr ⊢
  refine pauli_eq_one Z ?_ ?_
  · linear_combination hr / 2 + hs / 2
  · linear_combination (-1 / 2 : ℂ) * hr + (-1 / 2 : ℂ) * hs

omit [DecidableEq Q] in
/-- Subtracting a combination of `1` and `Z` from a multiple of `1`. -/
theorem pauli_sub (Z : Matrix (Q → F2) (Q → F2) ℂ) (c α β : ℂ) :
    c • (1 : Matrix (Q → F2) (Q → F2) ℂ) - (α • 1 + β • Z) = (c - α) • 1 + (-β) • Z := by
  rw [sub_smul, neg_smul]
  abel

/-- **Amplitude damping is close to the identity**: with `s = √(1 - γ)`,
`(N₀ - 1)ᴴ (N₀ - 1) + N₁ᴴ N₁ = (1 - s) (1 - Z) ≤ 2 - 2 s`. -/
theorem posSemidef_dampOp_close (hZ : Zᴴ = Z) (hZZ : Z * Z = 1) (hX : Xᴴ * X = 1) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (((Real.sqrt (2 - 2 * Real.sqrt (1 - γ)) ^ 2 : ℝ) : ℂ) • 1 -
      ((dampOp γ X Z false - 1)ᴴ * (dampOp γ X Z false - 1) +
        (dampOp γ X Z true)ᴴ * dampOp γ X Z true)).PosSemidef := by
  have hs1 : Real.sqrt (1 - γ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hW := conj_mul_pauli_real hZ hZZ 1 1
  push_cast at hW
  have key : (((Real.sqrt (2 - 2 * Real.sqrt (1 - γ)) ^ 2 : ℝ) : ℂ) • 1 -
      ((dampOp γ X Z false - 1)ᴴ * (dampOp γ X Z false - 1) +
        (dampOp γ X Z true)ᴴ * dampOp γ X Z true)) =
      (((1 - Real.sqrt (1 - γ)) / 2 : ℝ) : ℂ) •
        (((1 : ℂ) • (1 : Matrix (Q → F2) (Q → F2) ℂ) + (1 : ℂ) • Z)ᴴ *
          ((1 : ℂ) • 1 + (1 : ℂ) • Z)) := by
    rw [hW, dampOp_false_sub_one, conj_mul_pauli_real hZ hZZ, dampOp_true_conj hZ hZZ hX,
      pauli_add, pauli_sub, pauli_smul, Real.sq_sqrt (by linarith)]
    have hs := sq_sqrt_C (by linarith : 0 ≤ 1 - γ)
    have hr := sq_sqrt_C hγ0
    push_cast at hs hr ⊢
    refine pauli_congr Z ?_ ?_
    · linear_combination (-1 / 2 : ℂ) * hs + (-1 / 2 : ℂ) * hr
    · linear_combination (1 / 2 : ℂ) * hs + (1 / 2 : ℂ) * hr
  rw [key]
  exact (posSemidef_conjTranspose_mul_self _).smul (by exact_mod_cast (by linarith :
    (0 : ℝ) ≤ (1 - Real.sqrt (1 - γ)) / 2))

/-- The amplitude damping operators act on the qubit `q` only. -/
theorem isLocalMat_dampOp {S : Finset Q} {q : Q} (hq : q ∈ S) (γ : ℝ) (k : Bool) :
    IsLocalMat S (dampOp γ (pmat (Pi.single q 1) 0) (pmat 0 (Pi.single q 1)) k) := by
  have hZ := isLocalMat_pmat (zero_mem_supF S) (single_mem_supF q 1 hq)
  have hX := isLocalMat_pmat (single_mem_supF q 1 hq) (zero_mem_supF S)
  cases k
  · exact ((isLocalMat_one S).smul _).add (hZ.smul _)
  · exact (hX.mul (((isLocalMat_one S).smul _).add (hZ.smul _))).smul _

/-- Composing every Kraus operator `K_b` of an instrument with the operators `N_k`. -/
theorem sum_conj_mul_mul {ι : Type*} [Fintype ι] (N : ι → Matrix (Q → F2) (Q → F2) ℂ)
    (Kb : Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    ∑ k, ∑ b, (N k * Kb b)ᴴ * (N k * Kb b) = ∑ b, (Kb b)ᴴ * (∑ k, (N k)ᴴ * N k) * Kb b := by
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

/-- `c - ∑_b K_bᴴ B K_b` is positive semidefinite for an instrument `K` when `c - B` is. -/
theorem posSemidef_smul_one_sub_sum_conj (Kb : Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (hK : ∑ b, (Kb b)ᴴ * Kb b = 1) {B : Matrix (Q → F2) (Q → F2) ℂ} {c : ℂ}
    (h : (c • 1 - B).PosSemidef) : (c • 1 - ∑ b, (Kb b)ᴴ * B * Kb b).PosSemidef := by
  have e : c • 1 - ∑ b, (Kb b)ᴴ * B * Kb b = ∑ b, (Kb b)ᴴ * (c • 1 - B) * Kb b := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, sum_sub_distrib, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, ← smul_sum, hK]
  rw [e]
  exact posSemidef_sum _ fun b _ => h.conjTranspose_mul_mul_same _

/-- Closeness of `N_k K_b` to `c_k K_b` from the closeness of `N_k` to `c_k`. -/
theorem posSemidef_close_mul {N : Bool → Matrix (Q → F2) (Q → F2) ℂ}
    {Kb : Bool → Matrix (Q → F2) (Q → F2) ℂ} (hK : ∑ b, (Kb b)ᴴ * Kb b = 1) {c : Bool → ℂ}
    {t : ℂ} (h : (t • 1 - ∑ k, (N k - c k • 1)ᴴ * (N k - c k • 1)).PosSemidef) :
    (t • 1 - ∑ k, ∑ b, (N k * Kb b - c k • Kb b)ᴴ * (N k * Kb b - c k • Kb b)).PosSemidef := by
  have e : ∀ k b, N k * Kb b - c k • Kb b = (N k - c k • 1) * Kb b := fun k b => by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  simp only [e]
  rw [sum_conj_mul_mul]
  exact posSemidef_smul_one_sub_sum_conj Kb hK h

end Damping

section AmpDamp

variable {Out : Type}

/-- The ideal Kraus operators of a location form an instrument. -/
theorem sum_idealK_conj' (D : STower.Circuit Out) (x : D.L × Op D.Q) :
    ∑ b, (idealK D x b)ᴴ * idealK D x b = 1 := by
  have h := sum_idealK_conj D x
  rwa [Complex.ofReal_one, one_smul] at h

/-- **Amplitude damping as independent noise** (Gottesman §15.8.2, the book's example): every
location of `D` is followed by amplitude damping of strength `γ` on its first qubit,
`N₀ = diag (1, √(1 - γ))`, `N₁ = √γ |0⟩⟨1|`, the Kraus label recording which. The ideal
purification has the environment state `|0⟩`, and the amplitude is `√(2 - 2 √(1 - γ))`. -/
noncomputable def ampDamp (D : STower.Circuit Out) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ChanNoise D Bool (Real.sqrt (2 - 2 * Real.sqrt (1 - γ))) where
  M l k b := dampOp γ (pmat (Pi.single (opQ (opOf D l)) 1) 0)
    (pmat 0 (Pi.single (opQ (opOf D l)) 1)) k * idealK D (l, opOf D l) b
  c _ k := if k then 0 else 1
  isLocal x hx k b := by
    rw [opOf_eq' D hx]
    exact (isLocalMat_dampOp (opQ_mem x.2) γ k).mul (isLocalMat_skraus _ _ _ _ _ _)
  sum_conj l := by
    rw [sum_conj_mul_mul, sum_dampOp_conj (pmat_single_conjTranspose' _) (pmatZ_mul_self _)
      (pmat_conjTranspose_mul_self _ _) hγ0 hγ1]
    simp only [Matrix.mul_one]
    exact sum_idealK_conj' D _
  norm_c _ := by simp
  close x hx := by
    rw [opOf_eq' D hx, Prod.mk.eta]
    refine posSemidef_close_mul (sum_idealK_conj' D x) ?_
    rw [Fintype.sum_bool, add_comm]
    simp only [Bool.false_eq_true, ite_false, ite_true, zero_smul, sub_zero, one_smul]
    exact posSemidef_dampOp_close (pmat_single_conjTranspose' _) (pmatZ_mul_self _)
      (pmat_conjTranspose_mul_self _ _) hγ0 hγ1

/-- The amplitude of amplitude damping is at most `√(2 γ)`. -/
theorem sqrt_two_sub_two_sqrt_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Real.sqrt (2 - 2 * Real.sqrt (1 - γ)) ≤ Real.sqrt (2 * γ) := by
  refine Real.sqrt_le_sqrt ?_
  have h := Real.sqrt_le_sqrt (by nlinarith : (1 - γ) ^ 2 ≤ 1 - γ)
  rw [Real.sqrt_sq (by linarith)] at h
  linarith

variable [Fintype Out] [DecidableEq Out]

/-- **The threshold for amplitude damping** (Gottesman §15.8.2 with Theorem 15.5): for a Clifford
circuit `C` acting on prepared qubits, every damping strength with `2 γ < (1 / 10484640) ^ 2` and
every `ε > 0`, from some level of the tower on, the circuit with every location followed by
amplitude damping of strength `γ` has an outcome distribution within `ε` of the ideal one. -/
theorem exists_level_statDist_ampDamp_le (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hlt : 2 * γ < (1 / 10484640) ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, statDist (ampDamp (towerS C L) hγ0 hγ1).law (C.bornLaw 0) ≤ ε := by
  have hq : Real.sqrt (2 - 2 * Real.sqrt (1 - γ)) < 1 / 10484640 :=
    (sqrt_two_sub_two_sqrt_le hγ0 hγ1).trans_lt ((Real.sqrt_lt' (by norm_num)).mpr hlt)
  obtain ⟨L₀, h⟩ := exists_level_statDist_chan_le (K := Bool) C hC (Real.sqrt_nonneg _) hq hε
  exact ⟨L₀, fun L hL => h L hL _⟩

end AmpDamp

end QCoh

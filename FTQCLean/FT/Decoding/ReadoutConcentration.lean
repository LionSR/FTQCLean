/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.LocalChannelRecovery
import FTQCLean.Quantum.Channel.ReflectionPhase
import FTQCLean.Stabilizer.CSS

/-!
# Concentration of the reported correction on a fixed support

A single measured syndrome may arise from many distinct fault locations. We calculate
its exact Born probability for any number of local channels that have a common
two-dimensional invariant space. A rectangular array with one `X` check per row and
independent phase errors along columns realizes the hypotheses. It exhibits the cost
of using a deterministic representative in a local stochastic transfer.
-/

open Finset Matrix ClusterChannels ReflectionPhase IndependentNoise
open scoped ComplexOrder MatrixOrder

namespace SyndromeTransfer.Concentration

noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ}

/-- Ordered products on a common eigenvector. The operators can act in arbitrary
ways on the complement. -/
theorem ordered_eigen (K : Fin n → J → Matrix I I ℂ) (a : Fin n → J → ℂ) (x : I → ℂ)
    (h : ∀ i j, K i j *ᵥ x = a i j • x) (u : Fin n → J) :
    ordered K u *ᵥ x = (∏ i, a i (u i)) • x := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    have hi := ih (fun i => K i.succ) (fun i => a i.succ) (fun i => h i.succ)
      (fun i => u i.succ)
    unfold ordered at *
    rw [List.ofFn_succ, List.prod_cons, ← mulVec_mulVec, hi, mulVec_smul, h, smul_smul,
      Fin.prod_univ_succ, mul_comm]

def coeff (z : Fin n → ℂ) (u : Fin n → Bool) := ∏ i, ReflectionPhase.amplitude (z i) (u i)

def quiet (u : Fin n → Bool) : ℂ := if u = (fun _ => true) then 1 else 0

theorem prod_quiet (u : Fin n → Bool) :
    ∏ i, (if u i then (1 : ℂ) else 0) = quiet u := by
  by_cases hu : u = (fun _ => true)
  · simp [quiet, hu]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), quiet, ite_eq_right hu]

theorem sum_coeff {z : Fin n → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∑ u, ‖(coeff z u - quiet u) / 2‖ ^ 2 = (1 - (∏ i, z i).re) / 2 := by
  have hc : ∑ u, ‖coeff z u‖ ^ 2 = 1 := by
    have he := prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
      (fun i j => ‖ReflectionPhase.amplitude (z i) j‖ ^ 2)
    simp only [sum_norm_amplitude (hz _), prod_const_one, Fintype.piFinset_univ] at he
    simpa only [coeff, norm_prod, ← prod_pow] using he.symm
  have hl (u) : ‖(coeff z u - quiet u) / 2‖ ^ 2 =
      (‖coeff z u‖ ^ 2 + if u = (fun _ => true) then 1 - 2 * (∏ i, z i).re else 0) / 4 := by
    rw [norm_div, div_pow]
    by_cases hu : u = (fun _ => true)
    · subst u
      simp only [quiet, ite_true, coeff, ReflectionPhase.amplitude]
      rw [Complex.sq_norm (_ - 1), Complex.normSq_sub, Complex.sq_norm (∏ i, z i)]
      simp
      ring
    · simp [quiet, hu]
      ring
  simp_rw [hl]
  rw [← sum_div, sum_add_distrib, hc, sum_ite_eq', ite_eq_left (mem_univ _)]
  ring

/-- The exact branch amplitude of an observed transition, for nonidentical local
dephasing multipliers. -/
theorem measured {E : Fin n → Matrix I I ℂ} {L : Matrix I I ℂ} {x y : I → ℂ}
    (hx : L *ᵥ x = 0) (hy : L *ᵥ y = y)
    (hu : ∀ i, E i *ᵥ (x + y) = x + y) (hv : ∀ i, E i *ᵥ (x - y) = 0)
    (z : Fin n → ℂ) (u : Fin n → Bool) :
    (L * ordered (fun i => op (E i) (z i)) u) *ᵥ x = ((coeff z u - quiet u) / 2) • y := by
  let K := fun i => op (E i) (z i)
  have h1 : ordered K u *ᵥ (x + y) = coeff z u • (x + y) :=
    ordered_eigen K (fun i => ReflectionPhase.amplitude (z i)) _
      (fun i => op_mulVec_left (hu i) (z i)) u
  have h2 := ordered_eigen K (fun _ j => if j then (1 : ℂ) else 0) (x - y)
    (fun i => op_mulVec_right (hv i) (z i)) u
  rw [prod_quiet] at h2
  have he : x = (2⁻¹ : ℂ) • ((x + y) + (x - y)) := by module
  change (L * ordered K u) *ᵥ x = _
  rw [← mulVec_mulVec, he, mulVec_smul, mulVec_add, h1, h2, mulVec_smul, mulVec_add,
    mulVec_smul, mulVec_smul, mulVec_add, mulVec_sub, hx, hy]
  module

variable {V κ : Type} [Fintype V] [DecidableEq V] {x y : (V → F2) → ℂ}
  {M : κ → Pauli V} {S : StabCode V} {s : κ → F2}

/-- Trivial reference system. -/
def input (x : (V → F2) → ℂ) (p : (V → F2) × Unit) := x p.1

theorem inner_input (x : (V → F2) → ℂ) :
    star (input x) ⬝ᵥ input x = star x ⬝ᵥ x := by
  simp [input, dotProduct, Fintype.sum_prod_type]

/-- Exact Born law at a nontrivial syndrome for independent local phase channels
sharing a common transition. -/
theorem syndrome_transition {E : Fin n → QOp V} (hM : S.IsGeneratedBy M) (hs : s ≠ 0)
    (hx : x ∈ S.codeSpace) (hy : y ∈ Pauli.syndromeSpace M s) (hy1 : star y ⬝ᵥ y = 1)
    (hu : ∀ i, E i *ᵥ (x + y) = x + y) (hv : ∀ i, E i *ᵥ (x - y) = 0)
    {z : Fin n → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    syndromeLaw M (ordered (fun i => op (E i) (z i))) (input x) s =
      (1 - (∏ i, z i).re) / 2 := by
  let L := (Pauli.syndromeSpace M s).projMatrix
  have hx' : L *ᵥ x = 0 := projMatrix_mulVec_eq_zero hM.isHermitian hs
    (hM.syndromeSpace_zero.symm ▸ hx)
  have hy' : L *ᵥ y = y := Submodule.projMatrix_mulVec_of_mem _ hy
  rw [← sum_coeff hz]
  refine sum_congr rfl fun u _ => ?_
  let c := (coeff z u - quiet u) / 2
  have he : act (L * ordered (fun i => op (E i) (z i)) u) (input x) = c • input y := by
    funext ⟨i, _⟩
    rw [act_apply]
    exact congrFun (measured hx' hy' hu hv z u) i
  dsimp only
  rw [he, star_smul, smul_dotProduct, dotProduct_smul, inner_input, hy1,
    smul_eq_mul, smul_eq_mul, mul_one, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, ← Complex.sq_norm]

namespace ArrayCode

/-- `r` disjoint checks of weight `w`. -/
def rows (r w : ℕ) : Matrix (Fin r) (Fin r × Fin w) F2 :=
  Matrix.of fun i v => if v.1 = i then 1 else 0

def code (r w : ℕ) : CSSCode (Fin r × Fin w) :=
  CSSCode.ofCheck (rows r w) (0 : Matrix Empty (Fin r × Fin w) F2) (by simp)

def checks (r w : ℕ) := CSSCode.checkGenerators (rows r w) (0 : Matrix Empty (Fin r × Fin w) F2)

theorem generated (r w : ℕ) : (code r w).toStabCode.IsGeneratedBy (checks r w) :=
  CSSCode.ofCheck_isGeneratedBy _ _ _

variable {r w D : ℕ}

/-- The binary indicator for an entire column. -/
def col (r : ℕ) (j : Fin w) (v : Fin r × Fin w) : F2 := if v.2 = j then 1 else 0

/-- A phase error on a column changes every row parity. -/
def flip (r : ℕ) (j : Fin w) : Pauli (Fin r × Fin w) := GenPauli.ofZ (col r j)

theorem rows_apply (v : Fin r × Fin w → F2) (i : Fin r) :
    (rows r w *ᵥ v) i = ∑ j, v (i, j) := by
  simp only [mulVec, dotProduct, rows, Fintype.sum_prod_type, Matrix.of_apply, ite_mul,
    one_mul, zero_mul]
  rw [sum_comm]
  simp

theorem rows_col (r : ℕ) (j : Fin w) : rows r w *ᵥ col r j = 1 := by
  funext i
  simp [rows_apply, col]

theorem syndrome_flip (r : ℕ) (j : Fin w) :
    Pauli.syndrome (checks r w) (flip r j) = 1 := by
  rw [checks, CSSCode.syndrome_checkGenerators, flip, GenPauli.ofZ_z, rows_col]
  funext i
  rcases i with i | i
  · rfl
  · exact i.elim

theorem mem_row (i : Fin r) (v : Fin r × Fin w) :
    v ∈ Symp.support (checks r w (.inl i)).toSymp ↔ v.1 = i := by
  rw [Symp.mem_support]
  change ((rows r w).row i v ≠ 0 ∨ (0 : F2) ≠ 0) ↔ _
  simp [rows]

theorem check_weight (i : Fin r ⊕ Empty) : Symp.weight (checks r w i).toSymp = w := by
  rcases i with i | i
  swap
  · exact i.elim
  have he : Symp.support (checks r w (.inl i)).toSymp = ({i} : Finset (Fin r)) ×ˢ univ := by
    ext v
    rw [mem_row, mem_product, mem_singleton, and_iff_left (mem_univ _)]
  change #(Symp.support (checks r w (.inl i)).toSymp) = _
  simp [he]

theorem check_incidence (v : Fin r × Fin w) :
    #{k | v ∈ Symp.support (checks r w k).toSymp} = 1 := by
  refine card_eq_one.mpr ⟨.inl v.1, ?_⟩
  ext (i | i)
  · rw [mem_filter, mem_row]
    simp [eq_comm]
  · exact i.elim

/-- To obtain all parities one must touch every row. -/
theorem required_weight {v : Symp (Fin r × Fin w) F2} (hs : syn (checks r w) v = 1) :
    r ≤ #v.support := by
  let P : Pauli (Fin r × Fin w) := GenPauli.ofSymp v
  have hp : Pauli.syndrome (checks r w) P = 1 := by
    funext i
    rw [Pauli.syndrome_apply, show P.toSymp = v from GenPauli.toSymp_ofSymp v]
    exact congrFun hs i
  rw [checks, CSSCode.syndrome_checkGenerators] at hp
  have hsub : (univ : Finset (Fin r)) ⊆ v.support.image Prod.fst := by
    intro i _
    have hi : (rows r w *ᵥ P.z) i = 1 := congrFun hp (.inl i)
    rw [rows_apply] at hi
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero (hi ▸ one_ne_zero :
      ∑ j, P.z (i, j) ≠ 0)
    exact mem_image.mpr ⟨(i, j), Symp.mem_support.mpr (Or.inr hj), rfl⟩
  simpa using (card_le_card hsub).trans card_image_le

theorem weight_of_min [NeZero w] {C : (Fin r ⊕ Empty → F2) → Symp (Fin r × Fin w) F2}
    (hC : IsMinWeight (checks r w) C) : #(reported C 1) = r := by
  have he : syn (checks r w) (flip r (0 : Fin w)).toSymp = 1 :=
    syndrome_flip r (0 : Fin w)
  have hs := hC.syn_eq (flip r (0 : Fin w)).toSymp
  rw [he] at hs
  refine le_antisymm ?_ (required_weight hs)
  have hl := hC.weight_le (flip r (0 : Fin w)).toSymp
  rw [he] at hl
  refine hl.trans_eq ?_
  have ht : Symp.support (flip r (0 : Fin w)).toSymp =
      (univ : Finset (Fin r)) ×ˢ ({0} : Finset (Fin w)) := by
    ext v
    rw [Symp.mem_support, mem_product]
    change ((0 : F2) ≠ 0 ∨ col r (0 : Fin w) v ≠ 0) ↔ _
    simp [col]
  change #(Symp.support (flip r (0 : Fin w)).toSymp) = _
  simp [ht]

theorem adj_flip (r : ℕ) (j : Fin w) :
    (Pauli.toMatrix (flip r j))ᴴ = Pauli.toMatrix (flip r j) := by
  rw [Pauli.conjTranspose_toMatrix, flip, GenPauli.ofZ_inv, neg_eq_of_add_eq_zero_left
    (F2.vec_add_self _)]

theorem mul_flip (r : ℕ) (j : Fin w) :
    Pauli.toMatrix (flip r j) * Pauli.toMatrix (flip r j) = 1 := by
  rw [← map_mul, flip, ← GenPauli.ofZ_add, F2.vec_add_self, GenPauli.ofZ_zero, map_one]

/-- The zero coset state is a product of row cat states. Flipping any two
columns leaves it fixed. -/
theorem double_flip (r : ℕ) (j k : Fin w) :
    Pauli.toMatrix (flip r j) *ᵥ Pauli.toMatrix (flip r k) *ᵥ (code r w).cosetState 0 =
      (code r w).cosetState 0 := by
  have hm : col r j + col r k ∈ (code r w).C_X.dual := by
    rw [code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
      mulVec_add, rows_col, rows_col, F2.vec_add_self]
  rw [mulVec_mulVec, ← map_mul, flip, flip, ← GenPauli.ofZ_add,
    CSSCode.toMatrix_ofZ_mulVec_cosetState hm]
  simp

/-- Normalized zero coset state. -/
def state (r w : ℕ) : (Fin r × Fin w → F2) → ℂ :=
  (↑(Real.sqrt (Nat.card (code r w).C_X)) : ℂ)⁻¹ • (code r w).cosetState 0

theorem state_unit (r w : ℕ) : star (state r w) ⬝ᵥ state r w = 1 := by
  have hn : 0 < Nat.card (code r w).C_X := Nat.card_pos
  let a := Real.sqrt (Nat.card (code r w).C_X)
  have ha : 0 < a := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hh : (Nat.card (code r w).C_X : ℂ) = (a : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, show a ^ 2 = _ from Real.sq_sqrt (by positivity),
      Complex.ofReal_natCast]
  rw [state, star_smul, smul_dotProduct, dotProduct_smul, CSSCode.star_cosetState_dotProduct_self,
    hh, smul_eq_mul, smul_eq_mul]
  change star (a : ℂ)⁻¹ * ((a : ℂ)⁻¹ * (a : ℂ) ^ 2) = 1
  rw [show star (a : ℂ)⁻¹ = (a : ℂ)⁻¹ by simp]
  field_simp

theorem state_mem (r w : ℕ) : state r w ∈ (code r w).toStabCode.codeSpace :=
  Submodule.smul_mem _ _ (CSSCode.cosetState_mem_codeSpace (Submodule.zero_mem _))

/-- Every column reflection takes the normalized input to the same syndrome state. -/
def signal (r w : ℕ) [NeZero w] :=
  Pauli.toMatrix (flip r (0 : Fin w)) *ᵥ state r w

theorem flip_signal [NeZero w] (r : ℕ) (j : Fin w) :
    Pauli.toMatrix (flip r j) *ᵥ signal r w = state r w := by
  rw [signal, state, mulVec_smul, mulVec_smul, double_flip]

theorem flip_state [NeZero w] (r : ℕ) (j : Fin w) :
    Pauli.toMatrix (flip r j) *ᵥ state r w = signal r w := by
  rw [← flip_signal r j, mulVec_mulVec, mul_flip, Matrix.one_mulVec]

theorem signal_unit (r w : ℕ) [NeZero w] : star (signal r w) ⬝ᵥ signal r w = 1 := by
  rw [signal, star_mulVec_dotProduct_mulVec, adj_flip, mul_flip, Matrix.one_mulVec,
    state_unit]

theorem signal_mem (r w : ℕ) [NeZero w] :
    signal r w ∈ Pauli.syndromeSpace (checks r w) 1 := by
  have hm : state r w ∈ Pauli.syndromeSpace (checks r w) 0 := by
    rw [(generated _ _).syndromeSpace_zero]
    exact state_mem _ _
  simpa only [signal, zero_add, syndrome_flip] using
    Pauli.toMatrix_mulVec_mem_syndromeSpace (flip r (0 : Fin w)) hm

/-- The two eigenspaces of the column reflection. -/
def sector (r : ℕ) (j : Fin w) := positive (Pauli.toMatrix (flip r j))

theorem sectors (r : ℕ) (j : Fin w) : Sectors (sector r j) :=
  sectors_positive (adj_flip r j) (mul_flip r j)

theorem plus [NeZero w] (r : ℕ) (j : Fin w) :
    sector r j *ᵥ (state r w + signal r w) = state r w + signal r w := by
  rw [sector, positive, smul_mulVec, add_mulVec, one_mulVec, mulVec_add, flip_state, flip_signal]
  module

theorem minus [NeZero w] (r : ℕ) (j : Fin w) :
    sector r j *ᵥ (state r w - signal r w) = 0 := by
  rw [sector, positive, smul_mulVec, add_mulVec, one_mulVec, mulVec_sub, flip_state, flip_signal]
  module

/-- One whole column at a time. Different columns are disjoint. -/
def column (r : ℕ) (j : Fin w) : Finset (Fin r × Fin w) := univ ×ˢ {j}

theorem column_size (r : ℕ) (j : Fin w) : #(column r j) = r := by simp [column]

theorem supported (r : ℕ) (j : Fin w) (z : ℂ) (b : Bool) :
    Matrix.IsSupportedOn (X := fun _ : Fin r × Fin w => F2)
      (op (sector r j) z b) (column r j) := by
  have hi := Matrix.isSupportedOn_one (X := fun _ : Fin r × Fin w => F2) (column r j)
  have hp : Matrix.IsSupportedOn (X := fun _ : Fin r × Fin w => F2)
      (Pauli.toMatrix (flip r j)) (column r j) := by
    refine (Pauli.isSupportedOn_toMatrix _).mono fun v hv => ?_
    rw [GenPauli.support_def, Symp.mem_support] at hv
    change (0 : F2) ≠ 0 ∨ col r j v ≠ 0 at hv
    rw [column, mem_product, mem_singleton, and_iff_right (mem_univ _)]
    simpa [col] using hv
  have he : Matrix.IsSupportedOn (X := fun _ : Fin r × Fin w => F2)
      (sector r j) (column r j) := (hi.add hp).smul _
  cases b <;> exact (he.smul _).add ((hi.sub he).smul _)

def index (w D : ℕ) (i : Fin (w * D)) : Fin w := (finProdFinEquiv.symm i).1

/-- Exactly `D` independent locations on each column. -/
def patches (r w D : ℕ) (i : Fin (w * D)) := column r (index w D i)

theorem incidence (v : Fin r × Fin w) (D : ℕ) :
    #(LocalChannel.near (patches r w D) v) = D := by
  let f := fun j : Fin D => finProdFinEquiv (v.2, j)
  have he : LocalChannel.near (patches r w D) v = univ.image f := by
    ext i
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [LocalChannel.near, mem_filter, patches, column, mem_product, mem_singleton,
      index, Equiv.symm_apply_apply]
    simp [f]
  have hin : Function.Injective f := fun x y h =>
    congrArg Prod.snd (finProdFinEquiv.injective h)
  rw [he, card_image_of_injective _ hin, card_univ, Fintype.card_fin]

/-- Independent, potentially nonidentical phase channels at the physical locations. -/
def channels (r w D : ℕ) (z : Fin (w * D) → ℂ) (i : Fin (w * D)) :=
  op (sector r (index w D i)) (z i)

theorem noise {z : Fin (w * D) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    {a : ℝ} (ha : ∀ i, ‖z i - 1‖ ≤ a) :
    LocalChannel.Noise (patches r w D) (channels r w D z) a .joint :=
  ⟨fun i => (sectors _ _).complete (hz i), fun i => supported r (index w D i) (z i),
    fun i => ((sectors _ _).diamond_le (hz i)).trans (ha i)⟩

theorem amplitude_noise {z : Fin (w * D) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    {η : ℝ} (ha : ∀ i, (1 - (z i).re) / 2 ≤ η ^ 2) :
    LocalChannel.Noise (patches r w D) (channels r w D z) η := by
  refine ⟨fun i => (sectors _ _).complete (hz i), fun i => supported r (index w D i) (z i),
    fun i => ⟨scalar (z i), ?_, ?_⟩⟩
  · rw [scalar_mass (hz i)]
    linarith [(Complex.re_le_norm _).trans (hz i)]
  · unfold channels
    rw [(sectors _ _).residual (hz i)]
    exact smul_le_smul_of_nonneg_right (ha i) (nonneg_iff_posSemidef.2 PosSemidef.one)

variable [NeZero r] [NeZero w]

/-- Exact probability for the event that every check fires. -/
theorem born {z : Fin (w * D) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    syndromeLaw (checks r w) (ordered (channels r w D z)) (input (state r w)) 1 =
      (1 - (∏ i, z i).re) / 2 :=
  syndrome_transition (generated _ _) one_ne_zero (state_mem _ _) (signal_mem _ _)
    (signal_unit _ _) (fun i => plus r (index w D i)) (fun i => minus r (index w D i)) hz

omit [NeZero r] in
/-- A fixed set requires the whole mass of any one syndrome reported there. -/
theorem report_lower {μ : (Fin r ⊕ Empty → F2) → ℝ}
    {C : (Fin r ⊕ Empty → F2) → Symp (Fin r × Fin w) F2} {q : ℝ}
    (hC : IsMinWeight (checks r w) C) (hn : ∀ s, 0 ≤ μ s)
    (hq : SmallSetFlip.IsLocalStochasticSet μ (reported C) q) :
    μ 1 ≤ q ^ r := by
  have hh := hq (reported C 1)
  rw [weight_of_min hC] at hh
  exact (single_le_sum (fun s _ => hn s) (mem_filter.mpr ⟨mem_univ 1, Subset.rfl⟩ :
    1 ∈ univ.filter fun s => reported C 1 ⊆ reported C s)).trans hh

/-- **Concentration obstruction for arbitrary minimum-weight tie breaking.**
All rows can fire together after `w D` locations. The exponent of `q` is exactly the
number `r` of sites per location, even though every qubit participates in just one check. -/
theorem necessary {z : Fin (w * D) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    {C : (Fin r ⊕ Empty → F2) → Symp (Fin r × Fin w) F2} {q : ℝ}
    (hC : IsMinWeight (checks r w) C)
    (hq : SmallSetFlip.IsLocalStochasticSet (syndromeLaw (checks r w)
      (ordered (channels r w D z)) (input (state r w))) (reported C) q) :
    (1 - (∏ i, z i).re) / 2 ≤ q ^ r := by
  rw [← born (r := r) hz]
  exact report_lower hC (fun _ => sum_nonneg fun _ _ =>
    (Complex.nonneg_iff.mp (star_dotProduct_self_nonneg _)).1) hq

theorem exact_strength (r : ℕ) [NeZero r] (j : Fin w) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    diamondNorm ((KrausFamily.mk Bool (op (sector r j) z)).map - LinearMap.id) =
      ‖z - 1‖ := by
  have hs : state r w ∈ Pauli.syndromeSpace (checks r w) 0 := by
    rw [(generated _ _).syndromeSpace_zero]
    exact state_mem _ _
  have ho := Pauli.star_dotProduct_eq_zero_of_mem_syndromeSpace (generated r w).isHermitian
    zero_ne_one hs (signal_mem r w)
  refine (sectors r j).diamond_eq hz ?_ ?_ (plus r j) (minus r j)
  · intro he
    have hh := congrArg (star (state r w) ⬝ᵥ ·) he
    rw [dotProduct_add, state_unit, ho, add_zero, dotProduct_zero] at hh
    exact one_ne_zero hh
  · intro he
    have hh := congrArg (star (state r w) ⬝ᵥ ·) he
    rw [dotProduct_sub, state_unit, ho, sub_zero, dotProduct_zero] at hh
    exact one_ne_zero hh

/-- **Simultaneous obstruction from stochastic and coherent parts.** The local
channel has half-diamond distance at most `p + θ` by `ReflectionPhase.chord_multiplier_le`.
The two terms below have different powers of the number of locations `w D`. -/
theorem mixed_necessary {p θ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hn : (↑(w * D : ℕ) : ℝ) * p ≤ 1 / 4)
    (hθ : 0 ≤ θ) (hθ' : (↑(w * D : ℕ) : ℝ) * θ ≤ Real.pi / 2)
    {C : (Fin r ⊕ Empty → F2) → Symp (Fin r × Fin w) F2} {q : ℝ}
    (hC : IsMinWeight (checks r w) C)
    (hq : SmallSetFlip.IsLocalStochasticSet (syndromeLaw (checks r w)
      (ordered (channels r w D fun _ => multiplier p θ)) (input (state r w)))
      (reported C) q) :
    let N : ℝ := (w * D : ℕ)
    (N * p + (2 / Real.pi * (N * θ)) ^ 2) / 2 ≤ q ^ r := by
  have h := necessary (fun _ => multiplier_le hp hp' θ) hC hq
  rw [prod_const, card_univ, Fintype.card_fin] at h
  exact (accumulation hp hp' hn hθ hθ').trans h

end ArrayCode

end

end SyndromeTransfer.Concentration

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.MixedRecovery
import FTQCLean.FT.Decoding.SyndromeRuntime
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
    (hx : L *ᵥ x = 0)
    (hu : ∀ i, E i *ᵥ (x + y) = x + y) (hv : ∀ i, E i *ᵥ (x - y) = 0)
    (z : Fin n → ℂ) (u : Fin n → Bool) :
    (L * ordered (fun i => op (E i) (z i)) u) *ᵥ x = ((coeff z u - quiet u) / 2) • (L *ᵥ y) := by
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
    mulVec_smul, mulVec_smul, mulVec_add, mulVec_sub, hx]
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
    have hm := measured hx' hu hv z u
    rw [hy'] at hm
    exact congrFun hm i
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

/-- The rows where a syndrome is nonzero. -/
def fired (s : Fin r ⊕ Empty → F2) : Finset (Fin r) := univ.filter fun i => s (.inl i) ≠ 0

/-- Any Pauli with syndrome `s` touches each fired row. -/
theorem fired_subset (e : Symp (Fin r × Fin w) F2) :
    fired (syn (checks r w) e) ⊆ e.support.image Prod.fst := by
  let P : Pauli (Fin r × Fin w) := GenPauli.ofSymp e
  have hp : syn (checks r w) e = Pauli.syndrome (checks r w) P := by
    funext i
    rw [Pauli.syndrome_apply, show P.toSymp = e from GenPauli.toSymp_ofSymp e]
    rfl
  rw [hp, checks, CSSCode.syndrome_checkGenerators]
  intro i hi
  have ha : (rows r w *ᵥ P.z) i ≠ 0 := (mem_filter.mp hi).2
  rw [rows_apply] at ha
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero ha
  exact mem_image.mpr ⟨(i, j), Symp.mem_support.mpr (Or.inr hj), rfl⟩

/-- To obtain all parities one must touch every row. -/
theorem required_weight {v : Symp (Fin r × Fin w) F2} (hs : syn (checks r w) v = 1) :
    r ≤ #v.support := by
  have h := fired_subset v
  rw [hs] at h
  simpa [fired] using (card_le_card h).trans card_image_le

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

/-- Both local metrics in `MixedNoise` for the same Kraus representation. -/
theorem mixed_noise {z : Fin (w * D) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    LocalChannel.MixedNoise (patches r w D) (channels r w D z)
      (fun i => ‖z i - 1‖ / 2) (fun i => (1 - (z i).re) / 2) :=
  ⟨fun i => (sectors _ _).complete (hz i), fun i => supported r (index w D i) (z i),
    fun i => div_le_div_of_nonneg_right ((sectors _ _).diamond_le (hz i)) zero_le_two,
    fun i => (sectors _ _).infidelity_le (hz i)⟩

section Full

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

/-- The common code state attains the worst-input entanglement infidelity
for **each** column separately. -/
theorem exact_infidelity (r : ℕ) [NeZero r] (j : Fin w) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - ‖KrausCenter.center (op (sector r j) z)
      (vecMulVec (state r w) (star (state r w)))‖ ^ 2 = (1 - z.re) / 2 := by
  have hs : state r w ∈ Pauli.syndromeSpace (checks r w) 0 := by
    rw [(generated _ _).syndromeSpace_zero]
    exact state_mem _ _
  have ho := Pauli.star_dotProduct_eq_zero_of_mem_syndromeSpace (generated r w).isHermitian
    zero_ne_one hs (signal_mem r w)
  refine infidelity_balanced hz ?_ ?_
  · rw [trace_vecMulVec, dotProduct_comm, state_unit]
  · rw [trace_vecMulVec_mul, sector, positive, smul_mulVec, add_mulVec, one_mulVec,
      flip_state, dotProduct_smul, dotProduct_add, state_unit, ho, add_zero, smul_eq_mul,
      mul_one, one_div]

/-- The array realizes the leading term of the general channel composition bound
in an actual syndrome probability. The local parameters are attained by
`exact_strength` and `exact_infidelity`. -/
theorem composition_born {z : ℂ} (hz : ‖z‖ ≤ 1) :
    let N : ℝ := (w * D : ℕ)
    let δ := ‖z - 1‖ / 2
    let ε := (1 - z.re) / 2
    let U := N * ε + N * (N - 1) * δ ^ 2
    let B := syndromeLaw (checks r w) (ordered (channels r w D fun _ => z)) (input (state r w)) 1
    (1 - 2 * (N - 1) * δ) * U ≤ B ∧ B ≤ U := by
  dsimp only
  rw [born (fun _ => hz), prod_const, card_univ, Fintype.card_fin]
  exact composition_bounds hz _

/-- Necessary support rate in the very same parameters as `Mixed.Budget.uniform`.
The estimate is informative when `2(N-1)δ < 1`. -/
theorem metrics_necessary {z : ℂ} (hz : ‖z‖ ≤ 1)
    {C : (Fin r ⊕ Empty → F2) → Symp (Fin r × Fin w) F2} {q : ℝ}
    (hC : IsMinWeight (checks r w) C)
    (hq : SmallSetFlip.IsLocalStochasticSet (syndromeLaw (checks r w)
      (ordered (channels r w D fun _ => z)) (input (state r w))) (reported C) q) :
    let N : ℝ := (w * D : ℕ)
    let δ := ‖z - 1‖ / 2
    let ε := (1 - z.re) / 2
    (1 - 2 * (N - 1) * δ) * (N * ε + N * (N - 1) * δ ^ 2) ≤ q ^ r :=
  (composition_born (r := r) (w := w) (D := D) hz).1.trans
    (report_lower hC (fun _ => sum_nonneg fun _ _ =>
      (Complex.nonneg_iff.mp (star_dotProduct_self_nonneg _)).1) hq)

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

end Full

/-! ## Randomized representatives -/

variable {μ : (Fin r ⊕ Empty → F2) → ℝ} {q : ℝ}

/-- The union bound over columns is sharp as a criterion for the existence of a
synthetic law. Necessity applies to any Pauli labels, independent of the decoder. -/
theorem fired_of_models (h : Models (checks r w) μ q) :
    SmallSetFlip.IsLocalStochasticSet μ fired (w * q) := by
  obtain ⟨ν, hν, rfl⟩ := h
  intro R
  let M := checks r w
  let X := fun g : R → Fin w => univ.image (fun i : R => (i.val, g i))
  let E := fun g => univ.filter fun e : Symp (Fin r × Fin w) F2 => X g ⊆ e.support
  have hb : (univ.filter fun e => R ⊆ fired (syn M e)) ⊆ univ.biUnion E := by
    intro e he
    have hs : R ⊆ e.support.image Prod.fst := Subset.trans (mem_filter.mp he).2 (fired_subset e)
    have ht (i : R) : ∃ j, (i.val, j) ∈ e.support := by
      obtain ⟨⟨k, j⟩, hk, hki⟩ := mem_image.mp (hs i.property)
      exact ⟨j, (show k = i.val from hki) ▸ hk⟩
    choose g hg using ht
    exact mem_biUnion.mpr ⟨g, mem_univ _, mem_filter.mpr ⟨mem_univ _,
      image_subset_iff.mpr fun i _ => hg i⟩⟩
  have he : ∑ s with R ⊆ fired s, ∑ e with syn M e = s, ν e =
      ∑ e with R ⊆ fired (syn M e), ν e := by
    rw [sum_filter, sum_filter (p := fun e => R ⊆ fired (syn M e)),
      ← sum_fiberwise univ (syn M) (fun e => if R ⊆ fired (syn M e) then ν e else 0)]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : R ⊆ fired s
    · rw [ite_eq_left hs]
      exact sum_congr rfl fun e h => by rw [(mem_filter.mp h).2, ite_eq_left hs]
    · rw [ite_eq_right hs]
      exact (sum_eq_zero fun e h => by rw [(mem_filter.mp h).2, ite_eq_right hs]).symm
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => hν.nonneg _)).trans
    ((sum_biUnion_le_sum_of_nonneg _ E ν hν.nonneg).trans ?_)
  calc
    _ ≤ ∑ _ : R → Fin w, q ^ #R := by
      refine sum_le_sum fun g _ => (hν.stochastic (X g)).trans_eq ?_
      have hin : Function.Injective (fun i : R => (i.val, g i)) :=
        fun _ _ h => Subtype.ext (congrArg Prod.fst h)
      simp only [X, card_image_of_injective _ hin, card_univ, Fintype.card_coe]
    _ = _ := by simp [mul_pow]

/-- Put one `Z` in a uniformly chosen column of each fired row. -/
def scatter (p : (Fin r ⊕ Empty → F2) × (Fin r → Fin w)) :
    Symp (Fin r × Fin w) F2 :=
  Symp.mk 0 fun v => if p.2 v.1 = v.2 then p.1 (.inl v.1) else 0

theorem syn_scatter (s : Fin r ⊕ Empty → F2) (f : Fin r → Fin w) :
    syn (checks r w) (scatter (s, f)) = s := by
  let e := scatter (s, f)
  let P : Pauli (Fin r × Fin w) := GenPauli.ofSymp e
  have he : syn (checks r w) e = Pauli.syndrome (checks r w) P := by
    funext i
    rw [Pauli.syndrome_apply, show P.toSymp = e from GenPauli.toSymp_ofSymp e]
    rfl
  rw [he, checks, CSSCode.syndrome_checkGenerators]
  funext i
  rcases i with i | i
  · change (rows r w *ᵥ P.z) i = s (.inl i)
    rw [rows_apply]
    change (∑ j : Fin w, if f i = j then s (.inl i) else 0) = _
    simp
  · exact i.elim

/-- Column choices which can contain the given sites. -/
def choices (R : Finset (Fin r × Fin w)) :=
  univ.filter fun f : Fin r → Fin w => ∀ v ∈ R, f v.1 = v.2

theorem subset_scatter (s : Fin r ⊕ Empty → F2) (f : Fin r → Fin w)
    (R : Finset (Fin r × Fin w)) :
    R ⊆ Symp.support (scatter (s, f)) ↔ R.image Prod.fst ⊆ fired s ∧ f ∈ choices R := by
  rw [image_subset_iff, choices, mem_filter, and_iff_right (mem_univ _)]
  have he (v : Fin r × Fin w) : v ∈ Symp.support (scatter (s, f)) ↔
      v.1 ∈ fired s ∧ f v.1 = v.2 := by
    rw [Symp.mem_support]
    change ((0 : F2) ≠ 0 ∨ (if f v.1 = v.2 then s (.inl v.1) else 0) ≠ 0) ↔ _
    by_cases h : f v.1 = v.2 <;> simp [h, fired]
  exact ⟨fun h => ⟨fun v hv => ((he v).mp (h hv)).1, fun v hv => ((he v).mp (h hv)).2⟩,
    fun h v hv => (he v).2 ⟨h.1 v hv, h.2 v hv⟩⟩

theorem choices_card {R : Finset (Fin r × Fin w)} (hR : (choices R).Nonempty) :
    #(R.image Prod.fst) = #R ∧ #(choices R) * w ^ #R = w ^ r := by
  obtain ⟨f, hf⟩ := hR
  have hs := (mem_filter.mp hf).2
  have hin : Set.InjOn Prod.fst (R : Set (Fin r × Fin w)) := fun a ha b hb e =>
    Prod.ext e ((hs _ ha).symm.trans ((congrArg f e).trans (hs _ hb)))
  let A := R.image Prod.fst
  have hc := card_image_of_injOn hin
  have he : choices R = Fintype.piFinset
      (fun i => if i ∈ A then {f i} else (univ : Finset (Fin w))) := by
    ext g
    rw [choices, mem_filter, and_iff_right (mem_univ _), Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ A
      · rw [ite_eq_left hi, mem_singleton]
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
        exact (h v hv).trans (hs v hv).symm
      · rw [ite_eq_right hi]; exact mem_univ _
    · intro h v hv
      have hg := h v.1
      rw [ite_eq_left (show v.1 ∈ A from mem_image_of_mem _ hv), mem_singleton] at hg
      exact hg.trans (hs v hv)
  refine ⟨hc, ?_⟩
  rw [he, Fintype.card_piFinset]
  have hcard (i) : #(if i ∈ A then {f i} else (univ : Finset (Fin w))) =
      if i ∈ A then 1 else w := by split <;> simp
  simp_rw [hcard]
  rw [prod_ite, prod_const_one, one_mul, prod_const, filter_notMem_eq_sdiff,
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ← pow_add,
    ← hc, Nat.sub_add_cancel]
  simpa using card_le_univ A

/-- **Sharp stochastic transfer criterion for disjoint parity checks.**
A Pauli law with rate `q` exists exactly when the fired rows are locally stochastic
at rate `w q`. The construction uses one independent uniform column per row. -/
theorem models_iff [NeZero w] (hn : ∀ s, 0 ≤ μ s) (ht : ∑ s, μ s = 1) (hq : 0 ≤ q) :
    Models (checks r w) μ q ↔ SmallSetFlip.IsLocalStochasticSet μ fired (w * q) := by
  refine ⟨fired_of_models, fun h => ?_⟩
  let ρ := fun p : (Fin r ⊕ Empty → F2) × (Fin r → Fin w) => μ p.1 / (w : ℝ) ^ r
  have hw : 0 < (w : ℝ) ^ r := pow_pos (by exact_mod_cast NeZero.pos w) _
  have hm (s : Fin r ⊕ Empty → F2) : ∑ f : Fin r → Fin w, ρ (s, f) = μ s := by
    dsimp only [ρ]
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    exact mul_div_cancel₀ _ hw.ne'
  refine Models.of_sample (F := scatter) (ρ := ρ)
    (fun _ => div_nonneg (hn _) hw.le) ?_ ?_ ?_
  · rw [Fintype.sum_prod_type, sum_congr rfl (fun i _ => hm i), ht]
  · intro R
    have he : ∑ p with R ⊆ Symp.support (scatter p), ρ p =
        #(choices R) / (w : ℝ) ^ r * ∑ s with R.image Prod.fst ⊆ fired s, μ s := by
      rw [sum_filter, Fintype.sum_prod_type, sum_filter, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      simp only [subset_scatter]
      by_cases hs : R.image Prod.fst ⊆ fired s
      · simp only [hs, true_and, ite_true, ← sum_filter, filter_mem_eq_inter, univ_inter]
        dsimp only [ρ]
        rw [sum_const, nsmul_eq_mul]
        ring
      · simp [hs]
    rw [he]
    by_cases hR : (choices R).Nonempty
    · obtain ⟨hc, he⟩ := choices_card hR
      refine (mul_le_mul_of_nonneg_left (h (R.image Prod.fst)) (by positivity)).trans_eq ?_
      rw [hc, mul_pow]
      have he' : (↑(#(choices R)) : ℝ) * (w : ℝ) ^ #R = (w : ℝ) ^ r := by exact_mod_cast he
      rw [← mul_assoc, div_mul_eq_mul_div, he', div_self hw.ne', one_mul]
    · rw [not_nonempty_iff_eq_empty.mp hR, card_empty, Nat.cast_zero, zero_div, zero_mul]
      exact pow_nonneg hq _
  · intro s
    rw [sum_filter, Fintype.sum_prod_type]
    simp only [syn_scatter]
    rw [sum_eq_single_of_mem s (mem_univ _) (fun t _ h => by simp [h])]
    simp [hm]

private theorem two_support_iff {A : Type} [DecidableEq A]
    (Y : (Fin r ⊕ Empty → F2) → Finset A) (h₀ : Y 0 = ∅) (h₁ : #(Y 1) = r)
    (hn : ∀ s, 0 ≤ μ s) (ht : ∑ s, μ s = 1) (hs : ∀ s, s ≠ 0 → s ≠ 1 → μ s = 0)
    (hq : 0 ≤ q) : SmallSetFlip.IsLocalStochasticSet μ Y q ↔ μ 1 ≤ q ^ r := by
  constructor
  · intro h
    have hh := h (Y 1)
    rw [h₁] at hh
    exact (single_le_sum (fun s _ => hn s) (mem_filter.mpr ⟨mem_univ 1, Subset.rfl⟩ :
      1 ∈ univ.filter fun s => Y 1 ⊆ Y s)).trans hh
  · intro h U
    rcases U.eq_empty_or_nonempty with hU | hU
    · simp [hU, ht]
    have hz (s) (hu : U ⊆ Y s) (h : s ≠ 1) : μ s = 0 := by
      refine hs s (fun he => hU.ne_empty ?_) h
      rw [he, h₀] at hu
      exact subset_empty.mp hu
    by_cases hu : U ⊆ Y 1
    swap
    · rw [sum_eq_zero fun s h => hz s (mem_filter.mp h).2
        (fun he => hu (he ▸ (mem_filter.mp h).2))]
      exact pow_nonneg hq _
    rw [sum_eq_single_of_mem 1 (mem_filter.mpr ⟨mem_univ _, hu⟩)
      (fun s h => hz s (mem_filter.mp h).2)]
    by_cases hw : q ≤ 1
    · exact h.trans (pow_le_pow_of_le_one hq hw ((card_le_card hu).trans_eq h₁))
    · exact ((single_le_sum (fun s _ => hn s) (mem_univ 1)).trans_eq ht).trans
        (one_le_pow₀ (le_of_not_ge hw))

/-- Exact rate for **any** deterministic minimum-weight selector on the same
two-point syndrome distribution. -/
theorem fixed_iff [NeZero w] {C : (Fin r ⊕ Empty → F2) → Symp (Fin r × Fin w) F2}
    (hC : IsMinWeight (checks r w) C)
    (hn : ∀ s, 0 ≤ μ s) (ht : ∑ s, μ s = 1) (hs : ∀ s, s ≠ 0 → s ≠ 1 → μ s = 0)
    (hq : 0 ≤ q) :
    SmallSetFlip.IsLocalStochasticSet μ (reported C) q ↔ μ 1 ≤ q ^ r := by
  refine two_support_iff _ ?_ (weight_of_min hC) hn ht hs hq
  have h := hC.weight_le 0
  rw [show syn (checks r w) 0 = 0 by funext i; simp [syn], Symp.weight_zero] at h
  exact card_eq_zero.mp (Nat.eq_zero_of_le_zero h)

/-- For an all-or-none row syndrome there is an exact factor `w` between the
best synthetic rate and the best fixed-support rate. -/
theorem two_point_iff [NeZero w] (hn : ∀ s, 0 ≤ μ s) (ht : ∑ s, μ s = 1)
    (hs : ∀ s, s ≠ 0 → s ≠ 1 → μ s = 0) (hq : 0 ≤ q) :
    Models (checks r w) μ q ↔ μ 1 ≤ (w * q) ^ r := by
  rw [models_iff hn ht hq]
  exact two_support_iff _ (by simp [fired]) (by simp [fired]) hn ht hs (by positivity)

/-- All other syndromes have zero probability for the physical family. -/
theorem born_zero [NeZero w] (z : Fin (w * D) → ℂ) (s : Fin r ⊕ Empty → F2)
    (hs : s ≠ 0) (hs' : s ≠ 1) :
    syndromeLaw (checks r w) (ordered (channels r w D z)) (input (state r w)) s = 0 := by
  let L := (Pauli.syndromeSpace (checks r w) s).projMatrix
  have hx : L *ᵥ state r w = 0 := projMatrix_mulVec_eq_zero (generated r w).isHermitian hs
    ((generated r w).syndromeSpace_zero.symm ▸ state_mem r w)
  have hy : L *ᵥ signal r w = 0 := projMatrix_mulVec_eq_zero (generated r w).isHermitian hs'
    (signal_mem _ _)
  refine sum_eq_zero fun u _ => ?_
  have h := measured hx (fun i => plus r (index w D i)) (fun i => minus r (index w D i)) z u
  rw [hy, smul_zero] at h
  have he : act (L * ordered (channels r w D z) u) (input (state r w)) = 0 := by
    funext ⟨i, _⟩
    rw [act_apply]
    exact congrFun h i
  dsimp only
  rw [he, star_zero, zero_dotProduct, Complex.zero_re]

/-- **Optimal synthetic readout rate** for the entire family of phase channels.
A synthetic model can randomize its representatives and loses a factor `w` less
than every deterministic minimum-weight representative. -/
theorem born_models_iff [NeZero r] [NeZero w] {z : Fin (w * D) → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1) (hq : 0 ≤ q) :
    Models (checks r w) (syndromeLaw (checks r w) (ordered (channels r w D z))
      (input (state r w))) q ↔ (1 - (∏ i, z i).re) / 2 ≤ (w * q) ^ r := by
  have hn := (noise (r := r) hz (a := 2) (fun i => (norm_sub_le _ _).trans
    (by rw [norm_one]; linarith [hz i]))).complete
  have ht := sum_syndromeLaw (generated r w) ((inner_input _).trans (state_unit _ _))
    (FT.sum_conjTranspose_mul_prod_ofFn _ _ hn)
  rw [two_point_iff (w := w) (μ := syndromeLaw (checks r w) (ordered (channels r w D z))
    (input (state r w))) (fun _ => sum_nonneg fun _ _ =>
    (Complex.nonneg_iff.mp (star_dotProduct_self_nonneg _)).1) ht (born_zero z) hq, born hz]

end ArrayCode

end

end SyndromeTransfer.Concentration

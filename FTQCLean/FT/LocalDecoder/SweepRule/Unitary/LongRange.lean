/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.PeriodEvents
import FTQCLean.FT.LocalDecoder.SweepRule.Unitary.Correlated

/-!
# The measurement-free 4D memory with long-range interactions

The circuit is that of `Hamiltonian.lean`, but qubits at any distance interact directly, as in the
long-range noise model of D. Aharonov, A. Kitaev and J. Preskill, arXiv:quant-ph/0510231.

* `many_body_threshold`: terms on at most `m` qubits.
* `long_range_threshold`: pairs of qubits, with their condition (5).
* `power_law_threshold`: pairs with a power law, for an exponent `α > 4`.

The proof of the threshold uses the noise only through locally bounded amplitudes
(`threshold_of_locallyBounded`). These follow from `PeriodEvents.amplitudes_events`, their bound for
fault paths. The distance of the qubits enters only in the sum over all partners of a qubit.
-/

open Finset Matrix BathFamilies PeriodAmplitudes PeriodHamiltonian PeriodEvents PersistentEnv
  NonMarkovianModel LocalFamilies LinkedSets
open scoped Kronecker

namespace SweepRule.Unitary

variable {L T m : ℕ} [NeZero L] {E : Type} [Fintype E] [DecidableEq E]

/-! ### The noise -/

instance (q : Anc L ⊕ Dat L) (S : Finset (Anc L ⊕ Dat L)) : Decidable (q ∈ S) :=
  Finset.decidableMem q S

/-- **The Hamiltonians.** After the step `i`, the environment has the Hamiltonian `HB i`, and the
term `H i S` couples the set `S` of qubits, anywhere in the register, to the environment. All are
self-adjoint and continuous in time. This is AKP's `H_SB`: for `S = {q, q'}` their `H_<ij>`. -/
structure IsCoupling (HB : ℕ → ℝ → Matrix E E ℂ) (H : ℕ → Finset (Anc L ⊕ Dat L) → ℝ →
    Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ) : Prop where
  isHermitian_bath : ∀ i t, (HB i t).IsHermitian
  continuous_bath : ∀ i, Continuous (HB i)
  mem : ∀ i S t, H i S t ∈ interactionsOn S
  isHermitian : ∀ i S t, (H i S t).IsHermitian
  continuous : ∀ i S, Continuous (H i S)

variable {HB : ℕ → ℝ → Matrix E E ℂ} {H : ℕ → Finset (Anc L ⊕ Dat L) → ℝ →
    Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ}

open scoped Matrix.Norms.L2Operator in
/-- The evolution after the step `i`: all terms on at most `m` qubits act at the same time. After
the `22 T` steps of `T` rounds only the environment evolves. -/
noncomputable def manyBodyEvolution (T m : ℕ) (HB : ℕ → ℝ → Matrix E E ℂ)
    (H : ℕ → Finset (Anc L ⊕ Dat L) → ℝ →
      Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ) (i : ℕ) :
    Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ :=
  timeOrderedExp (fun t => (1 : Matrix (Anc L ⊕ Dat L → F2) (Anc L ⊕ Dat L → F2) ℂ) ⊗ₖ HB i t +
    ∑ S with i < 22 * T ∧ #S ≤ m, H i S t) 1

/-! ### The locations of a set of qubits -/

omit [NeZero L] in
theorem cellOf_injective : Function.Injective (cellOf (L := L)) := by
  rintro (a | a) (b | b) h
  · exact congrArg _ (Subtype.ext h)
  · exact absurd (a.property.symm.trans ((congrArg (#·.2) h).trans b.property)) (by norm_num)
  · exact absurd (a.property.symm.trans ((congrArg (#·.2) h).trans b.property)) (by norm_num)
  · exact congrArg _ (Subtype.ext h)

omit [NeZero L] in
theorem self_mem_supp (s : Step) (c : Cell 4 L) : c ∈ supp s c := by
  cases s <;> simp only [supp] <;> (try split_ifs) <;> simp

/-- The locations of the qubits `S` in the step `i`: every qubit is at its own cell. -/
def locs (T i : ℕ) (S : Finset (Anc L ⊕ Dat L)) : Finset (CLoc T L) :=
  {l | idx l = i ∧ ∃ q ∈ S, cellOf q = l.2}

omit [NeZero L] in
theorem idx_inj {l l' : CLoc T L} (h : idx l = idx l') (h' : l.2 = l'.2) : l = l' := by
  have h1 := l.1.2.isLt
  have h2 := l'.1.2.isLt
  unfold idx at h
  exact Prod.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) h'

theorem card_locs_le (i : ℕ) (S : Finset (Anc L ⊕ Dat L)) : #(locs T i S) ≤ #S := by
  refine (card_le_card_of_injOn (t := S.image cellOf) Prod.snd (fun l hl => ?_)
    fun l hl l' hl' h => ?_).trans card_image_le
  · obtain ⟨q, hq, h⟩ := (mem_filter.1 hl).2.2
    exact mem_coe.2 (mem_image.2 ⟨q, hq, h⟩)
  · exact idx_inj ((mem_filter.1 hl).2.1.trans (mem_filter.1 hl').2.1.symm) h

/-- The labels of the Pauli error `v` in the step `i`. -/
def cellLabels (T i : ℕ) (v : Symp (Anc L ⊕ Dat L) F2) (l : CLoc T L) : Symp (Anc L ⊕ Dat L) F2 :=
  if idx l = i then restrict {q | cellOf q = l.2} v else 0

theorem toSymp_cellLabels {i : ℕ} (hi : i < 22 * T) (v : Symp (Anc L ⊕ Dat L) F2) :
    (listPauli label (fun l : CLoc T L => i ≤ idx l ∧ idx l < i + 1) univ.toList
      (cellLabels T i v)).toSymp = v := by
  have h1 : ∀ ls : List (CLoc T L), (listPauli label (fun l => i ≤ idx l ∧ idx l < i + 1) ls
      (cellLabels T i v)).toSymp = (ls.map fun l => if idx l = i then
        restrict (qubits l) (cellLabels T i v l) else 0).sum := fun ls => by
    unfold listPauli
    induction ls with
    | nil => exact GenPauli.toSymp_one
    | cons l ls ih =>
      rw [List.map_cons, List.prod_cons, GenPauli.toSymp_mul, ih, List.map_cons, List.sum_cons]
      congr 1
      by_cases h : idx l = i
      · rw [ite_eq_left (by omega), ite_eq_left h, label, Pauli.toSymp_herm]
      · rw [ite_eq_right (by omega), ite_eq_right h]
        exact GenPauli.toSymp_one
  rw [h1, sum_map_toList]
  funext c
  set q := Sum.elim id id c with hq
  let l₀ : CLoc T L := ((⟨i / 11, by omega⟩, ⟨i % 11, Nat.mod_lt _ (by norm_num)⟩), cellOf q)
  have h0 : idx l₀ = i := by
    change 11 * (i / 11) + i % 11 = i
    omega
  rw [Finset.sum_apply, sum_eq_single_of_mem l₀ (mem_univ _) fun l _ hl => ?_]
  · have h2 : q ∈ qubits l₀ := mem_filter.2 ⟨mem_univ _, self_mem_supp _ _⟩
    have h3 : q ∈ ({q | cellOf q = l₀.2} : Finset (Anc L ⊕ Dat L)) :=
      mem_filter.2 ⟨mem_univ _, rfl⟩
    rw [ite_eq_left h0, cellLabels, ite_eq_left h0, restrict, ite_eq_left h2, restrict,
      ite_eq_left h3]
  · by_cases h : idx l = i
    · have h3 : q ∉ ({q | cellOf q = l.2} : Finset (Anc L ⊕ Dat L)) := fun h3 =>
        hl (idx_inj (h.trans h0.symm) (mem_filter.1 h3).2.symm)
      rw [ite_eq_left h, cellLabels, ite_eq_left h, restrict, restrict, ite_eq_right h3, ite_self]
    · rw [ite_eq_right h]
      rfl

/-- **A coupling of the qubits `S`** is a sum of errors at their locations. -/
theorem interactionsOn_le {E : Type} [Finite E] {i : ℕ} (hi : i < 22 * T)
    (S : Finset (Anc L ⊕ Dat L))
    {M : Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ}
    (hM : M ∈ interactionsOn S) : M ∈ faultSpan E (errOp T L i) (locs T i S) := by
  classical
  have := Fintype.ofFinite E
  rw [eq_sum_envCoeff_of_mem hM]
  refine Submodule.sum_mem _ fun v hv => ?_
  have hv := (mem_filter.1 hv).2
  obtain ⟨a, ha⟩ := GenPauli.toSymp_eq_iff.1
    ((toSymp_cellLabels hi v).trans (Pauli.toSymp_herm v).symm)
  have h1 : sigma v = Complex.I ^ a.val • errOp T L i (basis (cellLabels T i v)) := by
    rw [errOp, listOp_basis]
    change Pauli.toMatrix (Pauli.herm v) = _
    rw [ha, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]
  rw [h1, smul_kronecker]
  refine Submodule.smul_mem _ _ (mem_faultSpan (fun l hl => ?_) _)
  unfold cellLabels
  split_ifs with h
  · funext c
    change (if _ then _ else _) = (0 : F2)
    split_ifs with h2
    · by_contra h3
      refine hl (mem_filter.2 ⟨mem_univ _, h, _, hv (Symp.mem_support.2 ?_),
        (mem_filter.1 h2).2⟩)
      rcases c with c | c
      exacts [.inl h3, .inr h3]
    · rfl
  · rfl

/-! ### The amplitudes -/

omit [NeZero L] in
theorem linkedRate_le_one : linkedRate ≤ 1 := by
  unfold linkedRate linkThreshold
  refine div_le_one_of_le₀ ((Real.exp_le_one_iff.2 (by norm_num)).trans (by norm_num)) (by norm_num)

open scoped Matrix.Norms.L2Operator in
/-- **Noise with terms on at most `m` qubits is locally bounded** with the rate `ρ`. -/
theorem isLocallyBounded_manyBody [Nonempty E] (hm : 0 < m) (hN : IsCoupling HB H)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1)
    (hs : ∀ i q, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ S with q ∈ S ∧ #S ≤ m, ‖H i S t‖ ≤ ρ ^ m) :
    IsLocallyBounded T (manyBodyEvolution T m HB H) ρ := fun i => by
  classical
  let on (S : Finset (Anc L ⊕ Dat L)) : Prop := i < 22 * T ∧ #S ≤ m
  have hA : ((univ : Finset (CLoc T L)).toList.toFinset.filter
      fun l => i ≤ idx l ∧ idx l < i + 1) = between T L i (i + 1) := by
    rw [toList_toFinset]
    rfl
  have hP : IsEventPeriod (listOp label (fun l : CLoc T L => i ≤ idx l ∧ idx l < i + 1)
      univ.toList) ((univ : Finset (CLoc T L)).toList.toFinset.filter
        fun l => i ≤ idx l ∧ idx l < i + 1) (HB i) (fun S t => if on S then H i S t else 0)
      (fun S => if on S then locs T i S else ∅) m ρ :=
    { nonneg := hρ0
      le_one := hρ
      pos := hm
      isHermitian_bath := hN.isHermitian_bath i
      continuous_bath := hN.continuous_bath i
      isHermitian_term := fun S t => by
        split_ifs
        exacts [hN.isHermitian i S t, conjTranspose_zero]
      continuous_term := fun S => by
        split_ifs
        exacts [hN.continuous i S, continuous_const]
      mem_term := fun S t => by
        split_ifs with h
        exacts [interactionsOn_le h.1 S (hN.mem i S t), Submodule.zero_mem _]
      supp_subset := fun S => by
        rw [hA]
        split_ifs
        · intro l hl
          have := (mem_filter.1 hl).2.1
          exact mem_filter.2 ⟨mem_univ _, by omega⟩
        · exact empty_subset _
      card_supp := fun S => by
        split_ifs with h
        exacts [(card_locs_le i S).trans h.2, Nat.zero_le _]
      sum_le := fun l t ht => by
        by_cases h : ∃ q, cellOf q = l.2
        · obtain ⟨q, hq⟩ := h
          refine le_trans ?_ (hs i q t ht)
          rw [sum_filter, sum_filter]
          refine sum_le_sum fun S _ => ?_
          by_cases hS : on S
          · simp only [ite_eq_left hS]
            by_cases hl : l ∈ locs T i S
            · obtain ⟨q', hq', h'⟩ := (mem_filter.1 hl).2.2
              rw [cellOf_injective (h'.trans hq.symm)] at hq'
              rw [ite_eq_left hl, ite_eq_left ⟨hq', hS.2⟩]
            · rw [ite_eq_right hl]
              split_ifs
              exacts [norm_nonneg _, le_rfl]
          · simp only [ite_eq_right hS, norm_zero, ite_self]
            split_ifs
            exacts [norm_nonneg _, le_rfl]
        · rw [sum_eq_zero fun S hS => ?_]
          · exact pow_nonneg hρ0 m
          · by_cases hS' : on S
            · have hS := (mem_filter.1 hS).2
              rw [ite_eq_left hS'] at hS
              obtain ⟨q, -, hq⟩ := (mem_filter.1 hS).2.2
              exact absurd ⟨q, hq⟩ h
            · rw [ite_eq_right hS', norm_zero] }
  obtain ⟨K, hK⟩ := amplitudes_events isLabelling_label (nodup_toList _) hP
  have h1 : eventHamiltonian (Anc L ⊕ Dat L) (HB i) (fun S t => if on S then H i S t else 0) =
      fun t => (1 : Matrix (Anc L ⊕ Dat L → F2) (Anc L ⊕ Dat L → F2) ℂ) ⊗ₖ HB i t +
        ∑ S with i < 22 * T ∧ #S ≤ m, H i S t := funext fun t => by
    rw [eventHamiltonian, sum_filter]
  rw [h1, hA] at hK
  exact ⟨K, hK⟩

variable {R : Type} [Fintype R] [DecidableEq R] {Ψ : ((Dat L → F2) × E) × R → ℂ}

open scoped Matrix.Norms.L2Operator in
/-- **The measurement-free 4D memory with interactions of up to `m` qubits.** The circuit is that of
`hamiltonian_threshold`. After every step of `T` rounds, all sets `S` of at most `m` qubits interact
directly with one environment that is never renewed. If for every qubit `q` and at each time the sum
of `‖H i S t‖` over the sets with `q ∈ S` is at most `ρ ^ m`, `ρ ≤ linkedRate`, then the state of
data and reference system changes by at most `4 * linkedBound T L ρ` in trace distance.

This is the noise of Aharonov, Kitaev and Preskill, arXiv:quant-ph/0510231, who treat `m = 2`
and remark that for `m = 3` the rate is of the order of the cube root of the strength; see also
Preskill, arXiv:1207.6131, Theorem 1. It is their noise model for another scheme,
not an answer to an open question. -/
theorem many_body_threshold (hL : 8 ≤ L) (hm : 0 < m) (hN : IsCoupling HB H)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ linkedRate)
    (hs : ∀ i q, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ S with q ∈ S ∧ #S ≤ m, ‖H i S t‖ ≤ ρ ^ m)
    (hΨ : ∀ e r, IsCode fun y => Ψ ((y, e), r)) (h1 : star Ψ ⬝ᵥ Ψ = 1) :
    traceDistance (reduced Ψ)
      (output (∅ : Finset (CLoc T L)) (fun _ => manyBodyEvolution T m HB H) Ψ) ≤
        4 * linkedBound T L ρ := by
  have : Nonempty E := by
    by_contra hno
    rw [not_nonempty_iff] at hno
    simp [dotProduct] at h1
  exact threshold_of_locallyBounded hL hρ hρ0
    (isLocallyBounded_manyBody hm hN hρ0 (hρ.trans linkedRate_le_one) hs) hΨ h1

/-! ### Pairs of qubits -/

/-- The sets of at most two qubits with the qubit `q`. -/
theorem sum_pairs {Q : Type*} [Fintype Q] [DecidableEq Q] (q : Q) (f : Finset Q → ℝ) :
    ∑ S with q ∈ S ∧ #S ≤ 2, f S = ∑ q', f {q, q'} := by
  symm
  refine sum_bij (fun q' _ => {q, q'}) (fun q' _ => ?_) (fun a _ b _ h => ?_) (fun S hS => ?_)
    fun _ _ => rfl
  · exact mem_filter.2 ⟨mem_univ _, mem_insert_self _ _, card_le_two⟩
  · rcases Set.pair_eq_pair_iff.1 (by simpa using congrArg (fun S : Finset Q => (S : Set Q)) h) with
      ⟨-, h⟩ | ⟨h, h'⟩
    exacts [h, h'.trans h]
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hS
    by_cases h : ∃ x ∈ S, x ≠ q
    · obtain ⟨x, hx, hxq⟩ := h
      refine ⟨x, mem_univ _, eq_of_subset_of_card_le ?_ (h2.trans (card_pair hxq.symm).ge)⟩
      exact insert_subset h1 (singleton_subset_iff.2 hx)
    · refine ⟨q, mem_univ _, ?_⟩
      ext x
      simp only [mem_insert, mem_singleton, or_self]
      exact ⟨fun hx => hx ▸ h1, fun hx => by_contra fun hq => h ⟨x, hx, hq⟩⟩

open scoped Matrix.Norms.L2Operator in
/-- **The long-range noise of Aharonov, Kitaev and Preskill**, arXiv:quant-ph/0510231. After every
step of `T` rounds, every pair of qubits `q`, `q'` interacts directly, through a coupling to one
common environment (`q' = q` is a term of one qubit). The condition is their equation (5): for each
qubit `q` and at each time, `∑ q', ‖H i {q, q'} t‖ ≤ η`, where a step has the length `t₀ = 1`.
If `η ≤ linkedRate ^ 2`, about `10 ^ (-424)`, the state of data and reference system changes by at
most `4 * linkedBound T L √η` in trace distance. The square root is in their theorem as well: one
term can cause two faults.

**This is their noise model for a measurement-free memory, not an answer to an open question.** They
prove a threshold for universal computation, with concatenated codes. Here the circuit is a memory
only, but has no measurement, no classical computation and no hierarchy, only Toom's rule in four
dimensions. The library has this noise in two dimensions (`power_law_memory`, with a decoder).

*Limits*: those of `hamiltonian_threshold`, but the environment can be correlated with the data. In
particular the steps are instantaneous, and discarded ancillas do not interact. -/
theorem long_range_threshold (hL : 8 ≤ L) (hN : IsCoupling HB H)
    {η : ℝ} (hη : η ≤ linkedRate ^ 2)
    (hs : ∀ i q, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ q', ‖H i {q, q'} t‖ ≤ η)
    (hΨ : ∀ e r, IsCode fun y => Ψ ((y, e), r)) (h1 : star Ψ ⬝ᵥ Ψ = 1) :
    traceDistance (reduced Ψ)
      (output (∅ : Finset (CLoc T L)) (fun _ => manyBodyEvolution T 2 HB H) Ψ) ≤
        4 * linkedBound T L √η := by
  refine many_body_threshold hL two_pos hN (Real.sqrt_nonneg _)
    ((Real.sqrt_le_sqrt hη).trans (Real.sqrt_sq (linkThreshold_pos (by norm_num)).le).le)
    (fun i q t ht => ?_) hΨ h1
  have h0 : 0 ≤ η := le_trans (sum_nonneg fun q' _ => norm_nonneg (H i {q, q'} t)) (hs i q t ht)
  rw [Real.sq_sqrt h0, sum_pairs q fun S => ‖H i S t‖]
  exact hs i q t ht

/-! ### Power laws -/

/-- The distance of the base vertices of the cells of two qubits on the torus, in the maximum norm.
In odd half rounds these are the cells of the dual lattice, `(-v, Sᶜ)` for `(v, S)`. The distance of
the centres of the cells differs by at most `1`. So a power law in a physical distance of this kind
is one in `qdist` only up to a constant factor of the order `2 ^ α`. -/
def qdist (q q' : Anc L ⊕ Dat L) : ℕ := circ' ((cellOf q').1 - (cellOf q).1)

/-- At the distance `r` there are at most `1024 (r + 1) ^ 3` qubits. -/
theorem card_qdist_le (q : Anc L ⊕ Dat L) (r : ℕ) :
    #{q' | qdist q q' = r} ≤ 1024 * (r + 1) ^ 3 := by
  let B (k : Fin 4) : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset fun j => if j = k then {-(r : ℤ), (r : ℤ)} else Icc (-(r : ℤ)) r
  have hB : ∀ k, #(B k) ≤ 16 * (r + 1) ^ 3 := fun k => by
    have h2 : #({-(r : ℤ), (r : ℤ)} : Finset ℤ) ≤ 2 := card_le_two
    have h3 : #(Icc (-(r : ℤ)) r) ≤ 2 * (r + 1) := by rw [Int.card_Icc]; omega
    rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ k), ite_eq_left rfl]
    calc _ ≤ 2 * ∏ _j ∈ univ.erase k, 2 * (r + 1) := by
          refine Nat.mul_le_mul h2 (prod_le_prod fun j hj => ?_)
          rw [ite_eq_right (ne_of_mem_erase hj)]
          exact h3
      _ = _ := by
          rw [prod_const, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
          ring
  have h1 : #{q' | qdist q q' = r} ≤ #((univ.biUnion B) ×ˢ (univ : Finset (Finset (Fin 4)))) := by
    refine card_le_card_of_injOn (fun q' =>
      (fun j => (((cellOf q').1 - (cellOf q).1) j).valMinAbs, (cellOf q').2))
      (fun q' hq' => ?_) fun a _ b _ h => cellOf_injective ?_
    · have h : circ' ((cellOf q').1 - (cellOf q).1) = r := (mem_filter.1 hq').2
      obtain ⟨k, -, hk⟩ := exists_mem_eq_sup (univ : Finset (Fin 4)) univ_nonempty
        fun j => (((cellOf q').1 - (cellOf q).1) j).valMinAbs.natAbs
      refine mem_coe.2 (mem_product.2 ⟨mem_biUnion.2 ⟨k, mem_univ _,
        Fintype.mem_piFinset.2 fun j => ?_⟩, mem_univ _⟩)
      have hj := circ'_le.1 h.le j
      have hk : (((cellOf q').1 - (cellOf q).1) k).valMinAbs.natAbs = r := hk.symm.trans h
      split_ifs with hjk
      · subst hjk
        rw [mem_insert, mem_singleton]
        dsimp only
        omega
      · rw [mem_Icc]
        dsimp only
        omega
    · obtain ⟨h2, h3⟩ := Prod.mk.inj h
      refine Prod.ext (funext fun j => ?_) h3
      exact sub_left_injective (ZMod.injective_valMinAbs (congrFun h2 j))
  refine h1.trans ?_
  rw [card_product, card_univ, Fintype.card_finset, Fintype.card_fin]
  have h2 : #(univ.biUnion B) ≤ 4 * (16 * (r + 1) ^ 3) := by
    simpa using card_biUnion_le_card_mul univ B _ fun k _ => hB k
  omega

/-- The sum `∑ r ≥ 0, (r + 1) ^ (3 - α)`. **Only for `α > 4`** it has this meaning
(`summable_shell`). For `α ≤ 4` the series diverges, and the value of `∑'` in Lean is `0`. -/
noncomputable def shellSum (α : ℝ) : ℝ := ∑' r : ℕ, ((r : ℝ) + 1) ^ (3 - α)

theorem summable_shell {α : ℝ} (hα : 4 < α) : Summable fun r : ℕ => ((r : ℝ) + 1) ^ (3 - α) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : 3 - α < -1))
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem sum_powerLaw_le {α lam : ℝ} (hα : 4 < α) (hlam : 0 ≤ lam) (q : Anc L ⊕ Dat L) :
    ∑ q', lam * (1 + (qdist q q' : ℝ)) ^ (-α) ≤ 1024 * lam * shellSum α := by
  rw [← mul_sum, mul_comm 1024 lam, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hlam
  rw [← sum_fiberwise_of_maps_to (t := univ.image (qdist q)) (g := qdist q)
    fun s _ => mem_image_of_mem _ (mem_univ s)]
  calc _ ≤ ∑ r ∈ univ.image (qdist q), 1024 * ((r : ℝ) + 1) ^ (3 - α) := by
        refine sum_le_sum fun r _ => ?_
        have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        calc _ = #{q' | qdist q q' = r} * ((r : ℝ) + 1) ^ (-α) := by
              rw [← nsmul_eq_mul, ← sum_const]
              exact sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2, add_comm]
          _ ≤ ((1024 * (r + 1) ^ 3 : ℕ) : ℝ) * ((r : ℝ) + 1) ^ (-α) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_qdist_le q r)
                (Real.rpow_nonneg hr.le _)
          _ = _ := by
              rw [sub_eq_add_neg, Real.rpow_add hr, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast]
              push_cast
              ring
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((summable_shell hα).sum_le_tsum _
          fun r _ => by positivity) (by norm_num)

open scoped Matrix.Norms.L2Operator in
/-- **Interactions that decay as a power `α > 4` of the distance.** The coupling of the qubits `q`
and `q'` has norm at most `lam (1 + d(q, q')) ^ (-α)`, with the distance `d` on the four-dimensional
torus (`qdist`; for the distance of the centres `lam` changes by a factor of the order `2 ^ α`). The
condition for `lam` does not depend on `L`. This is equation (6) of Aharonov, Kitaev and
Preskill, arXiv:quant-ph/0510231, with their condition that the exponent is larger than the
dimension.

*The hypothesis `4 < α` is essential.* For `α ≤ 4` the value of `shellSum α` in Lean is `0`, since
the series diverges. So the condition for `lam` is stated for all partial sums: they have no bound
if `α ≤ 4`, and the condition cannot hold for `lam > 0`. The memory does fail for every `α ≤ 4` and
`lam > 0`, see `power_law_no_threshold` in `LongRangeFailure.lean`. -/
theorem power_law_threshold (hL : 8 ≤ L) (hN : IsCoupling HB H) {α lam : ℝ} (hα : 4 < α)
    (hlam : 0 ≤ lam)
    (hs : ∀ N, 1024 * lam * ∑ r ∈ range N, ((r : ℝ) + 1) ^ (3 - α) ≤ linkedRate ^ 2)
    (hn : ∀ i q q', ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖H i {q, q'} t‖ ≤ lam * (1 + (qdist q q' : ℝ)) ^ (-α))
    (hΨ : ∀ e r, IsCode fun y => Ψ ((y, e), r)) (h1 : star Ψ ⬝ᵥ Ψ = 1) :
    traceDistance (reduced Ψ)
      (output (∅ : Finset (CLoc T L)) (fun _ => manyBodyEvolution T 2 HB H) Ψ) ≤
        4 * linkedBound T L √(1024 * lam * shellSum α) :=
  long_range_threshold hL hN (le_of_tendsto'
    ((summable_shell hα).hasSum.tendsto_sum_nat.const_mul _) hs) (fun i q t ht =>
    (sum_le_sum fun q' _ => hn i q q' t ht).trans (sum_powerLaw_le hα hlam q)) hΨ h1

end SweepRule.Unitary

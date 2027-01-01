/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.CausalStep

/-!
# One block of measurements under Hamiltonian noise

Gottesman, Definition 15.2, Lemmas 15.6 and 15.7, Theorem 15.5, Section 15.8.3. A Hamiltonian model
of the simulation of a circuit by `L` levels of a kit, a time step `c` that separates the gadgets of
the first `k` locations of the circuit from the others, and the decoder of Lemma 15.7 give the
families of `CausalLaw.sum_abs_step_le`: the fault-path operators with an operator inserted at the
time step `c`, and those of the evolution before it. The records of the earlier locations are not
changed after `c`, so the weights of their classes are those at the cut.

The comparison of one block of measurements then needs two properties of the circuit only, on its
good fault paths: the runs with the projection of an outcome of the block inserted before the
location `k` give that outcome, and the runs of the first `k` locations have the ideal conditional
law of the block.

## Main statements

* `HamNoise.HamModel.IsStepwise.preEv_mem_unitary`: the evolution before a time step is unitary.
* `HilbertMB.Kit.ACircuit.ampR_reachV_le_prefSpan`: the states at a cut of a Hamiltonian model
  have the amplitudes of the fault runs of the first locations.
* `HilbertMB.Kit.decRSeq_congr`: the decoded record of the first `k` locations is a function of the
  records of the physical locations before the cut.
* `CausalLaw.sum_mul_inner_eq_zero`: a sesquilinear condition on the amplitude vectors holds for
  the states with these amplitudes.
* `HamNoise.HamModel.sum_abs_step_ham`: **one block of measurements under Hamiltonian noise**, for a
  circuit with a decoder.
* `HilbertMB.Kit.sum_abs_step_levSeq`: the same for the simulation by `L` levels of a kit, with
  the conditions on the circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2, Lemmas 15.6 and 15.7, Theorem 15.5, Section 15.8.3.
-/

open Finset Matrix
open scoped Kronecker

universe w

/-! ### The evolution before a time step and the number of coupling terms -/

namespace NonMarkovianModel

/-- The number of coupling terms of a location grows with the number of time steps. -/
theorem locCount_mono {Loc : Type*} [DecidableEq Loc] {r : ℕ} (cloc : ℕ → Fin (r + 1) → Loc)
    {D D' : ℕ} (h : D ≤ D') (l : Loc) : locCount cloc D l ≤ locCount cloc D' l :=
  card_le_card (filter_subset_filter _ (product_subset_product_left (range_subset_range.2 h)))

end NonMarkovianModel

namespace HamNoise.HamModel

open HilbertMB HilbertMB.Kit QHam QCoh CoherentTower NonMarkovianModel NonMarkovianLimit

variable {I : Interface} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {r : ℕ} {M : HamModel I H r} {c : ℕ}

/-- **The evolution before the time step `c` is unitary.** -/
theorem IsStepwise.preEv_mem_unitary (hM : M.IsStepwise) (hcs : c ≤ M.steps) :
    M.preEv c ∈ unitary (CoherentTower.Op I.X H) :=
  tprod_mem_unitary fun j hj => stepEvolution_mem_unitary M.HS_isSelfAdjoint
    (fun s => isSelfAdjoint_matB isHermitian_one (M.HB_isSelfAdjoint s)) M.hSB_isSelfAdjoint
    hM.HS_stepwise hM.matB_HB_stepwise hM.hSB_stepwise univ (show j < M.steps by omega)

end HamNoise.HamModel

/-! ### The states at the cut -/

namespace HilbertMB.Kit.ACircuit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B Mm Out : Type}
  [Fintype B] [DecidableEq B] (C : ACircuit A n B Mm Out)

/-- **The states at a cut have the amplitudes of the fault runs of the first locations**: the
amplitude vectors of the fault runs on `Φ` of the first `k` locations, with the cells of the others
blank, are fault runs of the first `k` locations from an arbitrary initial state. -/
theorem ampR_reachV_le_prefSpan (blank : C.Rec) (k : ℕ) (Φ : Finset (Fin (n + 2))) :
    C.ampR blank (C.reachV Φ) ((List.finRange (n + 2)).drop k) ≤ C.prefSpan k Φ := fun ξ hξ o => by
  have h := (hξ o).2 _ (List.take_append_drop k _)
  refine act_mono (fun N hN => ?_) le_rfl h
  have h1 := C.prog.data.ops_mono (F := (· ∈ Φ)) (F' := (· ∈ Φ ∪ C.startSet))
    (fun i hi => mem_union_left _ hi) (C.visR o) _ C.m0 hN
  have h2 := Submodule.mul_mem_mul
    (C.prog.data.one_mem_jn (· ∈ Φ ∪ C.startSet) ((List.finRange (n + 2)).drop k)) h1
  rwa [one_mul] at h2

end HilbertMB.Kit.ACircuit

/-! ### The decoded record before a cut -/

namespace HilbertMB.Kit

open HilbertStrip Compile

section Level

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A' A W Sc Rb)
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A' n B M Out)

/-- **The decoded record of a location before the location `k`** is a function of the records of the
locations of the compiled circuit before its cut. -/
theorem decR_congr {k : ℕ} {o o' : (K.compile C).Rec}
    (h : ∀ x : Fin (K.nc C + 2), x.val < K.cutPos C k → o x = o' x) (j : Fin (n + 2))
    (hj : j.val < k) : K.decR C o j = K.decR C o' j := by
  have key : ∀ x : Fin (K.nc C + 2), x.val < K.cutPos C k →
      toC ((K.compile C).visR o) (K.locE C x) = toC ((K.compile C).visR o') (K.locE C x) :=
    fun x hx => by rw [toC_locE, toC_locE, ACircuit.visR, ACircuit.visR, h x hx]
  have hv : (fun i => toC ((K.compile C).visR o) (Sum.inl ⟨j, i⟩)) =
      fun i => toC ((K.compile C).visR o') (Sum.inl ⟨j, i⟩) := funext fun i => by
    have hm : (Sum.inl ⟨j, i⟩ : K.CLoc C) ∈
        ((List.finRange (K.nc C + 2)).take (K.cutPos C k)).map (K.locE C) := by
      rw [K.take_cutPos C k]
      exact List.mem_flatMap.2 ⟨j, mem_take_finRange.2 hj,
        List.mem_append_left _ (mem_gadL.2 ⟨i, rfl⟩)⟩
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hm
    exact hxe ▸ key x (mem_take_finRange.1 hx)
  simp only [decR, dvisC, dvis]
  rw [hv]

end Level

section Seq

variable {Lb : ℕ → Type} [∀ m, Fintype (Lb m)] [∀ m, DecidableEq (Lb m)]
  {A : ∀ m, Alphabet (Lb m)} {W Sc Rb : ℕ → Type} [∀ m, Fintype (W m)] [∀ m, DecidableEq (W m)]
  [∀ m, Fintype (Rb m)] [∀ m, DecidableEq (Rb m)] [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)]
  [∀ m, DecidableEq (Sc m)] {Out : Type}
  (K : ∀ m, Kit (A (m + 1)) (A m) (W m) (Sc m) (Rb m))

/-- **The decoded record of the first `k` locations** is a function of the records of the physical
locations before the cut of the simulation. -/
theorem decRSeq_congr : ∀ L (s : KSpec (A L) Out) (k : ℕ) (o o' : (levSeq K L s).circ.Rec),
    (∀ x : Fin ((levSeq K L s).n + 2), x.val < cutSeq K L s k → o x = o' x) →
      ∀ j : Fin (s.n + 2), j.val < k → decRSeq K L s o j = decRSeq K L s o' j
  | 0, _, _, _, _, h, j, hj => h j hj
  | L + 1, s, k, o, o', h, j, hj =>
    decR_congr (K L) s.circ (decRSeq_congr L ((K L).ftSpec s) ((K L).cutPos s.circ k) o o' h) j hj

end Seq

end HilbertMB.Kit

/-! ### Sesquilinear conditions on the amplitudes -/

namespace CausalLaw

open QHam QCoh CoherentTower HilbertMB.Kit

section Gram

variable {Y : Type} [Fintype Y] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- **A sesquilinear condition on the amplitude vectors holds for the states with these
amplitudes**: if `⟨ξ, G ξ'⟩ = 0` for `ξ ∈ S` and `ξ' ∈ S'`, then `∑ G a b ⟨z a, z' b⟩ = 0` for the
states `z` with amplitudes in `S` and `z'` with amplitudes in `S'`, whatever the other system. -/
theorem sum_mul_inner_eq_zero (G : Matrix Y Y ℂ) {S S' : Submodule ℂ (Y → ℂ)}
    (h : ∀ ξ ∈ S, ∀ ξ' ∈ S', star ξ ⬝ᵥ (G *ᵥ ξ') = 0) {z z' : StateSp Y K}
    (hz : z ∈ tensSp K S) (hz' : z' ∈ tensSp K S') :
    ∑ a, ∑ b, G a b * inner ℂ (z a) (z' b) = 0 := by
  induction hz using Submodule.span_induction generalizing z' with
  | mem x hx =>
    obtain ⟨ξ, hξ, h₁, rfl⟩ := hx
    induction hz' using Submodule.span_induction with
    | mem x' hx' =>
      obtain ⟨ξ', hξ', h₂, rfl⟩ := hx'
      have e : ∀ a b, G a b * inner ℂ (tensV ξ h₁ a) (tensV ξ' h₂ b) =
          star (ξ a) * (G a b * ξ' b) * inner ℂ h₁ h₂ := fun a b => by
        rw [tensV_apply, tensV_apply, inner_smul_left, inner_smul_right, Complex.star_def]
        ring
      have h3 := h ξ hξ ξ' hξ'
      simp only [dotProduct, mulVec, Pi.star_apply, mul_sum] at h3
      simp only [e, ← sum_mul, h3, zero_mul]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [PiLp.add_apply, inner_add_right, mul_add, sum_add_distrib, hx, hy, add_zero]
    | smul c x _ hx =>
      have e : ∀ a b, G a b * inner ℂ (ξ a • h₁) ((c • x) b) =
          c * (G a b * inner ℂ (ξ a • h₁) (x b)) := fun a b => by
        rw [PiLp.smul_apply, inner_smul_right]
        ring
      have e' : ∀ a b, G a b * inner ℂ (tensV ξ h₁ a) ((c • x) b) =
          c * (G a b * inner ℂ (tensV ξ h₁ a) (x b)) := fun a b => by
        rw [tensV_apply]
        exact e a b
      simp only [e', ← mul_sum, hx, mul_zero]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [PiLp.add_apply, inner_add_left, mul_add, sum_add_distrib, hx hz', hy hz', add_zero]
  | smul c x _ hx =>
    have e : ∀ a b, G a b * inner ℂ ((c • x) a) (z' b) =
        (starRingEnd ℂ) c * (G a b * inner ℂ (x a) (z' b)) := fun a b => by
      rw [PiLp.smul_apply, inner_smul_left]
      ring
    simp only [e, ← mul_sum, hx hz', mul_zero]

/-- **A sesquilinear condition on generators holds on their spans.** -/
theorem dotProduct_mulVec_eq_zero_of_span (G : Matrix Y Y ℂ) {s s' : Set (Y → ℂ)}
    (h : ∀ ξ ∈ s, ∀ ξ' ∈ s', star ξ ⬝ᵥ (G *ᵥ ξ') = 0) {ξ ξ' : Y → ℂ}
    (hξ : ξ ∈ Submodule.span ℂ s) (hξ' : ξ' ∈ Submodule.span ℂ s') :
    star ξ ⬝ᵥ (G *ᵥ ξ') = 0 := by
  induction hξ using Submodule.span_induction generalizing ξ' with
  | mem x hx =>
    induction hξ' using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y y' _ _ hy hy' => rw [mulVec_add, dotProduct_add, hy, hy', add_zero]
    | smul c y _ hy => rw [mulVec_smul, dotProduct_smul, hy, smul_zero]
  | zero => simp
  | add x x' _ _ hx hx' => rw [star_add, add_dotProduct, hx hξ', hx' hξ', add_zero]
  | smul c x _ hx => rw [star_smul, smul_dotProduct, hx hξ', smul_zero]

end Gram

end CausalLaw

/-! ### One block of measurements under Hamiltonian noise -/

namespace HamNoise.HamModel

open HilbertMB HilbertMB.Kit QHam QCoh CoherentTower NonMarkovianModel NonMarkovianLimit CausalLaw

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B Mm Out : Type}
  [Fintype B] [DecidableEq B] {C : ACircuit A n B Mm Out} {H : Type w} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ} {b : C.Rec}

/-- **The fault-path operator with an operator on the cells and the systems inserted** before the
time step `c`, on the states with blank cells, as a linear map of the operator. -/
noncomputable def cutT (M : HamModel (kitData C b) H r) (c : ℕ) (Φ : Finset (Fin (n + 2))) :
    Matrix (C.Rec × (B → Lb)) (C.Rec × (B → Lb)) ℂ →ₗ[ℂ]
      StateSp (B → Lb) H →L[ℂ] StateSp (C.Rec × (B → Lb)) H where
  toFun V := M.cutW c Φ (matB V 1) ∘L (blankI b H).toContinuousLinearMap
  map_add' V V' := by
    rw [matB_add_left, map_add, ContinuousLinearMap.add_comp]
  map_smul' z V := by
    rw [matB_smul_left, map_smul, ContinuousLinearMap.smul_comp]
    rfl

/-- **The bad part of a locally bounded family on one state**: if the fault paths outside `𝒢` have
the total amplitude `e` at the rate `p`, a family of operators that is locally bounded with the rate
`p` has its bad part of norm at most `e` on every state of norm at most `1`. -/
theorem norm_sum_not_mem_le {L : Type} [Fintype L] [DecidableEq L] {𝒢 : Set (Finset L)}
    {p e : ℝ} (he : AmpLE.{w} 𝒢 (fun _ => p) e) {H₀ X : Type w} [NormedAddCommGroup H₀]
    [NormedSpace ℂ H₀] [NormedAddCommGroup X] [InnerProductSpace ℂ X] (W : Finset L → H₀ →L[ℂ] X)
    (hW : IsLocallyBounded W fun _ => p) {h₀ : H₀} (h1 : ‖h₀‖ ≤ 1) [DecidablePred (· ∈ 𝒢)] :
    ‖∑ Φ with Φ ∉ 𝒢, W Φ h₀‖ ≤ e := by
  rw [← _root_.sum_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h1).trans ?_)
  convert he _ W hW

variable {M : HamModel (kitData C b) H r} {c k : ℕ}

omit [CompleteSpace H] in
/-- A family of operators locally bounded with rates at most `p`, on the states with blank cells. -/
theorem isLocallyBounded_comp_blankI
    {F : Finset (Fin (n + 2)) → CoherentTower.Op (C.Rec × (B → Lb)) H} {ρ : Fin (n + 2) → ℝ}
    (hF : IsLocallyBounded F ρ) {p : ℝ} (hρ0 : ∀ l, 0 ≤ ρ l) (hρ : ∀ l, ρ l ≤ p) :
    IsLocallyBounded (fun Φ => F Φ ∘L (blankI b H).toContinuousLinearMap) fun _ => p := by
  intro T
  rw [← ContinuousLinearMap.finsetSum_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _)
      (LinearIsometry.norm_toContinuousLinearMap_le _)).trans
        ((hF T).trans (prod_le_prod₀ (fun i _ => hρ0 i) fun i _ => hρ i)))

/-- **One block of measurements under Hamiltonian noise** (Gottesman, Theorem 15.5 with
Definition 15.2, Lemma 15.6 and Section 15.8.3). Let a Hamiltonian model of a circuit have coupling
terms of norm at most `η`, at most `m` of them at each location, and a time step `c ≥ 1` that
separates the first `k` locations from the others. Let `Dec` decode the fault runs with an operator
`Lg U` inserted before the location `k`, and those of the first `k` locations, to vectors of `S₁ U`
and `P₁` on the bad locations, with the decoded record `δ`, and let the fault paths whose bad
locations are outside `𝒢` have the total amplitude `e` at the rate `m η`. Let `cls ∘ δ` see the
records of the first `k` locations only. If the projections `E v r'` of the block outcome give runs
of the new class `r'` on `𝒢` (`hsupp`), and the runs of the first `k` locations on `𝒢` have the
ideal conditional weights `κ v r'` (`hpure`), then the law of the new class of the final record is
within `8 e + 3 e ^ 2` of the law of the old class times `κ`. -/
theorem sum_abs_step_ham {R R' Rd Sd J Rc L₁ : Type} [Finite R] [DecidableEq R] [Fintype R']
    [DecidableEq R'] [Fintype Rd] [DecidableEq Rd] [Fintype Sd] [DecidableEq Sd] [Fintype J]
    (hM : M.IsStepwise) (hc : ∀ i : Fin (n + 2), M.time i < c ↔ i.val < k) (hcs : c ≤ M.steps)
    (hk : k ≤ n + 2) (hc1 : 1 ≤ c) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount M.cloc M.steps (some i) ≤ m)
    {Dec : (C.Rec × (B → Lb) → ℂ) →ₗ[ℂ] ((Rd × Sd) × J → ℂ)} {δ : C.Rec → Rd}
    (hD : IsRecDecoder (fun p => δ p.1) Prod.fst Dec)
    {Lg : Matrix Sd Sd ℂ →ₗ[ℂ] Matrix (B → Lb) (B → Lb) ℂ} (hL1 : Lg 1 = 1)
    (hLu : ∀ U, Uᴴ * U = 1 → (Lg U)ᴴ * Lg U = 1)
    (hLD : ∀ U ξ, Dec (((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ Lg U) *ᵥ ξ) =
      actFst ((1 : Matrix Rd Rd ℂ) ⊗ₖ U) (Dec ξ))
    {bad : Finset (Fin (n + 2)) → Finset L₁} {f : C.Rec × (B → Lb) → Rc} {g : Rd × Sd → Rc}
    {S₁ : Matrix Sd Sd ℂ → Finset L₁ → Submodule ℂ (Rd × Sd → ℂ)}
    {P₁ : Finset L₁ → Submodule ℂ (Rd × Sd → ℂ)}
    (hcut : ∀ U, IsSpanDecoder (C.cutSpan (Lg U) k) (S₁ U) bad f g J Dec)
    (hpre : IsSpanDecoder (C.prefSpan k) P₁ bad f g J Dec)
    {𝒢 : Set (Finset L₁)} {e : ℝ} (he : AmpLE.{w} {Φ | bad Φ ∈ 𝒢} (fun _ => (m : ℝ) * η) e)
    {cls : Rd → R} {cls' : Rd → R'} {tr : R' → R} (htr : ∀ o, cls o = tr (cls' o))
    (hcls : ∀ o o' : C.Rec, (∀ j : Fin (n + 2), j.val < k → o j = o' j) → cls (δ o) = cls (δ o'))
    {E : R → R' → Matrix Sd Sd ℂ} (hE1 : ∀ v, ∑ r', E v r' = 1)
    (hEm : ∀ v r' r'', (E v r')ᴴ * E v r'' = if r' = r'' then E v r' else 0)
    {κ : R → R' → ℝ} (hκ0 : ∀ v r', 0 ≤ κ v r') (hκ1 : ∀ v, ∑ r', κ v r' ≤ 1)
    (hsupp : ∀ Ω ∈ 𝒢, ∀ v r', ∀ ξ ∈ S₁ (E v r') Ω, ∀ y : Rd × Sd, cls y.1 = v → cls' y.1 ≠ r' →
      ξ y = 0)
    (hpure : ∀ Ω ∈ 𝒢, ∀ Ω' ∈ 𝒢, ∀ ξ ∈ P₁ Ω, ∀ ξ' ∈ P₁ Ω', ∀ v r',
      star ξ ⬝ᵥ ((recD (indOf cls v) * ((1 : Matrix Rd Rd ℂ) ⊗ₖ E v r')) *ᵥ ξ') =
        (κ v r' : ℂ) * (star ξ ⬝ᵥ (recD (indOf cls v) *ᵥ ξ')))
    {h₀ : StateSp (B → Lb) H} (h1 : ‖h₀‖ = 1) :
    ∑ r', |outDistQ (fun p => cls' (δ p.1)) (M.evolution (blankI b H h₀)) r' -
      κ (tr r') r' * outDistQ (fun p => cls (δ p.1)) (M.evolution (blankI b H h₀)) (tr r')| ≤
      8 * e + 3 * e ^ 2 := by
  classical
  have := Fintype.ofFinite R
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have hmul : ∀ X Y : Matrix (C.Rec × (B → Lb)) (C.Rec × (B → Lb)) ℂ,
      matB (X * Y) (1 : H →L[ℂ] H) = matB X 1 * matB Y 1 := fun X Y => by rw [matB_mul, mul_one]
  have hV : ∀ {V : Matrix (C.Rec × (B → Lb)) (C.Rec × (B → Lb)) ℂ}, Vᴴ * V = 1 →
      matB V (1 : H →L[ℂ] H) ∈ unitary (CoherentTower.Op (C.Rec × (B → Lb)) H) :=
    fun hV => matB_one_mem_unitary hV
  -- the two families
  set Pt : Finset (Fin (n + 2)) → StateSp (B → Lb) H →L[ℂ] StateSp (C.Rec × (B → Lb)) H :=
    fun Φ => M.preW c Φ ∘L (blankI b H).toContinuousLinearMap with hPt
  have hsumW : ∀ V, ∑ Φ, M.cutT c Φ V h₀ = M.cutEv c (matB V 1) (blankI b H h₀) := fun V => by
    rw [← M.sum_cutW hcs, LinearMap.sum_apply, _root_.sum_apply]
    rfl
  have hsumP : ∑ Φ, Pt Φ h₀ = M.preEv c (blankI b H h₀) := by
    rw [← M.sum_preW hcs, _root_.sum_apply]
    rfl
  -- the classes of the record before the cut
  have hχ : ∀ v, M.SeesBefore c (indOf (fun o => cls (δ o)) v) := fun v =>
    SeesBefore.of_eq hc fun o o' h => by simp only [indOf, hcls o o' h]
  -- the laws of the decoded records
  have hlaw : ∀ {R₀ : Type} [DecidableEq R₀] (g₀ : Rd → R₀) (Ψ : StateSp (C.Rec × (B → Lb)) H)
      (o : R₀), outDistQ (fun y : Rd × Sd => g₀ y.1) (decI Dec hD.1 Ψ) o =
        outDistQ (fun p : C.Rec × (B → Lb) => g₀ (δ p.1)) Ψ o := fun g₀ Ψ o => by
    change outDistQ _ (decH Dec Ψ) o = _
    rw [outDistQ_decH]
    exact outDistQ_liftH (f := fun p : C.Rec × (B → Lb) => g₀ (δ p.1))
      (g := fun y : Rd × Sd => g₀ y.1) ⟨hD.1, fun p q h => congrArg g₀ (hD.2 p q h)⟩ Ψ o
  have hfin : ∑ Φ, M.cutT c Φ 1 h₀ = M.evolution (blankI b H h₀) := by
    rw [hsumW, matB_one, hM.cutEv_one hcs]
  have h := CausalLaw.sum_abs_step_le hD hL1 hLu hLD (M.cutT c) Pt (fun Φ => bad Φ ∈ 𝒢) h₀
    (e := e) (fun V hV' => ?_) ?_ (fun V hV' => ?_) ?_ (cls := cls) (cls' := fun y => cls' y.1)
    (fun y => htr y.1) (fun v V Φ => ?_) (fun v V => ?_) hE1 hEm (fun Φ hΦ v r' y hv hy => ?_)
    hκ0 hκ1 (fun v r' => ?_)
  · simp only [hfin, hlaw cls, hlaw cls'] at h
    exact h
  · -- the evolution with a unitary operator inserted
    rw [hsumW]
    exact (ContinuousLinearMap.norm_map_of_mem_unitary (hM.cutEv_mem_unitary hcs (hV hV')) _).trans
      (((blankI b H).norm_map h₀).trans h1)
  · -- the evolution before the cut
    rw [hsumP]
    exact (ContinuousLinearMap.norm_map_of_mem_unitary (hM.preEv_mem_unitary hcs) _).trans
      (((blankI b H).norm_map h₀).trans h1)
  · -- the bad part of the evolution with a unitary operator inserted
    have hW : IsLocallyBounded (fun Φ => M.cutT c Φ V) fun _ => (m : ℝ) * η :=
      isLocallyBounded_comp_blankI (hM.isLocallyBounded_cutW hcs hη (hV hV'))
        (fun l => by positivity) fun l => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hm l)) hη0
    convert norm_sum_not_mem_le he _ hW h1.le using 3
  · -- the bad part of the evolution before the cut
    have hW : IsLocallyBounded Pt fun _ => (m : ℝ) * η :=
      isLocallyBounded_comp_blankI (hM.isLocallyBounded_preW hc1 hcs hη)
        (fun l => by positivity) fun l => mul_le_mul_of_nonneg_right
          (Nat.cast_le.2 ((locCount_mono M.cloc hcs _).trans (hm l))) hη0
    convert norm_sum_not_mem_le he _ hW h1.le using 3
  · -- the records before the cut are not changed after it
    change M.cutW c Φ (matB (recDiag (indOf (fun o => cls (δ o)) v) * V) 1) (blankI b H h₀) =
      matB (recDiag (indOf (fun o => cls (δ o)) v)) 1 (M.cutW c Φ (matB V 1) (blankI b H h₀))
    rw [hmul, hM.cutW_recDiag_mul (hχ v) hcs]
    rfl
  · -- the weights of the classes are those at the cut
    rw [hsumW, hsumP]
    change ‖matB (recDiag (indOf (fun o => cls (δ o)) v)) 1
        (M.cutEv c (matB V 1) (blankI b H h₀))‖ =
      ‖matB (recDiag (indOf (fun o => cls (δ o)) v) * V) 1 (M.preEv c (blankI b H h₀))‖
    rw [hM.norm_recDiag_cutEv (hχ v) hcs, hmul]
    rfl
  · -- on the good fault paths the projection gives the new class
    have hmem := (hcut (E v r')).decI_mem
      (hM.cutW_mem_tensSp_cutSpan hc hcs hk (Lg (E v r')) Φ h₀)
    refine Submodule.span_induction (p := fun Ψ _ => Ψ y = 0) ?_ (by simp)
      (fun Ψ Ψ' _ _ h h' => by rw [PiLp.add_apply, h, h', add_zero])
      (fun z Ψ _ h => by rw [PiLp.smul_apply, h, smul_zero]) hmem
    rintro _ ⟨ξ, hξ, h', rfl⟩
    rw [tensV_apply, hsupp _ hΦ v r' ξ hξ y hv hy, zero_smul]
  · -- the state at the cut on the good fault paths has the ideal conditional law
    set s : Set (Rd × Sd → ℂ) := ⋃ Ω ∈ 𝒢, (P₁ Ω : Set (Rd × Sd → ℂ)) with hs
    have hmem : ∀ Φ, bad Φ ∈ 𝒢 →
        decI Dec hD.1 (Pt Φ h₀) ∈ tensSp (StateSp J H) (Submodule.span ℂ s) := fun Φ hΦ =>
      tensSp_mono (fun x hx => Submodule.subset_span (Set.mem_iUnion₂.2 ⟨_, hΦ, hx⟩))
        (hpre.decI_mem (tensSp_mono (C.ampR_reachV_le_prefSpan b k Φ)
          (hM.preW_mem_tensSp_ampR hc hcs Φ h₀)))
    have hz : decI Dec hD.1 (∑ Φ with bad Φ ∈ 𝒢, Pt Φ h₀) ∈
        tensSp (StateSp J H) (Submodule.span ℂ s) := by
      rw [map_sum]
      exact Submodule.sum_mem _ fun Φ hΦ => hmem Φ (mem_filter.1 hΦ).2
    set z := decI Dec hD.1 (∑ Φ with bad Φ ∈ 𝒢, Pt Φ h₀) with hz'
    set N : Matrix (Rd × Sd) (Rd × Sd) ℂ := recD (indOf cls v) * ((1 : Matrix Rd Rd ℂ) ⊗ₖ E v r')
      with hN
    set P : Matrix (Rd × Sd) (Rd × Sd) ℂ := recD (indOf cls v) with hP
    have hG := sum_mul_inner_eq_zero (K := StateSp J H) (N - (κ v r' : ℂ) • P)
      (fun ξ hξ ξ' hξ' => dotProduct_mulVec_eq_zero_of_span _ (fun x hx y hy => by
        obtain ⟨Ω, hΩ, hx⟩ := Set.mem_iUnion₂.1 hx
        obtain ⟨Ω', hΩ', hy⟩ := Set.mem_iUnion₂.1 hy
        rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
          hpure Ω hΩ Ω' hΩ' x hx y hy v r', smul_eq_mul, sub_self]) hξ hξ') hz hz
    have hEp : (E v r')ᴴ * E v r' = E v r' := (hEm v r' r').trans (ite_eq_left rfl)
    have hNN : Nᴴ * N = N := by
      rw [hN, gram_recD_mul_one_kronecker cls v hEp, recD_mul_one_kronecker]
    have hPP : Pᴴ * P = P := by
      rw [hP, conjTranspose_recD_indOf, recD_indOf_mul_self]
    have e1 := norm_sq_matB N z
    have e2 := norm_sq_matB P z
    rw [hNN] at e1
    rw [hPP] at e2
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_mul, e1, e2]
    have e3 : ∑ a, ∑ b, (N - (κ v r' : ℂ) • P) a b * inner ℂ (z a) (z b) =
        ∑ a, ∑ b, N a b * inner ℂ (z a) (z b) -
          (κ v r' : ℂ) * ∑ a, ∑ b, P a b * inner ℂ (z a) (z b) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib,
        mul_sum, mul_assoc]
    rw [e3] at hG
    exact sub_eq_zero.1 hG

end HamNoise.HamModel

/-! ### The simulation by `L` levels of a kit -/

namespace HilbertMB.Kit

open QHam QCoh CoherentTower NonMarkovianModel HamNoise CausalLaw

variable {Lb : ℕ → Type} [∀ m, Fintype (Lb m)] [∀ m, DecidableEq (Lb m)] [∀ m, Inhabited (Lb m)]
  {A : ∀ m, Alphabet (Lb m)} {W Sc Rb : ℕ → Type} [∀ m, Fintype (W m)] [∀ m, DecidableEq (W m)]
  [∀ m, Fintype (Rb m)] [∀ m, DecidableEq (Rb m)] [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)]
  [∀ m, DecidableEq (Sc m)] {Out : Type}
  {K : ∀ m, Kit (A (m + 1)) (A m) (W m) (Sc m) (Rb m)} {fr : ∀ m, (A m).Sh → Bool} {t : ℕ}

/-- **One block of measurements of a circuit simulated by `L` levels, under Hamiltonian noise**
(Gottesman, Theorem 15.5 with Definition 15.2, Lemmas 15.6 and 15.7 and Section 15.8.3). The kits
are fault tolerant with the fragile shapes `fr`, the shapes `Q` idle at every level, and the first
locations of the circuit `s` on its systems, from the beginning and from the location `k` on, have
shapes in `Q`. Let the sums of the fault paths of the simulation with the same bad locations of `s`
be locally bounded with the rates `ρ` for a rate `m η` of the physical locations, and let the fault
paths of `s` outside `𝒢` have the total amplitude `e` at the rates `ρ`. Let the class `cls` of the
record of `s` see its first `k` locations only and be refined by the class `cls'`, and let the
projections `E v r'` of the outcomes of a block of measurements and the weights `κ v r'` satisfy, on
the fault paths of `𝒢`:

* the runs of `s` with `E v r'` before the location `k`, in the records of class `v`, end in the
  records of class `r'`;
* the runs of the first `k` locations of `s`, from any initial state, have the weights `κ v r'` in
  the records of class `v`.

Then for every Hamiltonian model of the simulation with coupling terms of norm at most `η`, at most
`m` of them at each location, and a time step `c ≥ 1` that separates the gadgets of the first `k`
locations of `s` from the others, the law of the class `cls'` of the decoded final record is within
`8 e + 3 e ^ 2` of the law of the class `cls` times `κ`, from every initial state of the physical
systems and the bath. -/
theorem sum_abs_step_levSeq (hK : ∀ m, (K m).IsFTF t (fr (m + 1)))
    (hsz : ∀ m σ, fr (m + 1) σ = true → t + 1 ≤ (K m).ng σ + 2) {Q : ∀ m, (A m).Sh → Prop}
    (hQ : ∀ m σ, Q (m + 1) σ → (K m).Idle (Q m) σ) {L : ℕ} {s : KSpec (A L) Out} {k : ℕ}
    (hk : k ≤ s.n + 2) (hf : s.circ.FirstIn (Q L) 0) (hf' : s.circ.FirstIn (Q L) k)
    {η : ℝ} {m : ℕ} {ρ : Fin (s.n + 2) → ℝ}
    (hq : ∀ (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Wt : Finset (Fin ((levSeq K L s).n + 2)) → E), IsLocallyBounded Wt (fun _ => (m : ℝ) * η) →
        IsLocallyBounded (fun Ω => ∑ Φ with badSeqF K fr t L s Φ = Ω, Wt Φ) ρ)
    {𝒢 : Set (Finset (Fin (s.n + 2)))} {e : ℝ} (he : AmpLE.{w} 𝒢 ρ e)
    {R R' : Type} [Finite R] [DecidableEq R] [Fintype R'] [DecidableEq R']
    {cls : s.circ.Rec → R} {cls' : s.circ.Rec → R'} {tr : R' → R} (htr : ∀ o, cls o = tr (cls' o))
    (hcls : ∀ o o' : s.circ.Rec, (∀ j : Fin (s.n + 2), j.val < k → o j = o' j) → cls o = cls o')
    {E : R → R' → Matrix (s.B → Lb L) (s.B → Lb L) ℂ} (hE1 : ∀ v, ∑ r', E v r' = 1)
    (hEm : ∀ v r' r'', (E v r')ᴴ * E v r'' = if r' = r'' then E v r' else 0)
    {κ : R → R' → ℝ} (hκ0 : ∀ v r', 0 ≤ κ v r') (hκ1 : ∀ v, ∑ r', κ v r' ≤ 1)
    (hsupp : ∀ Ω ∈ 𝒢, ∀ v r', ∀ ξ ∈ s.circ.cutSpan (E v r') k Ω,
      ∀ y : s.circ.Rec × (s.B → Lb L), cls y.1 = v → cls' y.1 ≠ r' → ξ y = 0)
    (hpure : ∀ Ω ∈ 𝒢, ∀ Ω' ∈ 𝒢, ∀ ξ ∈ s.circ.prefSpan k Ω, ∀ ξ' ∈ s.circ.prefSpan k Ω', ∀ v r',
      star ξ ⬝ᵥ ((recD (indOf cls v) * ((1 : Matrix s.circ.Rec s.circ.Rec ℂ) ⊗ₖ E v r')) *ᵥ ξ') =
        (κ v r' : ℂ) * (star ξ ⬝ᵥ (recD (indOf cls v) *ᵥ ξ')))
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
    {b : (levSeq K L s).circ.Rec} {M : HamNoise.HamModel (kitData (levSeq K L s).circ b) H r}
    (hM : M.IsStepwise) {c : ℕ}
    (hc : ∀ i : Fin ((levSeq K L s).n + 2), M.time i < c ↔ i.val < cutSeq K L s k)
    (hcs : c ≤ M.steps) (hc1 : 1 ≤ c) (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount M.cloc M.steps (some i) ≤ m) {h₀ : StateSp ((levSeq K L s).B → Lb 0) H}
    (h1 : ‖h₀‖ = 1) :
    ∑ r', |outDistQ (fun p => cls' (decRSeq K L s p.1)) (M.evolution (blankI b H h₀)) r' -
      κ (tr r') r' * outDistQ (fun p => cls (decRSeq K L s p.1)) (M.evolution (blankI b H h₀))
        (tr r')| ≤ 8 * e + 3 * e ^ 2 := by
  classical
  obtain ⟨J, hJ, Dec, hcut, hpre, hrec, hlog⟩ :=
    exists_seqDec_cut_pref (fr := fr) (t := t) hK hsz hQ L s
  let Lg : Matrix (s.B → Lb L) (s.B → Lb L) ℂ →ₗ[ℂ] _ :=
    ⟨⟨logSeq K L s, logSeq_add K L s⟩, logSeq_smul K L s⟩
  exact HamModel.sum_abs_step_ham hM hc hcs (cutSeq_le K L s hk) hc1 hη hm hrec (Lg := Lg)
    (logSeq_one K L s) (fun U hU => logSeq_isometry K L s hU) hlog
    (fun U => hcut U k hk hf hf') (hpre k hk hf hf') (he.comap _ hq) htr
    (fun o o' h => hcls _ _ (decRSeq_congr K L s k o o' h)) hE1 hEm hκ0 hκ1 hsupp hpure h1

end HilbertMB.Kit

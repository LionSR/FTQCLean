/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Decoding.PauliRecovery
import FTQCLean.Stabilizer.ProductCodes.Homological.Thickening

/-!
# Concealing a register of logical phases

When the noise law is invariant under every logical phase modulo
stabilizers, the exact optimal entanglement fidelity over all quantum
recoveries is `2⁻ᵏ`. The minimum half diamond error is `1 - 2⁻ᵏ`.

On a product with a classical code, independent copies of a noise
law can occupy its information columns simultaneously. Each retains
its local stochastic rate and each concealed logical phase stays
concealed. This applies to the same joint channel, so the entire
logical basis can be tested at once.
-/

open Finset Matrix Capacity IndependentNoise StabCode.PauliRecovery

namespace CSSCode

section Quantum

variable {V X k K : Type} [Fintype V] [DecidableEq V] [Fintype k] [DecidableEq k]
  {C : CSSCode V} {ρ : Finset V → ℝ}

/-- The recovered logical channel when the physical noise applies
the phase pattern `D` with probability `ρ D`. -/
noncomputable def phaseChannel (U : Encoder C.toStabCode.codeSpace k)
    (ρ : Finset V → ℝ) (D : KrausFamily (V → F2) k) :=
  channel U Pauli.ofZ (fun e => ρ (F2.support e)) D

/-- An optimum for both the average-input and worst-case criteria.
The fidelity uses the maximally mixed input with its reference. -/
def PhaseOptimum (U : Encoder C.toStabCode.codeSpace k)
    (ρ : Finset V → ℝ) (s : ℝ) : Prop :=
  (∀ D : KrausFamily (V → F2) k, D.IsTP →
    entFidelity (phaseChannel U ρ D).map ≤ s ∧
      1 - s ≤ diamondNorm ((phaseChannel U ρ D).map - LinearMap.id) / 2) ∧
  ∃ D : KrausFamily (V → F2) k, D.IsTP ∧
    entFidelity (phaseChannel U ρ D).map = s ∧
    diamondNorm ((phaseChannel U ρ D).map - LinearMap.id) / 2 = 1 - s

variable [Fintype X] {H : Matrix X V F2}

theorem phase_success (dec : Decoder (C.zDistProblem H)) :
    CosetDecoding.succProb C.C_Z.toAddSubgroup (fun e => H *ᵥ e)
      (fun e => ρ (F2.support e)) dec.decode =
      ∑ D with (C.zDistProblem H).L *ᵥ dec.residualOfSet D = 0, ρ D := by
  classical
  let e : Finset V ≃ (V → F2) :=
    ⟨F2.indicator, F2.support, F2.support_indicator, F2.indicator_support⟩
  rw [CosetDecoding.succProb, ← Equiv.sum_comp e, sum_filter]
  simp only [e, Equiv.coe_fn_mk, F2.support_indicator, Submodule.mem_toAddSubgroup,
    F2.vec_sub_eq_add, C.zDistProblem_L_mulVec_eq_zero_iff, Decoder.residualOfSet, zDistProblem_H]

variable [Nonempty k]

/-- A consistent syndrome decoder witnesses the best entanglement
fidelity attainable by an unrestricted quantum channel. -/
theorem phase_optimal (U : Encoder C.toStabCode.codeSpace k)
    (hH : LinearCode.ofGenerator H = C.C_X) (hn : ∀ D, 0 ≤ ρ D) (ht : ∑ D, ρ D = 1) :
    ∃ dec : Decoder (C.zDistProblem H), dec.IsConsistent ∧
      PhaseOptimum U ρ (∑ D with (C.zDistProblem H).L *ᵥ dec.residualOfSet D = 0, ρ D) := by
  classical
  let p (e : V → F2) := ρ (F2.support e)
  have hp : ∑ e, p e = 1 :=
    (Equiv.sum_comp (⟨F2.support, F2.indicator, F2.indicator_support,
      F2.support_indicator⟩ : (V → F2) ≃ Finset V) ρ).trans ht
  obtain ⟨Q, hQ⟩ := CosetDecoding.exists_isMaxLikelihood C.C_Z.toAddSubgroup (fun e => H *ᵥ e) p
  let dec : Decoder (C.zDistProblem H) := ⟨Q⟩
  refine ⟨dec, fun v => (hQ v).1, ?_⟩
  rw [← phase_success]
  exact (phase hH).optimal U (phase_syndrome hH) (fun e => hn _) hp hQ

omit [Fintype X] in
/-- A concealed register forces exactly the random-guessing fidelity
against any recovery, even one with no syndrome restriction. -/
theorem HidesPhase.quantum [Finite X] [Fintype K] {lx lz : K → V → F2}
    (h : ∀ i, C.HidesPhase ρ (lz i)) (b : C.IsLogicalBasis lx lz)
    (hH : LinearCode.ofGenerator H = C.C_X) (hn : ∀ D, 0 ≤ ρ D) (ht : ∑ D, ρ D = 1)
    (U : Encoder C.toStabCode.codeSpace k) :
    PhaseOptimum U ρ (1 / 2 ^ C.toStabCode.numLogical) := by
  let _ := Fintype.ofFinite X
  obtain ⟨_, hd, he⟩ := phase_optimal U hH hn ht
  rwa [HidesPhase.success h b ht hH hd] at he

end Quantum

namespace IndependentSets

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {ρ : I → Finset V → ℝ} {p : ℝ}

/-- Place a set in each copy of the same register. -/
def stack (a : I → Finset V) : Finset (V × I) :=
  univ.filter fun x => x.1 ∈ a x.2

omit [DecidableEq I] in
@[simp] theorem mem_stack {a : I → Finset V} {x : V × I} :
    x ∈ stack a ↔ x.1 ∈ a x.2 := by simp [stack]

def slice (T : Finset (V × I)) (i : I) : Finset V :=
  univ.filter fun v => (v, i) ∈ T

theorem sum_card_slice (T : Finset (V × I)) : ∑ i, #(slice T i) = #T := by
  unfold slice
  simp_rw [card_filter]
  rw [sum_comm, ← Fintype.sum_prod_type (f := fun x : V × I => if x ∈ T then 1 else 0)]
  simp

theorem subset_stack {T : Finset (V × I)} {a : I → Finset V} :
    T ⊆ stack a ↔ ∀ i, slice T i ⊆ a i := by
  refine ⟨fun h i v hv => mem_stack.mp (h (mem_filter.mp hv).2), ?_⟩
  rintro h ⟨v, i⟩ hx
  exact mem_stack.mpr (h i (mem_filter.mpr ⟨mem_univ _, hx⟩))

noncomputable def law (ρ : I → Finset V → ℝ) (T : Finset (V × I)) :=
  ∑ a : I → Finset V with stack a = T, ∏ i, ρ i (a i)

open SmallSetFlip in
theorem localStochastic (h : ∀ i, IsLocalStochastic (ρ i) (fun _ => p)) :
    IsLocalStochastic (law ρ) (fun _ => p) := by
  refine IsLocalStochasticSet.isLocalStochastic
    (w := fun a => ∏ i, ρ i (a i)) (X := stack)
    (fun a => prod_nonneg fun i _ => (h i).nonneg (a i)) ?_ ?_
  · rw [← Fintype.prod_sum]
    simp [fun i => (h i).sum_eq_one]
  intro T
  have he : (univ.filter fun a => T ⊆ stack a) =
      Fintype.piFinset (fun i => univ.filter fun x => slice T i ⊆ x) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, subset_stack]
  rw [he, ← sum_card_slice T, ← prod_pow_eq_pow_sum]
  refine le_of_eq_of_le (b := ∏ i, ∑ x with slice T i ⊆ x, ρ i x) ?_ ?_
  · rw [prod_univ_sum]
  · exact prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => (h i).nonneg _)
      fun i _ => by simpa only [prod_const] using (h i).sum_superset_le (slice T i)

omit [DecidableEq V] in
/-- A single-coordinate conditional identity may be summed over
independent draws of all columns. -/
theorem resample (ρ : I → Finset V → ℝ) (i : I) (f g : (I → Finset V) → ℝ)
    (h : ∀ a : I → Finset V,
      ∑ D, ρ i D * f (Function.update a i D) = ∑ D, ρ i D * g (Function.update a i D)) :
    ∑ a, (∏ j, ρ j (a j)) * f a = ∑ a, (∏ j, ρ j (a j)) * g a := by
  let e := (Equiv.piSplitAt i (fun _ => Finset V)).symm
  rw [← Equiv.sum_comp e (fun a => (∏ j, ρ j (a j)) * f a),
    ← Equiv.sum_comp e (fun a => (∏ j, ρ j (a j)) * g a),
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun a _ => ?_
  let b := e (∅, a)
  have he (D : Finset V) : e (D, a) = Function.update b i D := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [e, Equiv.piSplitAt_symm_apply]
    · simp [e, b, Equiv.piSplitAt_symm_apply, hj, Function.update_of_ne]
  let c := ∏ j ∈ univ.erase i, ρ j (b j)
  have hw (D : Finset V) : ∏ j, ρ j (Function.update b i D j) = c * ρ i D := by
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self, mul_comm]
    exact congrArg (· * ρ i D) (prod_congr rfl fun j hj =>
      by rw [Function.update_of_ne (mem_erase.mp hj).1])
  simp_rw [he, hw, mul_assoc, ← mul_sum, h]

end IndependentSets

namespace Thickening

open IndependentSets ProductSlice

variable {V X W Y : Type*} {I : Finset W}

/-- Information columns embed as disjoint copies of the base register. -/
def insertSites (X Y : Type*) (I : Finset W) : V × I ↪ Q V X W Y :=
  ⟨fun x => .inl (x.1, x.2.val), by
    intro x y h
    have hh : (x.1, x.2.val) = (y.1, y.2.val) := Sum.inl.inj h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hh
    exact Prod.ext h₁ (Subtype.ext h₂)⟩

variable [Fintype V] [DecidableEq V] [DecidableEq W] [DecidableEq X] [DecidableEq Y]

def into (X Y : Type*) {I : Finset W} (a : I → Finset V) :=
  (stack a).map (insertSites X Y I)

omit [DecidableEq W] [DecidableEq X] [DecidableEq Y] in
@[simp] theorem mem_into (a : I → Finset V) (v : V) (i : I) :
    Sum.inl (v, i.val) ∈ into X Y a ↔ v ∈ a i :=
  (mem_map' (insertSites X Y I) (a := (v, i))).trans (mem_stack (a := a))

/-- The binary word in the product is the sum of the placed columns. -/
theorem indicator_into (a : I → Finset V) :
    F2.indicator (into X Y a) = ∑ i : I, place X Y i.val (F2.indicator (a i)) := by
  funext q
  rcases q with ⟨v, w⟩ | z
  · by_cases hw : w ∈ I
    · let i : I := ⟨w, hw⟩
      rw [Finset.sum_apply, sum_eq_single i]
      · change F2.indicator (into X Y a) (.inl (v, i.val)) = _
        simp only [F2.indicator_apply, mem_into]
        simp [place, hgpLogicalZ, i]
      · intro j _ h
        have hn : w ≠ j.val := fun he => h (Subtype.ext he.symm)
        simp [place, hgpLogicalZ, hn]
      · simp
    · have hn : Sum.inl (v, w) ∉ into X Y a := by
        rintro h
        obtain ⟨⟨v', i⟩, _, he⟩ := mem_map.mp h
        have e : (v', i.val) = (v, w) := Sum.inl.inj he
        exact hw ((show i.val = w from congrArg Prod.snd e) ▸ i.property)
      have hi (j : I) : w ≠ j.val := fun h => hw (h ▸ j.property)
      simp [place, hgpLogicalZ, hn, hi]
  · simp [place, hgpLogicalZ, into, insertSites, mem_map]

theorem indicator_update (a : I → Finset V) (i : I) (D : Finset V) :
    F2.indicator (into X Y (Function.update a i D)) =
      place X Y i.val (F2.indicator D) +
        ∑ j ∈ univ.erase i, place X Y j.val (F2.indicator (a j)) := by
  rw [indicator_into, ← add_sum_erase _ _ (mem_univ i), Function.update_self]
  exact congrArg (_ + ·) (sum_congr rfl fun j hj =>
    by rw [Function.update_of_ne (mem_erase.mp hj).1])

variable [Fintype W] [Fintype X] [Fintype Y]
  {ρ : I → Finset V → ℝ} {p : ℝ} {C : CSSCode V} {A : Matrix X V F2} {B : Matrix Y W F2}

/-- Independent phase noise on a selected set of columns. -/
noncomputable def parallel (X Y : Type*) [DecidableEq X] [DecidableEq Y] {I : Finset W}
    (ρ : I → Finset V → ℝ) := push (insertSites X Y I) (law ρ)

theorem parallel_ls (hp : 0 ≤ p) (h : ∀ i, IsLocalStochastic (ρ i) (fun _ => p)) :
    IsLocalStochastic (parallel X Y ρ) (fun _ => p) :=
  push_ls _ hp (localStochastic h)

theorem parallel_sum (ρ : I → Finset V → ℝ) (f : (Q V X W Y → F2) → ℝ) :
    ∑ D, parallel X Y ρ D * f (F2.indicator D) =
      ∑ a : I → Finset V, (∏ i, ρ i (a i)) * f (F2.indicator (into X Y a)) := by
  unfold parallel push law
  rw [HidesPhase.expectation _ _ (fun D => f (F2.indicator D)),
    HidesPhase.expectation _ _ (fun T => f (F2.indicator (T.map (insertSites X Y I))))]
  rfl

/-- Independent noise elsewhere cannot reveal a phase hidden in the
chosen column. The other column laws can all be different. -/
theorem parallel_hides (hA : LinearCode.ofGenerator A = C.C_X)
    (hI : (LinearCode.ofCheck B).IsInfoSet I) {i : I} {z : V → F2}
    (h : C.HidesPhase (ρ i) z) :
    (code C A B).HidesPhase (parallel X Y ρ) (place X Y i.val z) := by
  have hj : LinearCode.infoVec hI i i.val = 1 := by simp [LinearCode.infoVec_apply]
  refine ⟨place_dual hA h.logical _, fun he =>
    h.nontrivial ((place_mem_iff hA (LinearCode.infoVec_mem hI i) hj _).mp he), fun f hf => ?_⟩
  rw [parallel_sum _ f, parallel_sum _ (fun u => f (u + place X Y i.val z))]
  refine resample ρ i _ _ fun a => ?_
  let r := ∑ j ∈ univ.erase i, place X Y j.val (F2.indicator (a j))
  have he := h.invariant (fun v => f (r + place X Y i.val v)) (fun u v huv => hf _ _ (by
    rw [add_add_add_comm, F2.vec_add_self, zero_add, ← place_add]
    exact place_mem hA huv i.val))
  simp only [place_add, ← add_assoc] at he
  simp only [indicator_update, add_comm (place X Y i.val (F2.indicator _))]
  exact he

/-- All basis phases stay concealed when the base law conceals every
basis phase and independent copies occupy an information set. -/
theorem parallel_basis (hA : LinearCode.ofGenerator A = C.C_X) (hf : Full A B)
    (hI : (LinearCode.ofCheck B).IsInfoSet I) {K : Type*} [Fintype K] {lx lz : K → V → F2}
    (b : C.IsLogicalBasis lx lz) (h : ∀ (i : I) j, C.HidesPhase (ρ i) (lz j)) :
    ∃ lx' lz' : K × I → Q V X W Y → F2, (code C A B).IsLogicalBasis lx' lz' ∧
      ∀ j, (code C A B).HidesPhase (parallel X Y ρ) (lz' j) :=
  ⟨_, _, basis hA hf hI b, fun j => parallel_hides hA hI (h j.2 j.1)⟩

section Quantum

variable {V X W Y K k : Type} [Fintype V] [Fintype X] [Fintype W] [Fintype Y]
  [DecidableEq V] [DecidableEq W] [DecidableEq X] [DecidableEq Y]
  [Fintype K] [Fintype k] [DecidableEq k] [Nonempty k]
  {I : Finset W} {C : CSSCode V} {A : Matrix X V F2} {B : Matrix Y W F2}
  {ρ : I → Finset V → ℝ} {lx lz : K → V → F2}

/-- The optimum fidelity decays exponentially in the number of
concealed information columns, with no penalty in the physical rate. -/
theorem parallel_optimum (hA : LinearCode.ofGenerator A = C.C_X) (hf : Full A B)
    (hI : (LinearCode.ofCheck B).IsInfoSet I) (b : C.IsLogicalBasis lx lz)
    (h : ∀ (i : I) j, C.HidesPhase (ρ i) (lz j)) (hp : 0 ≤ p)
    (hn : ∀ i, IsLocalStochastic (ρ i) (fun _ => p))
    (U : Encoder (code C A B).toStabCode.codeSpace k) :
    PhaseOptimum U (parallel X Y ρ) (1 / 2 ^ (Fintype.card K * #I)) := by
  obtain ⟨_, _, hb, hs⟩ := parallel_basis hA hf hI b h
  have he := parallel_ls (X := X) (Y := Y) hp hn
  have hq := HidesPhase.quantum hs hb (H := hgpHX A B) rfl he.nonneg he.sum_eq_one U
  rwa [← hb.card_eq, Fintype.card_prod, Fintype.card_coe] at hq

end Quantum

end Thickening

end CSSCode

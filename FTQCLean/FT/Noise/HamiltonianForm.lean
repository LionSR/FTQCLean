/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.General157Ops
import FTQCLean.FT.Noise.HamiltonianPaths

/-!
# The form of the fault paths of the Hamiltonian noise model

The operator of a fault path `Φ` of the Hamiltonian noise (`HamNoise.HamModel.W`) performs the
ideal circuit outside `Φ` (Gottesman, eq. (15.59)). For data whose operators at two locations of one
time step commute (`HamNoise.Interface.IsLocal`), this is stated for the amplitudes: a step with the
coupling switched off outside `Ξ` is the product of the ideal evolutions of its locations outside
`Ξ` and an operator on the locations of the step in `Ξ` and the bath, so the amplitudes can be
followed one location at a time.

## Main definitions

* `HamNoise.Interface.IsLocal`: the locality of the data of a circuit.
* `HamNoise.HamModel.idealOp`: the ideal evolution of a location.

## Main statements

* `HamNoise.HamModel.IsStepwise.W_mem_tensSp`: **the form of the fault paths.**

**Scope restriction (terms continuous during each step):** the form of the fault paths is proved for
terms continuous during each time step, and the coupling acts on a system only during the time steps
in which a location acts on it.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Lemma 15.6, eqs. (15.59)-(15.61).
-/

open Matrix Finset MeasureTheory

namespace HamNoise

open QHam CoherentTower NonMarkovianModel NonMarkovianLimit FaultPathExpansion

/-- **The evolution of a controlled term** over one time step, for a control with any set of
values: only the values on the finite register matter. -/
theorem timeOrderedExp_matB_op_any {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Nonempty X] (c : Cell X Y R) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {N : R → ℝ → Matrix Y Y ℂ}
    (hN : ∀ p, ContinuousOn (N p) (Set.Icc 0 1)) :
    timeOrderedExp (fun s => (matB (c.op fun p => N p s) 1 : CoherentTower.Op X H)) 1 =
      matB (c.op fun p => cellEvol (N p)) 1 := by
  let c' : Cell X Y (Set.range c.ctl) :=
    { get := c.get, set := c.set, ctl := Set.rangeFactorization c.ctl, get_set := c.get_set
      set_get := c.set_get, set_set := c.set_set
      ctl_set := fun x y => Subtype.ext (c.ctl_set x y) }
  have hc : ∀ N : R → Matrix Y Y ℂ, c.op N = c'.op fun p => N p.val := fun N => by
    ext x x'
    rw [Cell.op_apply, Cell.op_apply]
    rfl
  simp only [hc]
  exact c'.timeOrderedExp_matB_op fun p => hN p.val

namespace HamModel

variable {I : Interface} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {r : ℕ} (M : HamModel I H r)

/-! ### The locations of a time step -/

/-- The locations of a time step, in their order. -/
def layer (j : ℕ) : List I.Loc :=
  I.prog.filter fun l => M.time l = j

/-- The locations performed from the time step `j` on, in their order. -/
def rest (j : ℕ) : List I.Loc :=
  I.prog.filter fun l => j ≤ M.time l

theorem rest_zero : M.rest 0 = I.prog :=
  List.filter_eq_self.2 fun _ _ => by simp

theorem rest_steps : M.rest M.steps = [] :=
  List.filter_eq_nil_iff.2 fun l _ => by simpa using M.time_lt l

/-- The locations from the step `j` on are those of the step `j` followed by those after it. -/
theorem rest_eq_append (j : ℕ) : M.rest j = M.layer j ++ M.rest (j + 1) := by
  have key : ∀ l : List I.Loc, l.Pairwise (fun i k => M.time i ≤ M.time k) →
      l.filter (fun i => j ≤ M.time i) =
        l.filter (fun i => M.time i = j) ++ l.filter fun i => j + 1 ≤ M.time i := by
    intro l hl
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.pairwise_cons] at hl
      rw [List.filter_cons, List.filter_cons, List.filter_cons, ih hl.2]
      rcases lt_trichotomy (M.time i) j with h | h | h
      · simp [h.ne, h.not_ge, show ¬ j + 1 ≤ M.time i by omega]
      · simp [h]
      · have h0 : l.filter (fun i => decide (M.time i = j)) = [] :=
          List.filter_eq_nil_iff.2 fun i' hi' => by
            have := hl.1 i' hi'
            simp only [decide_eq_true_eq]
            omega
        simp [h.le, h.ne', show j + 1 ≤ M.time i by omega, h0]
  exact key _ M.time_sorted

/-- **The ideal evolution of a location** over its time step: the evolution of the term of the
parameter read from the configuration. -/
noncomputable def idealOp (l : I.Loc) : Matrix I.X I.X ℂ :=
  (I.cell M.time l).op fun p => cellDyson (M.k l p)

end HamModel

/-- **The locality of the data of a circuit**: every location occurs once in the program, the
operators on the cell and the systems of a location are among those through which it is coupled to
the bath, and these operators of two locations of one time step on disjoint systems commute. -/
structure Interface.IsLocal (I : Interface) : Prop where
  /-- No location occurs twice. -/
  nodup : I.prog.Nodup
  /-- Every location occurs. -/
  complete : ∀ l, l ∈ I.prog
  /-- The operators on the cell and the systems of a location are operators at this location. -/
  op_mem : ∀ time l N, (I.cell time l).op N ∈ I.coup time l
  /-- The operators at two locations of one time step commute. -/
  commute : ∀ (time : I.Loc → ℕ) l l', l ≠ l' → time l = time l' →
    Disjoint (I.supp l) (I.supp l') → ∀ A ∈ I.coup time l, ∀ B ∈ I.coup time l', Commute A B

namespace HamModel

variable {I : Interface} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {r : ℕ} (M : HamModel I H r)

/-! ### The form of the fault paths -/

section Form

variable (Ξ : Finset (Option I.Loc))

/-- The algebra generated by the operators at the locations of a list that lie in `Ξ`. -/
def badAlg : List I.Loc → Subalgebra ℂ (Matrix I.X I.X ℂ)
  | [] => ⊥
  | i :: l => (if some i ∈ Ξ then I.coup M.time i else ⊥) ⊔ badAlg l

/-- The product of the ideal evolutions of the locations of a list outside `Ξ`. -/
noncomputable def goodEv (l : List I.Loc) : Matrix I.X I.X ℂ :=
  (l.map fun i => if some i ∈ Ξ then 1 else M.idealOp i).prod

theorem coup_le_badAlg {l : List I.Loc} {i : I.Loc} (hi : i ∈ l) (h : some i ∈ Ξ) :
    I.coup M.time i ≤ M.badAlg Ξ l := by
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    rcases List.mem_cons.1 hi with rfl | hi
    · rw [badAlg, ite_eq_left h]
      exact le_sup_left
    · exact (ih hi).trans le_sup_right

variable {M}

/-- The operators at two locations of one time step commute. -/
theorem commute_coup (hI : I.IsLocal) {i k : I.Loc} (hik : i ≠ k) (ht : M.time i = M.time k)
    {A B : Matrix I.X I.X ℂ} (hA : A ∈ I.coup M.time i) (hB : B ∈ I.coup M.time k) :
    Commute A B := by
  refine hI.commute M.time i k hik ht ?_ A hA B hB
  have hs : Std.Symm fun l l' => M.time l = M.time l' → Disjoint (I.supp l) (I.supp l') :=
    ⟨fun _ _ h e => (h e.symm).symm⟩
  exact M.disjoint.forall (hI.complete i) (hI.complete k) hik ht

/-- The operators at a location commute with those at the other locations of its step. -/
theorem commute_badAlg (hI : I.IsLocal) {i : I.Loc} {A : Matrix I.X I.X ℂ}
    (hA : A ∈ I.coup M.time i) {l : List I.Loc}
    (hl : ∀ k ∈ l, some k ∈ Ξ → i ≠ k ∧ M.time i = M.time k) {Y : Matrix I.X I.X ℂ}
    (hY : Y ∈ M.badAlg Ξ l) : Commute A Y := by
  have key : M.badAlg Ξ l ≤ Subalgebra.centralizer ℂ {A} := by
    clear hY
    induction l with
    | nil => exact bot_le
    | cons k l ih =>
      refine sup_le ?_ (ih fun k' hk' => hl k' (List.mem_cons_of_mem _ hk'))
      split_ifs with hk
      · intro B hB
        rw [Subalgebra.mem_centralizer_iff]
        rintro _ rfl
        obtain ⟨h1, h2⟩ := hl k List.mem_cons_self hk
        exact commute_coup hI h1 h2 hA hB
      · exact bot_le
  exact (Subalgebra.mem_centralizer_iff ℂ).1 (key hY) A rfl

variable {Ξ}

/-- **The amplitudes of a run, one location at a time.** Let `S l` be the amplitudes before the
last locations `l`, let the ideal evolution of a location outside `Ξ`, and every operator at a
location of `Ξ`, map `S (i :: l)` into `S l`. Then the product of the ideal evolutions of the
locations of a list of one time step outside `Ξ` and an operator at the others maps the amplitudes
before the list to those after it. -/
theorem goodEv_mul_mulVec_mem (hI : I.IsLocal) {S : List I.Loc → Submodule ℂ (I.X → ℂ)}
    (hgood : ∀ pre i l, pre ++ i :: l = I.prog → some i ∉ Ξ → ∀ ξ ∈ S (i :: l),
      M.idealOp i *ᵥ ξ ∈ S l)
    (hbad : ∀ pre i l, pre ++ i :: l = I.prog → some i ∈ Ξ → ∀ A ∈ I.coup M.time i,
      ∀ ξ ∈ S (i :: l), A *ᵥ ξ ∈ S l) {l₁ l₂ pre : List I.Loc}
    (hl : pre ++ (l₁ ++ l₂) = I.prog)
    (ht : ∀ i ∈ l₁, ∀ k ∈ l₁, M.time i = M.time k) {Y : Matrix I.X I.X ℂ}
    (hY : Y ∈ M.badAlg Ξ l₁) {ξ : I.X → ℂ} (hξ : ξ ∈ S (l₁ ++ l₂)) :
    (M.goodEv Ξ l₁ * Y) *ᵥ ξ ∈ S l₂ := by
  have hev : ∀ i, M.idealOp i ∈ I.coup M.time i := fun i => hI.op_mem M.time i _
  induction l₁ generalizing pre Y ξ with
  | nil =>
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hY
    rw [goodEv, List.map_nil, List.prod_nil, one_mul, Algebra.algebraMap_eq_smul_one, smul_mulVec,
      one_mulVec]
    exact Submodule.smul_mem _ c hξ
  | cons i l ih =>
    have hnd := hI.nodup
    rw [← hl, List.nodup_append, List.cons_append, List.nodup_cons] at hnd
    have hil : ∀ k ∈ l, i ≠ k ∧ M.time i = M.time k := fun k hk =>
      ⟨fun h => hnd.2.1.1 (h ▸ List.mem_append_left _ hk),
        ht i List.mem_cons_self k (List.mem_cons_of_mem _ hk)⟩
    set A₀ : Subalgebra ℂ (Matrix I.X I.X ℂ) := if some i ∈ Ξ then I.coup M.time i else ⊥ with hA₀
    set e₀ : Matrix I.X I.X ℂ := if some i ∈ Ξ then 1 else M.idealOp i with he₀
    have hA₀i : A₀ ≤ I.coup M.time i := by
      rw [hA₀]
      split_ifs
      exacts [le_rfl, bot_le]
    have he₀i : e₀ ∈ I.coup M.time i := by
      rw [he₀]
      split_ifs
      exacts [(I.coup M.time i).one_mem, hev i]
    have hstep : ∀ A ∈ A₀, ∀ ξ ∈ S (i :: (l ++ l₂)), (e₀ * A) *ᵥ ξ ∈ S (l ++ l₂) := by
      intro A hA ξ hξ
      by_cases h : some i ∈ Ξ
      · rw [he₀, ite_eq_left h, one_mul]
        rw [hA₀, ite_eq_left h] at hA
        exact hbad pre i _ hl h A hA ξ hξ
      · rw [hA₀, ite_eq_right h] at hA
        obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hA
        rw [he₀, ite_eq_right h, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
          smul_mulVec]
        exact Submodule.smul_mem _ c (hgood pre i _ hl h ξ hξ)
    have hG : Commute e₀ (M.goodEv Ξ l) := by
      refine Commute.list_prod_right _ _ fun B hB => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hB
      split_ifs
      · exact Commute.one_right _
      · exact commute_coup hI (hil k hk).1 (hil k hk).2 he₀i (hev k)
    have hY' := mem_mul_of_mem_sup
      (fun a ha b hb => commute_badAlg Ξ hI (hA₀i ha) (fun k hk _ => hil k hk) hb) hY
    have hl' : (pre ++ [i]) ++ (l ++ l₂) = I.prog := by
      rw [← hl]
      simp
    have ht' : ∀ i ∈ l, ∀ k ∈ l, M.time i = M.time k := fun i hi k hk =>
      ht i (List.mem_cons_of_mem _ hi) k (List.mem_cons_of_mem _ hk)
    refine Submodule.mul_induction_on (C := fun Y => (M.goodEv Ξ (i :: l) * Y) *ᵥ ξ ∈ S l₂) hY'
      (fun B hB A hA => ?_) fun Y Y' h h' => ?_
    · have e : M.goodEv Ξ (i :: l) * (B * A) = M.goodEv Ξ l * B * (e₀ * A) := by
        rw [show M.goodEv Ξ (i :: l) = e₀ * M.goodEv Ξ l from List.prod_cons, hG.eq,
          mul_assoc, ← mul_assoc e₀ B A,
          (commute_badAlg Ξ hI he₀i (fun k hk _ => hil k hk) hB).eq]
        simp only [mul_assoc]
      rw [e, ← mulVec_mulVec]
      exact ih hl' ht' hB (hstep A hA ξ hξ)
    · rw [mul_add, add_mulVec]
      exact Submodule.add_mem _ h h'

variable (Ξ)

namespace IsStepwise

/-- The term of a location is continuous during its step. -/
theorem continuousOn_matB_term (hM : M.IsStepwise) (l : I.Loc) :
    ContinuousOn (fun s => (matB (M.term l s) 1 : CoherentTower.Op I.X H)) (Set.Icc 0 1) :=
  (continuous_matB_left 1).comp_continuousOn (Cell.continuousOn_op _ (hM.k_continuousOn l))

/-- The evolution of the term of a location over its step is its ideal evolution. -/
theorem timeOrderedExp_term [Nontrivial H] [Nonempty I.X] (hM : M.IsStepwise) (l : I.Loc) :
    timeOrderedExp (fun s => (matB (M.term l s) 1 : CoherentTower.Op I.X H)) 1 =
      matB (M.idealOp l) 1 := by
  have h : (fun s => (matB (M.term l s) 1 : CoherentTower.Op I.X H)) =
      fun s => matB ((I.cell M.time l).op fun p => M.k l p s) 1 := rfl
  rw [h, timeOrderedExp_matB_op_any _ fun p => hM.k_continuousOn l p]
  simp only [idealOp, cellDyson_eq_cellEvol (hM.k_continuousOn l _)]

/-- **The evolution of one time step with the coupling switched off outside `Ξ`** is the product of
the ideal evolutions of the locations of the step outside `Ξ` and an operator at the locations of
the step in `Ξ` and on the bath. -/
theorem exists_stepEvol_eq [Nontrivial H] [Nonempty I.X]
    (hM : M.IsStepwise) (hI : I.IsLocal) {j : ℕ} (hj : j < M.steps) :
    ∃ Y ∈ tensAlg H (M.badAlg Ξ (M.layer j)),
      timeOrderedExp (fun s => ∑ i, blockTerms M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc Ξ j i s)
        1 = matB (M.goodEv Ξ (M.layer j)) 1 * Y := by
  have hmem_layer : ∀ {i}, i ∈ M.layer j ↔ M.time i = j := by simp [layer, hI.complete]
  have hnd : (M.layer j).Nodup := hI.nodup.filter _
  have hterm : ∀ i s, M.term i s ∈ I.coup M.time i := fun i s => hI.op_mem M.time i _
  set 𝒴 := tensAlg H (M.badAlg Ξ (M.layer j)) with h𝒴
  obtain ⟨gB, hgBc, hgB⟩ := hM.matB_HB_stepwise j hj
  choose g hgc hg using fun a => hM.hSB_stepwise a j hj
  let kt : I.Loc → ℝ → CoherentTower.Op I.X H := fun i s => matB (M.term i s) 1
  let X₁ : I.Loc → ℝ → CoherentTower.Op I.X H := fun i s => if some i ∈ Ξ then 0 else kt i s
  let Y₁ : I.Loc → ℝ → CoherentTower.Op I.X H := fun i s => if some i ∈ Ξ then kt i s else 0
  let G : ℝ → CoherentTower.Op I.X H := fun s => ((M.layer j).map fun i => X₁ i s).sum
  let Y : ℝ → CoherentTower.Op I.X H := fun s => ((M.layer j).map fun i => Y₁ i s).sum + gB s +
    ∑ a, if M.cloc j a ∈ Ξ then g a s else 0
  have hX₁c : ∀ i, ContinuousOn (X₁ i) (Set.Icc 0 1) := fun i => by
    by_cases h : some i ∈ Ξ
    · simp only [X₁, h, ite_true]
      exact continuousOn_const
    · simp only [X₁, h, ite_false]
      exact hM.continuousOn_matB_term i
  have hY₁c : ∀ i, ContinuousOn (Y₁ i) (Set.Icc 0 1) := fun i => by
    by_cases h : some i ∈ Ξ
    · simp only [Y₁, h, ite_true]
      exact hM.continuousOn_matB_term i
    · simp only [Y₁, h, ite_false]
      exact continuousOn_const
  have hGc : ContinuousOn G (Set.Icc 0 1) := continuousOn_list_sum _ fun i _ => hX₁c i
  have hYc : ContinuousOn Y (Set.Icc 0 1) := by
    refine ((continuousOn_list_sum _ fun i _ => hY₁c i).add hgBc).add
      (continuousOn_finsetSum _ fun a _ => ?_)
    by_cases h : M.cloc j a ∈ Ξ
    · simp only [h, ite_true]
      exact hgc a
    · simp only [h, ite_false]
      exact continuousOn_const
  have hYmem : ∀ s ∈ Set.Ico (0 : ℝ) 1, Y s ∈ 𝒴 := by
    intro s hs
    refine add_mem (add_mem (Subalgebra.list_sum_mem _ ?_) ?_) (sum_mem fun a _ => ?_)
    · rintro _ hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
      by_cases h : some i ∈ Ξ
      · simp only [Y₁, h, ite_true]
        exact matB_mem_tensAlg (M.coup_le_badAlg Ξ hi h (hterm i s)) 1
      · simp only [Y₁, h, ite_false]
        exact zero_mem _
    · rw [← hgB hs]
      exact matB_mem_tensAlg (one_mem _) _
    · split_ifs with ha
      · rw [← hg a hs]
        cases hc : M.cloc j a with
        | none =>
          simp only [M.cloc_none j hj a hc s hs]
          exact zero_mem _
        | some i =>
          obtain ⟨ht, hmem⟩ := M.cloc_some j hj a i hc
          exact tensAlg_mono (M.coup_le_badAlg Ξ (hmem_layer.2 ht) (hc ▸ ha)) (hmem s hs)
      · exact zero_mem _
  have hne : ∀ i ∈ M.layer j, ∀ k ∈ M.layer j, M.time i = M.time k := fun i hi k hk =>
    (hmem_layer.1 hi).trans (hmem_layer.1 hk).symm
  have hcomm : ∀ i ∈ M.layer j, some i ∉ Ξ → ∀ s, ∀ T ∈ 𝒴, Commute (kt i s) T := by
    intro i hi h s T hT
    exact commute_matB_tensAlg (fun Y hY => commute_badAlg Ξ hI (hterm i s)
      (fun k hk hkΞ => ⟨fun e => h (e ▸ hkΞ), hne i hi k hk⟩) hY) hT
  have hGY : ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ s' ∈ Set.Ico (0 : ℝ) 1, Commute (G s) (Y s') := by
    intro s _ s' hs'
    refine Commute.list_sum_left _ _ fun _ hm => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    by_cases h : some i ∈ Ξ
    · simp only [X₁, h, ite_true]
      exact Commute.zero_left _
    · simp only [X₁, h, ite_false]
      exact hcomm i hi h s _ (hYmem s' hs')
  have hgen : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      ∑ i, blockTerms M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc Ξ j i s = G s + Y s := by
    intro s hs
    simp only [blockTerms, sum_fullTerms]
    have hS : M.HS (j + s) = ((M.layer j).map fun i => kt i s).sum := by
      have hl : (M.layer j).toFinset = univ.filter fun i => M.time i = j := by
        ext i
        simp [hmem_layer]
      rw [M.HS_add j hs, ← hl, List.sum_toFinset _ hnd]
    have hsplit : ((M.layer j).map fun i => kt i s).sum =
        ((M.layer j).map fun i => X₁ i s).sum + ((M.layer j).map fun i => Y₁ i s).sum := by
      rw [← List.sum_map_add]
      refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
      by_cases h : some i ∈ Ξ <;> simp [X₁, Y₁, h]
    have hsum : (∑ a, if M.cloc j a ∈ Ξ then M.hSB a (j + s) else 0) =
        ∑ a, if M.cloc j a ∈ Ξ then g a s else 0 :=
      sum_congr rfl fun a _ => by rw [show M.hSB a (j + s) = g a s from hg a hs]
    rw [hS, show matB 1 (M.HB (j + s)) = gB s from hgB hs, hsum, hsplit]
    simp only [G, Y]
    abel
  have hG : timeOrderedExp G 1 = matB (M.goodEv Ξ (M.layer j)) 1 := by
    have hpw : ((M.layer j).map X₁).Pairwise fun X Y =>
        ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ s' ∈ Set.Ico (0 : ℝ) 1, Commute (X s) (Y s') := by
      rw [List.pairwise_map]
      refine hnd.imp_of_mem fun {i k} hi hk hik s _ s' _ => ?_
      by_cases h : some i ∈ Ξ
      · simp only [X₁, h, ite_true]
        exact Commute.zero_left _
      by_cases h' : some k ∈ Ξ
      · simp only [X₁, h', ite_true]
        exact Commute.zero_right _
      · simp only [X₁, h, h', ite_false]
        exact commute_matB (commute_coup hI hik (hne i hi k hk) (hterm i s) (hterm k s')) 1
    have h := timeOrderedExp_list_sum_of_commute zero_le_one ((M.layer j).map X₁)
      (fun _ hm => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 hm; exact hX₁c i) hpw
    simp only [List.map_map, Function.comp_def] at h
    refine h.trans ?_
    rw [goodEv, ← matA_apply, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    by_cases h : some i ∈ Ξ
    · simp only [Function.comp_apply, X₁, h, ite_true, map_one]
      rw [timeOrderedExp_const _ zero_le_one]
      simp [stepExp]
    · simp only [Function.comp_apply, X₁, h, ite_false]
      exact hM.timeOrderedExp_term i
  refine ⟨timeOrderedExp Y 1, timeOrderedExp_mem (isClosed_tensAlg _) zero_le_one hYc hYmem, ?_⟩
  rw [timeOrderedExp_congr_Ico (G := fun s => G s + Y s) hgen,
    timeOrderedExp_add_of_commute zero_le_one hGc hYc hGY, hG]

/-- **The form of the evolution over the time steps from `a` to `a + n`** with the coupling switched
off outside `Ξ`: it maps the states with amplitudes before the locations from the step `a` on to the
states with amplitudes before the locations from the step `a + n` on. -/
theorem stepEvolution_tprod_mem_tensSp [Nontrivial H] [Nonempty I.X]
    (hM : M.IsStepwise) (hI : I.IsLocal) {S : List I.Loc → Submodule ℂ (I.X → ℂ)}
    (hgood : ∀ pre i l, pre ++ i :: l = I.prog → some i ∉ Ξ → ∀ ξ ∈ S (i :: l),
      M.idealOp i *ᵥ ξ ∈ S l)
    (hbad : ∀ pre i l, pre ++ i :: l = I.prog → some i ∈ Ξ → ∀ A ∈ I.coup M.time i,
      ∀ ξ ∈ S (i :: l), A *ᵥ ξ ∈ S l) {a n : ℕ} (han : a + n ≤ M.steps) {Ψ : StateSp I.X H}
    (hΨ : Ψ ∈ tensSp H (S (M.rest a))) :
    tprod (fun j => timeOrderedExp (fun s => ∑ i,
      blockTerms M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc Ξ (a + j) i s) 1) n Ψ ∈
        tensSp H (S (M.rest (a + n))) := by
  have hpre : ∀ j, ∃ pre, pre ++ M.rest j = I.prog := by
    intro j
    induction j with
    | zero => exact ⟨[], M.rest_zero⟩
    | succ j ih =>
      obtain ⟨pre, h⟩ := ih
      exact ⟨pre ++ M.layer j, by rw [← h, M.rest_eq_append j, List.append_assoc]⟩
  induction n with
  | zero => exact hΨ
  | succ n ih =>
    obtain ⟨Y, hY, e⟩ := hM.exists_stepEvol_eq Ξ hI (show a + n < M.steps by omega)
    obtain ⟨pre, hpre⟩ := hpre (a + n)
    rw [M.rest_eq_append (a + n)] at hpre
    have h := ih (by omega)
    rw [M.rest_eq_append (a + n)] at h
    have ht : ∀ i ∈ M.layer (a + n), M.time i = a + n := by simp [layer]
    rw [tprod_succ, mul_apply_eq_comp, e]
    exact matB_mul_mem_tensSp (fun B hB ξ hξ => goodEv_mul_mulVec_mem hI hgood hbad hpre
      (fun i hi k hk => (ht i hi).trans (ht k hk).symm) hB hξ) hY h

/-- **The form of the evolution with the coupling switched off outside `Ξ`**: it maps the states
with amplitudes before all locations to the states with amplitudes after them. -/
theorem switchedEvolution_mem_tensSp [Nontrivial H] [Nonempty I.X]
    (hM : M.IsStepwise) (hI : I.IsLocal) {S : List I.Loc → Submodule ℂ (I.X → ℂ)}
    (hgood : ∀ pre i l, pre ++ i :: l = I.prog → some i ∉ Ξ → ∀ ξ ∈ S (i :: l),
      M.idealOp i *ᵥ ξ ∈ S l)
    (hbad : ∀ pre i l, pre ++ i :: l = I.prog → some i ∈ Ξ → ∀ A ∈ I.coup M.time i,
      ∀ ξ ∈ S (i :: l), A *ᵥ ξ ∈ S l) {Ψ : StateSp I.X H} (hΨ : Ψ ∈ tensSp H (S I.prog)) :
    switchedEvolution M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc M.steps Ξ Ψ ∈
      tensSp H (S []) := by
  have h := hM.stepEvolution_tprod_mem_tensSp Ξ hI hgood hbad (Nat.zero_add M.steps).le
    (M.rest_zero ▸ hΨ)
  simp only [Nat.zero_add, M.rest_steps] at h
  exact h

end IsStepwise

end Form

variable {M}

/-- **The form of the fault paths of the model** (eq. (15.59)): let `S Φ l` be the amplitudes of the
fault runs on `Φ` before the last locations `l`, growing with `Φ`, such that the ideal evolution of
a location outside `Φ`, and every operator at a location of `Φ`, map `S Φ (i :: l)` into `S Φ l`.
Then the fault-path operator of `Φ` maps the states with amplitudes before all locations to the
states with the amplitudes of the complete fault runs on `Φ`. -/
theorem IsStepwise.W_mem_tensSp [Nonempty I.X] (hM : M.IsStepwise)
    (hI : I.IsLocal) {S : Finset I.Loc → List I.Loc → Submodule ℂ (I.X → ℂ)}
    (hmono : ∀ Φ Φ', Φ ⊆ Φ' → S Φ [] ≤ S Φ' [])
    (hgood : ∀ Φ pre i l, pre ++ i :: l = I.prog → i ∉ Φ → ∀ ξ ∈ S Φ (i :: l),
      M.idealOp i *ᵥ ξ ∈ S Φ l)
    (hbad : ∀ Φ pre i l, pre ++ i :: l = I.prog → i ∈ Φ → ∀ A ∈ I.coup M.time i,
      ∀ ξ ∈ S Φ (i :: l), A *ᵥ ξ ∈ S Φ l) {Ψ : StateSp I.X H}
    (hΨ : ∀ Φ, Ψ ∈ tensSp H (S Φ I.prog)) (Φ : Finset I.Loc) : M.W Φ Ψ ∈ tensSp H (S Φ []) := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · rw [show M.W Φ Ψ = 0 from PiLp.ext fun _ => Subsingleton.elim _ _]
    exact Submodule.zero_mem _
  rw [hM.W_eq_limitW, limitW, _root_.sum_apply]
  refine Submodule.sum_mem _ fun Ξ hΞ => ?_
  have hΞ' := mem_powerset.1 hΞ
  have hmem : ∀ i, i ∈ Finset.eraseNone Ξ ↔ some i ∈ Ξ := fun i => Finset.mem_eraseNone
  have hsub : Finset.eraseNone Ξ ⊆ Φ := fun i hi => by
    simpa using hΞ' ((hmem i).1 hi)
  have h := hM.switchedEvolution_mem_tensSp Ξ hI (S := S (Finset.eraseNone Ξ))
    (fun pre i l hl hi => hgood _ pre i l hl fun h => hi ((hmem i).1 h))
    (fun pre i l hl hi => hbad _ pre i l hl ((hmem i).2 hi)) (hΨ _)
  exact tensSp_mono (hmono _ _ hsub) (zsmul_mem h _)

end HamModel

end HamNoise

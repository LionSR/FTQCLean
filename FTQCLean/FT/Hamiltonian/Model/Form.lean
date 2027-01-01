/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent.General157Ops
import FTQCLean.FT.Hamiltonian.Model.Paths

/-!
# Lemma 15.6 for the Hamiltonian noise model

The evolution of a computer coupled to a bath is a sum of operators `W_Φ`, one for every set `Φ` of
locations, that perform the ideal circuit outside `Φ`; with coupling terms of norm at most `η` and
at most `m` of them at a location, `‖W_Φ‖ ≤ (m η) ^ |Φ|`, and the same bound holds for the sum of
the `W_Ξ` over the `Ξ ⊇ Φ`. This is Lemma 15.6, proved here in one statement
(`HamNoise.HamModel.IsRegular.faultPathExpansion`) for every model of the Hamiltonian noise
(`HamNoise.HamModel`): the bath is any Hilbert space, and the terms are integrable in time, the
condition under which the evolution exists as a Dyson series.

"Performs the ideal circuit outside `Φ`" means: the operator is a combination of products over the
time steps, later steps to the left, of the ideal evolutions of the locations of the step outside
`Φ` and an operator on the locations of the step in `Φ` and the bath
(`HamNoise.HamModel.idealOutside`). It is proved for data whose operators at two locations of one
time step commute (`HamNoise.Interface.IsLocal`): the evolution of a step with the coupling
switched off outside `Φ` is such a product. The amplitudes of a state can then be followed one
location at a time (`HamNoise.HamModel.IsRegular.W_mem_tensSp`, eq. (15.59)).

## Main definitions

* `HamNoise.Interface.IsLocal`: the locality of the data of a circuit.
* `HamNoise.HamModel.idealOp`: the ideal evolution of a location.
* `HamNoise.HamModel.idealOutside`: the operators that perform the ideal circuit outside a set of
  locations.

## Main statements

* `HamNoise.HamModel.IsRegular.faultPathExpansion`: **Lemma 15.6.**
* `HamNoise.HamModel.IsRegular.W_mem_idealOutside`: a fault-path operator performs the ideal
  circuit outside its fault path.
* `HamNoise.HamModel.IsRegular.W_mem_tensSp`: **the form of the fault paths**, for the amplitudes;
  `HamNoise.HamModel.IsRegular.W_mem_tensSp_of_le`: with larger algebras of the locations.
* `HamNoise.HamModel.IsRegular.exists_stepEvol_eq_of_mem`,
  `HamNoise.HamModel.IsStepwise.stepEvolution_tprod_mem_tensSp_of_mem`: the evolution of a time
  step, and the amplitudes after several steps, for coupling terms that may act at several
  locations at once.

The theorems on the evolution of a model,
`HamNoise.HamModel.IsRegular.faultPathExpansion`, `HamNoise.HamModel.IsRegular.W_mem_idealOutside`,
`HamNoise.HamModel.IsRegular.W_mem_tensSp`,
`HamNoise.HamModel.IsRegular.regEvolution_mem_idealOutside`,
`HamNoise.HamModel.IsRegular.exists_stepEvol_eq` and
`HamNoise.HamModel.IsStepwise.stepEvolution_tprod_mem_tensSp`, take the Hamiltonian of the bath to
be a bounded operator at every time, integrable in time for the operator norm; Definition 15.2
asks nothing of it. For any other dynamics of the bath Lemma 15.6 is
`HamNoise.HamModel.faultPathExpansion_bathEvolution` (`FTQCLean.FT.Hamiltonian.Model.BathDynamics`),
through the interaction picture of the bath. The statements on the data and the schedule
(`HamNoise.Interface.IsLocal`, `HamNoise.HamModel.tprod_mem_tensSp`,
`HamNoise.HamModel.apply_mem_tensSp_of_mem_idealOutside`) do not involve the bath Hamiltonian.

The coupling acts on a system only during the time steps in which a location acts on it, as in the
proof of Lemma 15.6 (pp. 309-310); a waiting system is coupled through a wait location
(Definition 10.1, item 3).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Lemma 15.6, eqs. (15.39)-(15.42), (15.59)-(15.61).
-/

open Matrix Finset MeasureTheory

namespace HamNoise

open QHam CoherentTower NonMarkovianModel NonMarkovianLimit FaultPathExpansion

/-- **The evolution of a controlled term** with integrable entries over one time step, for a control
with any set of values: only the values on the finite register matter. -/
theorem dysonExp_matB_op_any {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (c : Cell X Y R) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N : R → ℝ → Matrix Y Y ℂ}
    (hN : ∀ p a b, IntegrableOn (fun t => N p t a b) (Set.Icc 0 1)) :
    dysonExp (fun s => (matB (c.op fun p => N p s) 1 : CoherentTower.Op X H)) 1 =
      matB (c.op fun p => cellDyson (N p)) 1 := by
  let c' : Cell X Y (Set.range c.ctl) :=
    { get := c.get, set := c.set, ctl := Set.rangeFactorization c.ctl, get_set := c.get_set
      set_get := c.set_get, set_set := c.set_set
      ctl_set := fun x y => Subtype.ext (c.ctl_set x y) }
  have hc : ∀ N : R → Matrix Y Y ℂ, c.op N = c'.op fun p => N p.val := fun N => by
    ext x x'
    rw [Cell.op_apply, Cell.op_apply]
    rfl
  simp only [hc]
  exact c'.dysonExp_matB_op fun p => hN p.val

/-- The evolution over one time step of a generator with values in an algebra of matrices lies in
this algebra. -/
theorem cellDyson_mem {Y : Type} [Fintype Y] [DecidableEq Y] {𝒮 : Subalgebra ℂ (Matrix Y Y ℂ)}
    {k : ℝ → Matrix Y Y ℂ} (hk : ∀ a b, IntegrableOn (fun t => k t a b) (Set.Icc 0 1))
    (h : ∀ s, k s ∈ 𝒮) : cellDyson k ∈ 𝒮 := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · rw [Subsingleton.elim (cellDyson k) 0]
    exact zero_mem _
  let e : Matrix Y Y ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ Y) :=
    toEuclideanCLM (n := Y) (𝕜 := ℂ)
  have hS : dysonExp (fun s => e (k s)) 1 ∈ 𝒮.map e.toAlgEquiv.toAlgHom :=
    dysonExp_mem (Submodule.isClosed_of_finiteDimensional
      (𝒮.map e.toAlgEquiv.toAlgHom).toSubmodule) zero_le_one
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
        (integrableOn_of_entries e.toAlgEquiv.toLinearMap hk)) fun s _ => ⟨k s, h s, rfl⟩
  obtain ⟨N, hN, he⟩ := hS
  have h' : cellDyson k = N := (congrArg e.symm he).symm.trans (e.symm_apply_apply N)
  rwa [h']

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

/-- The algebra generated by the matrices allowed as terms of a location. -/
def Interface.termAlg (I : Interface) (l : I.Loc) :
    Subalgebra ℂ (Matrix (I.O l × I.Y l) (I.O l × I.Y l) ℂ) :=
  Algebra.adjoin ℂ {k | I.IsTerm l k}

/-- **The locality of the data of a circuit**: every location occurs once in the program, the
operators of the terms of a location are among those through which it is coupled to the bath, and
these operators of two locations of one time step on disjoint systems commute. -/
structure Interface.IsLocal (I : Interface) : Prop where
  /-- No location occurs twice. -/
  nodup : I.prog.Nodup
  /-- Every location occurs. -/
  complete : ∀ l, l ∈ I.prog
  /-- The operators generated by the terms of a location are operators at this location. -/
  op_mem : ∀ time l N, (∀ p, N p ∈ I.termAlg l) → (I.cell time l).op N ∈ I.coup time l
  /-- The operators at two locations of one time step commute. -/
  commute : ∀ (time : I.Loc → ℕ) l l', l ≠ l' → time l = time l' →
    Disjoint (I.supp l) (I.supp l') → ∀ A ∈ I.coup time l, ∀ B ∈ I.coup time l', Commute A B

namespace HamModel

variable {I : Interface} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {r : ℕ} (M : HamModel I H r)

variable {M} in
/-- The term of a location is an operator at this location. -/
theorem term_mem_coup (hI : I.IsLocal) (l : I.Loc) (s : ℝ) : M.term l s ∈ I.coup M.time l :=
  hI.op_mem M.time l _ fun p => Algebra.subset_adjoin (M.k_isTerm l p s)

variable {M} in
/-- The ideal evolution of a location is an operator at this location. -/
theorem IsRegular.idealOp_mem_coup (hM : M.IsRegular) (hI : I.IsLocal) (l : I.Loc) :
    M.idealOp l ∈ I.coup M.time l :=
  hI.op_mem M.time l _ fun p => cellDyson_mem (hM.k_integrable l p) fun s =>
    Algebra.subset_adjoin (M.k_isTerm l p s)

/-! ### The form of the fault paths -/

section Form

variable (Φ : Finset I.Loc)

/-- The algebra generated by the operators at the locations of a list that lie in `Φ`. -/
def badAlg : List I.Loc → Subalgebra ℂ (Matrix I.X I.X ℂ)
  | [] => ⊥
  | i :: l => (if i ∈ Φ then I.coup M.time i else ⊥) ⊔ badAlg l

/-- The product of the ideal evolutions of the locations of a list outside `Φ`. -/
noncomputable def goodEv (l : List I.Loc) : Matrix I.X I.X ℂ :=
  (l.map fun i => if i ∈ Φ then 1 else M.idealOp i).prod

theorem coup_le_badAlg {l : List I.Loc} {i : I.Loc} (hi : i ∈ l) (h : i ∈ Φ) :
    I.coup M.time i ≤ M.badAlg Φ l := by
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    rcases List.mem_cons.1 hi with rfl | hi
    · rw [badAlg, ite_eq_left h]
      exact le_sup_left
    · exact (ih hi).trans le_sup_right

/-- More faulty locations allow more operators. -/
theorem badAlg_mono {Φ Ψ : Finset I.Loc} (h : Φ ⊆ Ψ) (l : List I.Loc) :
    M.badAlg Φ l ≤ M.badAlg Ψ l := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [badAlg, badAlg]
    refine sup_le_sup ?_ ih
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h h1) h2, bot_le, bot_le]

/-- The operators at faulty locations depend only on the schedule. -/
theorem badAlg_congr {r' : ℕ} {M : HamModel I H r} {M' : HamModel I H r'} (h : M'.time = M.time)
    (Φ : Finset I.Loc) (l : List I.Loc) : M'.badAlg Φ l = M.badAlg Φ l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [badAlg, badAlg, ih, h]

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
    (hl : ∀ k ∈ l, k ∈ Φ → i ≠ k ∧ M.time i = M.time k) {Y : Matrix I.X I.X ℂ}
    (hY : Y ∈ M.badAlg Φ l) : Commute A Y := by
  have key : M.badAlg Φ l ≤ Subalgebra.centralizer ℂ {A} := by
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

variable {Φ}

/-- **The amplitudes of a run, one location at a time.** Let `S l` be the amplitudes before the
last locations `l`, let the ideal evolution of a location outside `Φ`, and every operator at a
location of `Φ`, map `S (i :: l)` into `S l`. Then the product of the ideal evolutions of the
locations of a list of one time step outside `Φ` and an operator at the others maps the amplitudes
before the list to those after it. -/
theorem goodEv_mul_mulVec_mem (hM : M.IsRegular) (hI : I.IsLocal)
    {S : List I.Loc → Submodule ℂ (I.X → ℂ)}
    (hgood : ∀ pre i l, pre ++ i :: l = I.prog → i ∉ Φ → ∀ ξ ∈ S (i :: l),
      M.idealOp i *ᵥ ξ ∈ S l)
    (hbad : ∀ pre i l, pre ++ i :: l = I.prog → i ∈ Φ → ∀ A ∈ I.coup M.time i,
      ∀ ξ ∈ S (i :: l), A *ᵥ ξ ∈ S l) {l₁ l₂ pre : List I.Loc}
    (hl : pre ++ (l₁ ++ l₂) = I.prog)
    (ht : ∀ i ∈ l₁, ∀ k ∈ l₁, M.time i = M.time k) {Y : Matrix I.X I.X ℂ}
    (hY : Y ∈ M.badAlg Φ l₁) {ξ : I.X → ℂ} (hξ : ξ ∈ S (l₁ ++ l₂)) :
    (M.goodEv Φ l₁ * Y) *ᵥ ξ ∈ S l₂ := by
  have hev : ∀ i, M.idealOp i ∈ I.coup M.time i := hM.idealOp_mem_coup hI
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
    set A₀ : Subalgebra ℂ (Matrix I.X I.X ℂ) := if i ∈ Φ then I.coup M.time i else ⊥ with hA₀
    set e₀ : Matrix I.X I.X ℂ := if i ∈ Φ then 1 else M.idealOp i with he₀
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
      by_cases h : i ∈ Φ
      · rw [he₀, ite_eq_left h, one_mul]
        rw [hA₀, ite_eq_left h] at hA
        exact hbad pre i _ hl h A hA ξ hξ
      · rw [hA₀, ite_eq_right h] at hA
        obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hA
        rw [he₀, ite_eq_right h, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
          smul_mulVec]
        exact Submodule.smul_mem _ c (hgood pre i _ hl h ξ hξ)
    have hG : Commute e₀ (M.goodEv Φ l) := by
      refine Commute.list_prod_right _ _ fun B hB => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hB
      split_ifs
      · exact Commute.one_right _
      · exact commute_coup hI (hil k hk).1 (hil k hk).2 he₀i (hev k)
    have hY' := mem_mul_of_mem_sup
      (fun a ha b hb => commute_badAlg Φ hI (hA₀i ha) (fun k hk _ => hil k hk) hb) hY
    have hl' : (pre ++ [i]) ++ (l ++ l₂) = I.prog := by
      rw [← hl]
      simp
    have ht' : ∀ i ∈ l, ∀ k ∈ l, M.time i = M.time k := fun i hi k hk =>
      ht i (List.mem_cons_of_mem _ hi) k (List.mem_cons_of_mem _ hk)
    refine Submodule.mul_induction_on (C := fun Y => (M.goodEv Φ (i :: l) * Y) *ᵥ ξ ∈ S l₂) hY'
      (fun B hB A hA => ?_) fun Y Y' h h' => ?_
    · have e : M.goodEv Φ (i :: l) * (B * A) = M.goodEv Φ l * B * (e₀ * A) := by
        rw [show M.goodEv Φ (i :: l) = e₀ * M.goodEv Φ l from List.prod_cons, hG.eq,
          mul_assoc, ← mul_assoc e₀ B A,
          (commute_badAlg Φ hI he₀i (fun k hk _ => hil k hk) hB).eq]
        simp only [mul_assoc]
      rw [e, ← mulVec_mulVec]
      exact ih hl' ht' hB (hstep A hA ξ hξ)
    · rw [mul_add, add_mulVec]
      exact Submodule.add_mem _ h h'

variable (Φ)

/-- **The form of a product over the time steps from `a` to `a + n`** of the ideal evolutions of the
locations outside `Φ` and operators at the locations in `Φ` and on the bath: it maps the states
with amplitudes before the locations from the step `a` on to the states with amplitudes before the
locations from the step `a + n` on. -/
theorem tprod_mem_tensSp (hM : M.IsRegular) (hI : I.IsLocal)
    {S : List I.Loc → Submodule ℂ (I.X → ℂ)}
    (hgood : ∀ pre i l, pre ++ i :: l = I.prog → i ∉ Φ → ∀ ξ ∈ S (i :: l),
      M.idealOp i *ᵥ ξ ∈ S l)
    (hbad : ∀ pre i l, pre ++ i :: l = I.prog → i ∈ Φ → ∀ A ∈ I.coup M.time i,
      ∀ ξ ∈ S (i :: l), A *ᵥ ξ ∈ S l) {a n : ℕ} {Y : ℕ → CoherentTower.Op I.X H}
    (hY : ∀ j < n, Y j ∈ tensAlg H (M.badAlg Φ (M.layer (a + j)))) {Ψ : StateSp I.X H}
    (hΨ : Ψ ∈ tensSp H (S (M.rest a))) :
    (tprod (fun j => matB (M.goodEv Φ (M.layer (a + j))) 1 * Y j) n : CoherentTower.Op I.X H) Ψ ∈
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
    obtain ⟨pre, hpre⟩ := hpre (a + n)
    rw [M.rest_eq_append (a + n)] at hpre
    have h := ih fun j hj => hY j (hj.trans n.lt_succ_self)
    rw [M.rest_eq_append (a + n)] at h
    have ht : ∀ i ∈ M.layer (a + n), M.time i = a + n := by simp [layer]
    rw [tprod_succ, mul_apply_eq_comp]
    exact matB_mul_mem_tensSp (fun B hB ξ hξ => goodEv_mul_mulVec_mem hM hI hgood hbad hpre
      (fun i hi k hk => (ht i hi).trans (ht k hk).symm) hB hξ) (hY n n.lt_succ_self) h

/-- **The operators that perform the ideal circuit outside `Φ`**: the combinations of the products
over the time steps, later steps to the left, of the ideal evolutions of the locations of the step
outside `Φ` and an operator at the locations of the step in `Φ` and on the bath. -/
noncomputable def idealOutside (M : HamModel I H r) (Φ : Finset I.Loc) :
    Submodule ℂ (CoherentTower.Op I.X H) :=
  Submodule.span ℂ {T | ∃ Y : ℕ → CoherentTower.Op I.X H,
    (∀ j < M.steps, Y j ∈ tensAlg H (M.badAlg Φ (M.layer j))) ∧
      T = tprod (fun j => matB (M.goodEv Φ (M.layer j)) 1 * Y j) M.steps}

variable {Φ}

/-- An operator that performs the ideal circuit outside `Φ` maps the states with amplitudes before
all locations to states with amplitudes after them. -/
theorem apply_mem_tensSp_of_mem_idealOutside (hM : M.IsRegular) (hI : I.IsLocal)
    {S : List I.Loc → Submodule ℂ (I.X → ℂ)}
    (hgood : ∀ pre i l, pre ++ i :: l = I.prog → i ∉ Φ → ∀ ξ ∈ S (i :: l),
      M.idealOp i *ᵥ ξ ∈ S l)
    (hbad : ∀ pre i l, pre ++ i :: l = I.prog → i ∈ Φ → ∀ A ∈ I.coup M.time i,
      ∀ ξ ∈ S (i :: l), A *ᵥ ξ ∈ S l) {T : CoherentTower.Op I.X H} (hT : T ∈ M.idealOutside Φ)
    {Ψ : StateSp I.X H} (hΨ : Ψ ∈ tensSp H (S I.prog)) : T Ψ ∈ tensSp H (S []) := by
  refine Submodule.span_induction (p := fun T _ => T Ψ ∈ tensSp H (S [])) ?_ ?_ ?_ ?_ hT
  · rintro _ ⟨Y, hY, rfl⟩
    have h := tprod_mem_tensSp Φ hM hI hgood hbad (a := 0) (n := M.steps) (Y := Y)
      (fun j hj => by rw [Nat.zero_add]; exact hY j hj) (M.rest_zero ▸ hΨ)
    simp only [Nat.zero_add, M.rest_steps] at h
    exact h
  · exact Submodule.zero_mem _
  · exact fun _ _ _ _ h h' => Submodule.add_mem _ h h'
  · exact fun c _ _ h => Submodule.smul_mem _ c h

namespace IsRegular

/-- **The evolution of one time step with a coupling `K` at the locations of `Φ`** is the product of
the ideal evolutions of the locations of the step outside `Φ` and an operator at the locations of
the step in `Φ` and on the bath. The terms of `K` may act at several of these locations at once. -/
theorem exists_stepEvol_eq_of_mem [Nontrivial (CoherentTower.Op I.X H)] (hM : M.IsRegular)
    (hI : I.IsLocal) {j : ℕ} (hj : j < M.steps) {K : ℝ → CoherentTower.Op I.X H}
    (hKi : IntervalIntegrable K volume 0 1)
    (hK : ∀ s ∈ Set.Ico (0 : ℝ) 1, K s ∈ tensAlg H (M.badAlg Φ (M.layer j))) :
    ∃ Y ∈ tensAlg H (M.badAlg Φ (M.layer j)),
      dysonExp (fun s => M.HS (j + s) + matB 1 (M.HB (j + s)) + K s) 1 =
        matB (M.goodEv Φ (M.layer j)) 1 * Y := by
  have hmem_layer : ∀ {i}, i ∈ M.layer j ↔ M.time i = j := by simp [layer, hI.complete]
  have hnd : (M.layer j).Nodup := hI.nodup.filter _
  have hterm : ∀ i s, M.term i s ∈ I.coup M.time i := term_mem_coup hI
  set 𝒴 := tensAlg H (M.badAlg Φ (M.layer j)) with h𝒴
  let kt : I.Loc → ℝ → CoherentTower.Op I.X H := fun i s => matB (M.term i s) 1
  let X₁ : I.Loc → ℝ → CoherentTower.Op I.X H := fun i s => if i ∈ Φ then 0 else kt i s
  let Y₁ : I.Loc → ℝ → CoherentTower.Op I.X H := fun i s => if i ∈ Φ then kt i s else 0
  let G : ℝ → CoherentTower.Op I.X H := fun s => ((M.layer j).map fun i => X₁ i s).sum
  let Y : ℝ → CoherentTower.Op I.X H := fun s => ((M.layer j).map fun i => Y₁ i s).sum +
    matB 1 (M.HB (j + s)) + K s
  have hD : ∀ {f : ℝ → CoherentTower.Op I.X H}, IntegrableOn f (Set.Icc 0 (M.steps : ℝ)) →
      IntervalIntegrable (fun s => f (j + s)) volume 0 1 := fun hf =>
    intervalIntegrable_comp_natCast_add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg _)).2 hf) hj
  have hkt : ∀ i, IntervalIntegrable (kt i) volume 0 1 := fun i =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
      (integrableOn_of_entries (matA I.X H).toLinearMap
        (Cell.integrableOn_op _ fun p => hM.k_integrable i p))
  have hX₁i : ∀ i, IntervalIntegrable (X₁ i) volume 0 1 := fun i => by
    by_cases h : i ∈ Φ
    · simp only [X₁, h, ite_true]
      exact intervalIntegrable_const
    · simp only [X₁, h, ite_false]
      exact hkt i
  have hY₁i : ∀ i, IntervalIntegrable (Y₁ i) volume 0 1 := fun i => by
    by_cases h : i ∈ Φ
    · simp only [Y₁, h, ite_true]
      exact hkt i
    · simp only [Y₁, h, ite_false]
      exact intervalIntegrable_const
  have hGi : IntervalIntegrable G volume 0 1 := by
    have h := intervalIntegrable_list_sum (Xs := (M.layer j).map X₁) (a := 0) (b := 1)
      fun _ hm => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 hm; exact hX₁i i
    simpa only [List.map_map, Function.comp_def] using h
  have hYi : IntervalIntegrable Y volume 0 1 := by
    have h := intervalIntegrable_list_sum (Xs := (M.layer j).map Y₁) (a := 0) (b := 1)
      fun _ hm => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 hm; exact hY₁i i
    simp only [List.map_map, Function.comp_def] at h
    exact (h.add (hD (integrableOn_matB_one hM.HB_integrable))).add hKi
  have hYmem : ∀ s ∈ Set.Ico (0 : ℝ) 1, Y s ∈ 𝒴 := by
    intro s hs
    refine add_mem (add_mem (Subalgebra.list_sum_mem _ ?_) (matB_mem_tensAlg (one_mem _) _))
      (hK s hs)
    rintro _ hm
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    by_cases h : i ∈ Φ
    · simp only [Y₁, h, ite_true]
      exact matB_mem_tensAlg (M.coup_le_badAlg Φ hi h (hterm i s)) 1
    · simp only [Y₁, h, ite_false]
      exact zero_mem _
  have hne : ∀ i ∈ M.layer j, ∀ k ∈ M.layer j, M.time i = M.time k := fun i hi k hk =>
    (hmem_layer.1 hi).trans (hmem_layer.1 hk).symm
  have hcomm : ∀ i ∈ M.layer j, i ∉ Φ → ∀ s, ∀ T ∈ 𝒴, Commute (kt i s) T := by
    intro i hi h s T hT
    exact commute_matB_tensAlg (fun Y hY => commute_badAlg Φ hI (hterm i s)
      (fun k hk hkΦ => ⟨fun e => h (e ▸ hkΦ), hne i hi k hk⟩) hY) hT
  have hGY : ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ s' ∈ Set.Ico (0 : ℝ) 1, Commute (G s) (Y s') := by
    intro s _ s' hs'
    refine Commute.list_sum_left _ _ fun _ hm => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    by_cases h : i ∈ Φ
    · simp only [X₁, h, ite_true]
      exact Commute.zero_left _
    · simp only [X₁, h, ite_false]
      exact hcomm i hi h s _ (hYmem s' hs')
  have hgen : Set.EqOn (fun s => M.HS (j + s) + matB 1 (M.HB (j + s)) + K s)
      (fun s => G s + Y s) (Set.Ico 0 1) := by
    intro s hs
    have hS : M.HS (j + s) = ((M.layer j).map fun i => kt i s).sum := by
      have hl : (M.layer j).toFinset = univ.filter fun i => M.time i = j := by
        ext i
        simp [hmem_layer]
      rw [M.HS_add j hs, ← hl, List.sum_toFinset _ hnd]
    have hsplit : ((M.layer j).map fun i => kt i s).sum =
        ((M.layer j).map fun i => X₁ i s).sum + ((M.layer j).map fun i => Y₁ i s).sum := by
      rw [← List.sum_map_add]
      refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
      by_cases h : i ∈ Φ <;> simp [X₁, Y₁, h]
    simp only [G, Y, hS, hsplit]
    abel
  have hG : dysonExp G 1 = matB (M.goodEv Φ (M.layer j)) 1 := by
    have hpw : ((M.layer j).map X₁).Pairwise fun X Y =>
        ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ s' ∈ Set.Ico (0 : ℝ) 1, Commute (X s) (Y s') := by
      rw [List.pairwise_map]
      refine hnd.imp_of_mem fun {i k} hi hk hik s _ s' _ => ?_
      by_cases h : i ∈ Φ
      · simp only [X₁, h, ite_true]
        exact Commute.zero_left _
      by_cases h' : k ∈ Φ
      · simp only [X₁, h', ite_true]
        exact Commute.zero_right _
      · simp only [X₁, h, h', ite_false]
        exact commute_matB (commute_coup hI hik (hne i hi k hk) (hterm i s) (hterm k s')) 1
    have h := dysonExp_list_sum_of_commute ((M.layer j).map X₁)
      (fun _ hm => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 hm; exact hX₁i i) hpw
    simp only [List.map_map, Function.comp_def] at h
    refine h.trans ?_
    rw [goodEv, ← matA_apply, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    by_cases h : i ∈ Φ
    · simp only [Function.comp_apply, X₁, h, ite_true, map_one]
      rw [dysonExp_const _ zero_le_one]
      simp [stepExp]
    · simp only [Function.comp_apply, X₁, h, ite_false]
      exact dysonExp_matB_op_any _ fun p => hM.k_integrable i p
  refine ⟨dysonExp Y 1, dysonExp_mem (isClosed_tensAlg _) zero_le_one hYi hYmem, ?_⟩
  have h := dysonExp_add_of_commute 1 (by simpa using hGi) (by simpa using hYi)
    (by simpa using hGY)
  rw [Nat.cast_one] at h
  rw [dysonExp_congr_Ico zero_le_one hgen, h, hG]

omit [CompleteSpace H] in
/-- A coupling term that belongs to a location of `Φ` acts at the locations of `Φ`. -/
theorem _root_.HamNoise.HamModel.hSB_mem_badAlg [CompleteSpace H] (M : HamModel I H r)
    (hI : I.IsLocal) {Ξ : Finset (Option I.Loc)} (hΞ : ∀ i, some i ∈ Ξ → i ∈ Φ) {j : ℕ}
    (hj : j < M.steps) {a : Fin (r + 1)} (ha : M.cloc j a ∈ Ξ) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    M.hSB a (j + s) ∈ tensAlg H (M.badAlg Φ (M.layer j)) := by
  cases hc : M.cloc j a with
  | none =>
    rw [M.cloc_none j hj a hc s hs]
    exact zero_mem _
  | some i =>
    obtain ⟨ht, hmem⟩ := M.cloc_some j hj a i hc
    exact tensAlg_mono (M.coup_le_badAlg Φ (by simp [layer, hI.complete, ht]) (hΞ i (hc ▸ ha)))
      (hmem s hs)

/-- **The evolution of one time step with the coupling switched off outside a subset `Ξ` of `Φ`** is
the product of the ideal evolutions of the locations of the step outside `Φ` and an operator at
the locations of the step in `Φ` and on the bath. -/
theorem exists_stepEvol_eq [Nontrivial (CoherentTower.Op I.X H)] (hM : M.IsRegular)
    (hI : I.IsLocal) {Ξ : Finset (Option I.Loc)} (hΞ : ∀ i, some i ∈ Ξ → i ∈ Φ) {j : ℕ}
    (hj : j < M.steps) :
    ∃ Y ∈ tensAlg H (M.badAlg Φ (M.layer j)),
      dysonExp (fun s => M.HS (j + s) + matB 1 (M.HB (j + s)) +
        ∑ a, if M.cloc j a ∈ Ξ then M.hSB a (j + s) else 0) 1 =
          matB (M.goodEv Φ (M.layer j)) 1 * Y := by
  refine hM.exists_stepEvol_eq_of_mem hI hj (intervalIntegrable_sum fun a => ?_)
    fun s hs => sum_mem fun a _ => ?_
  · by_cases h : M.cloc j a ∈ Ξ
    · simp only [h, ite_true]
      exact intervalIntegrable_comp_natCast_add ((intervalIntegrable_iff_integrableOn_Icc_of_le
        (Nat.cast_nonneg _)).2 (hM.hSB_integrable a)) hj
    · simp only [h, ite_false]
      exact intervalIntegrable_const
  · split_ifs with ha
    · exact M.hSB_mem_badAlg hI hΞ hj ha hs
    · exact zero_mem _

/-- **The evolution with the coupling switched off outside a subset of `Φ`** performs the ideal
circuit outside `Φ`. -/
theorem regEvolution_mem_idealOutside [Nontrivial (CoherentTower.Op I.X H)] (hM : M.IsRegular)
    (hI : I.IsLocal) {Ξ : Finset (Option I.Loc)} (hΞ : ∀ i, some i ∈ Ξ → i ∈ Φ) :
    regEvolution M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc M.steps Ξ ∈ M.idealOutside Φ := by
  choose! Y hY he using fun j (hj : j < M.steps) => hM.exists_stepEvol_eq hI hΞ hj
  refine Submodule.subset_span ⟨Y, hY, ?_⟩
  have hII : ∀ {f : ℝ → CoherentTower.Op I.X H},
      IntegrableOn f (Set.Icc 0 (M.steps : ℝ)) → IntervalIntegrable f volume 0 M.steps :=
    fun hf => (intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg _)).2 hf
  rw [regEvolution, dysonExp_eq_tprod M.steps ((hM.intervalIntegrable_HS.add
    (hII (integrableOn_matB_one hM.HB_integrable))).add (intervalIntegrable_sum fun a =>
      intervalIntegrable_switchOff (hII (hM.hSB_integrable a)) Ξ))]
  refine tprod_congr fun j hj => (dysonExp_congr_Ico zero_le_one fun s hs => ?_).trans (he j hj)
  simp only [switchOff, (floor_fract_natCast_add j hs).1]

/-- **A fault-path operator performs the ideal circuit outside its fault path** (Lemma 15.6). -/
theorem W_mem_idealOutside (hM : M.IsRegular) (hI : I.IsLocal) (Φ : Finset I.Loc) :
    M.W Φ ∈ M.idealOutside Φ := by
  rcases subsingleton_or_nontrivial (CoherentTower.Op I.X H) with hA | hA
  · rw [Subsingleton.elim (M.W Φ) 0]
    exact Submodule.zero_mem _
  refine Submodule.sum_mem _ fun Ξ hΞ => zsmul_mem (hM.regEvolution_mem_idealOutside hI ?_) _
  intro i hi
  simpa using mem_powerset.1 hΞ hi

/-- **The form of the fault paths of the model** (eq. (15.59)): let `S l` be the amplitudes of the
fault runs on `Φ` before the last locations `l`, such that the ideal evolution of a location
outside `Φ`, and every operator at a location of `Φ`, map `S (i :: l)` into `S l`. Then the
fault-path operator of `Φ` maps the states with amplitudes before all locations to the states with
the amplitudes of the complete fault runs on `Φ`. -/
theorem W_mem_tensSp (hM : M.IsRegular) (hI : I.IsLocal)
    {S : List I.Loc → Submodule ℂ (I.X → ℂ)}
    (hgood : ∀ pre i l, pre ++ i :: l = I.prog → i ∉ Φ → ∀ ξ ∈ S (i :: l),
      M.idealOp i *ᵥ ξ ∈ S l)
    (hbad : ∀ pre i l, pre ++ i :: l = I.prog → i ∈ Φ → ∀ A ∈ I.coup M.time i,
      ∀ ξ ∈ S (i :: l), A *ᵥ ξ ∈ S l) {Ψ : StateSp I.X H} (hΨ : Ψ ∈ tensSp H (S I.prog)) :
    M.W Φ Ψ ∈ tensSp H (S []) :=
  apply_mem_tensSp_of_mem_idealOutside hM hI hgood hbad (hM.W_mem_idealOutside hI Φ) hΨ

/-- **Lemma 15.6** (Gottesman, eqs. (15.39)-(15.42)). Let a computer performing a circuit be coupled
to a bath, any Hilbert space, by the model `M` of Definition 15.2 with terms integrable in time.
Let the coupling terms have norm at most `η` during the computation, the noise strength, and let
every location have at most `m` of them: for one coupling term on each system during each time
step, `m` is the largest number of systems of a location. The evolution of computer and bath is
the sum of operators `W_Φ` over the fault paths `Φ`, the sets of locations, such that

* `W_Φ` performs the ideal operation at the locations outside `Φ`;
* `‖W_Φ‖ ≤ (m η) ^ |Φ|`, and `‖∑_{Ξ ⊇ Φ} W_Ξ‖ ≤ (m η) ^ |Φ|`. -/
theorem faultPathExpansion (hM : M.IsRegular) (hI : I.IsLocal) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) {m : ℕ}
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m) :
    ∑ Φ, M.W Φ = M.evolution ∧ (∀ Φ, M.W Φ ∈ M.idealOutside Φ) ∧
      (∀ Φ, ‖M.W Φ‖ ≤ (m * η) ^ #Φ) ∧ ∀ Φ, ‖∑ Ξ with Φ ⊆ Ξ, M.W Ξ‖ ≤ (m * η) ^ #Φ := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have hle : ∀ Φ : Finset I.Loc,
      ∏ l ∈ Φ, (locCount M.cloc M.steps (some l) : ℝ) * η ≤ (m * η) ^ #Φ := fun Φ => by
    rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun l _ => ?_
    gcongr
    exact_mod_cast hm l
  refine ⟨M.sum_W, hM.W_mem_idealOutside hI, fun Φ => ?_, fun Φ =>
    (hM.isLocallyBounded_W hη Φ).trans (hle Φ)⟩
  exact (hM.norm_W_le hη Φ).trans (hle Φ)

end IsRegular

/-- **The form of the evolution over the time steps from `a` to `a + n`** for coupling terms `h`
with labels `cl`, switched off outside a set `Ξ` of labels whose terms act at locations of `Φ`, for
terms continuous during each step: it maps the states with amplitudes before the locations from the
step `a` on to the states with amplitudes before the locations from the step `a + n` on. A term may
act at several locations. -/
theorem IsStepwise.stepEvolution_tprod_mem_tensSp_of_mem (hM : M.IsStepwise) (hI : I.IsLocal)
    {r' : ℕ} {h : Fin (r' + 1) → ℝ → CoherentTower.Op I.X H}
    (hh : ∀ a, IsStepwiseContinuous (h a) M.steps) {E : Type*} [DecidableEq E]
    {cl : ℕ → Fin (r' + 1) → E} {Ξ : Finset E}
    (hΞ : ∀ j < M.steps, ∀ a, cl j a ∈ Ξ → ∀ s ∈ Set.Ico (0 : ℝ) 1,
      h a (j + s) ∈ tensAlg H (M.badAlg Φ (M.layer j)))
    {S : List I.Loc → Submodule ℂ (I.X → ℂ)}
    (hgood : ∀ pre i l, pre ++ i :: l = I.prog → i ∉ Φ → ∀ ξ ∈ S (i :: l),
      M.idealOp i *ᵥ ξ ∈ S l)
    (hbad : ∀ pre i l, pre ++ i :: l = I.prog → i ∈ Φ → ∀ A ∈ I.coup M.time i,
      ∀ ξ ∈ S (i :: l), A *ᵥ ξ ∈ S l) {a n : ℕ} (han : a + n ≤ M.steps) {Ψ : StateSp I.X H}
    (hΨ : Ψ ∈ tensSp H (S (M.rest a))) :
    tprod (fun j => timeOrderedExp (fun s => ∑ i,
      blockTerms M.HS (fun s => matB 1 (M.HB s)) h cl Ξ (a + j) i s) 1) n Ψ ∈
        tensSp H (S (M.rest (a + n))) := by
  rcases subsingleton_or_nontrivial (CoherentTower.Op I.X H) with hA | hA
  · rw [Subsingleton.elim (tprod _ n) 0]
    exact Submodule.zero_mem _
  choose! Y hY he using fun j (hj : j < M.steps) => hM.isRegular.exists_stepEvol_eq_of_mem hI hj
    (K := fun s => ∑ a, if cl j a ∈ Ξ then h a (j + s) else 0)
    (intervalIntegrable_sum fun a => by
      by_cases ha : cl j a ∈ Ξ
      · simp only [ha, ite_true]
        exact intervalIntegrable_comp_natCast_add ((intervalIntegrable_iff_integrableOn_Icc_of_le
          (Nat.cast_nonneg _)).2 (hh a).integrableOn) hj
      · simp only [ha, ite_false]
        exact intervalIntegrable_const)
    fun s hs => sum_mem fun a _ => by
      split_ifs with ha
      exacts [hΞ j hj a ha s hs, zero_mem _]
  have hE : ∀ j < n, timeOrderedExp (fun s => ∑ i,
      blockTerms M.HS (fun s => matB 1 (M.HB s)) h cl Ξ (a + j) i s) 1 =
        matB (M.goodEv Φ (M.layer (a + j))) 1 * Y (a + j) := fun j hj => by
    have hj' : a + j < M.steps := by omega
    obtain ⟨G, hG, hFG⟩ := exists_blockTerms_eqOn (cloc := cl) hM.HS_stepwise
      hM.matB_HB_stepwise hh Ξ hj'
    rw [← he _ hj', ← dysonExp_eq_timeOrderedExp_of_eqOn
      (continuousOn_finsetSum univ fun i _ => hG i)
      fun s hs => sum_congr rfl fun i _ => hFG i hs]
    simp only [blockTerms, sum_fullTerms]
  rw [tprod_congr hE]
  exact tprod_mem_tensSp Φ hM.isRegular hI hgood hbad (a := a) (n := n) (Y := fun j => Y (a + j))
    (fun j hj => hY _ (by omega)) hΨ

/-- **The form of the evolution over the time steps from `a` to `a + n`** with the coupling switched
off outside a subset `Ξ` of `Φ`, for terms continuous during each step: it maps the states with
amplitudes before the locations from the step `a` on to the states with amplitudes before the
locations from the step `a + n` on. -/
theorem IsStepwise.stepEvolution_tprod_mem_tensSp (hM : M.IsStepwise) (hI : I.IsLocal)
    {Ξ : Finset (Option I.Loc)} (hΞ : ∀ i, some i ∈ Ξ → i ∈ Φ)
    {S : List I.Loc → Submodule ℂ (I.X → ℂ)}
    (hgood : ∀ pre i l, pre ++ i :: l = I.prog → i ∉ Φ → ∀ ξ ∈ S (i :: l),
      M.idealOp i *ᵥ ξ ∈ S l)
    (hbad : ∀ pre i l, pre ++ i :: l = I.prog → i ∈ Φ → ∀ A ∈ I.coup M.time i,
      ∀ ξ ∈ S (i :: l), A *ᵥ ξ ∈ S l) {a n : ℕ} (han : a + n ≤ M.steps) {Ψ : StateSp I.X H}
    (hΨ : Ψ ∈ tensSp H (S (M.rest a))) :
    tprod (fun j => timeOrderedExp (fun s => ∑ i,
      blockTerms M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc Ξ (a + j) i s) 1) n Ψ ∈
        tensSp H (S (M.rest (a + n))) :=
  hM.stepEvolution_tprod_mem_tensSp_of_mem hI hM.hSB_stepwise
    (fun _ hj _ ha _ hs => M.hSB_mem_badAlg hI hΞ hj ha hs) hgood hbad han hΨ

end Form

end HamModel

/-! ### Larger algebras of the locations -/

/-- **The data with other operators at the locations** in place of those through which they are
coupled to the bath. -/
def Interface.withCoup (I : Interface)
    (𝒜 : (I.Loc → ℕ) → I.Loc → Subalgebra ℂ (Matrix I.X I.X ℂ)) : Interface :=
  { I with coup := 𝒜 }

namespace HamModel

variable {I : Interface} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {r : ℕ} {𝒜 : (I.Loc → ℕ) → I.Loc → Subalgebra ℂ (Matrix I.X I.X ℂ)}

/-- A model whose coupling algebras are contained in the algebras `𝒜`, as a model on the data with
the algebras `𝒜`. -/
def withCoup (M : HamModel I H r) (h𝒜 : ∀ l, I.coup M.time l ≤ 𝒜 M.time l) :
    HamModel (I.withCoup 𝒜) H r where
  steps := M.steps
  one_le_steps := M.one_le_steps
  time := M.time
  time_lt := M.time_lt
  time_sorted := M.time_sorted
  disjoint := M.disjoint
  causal := M.causal
  k := M.k
  k_isHermitian := M.k_isHermitian
  k_isTerm := M.k_isTerm
  k_ideal := M.k_ideal
  HB := M.HB
  HB_isSelfAdjoint := M.HB_isSelfAdjoint
  hSB := M.hSB
  hSB_isSelfAdjoint := M.hSB_isSelfAdjoint
  cloc := M.cloc
  cloc_some j hj a l h := ⟨(M.cloc_some j hj a l h).1, fun s hs =>
    tensAlg_mono (h𝒜 l) ((M.cloc_some j hj a l h).2 s hs)⟩
  cloc_none := M.cloc_none

/-- **The form of the fault paths for larger algebras of the locations**
(`HamNoise.HamModel.IsRegular.W_mem_tensSp`). The coupling of a location need not reach its cell;
the operators at the location in the hypotheses may then be taken from algebras `𝒜` that contain
the coupling algebras and the operators of the terms. -/
theorem IsRegular.W_mem_tensSp_of_le {M : HamModel I H r} (hM : M.IsRegular)
    (h𝒜 : ∀ l, I.coup M.time l ≤ 𝒜 M.time l) (hI : (I.withCoup 𝒜).IsLocal) {Φ : Finset I.Loc}
    {S : List I.Loc → Submodule ℂ (I.X → ℂ)}
    (hgood : ∀ pre i l, pre ++ i :: l = I.prog → i ∉ Φ → ∀ ξ ∈ S (i :: l),
      M.idealOp i *ᵥ ξ ∈ S l)
    (hbad : ∀ pre i l, pre ++ i :: l = I.prog → i ∈ Φ → ∀ A ∈ 𝒜 M.time i,
      ∀ ξ ∈ S (i :: l), A *ᵥ ξ ∈ S l) {Ψ : StateSp I.X H} (hΨ : Ψ ∈ tensSp H (S I.prog)) :
    M.W Φ Ψ ∈ tensSp H (S []) :=
  IsRegular.W_mem_tensSp (I := I.withCoup 𝒜) (M := M.withCoup h𝒜)
    ⟨hM.k_integrable, hM.HB_integrable, hM.hSB_integrable⟩ hI hgood hbad hΨ

end HamModel

end HamNoise

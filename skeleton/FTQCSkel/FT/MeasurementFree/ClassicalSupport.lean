/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.Complex.Order

/-!
# Classical data under CP faults: the support of a noisy run

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 15.3.1, p. 287: the classical processing of a fault-tolerant protocol is replaced by a
quantum circuit acting on classical data, and "we don't care about phase errors on the classical
data, so it's enough to use a classical error-correcting code and fault-tolerant protocol for
this part of the circuit".

This file gives the general statement behind that sentence. A register of classical data has the
basis `S` (the configurations of its bits) and sits next to an arbitrary system `E`: the
environment of the noise, and any quantum data. A Kraus operator on `S × E` is **along** a
relation `R` on `S` when its blocks `⟨s'| K |s⟩` (operators on `E`) vanish unless `R s s'`.

* A location that acts classically on the register is along the graph of its action, whatever
  it does to `E` and whatever phases it puts on the configurations: a reversible gate, the same
  gate after dephasing, a gate on the quantum data controlled by bits of the register
  (`classOp`), a phase error.
* A faulty location acting on some bits and on `E` by an arbitrary CP map is along the relation
  "the other bits are unchanged".

Products of Kraus operators are along the composite relation (`KProd.along`), and a state
supported on a set of configurations is mapped to a state supported on the configurations
reachable from it (`suppOn_evolve`): the configurations seen at the end of a run with CP faults
are those of the runs of the classical fault model, in which a faulty location writes arbitrary
values on its bits. No coherence of the register and no entanglement with `E` matters.

## Main definitions

* `ClassicalCP.Along`, `ClassicalCP.SuppOn`: operators along a relation, states supported on a
  set of configurations.
* `ClassicalCP.kstep`, `ClassicalCP.evolve`: a CP map from Kraus operators, a list of them.
* `ClassicalCP.Reach`, `ClassicalCP.KProd`: the composite relation and the Kraus operators of a
  list of locations.
* `ClassicalCP.classOp`, `ClassicalCP.initState`, `ClassicalCP.marg`.

## Main statements

* `ClassicalCP.Along.mul`, `ClassicalCP.KProd.along`, `ClassicalCP.exists_kprod_evolve`.
* `ClassicalCP.suppOn_kstep`, `ClassicalCP.suppOn_evolve`, `ClassicalCP.marg_eq_zero`.
* `ClassicalCP.trace_evolve`, `ClassicalCP.posSemidef_evolve`, `ClassicalCP.sum_marg`.
-/

open Finset Matrix
open scoped ComplexOrder

namespace ClassicalCP

variable {S E I α : Type}

/-- Operators on a classical register with configurations `S` next to a system `E`. -/
abbrev Op (S E : Type) : Type := Matrix (S × E) (S × E) ℂ

/-- **An operator along a relation**: its block from the configuration `s` to the configuration
`s'` vanishes unless `R s s'`. -/
def Along (R : S → S → Prop) (K : Op S E) : Prop :=
  ∀ s s' e e', K (s', e') (s, e) ≠ 0 → R s s'

/-- **A state supported on a set of configurations**: all its blocks between configurations
outside the set vanish. -/
def SuppOn (T : Set S) (σ : Op S E) : Prop :=
  ∀ a b, σ a b ≠ 0 → a.1 ∈ T ∧ b.1 ∈ T

/-- The CP map with the Kraus operators `op k`. -/
def kstep [Fintype S] [Fintype E] [Fintype I] (op : I → Op S E) (σ : Op S E) : Op S E :=
  ∑ k, op k * σ * (op k)ᴴ

/-- The CP maps of the locations of a list, applied in order. -/
def evolve [Fintype S] [Fintype E] [Fintype I]
    (op : α → I → Op S E) (P : List α) (σ : Op S E) : Op S E :=
  P.foldl (fun σ a => kstep (op a) σ) σ

/-- The composite of the relations of the locations of a list. -/
def Reach (R : α → S → S → Prop) : List α → S → S → Prop
  | [], s, s' => s' = s
  | a :: P, s, s' => ∃ u, R a s u ∧ Reach R P u s'

/-- **The Kraus operators of a list of locations**: the products of one Kraus operator of each
location, in the order of the list. -/
inductive KProd [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (op : α → I → Op S E) : List α → Op S E → Prop
  | nil : KProd op [] 1
  | cons (a : α) (P : List α) (k : I) (K : Op S E) :
      KProd op P K → KProd op (a :: P) (K * op a k)

/-- **A classical action on the register with operators on the other system**: the configuration
`s` becomes `f s` while `A s` acts on `E`. A reversible gate (`A s = 1`), a gate on quantum data
controlled by the register (`f = id`, `A s` the selected unitary), a phase error (`f = id`,
`A s` a scalar of modulus one) are of this form. -/
def classOp [DecidableEq S] (f : S → S) (A : S → Matrix E E ℂ) : Op S E :=
  Matrix.of fun a b => if a.1 = f b.1 then A b.1 a.2 b.2 else 0

/-- The state with the register in the configuration `s₀` and `E` in the state `ρ`. -/
def initState [DecidableEq S] (s₀ : S) (ρ : Matrix E E ℂ) : Op S E :=
  Matrix.of fun a b => if a.1 = s₀ ∧ b.1 = s₀ then ρ a.2 b.2 else 0

/-- The weight of a configuration in a state: the trace of its diagonal block. -/
def marg [Fintype E] (σ : Op S E) (s : S) : ℝ :=
  (∑ e, σ (s, e) (s, e)).re

/-! ### Operators along relations -/

/-- The identity is along the identity relation. -/
theorem along_one [DecidableEq S] [DecidableEq E] : Along (fun s s' => s' = s) (1 : Op S E) := by
  intro s s' e e' h
  by_contra hne
  exact h (Matrix.one_apply_ne fun hh => hne (congrArg Prod.fst hh))

/-- An operator along a relation is along every weaker relation. -/
theorem Along.mono {R R' : S → S → Prop} {K : Op S E} (h : Along R K)
    (hR : ∀ s s', R s s' → R' s s') : Along R' K :=
  fun s s' e e' hne => hR s s' (h s s' e e' hne)

/-- A product of operators along two relations is along their composite. -/
theorem Along.mul [Fintype S] [Fintype E]
    {R R' : S → S → Prop} {K K' : Op S E} (h : Along R K) (h' : Along R' K') :
    Along (fun s s' => ∃ u, R s u ∧ R' u s') (K' * K) := by
  intro s s' e e' hne
  rw [Matrix.mul_apply] at hne
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨c.1, h s c.1 e c.2 (right_ne_zero_of_mul hc), h' c.1 s' c.2 e' (left_ne_zero_of_mul hc)⟩

/-- A classical action is along its graph, whatever it does to the other system. -/
theorem along_classOp [DecidableEq S] (f : S → S) (A : S → Matrix E E ℂ) :
    Along (fun s s' => s' = f s) (classOp f A) := by
  intro s s' e e' h
  by_contra hne
  exact h (by simp [classOp, hne])

-- SKEL unit=g15.mfc_support size=S route=entrywise; the row sum collapses by injectivity of `f`
/-- A reversible classical action with unitaries on the other system is an isometry. -/
theorem classOp_conjTranspose_mul [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    {f : S → S} (hf : Function.Injective f)
    {A : S → Matrix E E ℂ} (hA : ∀ s, (A s)ᴴ * A s = 1) :
    (classOp f A)ᴴ * classOp f A = 1 := by
  sorry

/-- **Every Kraus operator of a list of locations is along the composite relation** of the
locations. -/
theorem KProd.along [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    {op : α → I → Op S E} {R : α → S → S → Prop} {P : List α} {K : Op S E}
    (hK : KProd op P K) (h : ∀ a ∈ P, ∀ k, Along (R a) (op a k)) : Along (Reach R P) K := by
  induction hK with
  | nil => exact along_one
  | cons a P k K _ ih =>
    exact (h a List.mem_cons_self k).mul (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

-- SKEL unit=g15.mfc_support size=S route=induction on `P` with index type `J × I`
/-- The CP map of a list of locations has the Kraus operators `KProd`. -/
theorem exists_kprod_evolve [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E] [Fintype I]
    (op : α → I → Op S E) (P : List α) :
    ∃ (J : Type) (_ : Fintype J) (K : J → Op S E), (∀ j, KProd op P (K j)) ∧
      ∀ σ : Op S E, evolve op P σ = ∑ j, K j * σ * (K j)ᴴ := by
  sorry

/-! ### The support of a state -/

/-- A state supported on a set is supported on every larger set. -/
theorem SuppOn.mono {T T' : Set S} {σ : Op S E} (h : SuppOn T σ) (hT : T ⊆ T') : SuppOn T' σ :=
  fun a b hne => ⟨hT (h a b hne).1, hT (h a b hne).2⟩

-- SKEL unit=g15.mfc_support size=S route=expand entrywise, a nonzero sum has a nonzero term
/-- A CP map with Kraus operators along `R` maps a state supported on `T` to a state supported
on the configurations related to those of `T`. -/
theorem suppOn_kstep [Fintype S] [Fintype E] [Fintype I]
    {op : I → Op S E} {R : S → S → Prop} (h : ∀ k, Along R (op k))
    {T : Set S} {σ : Op S E} (hσ : SuppOn T σ) :
    SuppOn {s' | ∃ s ∈ T, R s s'} (kstep op σ) := by
  sorry

/-- **The support of a noisy run**: a list of locations with Kraus operators along the relations
`R a` maps a state supported on `T` to a state supported on the configurations reachable from
`T`. -/
theorem suppOn_evolve [Fintype S] [Fintype E] [Fintype I]
    {op : α → I → Op S E} {R : α → S → S → Prop} {P : List α}
    (h : ∀ a ∈ P, ∀ k, Along (R a) (op a k)) {T : Set S} {σ : Op S E} (hσ : SuppOn T σ) :
    SuppOn {s' | ∃ s ∈ T, Reach R P s s'} (evolve op P σ) := by
  induction P generalizing T σ with
  | nil => exact hσ.mono fun s hs => ⟨s, hs, rfl⟩
  | cons a P ih =>
    have h1 := suppOn_kstep (h a List.mem_cons_self) hσ
    refine (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) h1).mono ?_
    rintro s' ⟨u, ⟨s, hs, hsu⟩, hu⟩
    exact ⟨s, hs, u, hsu, hu⟩

/-- The initial state is supported on its configuration. -/
theorem suppOn_initState [DecidableEq S]
    (s₀ : S) (ρ : Matrix E E ℂ) : SuppOn {s₀} (initState s₀ ρ) := by
  intro a b h
  simp only [initState, Matrix.of_apply] at h
  split_ifs at h with hh
  · exact hh
  · exact absurd rfl h

/-- A configuration outside the support of a state has weight zero. -/
theorem marg_eq_zero [Fintype E] {T : Set S} {σ : Op S E} (hσ : SuppOn T σ) {s : S} (hs : s ∉ T) :
    marg σ s = 0 := by
  have : ∀ e, σ (s, e) (s, e) = 0 := fun e => by
    by_contra hne
    exact hs (hσ _ _ hne).1
  simp [marg, this]

/-! ### Positivity and normalization -/

-- SKEL unit=g15.mfc_support size=S route=`Matrix.PosSemidef` gives nonnegative diagonal entries
/-- The weights of the configurations in a positive semidefinite state are nonnegative. -/
theorem marg_nonneg [Fintype E] {σ : Op S E} (hσ : σ.PosSemidef) (s : S) : 0 ≤ marg σ s := by
  sorry

/-- The weights of the configurations sum to the trace. -/
theorem sum_marg [Fintype S] [Fintype E] (σ : Op S E) : ∑ s, marg σ s = σ.trace.re := by
  simp only [marg, Matrix.trace, Matrix.diag_apply, ← Complex.re_sum, Fintype.sum_prod_type]

-- SKEL unit=g15.mfc_support size=S route=cyclicity of the trace and the completeness relation
/-- A trace-preserving family of Kraus operators preserves the trace. -/
theorem trace_kstep [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E] [Fintype I]
    {op : I → Op S E} (htp : ∑ k, (op k)ᴴ * op k = 1) (σ : Op S E) :
    (kstep op σ).trace = σ.trace := by
  sorry

-- SKEL unit=g15.mfc_support size=S route=`PosSemidef.mul_mul_conjTranspose_same`, finite sum
/-- A CP map preserves positive semidefiniteness. -/
theorem posSemidef_kstep [Fintype S] [Fintype E] [Fintype I]
    (op : I → Op S E) {σ : Op S E} (hσ : σ.PosSemidef) :
    (kstep op σ).PosSemidef := by
  sorry

/-- A list of trace-preserving locations preserves the trace. -/
theorem trace_evolve [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E] [Fintype I]
    {op : α → I → Op S E} {P : List α}
    (htp : ∀ a ∈ P, ∑ k, (op a k)ᴴ * op a k = 1) (σ : Op S E) :
    (evolve op P σ).trace = σ.trace := by
  induction P generalizing σ with
  | nil => rfl
  | cons a P ih =>
    exact (ih (fun b hb => htp b (List.mem_cons_of_mem _ hb)) _).trans
      (trace_kstep (htp a List.mem_cons_self) σ)

/-- A list of locations preserves positive semidefiniteness. -/
theorem posSemidef_evolve [Fintype S] [Fintype E] [Fintype I]
    (op : α → I → Op S E) (P : List α) {σ : Op S E}
    (hσ : σ.PosSemidef) : (evolve op P σ).PosSemidef := by
  induction P generalizing σ with
  | nil => exact hσ
  | cons a P ih => exact ih (posSemidef_kstep (op a) hσ)

-- SKEL unit=g15.mfc_support size=S route=quadratic form of `ρ` on the slice `s₀` of the vector
/-- The initial state is positive semidefinite. -/
theorem posSemidef_initState [DecidableEq S] (s₀ : S) {ρ : Matrix E E ℂ} (hρ : ρ.PosSemidef) :
    (initState s₀ ρ).PosSemidef := by
  sorry

-- SKEL unit=g15.mfc_support size=S route=`Fintype.sum_prod_type`, single term `s₀`
/-- The trace of the initial state is the trace of the state of the other system. -/
theorem trace_initState [Fintype S] [DecidableEq S] [Fintype E]
    (s₀ : S) (ρ : Matrix E E ℂ) : (initState s₀ ρ).trace = ρ.trace := by
  sorry

end ClassicalCP

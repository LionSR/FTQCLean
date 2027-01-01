/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.DirectBiased
import FTQCLean.FT.Threshold.BiasedDirect.InjectLaw

/-!
# Biased noise on the encoded circuit with injection

Adversarial local stochastic biased noise on the encoded circuit with injection for a level of the
universal tower gives adversarial local stochastic noise with causal faults on this level
(`BiasedDirect.exists_reduce_injNoisy`). The first waits of the register, which receive the magic
states, get the rate of an injection, and the other locations a much smaller rate.

An injection and a test at another location can share a Bell pair, so their errors are not
independent. The probability `P` of errors at a set `A` of injections and a set `S` of other
locations is at most `η₀ ^ #A` and at most `c₀ ^ #S`. Since `P ^ (k + 1) ≤ η₀ ^ (k #A) c₀ ^ #S`, it
is at most `η ^ #A c ^ #S` if `η₀ ^ k ≤ η ^ (k + 1)` and `c₀ ≤ c ^ (k + 1)`
(`BiasedDirect.le_mul_of_le`). For a large `k` the rate of an injection is nearly unchanged. At the
other locations the adversary chooses the decoded outcomes on which a fault occurs, which costs a
factor of two for every location, since only the basis of the location matters.

## Main definitions

* `BiasedDirect.injFrame`, `BiasedDirect.injNoisy`: the frame of the encoded circuit with injection,
  and the noisy circuit.

## Main statements

* `BiasedDirect.isPhase_directInject`: the operations of the encoded circuit.
* `BiasedDirect.exists_reduce_injNoisy`: **the reduction to the level.**

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Definition 14.1 and Section 15.5.
-/

open Finset CSSTower WeightedCover
open scoped ENNReal

namespace BiasedDirect

open FibonacciScheme BS5Tower BS5Inj BS5Causal CSSInput

/-- **Interpolation of two bounds.** -/
theorem le_mul_of_le {P η₀ c₀ η c : ℝ} {a b k : ℕ} (hP : 0 ≤ P) (hη₀ : 0 ≤ η₀)
    (hη : 0 ≤ η) (hc : 0 ≤ c) (h1 : P ≤ η₀ ^ a) (h2 : P ≤ c₀ ^ b) (h3 : η₀ ^ k ≤ η ^ (k + 1))
    (h4 : c₀ ≤ c ^ (k + 1)) (h5 : 0 ≤ c₀) : P ≤ η ^ a * c ^ b := by
  refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero k) (by positivity) ?_
  calc P ^ (k + 1) = P ^ k * P := pow_succ _ _
    _ ≤ (η₀ ^ a) ^ k * c₀ ^ b :=
        mul_le_mul (pow_le_pow_left₀ hP h1 k) h2 hP (by positivity)
    _ = (η₀ ^ k) ^ a * c₀ ^ b := by rw [← pow_mul, ← pow_mul, mul_comm a k]
    _ ≤ (η ^ (k + 1)) ^ a * (c ^ (k + 1)) ^ b :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h3 a) (pow_le_pow_left₀ h5 h4 b)
          (by positivity) (by positivity)
    _ = (η ^ a * c ^ b) ^ (k + 1) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b]

section Weights

variable {I L : Type} [Fintype I] {w : I → ℝ}

open scoped Classical in
/-- The weight of a set of values of a hidden variable. -/
noncomputable def wtOf (w : I → ℝ) (E : I → Prop) : ℝ := ∑ i with E i, w i

theorem wtOf_eq (E : I → Prop) [DecidablePred E] : wtOf w E = ∑ i with E i, w i := by
  unfold wtOf
  congr

theorem wtOf_nonneg (hw : ∀ i, 0 ≤ w i) (E : I → Prop) : 0 ≤ wtOf w E :=
  sum_nonneg fun i _ => hw i

theorem wtOf_mono (hw : ∀ i, 0 ≤ w i) {E E' : I → Prop} (h : ∀ i, E i → E' i) :
    wtOf w E ≤ wtOf w E' := by
  classical
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_filter.mpr ⟨mem_univ _, h i (mem_filter.mp hi).2⟩) fun i _ _ => hw i

/-- The union bound. -/
theorem wtOf_le_sum {κ : Type} (hw : ∀ i, 0 ≤ w i) {E : I → Prop} (T : Finset κ)
    (E' : κ → I → Prop) (h : ∀ i, E i → ∃ U ∈ T, E' U i) : wtOf w E ≤ ∑ U ∈ T, wtOf w (E' U) := by
  classical
  simp only [wtOf, sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  have h0 : ∀ U ∈ T, 0 ≤ if E' U i then w i else 0 := fun U _ => by
    split_ifs
    · exact hw i
    · exact le_rfl
  split_ifs with hi
  · obtain ⟨U, hU, hi⟩ := h i hi
    exact (ite_eq_left hi).symm.le.trans (single_le_sum h0 hU)
  · exact sum_nonneg h0

/-- **Faults at two kinds of locations**: if faults at a set `S` of locations of `J` have the weight
`η₀ ^ #S`, and for each choice of a bit at every other location those with these bits have the
weight `δ ^ #S`, then all faults are locally stochastic with the rates `η` and `c`. -/
theorem wtOf_le_prod [DecidableEq L] (hw : ∀ i, 0 ≤ w i) (J : Finset L) {f : I → L → Prop}
    (p : Bool → I → L → Prop) {η₀ δ η c : ℝ} {k : ℕ} (hη₀ : 0 ≤ η₀) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hc : 0 ≤ c) (h3 : η₀ ^ k ≤ η ^ (k + 1)) (h4 : 2 * δ ≤ c ^ (k + 1))
    (hI : ∀ S ⊆ J, wtOf w (fun i => ∀ l ∈ S, f i l) ≤ η₀ ^ #S)
    (hp : ∀ i, ∀ l ∉ J, f i l → ∃ b, p b i l)
    (hO : ∀ (U S : Finset L), (∀ l ∈ S, l ∉ J) →
      wtOf w (fun i => ∀ l ∈ S, p (decide (l ∈ U)) i l) ≤ δ ^ #S) (S : Finset L) :
    wtOf w (fun i => ∀ l ∈ S, f i l) ≤ ∏ l ∈ S, if l ∈ J then η else c := by
  rw [prod_ite, prod_const, prod_const]
  refine le_mul_of_le (k := k) (wtOf_nonneg hw _) hη₀ hη hc ?_ ?_ h3 h4 (by positivity)
  · exact (wtOf_mono hw fun i hi l hl => hi l (mem_filter.mp hl).1).trans
      (hI {l ∈ S | l ∈ J} fun l hl => (mem_filter.mp hl).2)
  · set S' : Finset L := {l ∈ S | l ∉ J}
    refine (wtOf_le_sum hw S'.powerset (fun U i => ∀ l ∈ S', p (decide (l ∈ U)) i l)
      fun i hi => ?_).trans ((sum_le_sum fun U _ => hO U S' fun l hl => (mem_filter.mp hl).2).trans
        (le_of_eq ?_))
    · have h6 : ∀ l ∈ S', ∃ b, p b i l := fun l hl =>
        hp i l (mem_filter.mp hl).2 (hi l (mem_filter.mp hl).1)
      choose! b hb using h6
      refine ⟨{l ∈ S' | b l = true}, mem_powerset.mpr (filter_subset _ _), fun l hl => ?_⟩
      have h7 : decide (l ∈ ({l ∈ S' | b l = true} : Finset L)) = b l :=
        Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (mem_filter.trans (and_iff_right hl)))
      rw [h7]
      exact hb l hl
    · rw [sum_const, card_powerset, nsmul_eq_mul, mul_pow, Nat.cast_pow, Nat.cast_ofNat]

end Weights

/-! ### The frame -/

section Frame

variable {Out : Type} (D : Circuit Out) (J : Finset D.L) {j M t u : ℕ}
  {B : SelectCircuit (Bool × Frame j)} {out : (Bool × Addr j) × Fin (2 * t + 1) → B.Q}

/-- **The frame of the encoded circuit with injection.** -/
noncomputable def injFrame (σ : B.Q → Bool) : (directInject D J B out M u).Q → Bool :=
  SelectCircuit.composeFrame (fun i => match i with
    | .inl _ => σ
    | .inr _ => fun _ => false) fun q => parFrame q.2

/-- **The operations of the encoded circuit with injection** are preparations of `|+⟩`, measurements
of `X`, `CPHASE` gates and the waits of the bare qubits, and the choices keep the frame. -/
theorem isPhase_directInject {σ : B.Q → Bool} (h : B.IsPhase σ) (hk : B.KeepsFrame σ)
    (ho : ∀ x, σ (out x) = false) : (directInject D J B out M u).IsPhase (injFrame D J σ) ∧
      (directInject D J B out M u).KeepsFrame (injFrame D J σ) := by
  refine ⟨SelectCircuit.isPhase_compose (fun i => ?_)
    (Circuit.isPhase_transversal (isPhase_parCirc _ _) _),
      SelectCircuit.keepsFrame_compose (fun i => ?_) fun i x => ?_⟩
  · rcases i with i | i
    · exact h
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      rfl
  · rcases i with i | i
    · exact hk
    · exact fun _ _ hg => absurd hg List.not_mem_nil
  · rcases i with i | i
    · exact ho x
    · rfl

end Frame

/-! ### The noisy circuit -/

section Noisy

variable {Out : Type} [Fintype Out] [DecidableEq Out] {A : UCirc Out} {X : JLevel A}
  {j M t u : ℕ} {B : SelectCircuit (Bool × Frame j)}
  {out : (Bool × Addr j) × Fin (2 * t + 1) → B.Q}

/-- **The noisy circuit of the encoded level with injection** under biased noise. The operations and
the conditions on the faults are the same for all decoded outcomes. -/
noncomputable def injNoisy (hg : JGood X) (hB : ∃ acc n cb e, IsRepBell B out acc n cb e)
    (M u : ℕ) (σ : B.Q → Bool) :
    NoisyCircuit (DirInjL (injSet X) j M t u B ⊕ DirInjL (injSet X) j M t u B) Out where
  Real Φ := ((injCirc X B out M u 0).biased (injFrame _ _ σ)).Real Φ
  out F := injLaw X B out M u F.val
  ideal := injLaw X B out M u 0
  isProbDist_out F := by
    obtain ⟨acc, n, cb, e, hB⟩ := hB
    exact isProbDist_injLaw hg hB F.val
  isProbDist_ideal := by
    obtain ⟨acc, n, cb, e, hB⟩ := hB
    exact isProbDist_injLaw hg hB 0
  out_empty F := congrArg (injLaw X B out M u) (funext fun l =>
    (F.property l).2 (notMem_empty _) (notMem_empty _))

variable {hg : JGood X} {hB' : ∃ acc n cb e, IsRepBell B out acc n cb e} {σ : B.Q → Bool}
  {I : Type} [Fintype I]

/-- Noise on the encoded level is noise on the encoded circuit for fixed decoded outcomes. -/
def toBiased (ν : AdvNoise (injNoisy (out := out) hg hB' M u σ) I) :
    AdvNoise ((injCirc X B out M u 0).biased (injFrame _ _ σ)) I where
  w := ν.w
  w_nonneg := ν.w_nonneg
  w_sum := ν.w_sum
  path := ν.path
  real := ν.real
  rate := ν.rate
  sum_superset_le := ν.sum_superset_le

variable {acc : (B.L → Fault) → Bool} {n : (B.L → Fault) → Bool → Bool → Noise j}
  {cb : (B.L → Fault) → (B.L → Bool) → Bool → Bool}
  {e : (B.L → Fault) → Bool × Addr j → LErr (2 * t + 1)}

/-- **Events dominated by the kinds of faults** have at most their weight. -/
theorem wtOf_le_of_covK (h : B.IsPhase σ) (hk : B.KeepsFrame σ) (ho : ∀ x, σ (out x) = false)
    {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (ν : AdvNoise (injNoisy (out := out) hg hB' M u σ) I)
    (hν : ∀ l, ν.rate (.inl l) ≤ ε) (hν' : ∀ l, ν.rate (.inr l) ≤ ε')
    {E : Set (DirInjL (injSet X) j M t u B → Fault)} {v : ℝ} (hv : 0 ≤ v)
    (hE : CovK (injK (circK B.toCircuit)) (kindRate ε ε') E (ENNReal.ofReal v)) :
    wtOf ν.w (fun i => (ν.real i).val ∈ E) ≤ v := by
  classical
  have hσ := (isPhase_directInject (X.lv.slice 0) (injSet X) (M := M) (u := u) h hk ho).1
  have h1 := sum_le_of_covK hσ (toBiased ν) hε hε' hv hν hν' (by rwa [circK_directInject])
  exact (wtOf_eq _).trans_le h1

omit [Fintype Out] [DecidableEq Out] in
theorem injErr_of_mem {D D' : A.C.L → Bool} {F : DirInjL (injSet X) j M t u B → Fault} {m : Bool}
    {l : X.lv.B.L} (hl : l ∈ injSet X) :
    injErr (D := X.lv.slice D) acc n e F m l false =
      injErr (D := X.lv.slice D') acc n e F m l false :=
  (ite_eq_left ⟨hl, rfl⟩).trans (ite_eq_left ⟨hl, rfl⟩).symm

/-- **Biased noise on the encoded level gives noise with causal faults on the level**, with the rate
`η` at the first waits of the register and the rate `c` at the other locations. -/
theorem exists_reduce_injNoisy (hB : IsRepBell B out acc n cb e) (h : B.IsPhase σ)
    (hk : B.KeepsFrame σ) (ho : ∀ x, σ (out x) = false) {ε ε' η₀ δ η c : ℝ} {k : ℕ} (hε : 0 ≤ ε)
    (hε' : 0 ≤ ε') (hη₀ : 0 ≤ η₀) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hc : 0 ≤ c)
    (h3 : η₀ ^ k ≤ η ^ (k + 1)) (h4 : 2 * δ ≤ c ^ (k + 1))
    (hI : ∀ S ⊆ injSet X, CovK (injK (circK B.toCircuit)) (kindRate ε ε')
      {F : DirInjL (injSet X) j M t u B → Fault | ∀ l ∈ S, ∃ m,
        injErr (D := X.lv.slice 0) acc n e F m l false = true} (ENNReal.ofReal η₀ ^ #S))
    (hO : ∀ (b : X.lv.B.L → Bool) (S : Finset X.lv.B.L),
      CovK (encK (reb X.lv.B b (X.lv.roK 0)) (circK B.toCircuit)) (kindRate ε ε')
        {F : DirEncL (reb X.lv.B b (X.lv.roK 0)) j M t u B.L → Fault | ∀ l ∈ S,
          trackF (reb X.lv.B b (X.lv.roK 0)) (dirErr acc n e F) l ≠ 0} (ENNReal.ofReal δ ^ #S))
    (ν : AdvNoise (injNoisy (out := out) hg hB' M u σ) I)
    (hν : ∀ l, ν.rate (.inl l) ≤ ε) (hν' : ∀ l, ν.rate (.inr l) ≤ ε') :
    ∃ ν' : AdvNoise (cnoisyJ X hg) I, ν'.out = ν.out ∧
      ∀ l, ν'.rate l = if l ∈ injSet X then η else c := by
  classical
  have hcov := fun {E : Set (DirInjL (injSet X) j M t u B → Fault)} {v : ℝ} =>
    wtOf_le_of_covK (E := E) (v := v) h hk ho hε hε' ν hν hν'
  set G : I → (A.C.L → Bool) → X.lv.B.L → Fault := fun i => injFault X acc n e (ν.real i).val
    with hG
  have key := wtOf_le_prod ν.w_nonneg (injSet X) (f := fun i l => ∃ κ, G i κ l ≠ 0)
    (fun b i l => trackF (reb X.lv.B (fun _ => b) (X.lv.roK 0))
      (injErr (D := reb X.lv.B (fun _ => b) (X.lv.roK 0)) (J := injSet X) acc n e (ν.real i).val)
        l ≠ 0) hη₀ hδ hη hc h3 h4 (fun S hS => ?_) (fun i l _ hl => ?_) fun U S hS => ?_
  · refine ⟨{
      w := ν.w
      w_nonneg := ν.w_nonneg
      w_sum := ν.w_sum
      path := fun i => {l | ∃ κ, G i κ l ≠ 0}
      real := fun i => ⟨G i, fun κ l hl => by_contra fun h0 =>
          hl (mem_filter.mpr ⟨mem_univ _, κ, h0⟩), causalG_injFault hg _,
            isProbDist_lawG hg.ug (causalG_injFault hg _)⟩
      rate := fun l => if l ∈ injSet X then η else c
      sum_superset_le := fun S => le_trans (le_of_eq ?_) (key S) }, ?_, fun _ => rfl⟩
    · rw [wtOf_eq]
      refine sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl
      rw [subset_iff]
      simp only [mem_filter, mem_univ, true_and]
    · funext x
      exact sum_congr rfl fun i _ => congrArg (ν.w i * ·)
        (congrFun (injLaw_eq hg hB (ν.real i).val) x).symm
  · have h5 := hI S hS
    rw [← ENNReal.ofReal_pow hη₀] at h5
    refine (wtOf_mono ν.w_nonneg fun i hi l hl => ?_).trans (hcov (pow_nonneg hη₀ _) h5)
    obtain ⟨κ, hκ⟩ := hi l hl
    obtain ⟨q, hq, -⟩ := freshWait_injSet hg κ l (hS hl)
    obtain ⟨m, hm⟩ := trackF_injErr_ne_zero (X.lv.slice κ) ⟨q, hq⟩ hκ
    exact ⟨m, (injErr_of_mem (hS hl)).trans hm⟩
  · obtain ⟨κ, hκ⟩ := hl
    exact ⟨X.lv.basK κ l, fun h0 => hκ ((trackF_injErr_congr X.lv.B (b := X.lv.basK κ)
      (b' := fun _ => X.lv.basK κ l) (ro := X.lv.roK κ) (ro' := X.lv.roK 0) rfl _).trans h0)⟩
  · have h6 := hO (fun l => decide (l ∈ U)) S
    rw [← ENNReal.ofReal_pow hδ] at h6
    refine (wtOf_mono ν.w_nonneg fun i hi l hl => ?_).trans
      (hcov (pow_nonneg hδ _) (covK_ordinary _ h6))
    intro h0
    have h7 := (trackF_injErr_of_notMem (reb X.lv.B (fun l => decide (l ∈ U)) (X.lv.roK 0))
      (J := injSet X) (ν.real i).val (hS l hl)).trans h0
    exact hi l hl ((trackF_injErr_congr X.lv.B (b := fun _ => decide (l ∈ U))
      (b' := fun l => decide (l ∈ U)) (ro := X.lv.roK 0) (ro' := X.lv.roK 0) rfl _).trans h7)

end Noisy

end BiasedDirect

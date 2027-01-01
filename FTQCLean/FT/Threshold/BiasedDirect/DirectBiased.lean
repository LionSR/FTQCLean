/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.DirectEncodeNoise
import FTQCLean.FT.Threshold.BiasedDirect.Recursion
import FTQCLean.FT.Threshold.BiasedRep.Noise
import FTQCLean.FT.Threshold.Fibonacci.EncodedLevel

/-!
# The encoded circuit under biased noise

The circuits with direct parity measurements consist of preparations of `|+⟩`, measurements of `X`
and `CPHASE` gates, in the frame where the ancillas carry a Hadamard
(`BiasedDirect.isPhase_dirPair`, `BiasedDirect.isPhase_directEncode`), and the choices of accepted
attempts keep this frame (`CSSTower.SelectCircuit.KeepsFrame`). For a circuit of this form, biased
noise with the rates `ε` and `ε'` gives every set of dephasing faults (kind `false`) and other
faults (kind `true`) at most the product of the rates `ε + ε'` and `ε'`
(`BiasedDirect.sum_kinds_le`). So events that are dominated by the kinds of faults
(`WeightedCover.CovK`) have at most their weight, and biased noise on the encoded circuit is
simulated by noise on `D` (`BiasedDirect.exists_reduce_directEncode`).

## Main definitions

* `CSSTower.SelectCircuit.KeepsFrame`: choices that move qubits inside and outside the frame to
  qubits of the same kind.
* `BiasedDirect.dirFrame`, `BiasedDirect.encFrame`: the frames of the preparations and of the
  encoded circuit.

## Main statements

* `BiasedDirect.sum_kinds_le`: the weight of a set of faults with kinds.
* `BiasedDirect.exists_reduce_directEncode`: the reduction to noise on `D`.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Sections II, III and V; D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (draft of 31 March 2026), Section 15.5.
-/

open Finset
open scoped ENNReal

/-! ### Frames of composed circuits -/

namespace CSSTower

/-- The condition of `CSSTower.Circuit.IsPhase` at one location with the basis `b`. -/
def Op.InFrame {Q : Type} (b : Bool) (σ : Q → Bool) : Op Q → Prop
  | .prep q => b = !σ q
  | .meas q => b = !σ q
  | .cnot p q _ => b = false ∧ σ p = false ∧ σ q = true
  | .wait q => σ q = false

theorem Op.inFrame_map {Q Q' : Type} {b : Bool} {σ : Q' → Bool} (e : Q → Q')
    (he : Function.Injective e) {op : Op Q} (h : op.InFrame b fun q => σ (e q)) :
    (op.map e he).InFrame b σ := by
  cases op <;> exact h

theorem Circuit.isPhase_iff {Out : Type} {C : Circuit Out} {σ : C.Q → Bool} :
    C.IsPhase σ ↔ ∀ x ∈ C.prog, x.2.InFrame (C.basis x.1) σ :=
  forall₂_congr fun x _ => by cases x.2 <;> rfl

namespace SelectCircuit

/-- **Choices that keep the frame** `σ`: every choice moves qubits to qubits with the same value of
`σ`, so that it needs no Hadamard. -/
def KeepsFrame {Out : Type} (C : SelectCircuit Out) (σ : C.Q → Bool) : Prop :=
  ∀ l, ∀ g ∈ C.sel l, ∀ a, (g.blk a).map σ = g.slot.map σ

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : ι → Type} {S : ∀ i, SelectCircuit (O i)}
  {κ : ι → Type} [∀ i, Fintype (κ i)] {out : ∀ i, κ i → (S i).Q} {ok : ∀ i, O i → Bool} {M : ℕ}
  {Out : Type} {W : Circuit ((∀ i, O i) → Out)} {slot : (Σ i, κ i) → W.Q}
  {σS : ∀ i, (S i).Q → Bool} {σW : W.Q → Bool}

/-- **The frame of a composed circuit**, from those of its parts and of its own locations. -/
def composeFrame (σS : ∀ i, (S i).Q → Bool) (σW : W.Q → Bool) : CQ S M W → Bool :=
  Sum.elim (fun x => σS x.1 x.2.2) σW

theorem isPhase_compose (hS : ∀ i, (S i).IsPhase (σS i)) (hW : W.IsPhase σW) :
    (compose S out ok W slot M).IsPhase (composeFrame σS σW) := by
  refine Circuit.isPhase_iff.mpr fun x hx => ?_
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨i, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨k, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Op.inFrame_map _ (inQ_injective i k) (Circuit.isPhase_iff.mp (hS i) y hy)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Op.inFrame_map _ Sum.inr_injective (Circuit.isPhase_iff.mp hW y hy)

theorem keepsFrame_compose (hS : ∀ i, (S i).KeepsFrame (σS i))
    (ho : ∀ i x, σS i (out i x) = σW (slot ⟨i, x⟩)) :
    (compose S out ok W slot M).KeepsFrame (composeFrame σS σW) := by
  rintro (⟨i, k, l⟩ | l) g hg a
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      change ((g'.blk a).map _).map _ = (g'.slot.map _).map _
      rw [List.map_map, List.map_map]
      exact hS i l g' hg' a
    · have h1 : g = pick out ok slot i := by
        change g ∈ (if _ then [pick out ok slot i] else []) at hg
        split_ifs at hg
        · exact List.mem_singleton.mp hg
        · exact absurd hg List.not_mem_nil
      subst h1
      change ((univ : Finset (κ i)).toList.map _).map _ =
        ((univ : Finset (κ i)).toList.map _).map _
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun x _ => ho i x
  · exact absurd hg List.not_mem_nil

end SelectCircuit

theorem Circuit.isPhase_transversal {Out Out' A : Type} [Fintype A] [DecidableEq A]
    {C : Circuit Out} {σ : C.Q → Bool} (h : C.IsPhase σ) (rd : (A × C.L → Bool) → Out') :
    (C.transversal A rd).IsPhase fun q => σ q.2 := by
  refine isPhase_iff.mpr fun x hx => ?_
  obtain ⟨a, -, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact Op.inFrame_map _ (Prod.mk_right_injective a) (isPhase_iff.mp h y hy)

end CSSTower

namespace BiasedDirect

open CSSTower FibonacciScheme WeightedCover

/-! ### The frames of the preparations -/

theorem isPhase_parCirc {β κ : Type} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
    {n r : ℕ} {S : κ → β → Bool} {fr mxd : β → Bool} {ord : List β} (hn : ord.Nodup)
    (ho : ∀ b, b ∈ ord) : (parCirc n r S fr mxd ord hn ho).IsPhase parFrame := by
  refine Circuit.isPhase_iff.mpr fun x hx => ?_
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
  cases l with
  | fresh b i => cases h : fr b <;> simp [parOp, h, Op.InFrame, parBasis, parFrame]
  | cpl z k b i => cases h : S z b <;> simp [parOp, h, Op.InFrame, parBasis, parFrame]
  | mx b i => cases h : mxd b <;> simp [parOp, h, Op.InFrame, parBasis, parFrame]
  | _ => rfl

theorem isPhase_basePair (t u a : ℕ) : (basePair t u a).IsPhase parFrame := by
  have h : (baseCirc t u).IsPhase parFrame := isPhase_parCirc _ _
  exact Circuit.isPhase_iff.mpr fun x hx => Circuit.isPhase_iff.mp h x hx

/-- **The frame of a preparation**: the ancillas. -/
noncomputable def dirFrame : ∀ n, (dirPair n).1.Q → Bool
  | 0 => SelectCircuit.composeFrame (fun _ => parFrame) fun q => parFrame q.2
  | n + 1 => SelectCircuit.composeFrame (fun i => match i with
      | .inl _ => SelectCircuit.composeFrame (fun _ => dirFrame n) fun q => parFrame q.2
      | .inr _ => dirFrame n) fun q => parFrame q.2

theorem dirFrame_out : ∀ n x, dirFrame n ((dirPair n).2 x) = false
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- **The preparations consist of preparations of `|+⟩`, measurements of `X` and `CPHASE` gates**,
and their choices keep the frame. -/
theorem isPhase_dirPair : ∀ n, (dirPair n).1.IsPhase (dirFrame n) ∧
    (dirPair n).1.KeepsFrame (dirFrame n)
  | 0 => ⟨SelectCircuit.isPhase_compose (fun _ => isPhase_basePair _ _ _)
      (Circuit.isPhase_transversal (isPhase_parCirc _ _) _),
    SelectCircuit.keepsFrame_compose (fun _ _ _ hg => absurd hg List.not_mem_nil) fun _ _ => rfl⟩
  | n + 1 => by
    have h := isPhase_dirPair n
    refine ⟨SelectCircuit.isPhase_compose (fun i => ?_)
      (Circuit.isPhase_transversal (isPhase_parCirc _ _) _),
        SelectCircuit.keepsFrame_compose (fun i => ?_) fun i x => ?_⟩
    · rcases i with i | i
      · exact SelectCircuit.isPhase_compose (fun _ => h.1)
          (Circuit.isPhase_transversal (isPhase_parCirc _ _) _)
      · exact h.1
    · rcases i with i | i
      · exact SelectCircuit.keepsFrame_compose (fun _ => h.2) fun _ x => dirFrame_out n x
      · exact h.2
    · rcases i with i | i
      · rfl
      · exact dirFrame_out n x

/-- **The frame of the encoded circuit.** -/
noncomputable abbrev encFrame {Out : Type} (D : Circuit Out) {j t M u : ℕ}
    {B : SelectCircuit (Bool × Frame j)} {out : (Bool × Addr j) × Fin (2 * t + 1) → B.Q}
    (σ : B.Q → Bool) : (directEncode D B out M u).Q → Bool :=
  SelectCircuit.composeFrame (fun _ => σ) fun q => parFrame q.2

theorem isPhase_directEncode {Out : Type} (D : Circuit Out) {j t M u : ℕ}
    {B : SelectCircuit (Bool × Frame j)} {out : (Bool × Addr j) × Fin (2 * t + 1) → B.Q}
    {σ : B.Q → Bool} (h : B.IsPhase σ) (hk : B.KeepsFrame σ) (ho : ∀ x, σ (out x) = false) :
    (directEncode D B out M u).IsPhase (encFrame D σ) ∧
      (directEncode D B out M u).KeepsFrame (encFrame D σ) :=
  ⟨SelectCircuit.isPhase_compose (fun _ => h)
    (Circuit.isPhase_transversal (isPhase_parCirc _ _) _),
      SelectCircuit.keepsFrame_compose (fun _ => hk) fun _ x => ho x⟩

/-! ### Biased noise and the kinds of faults -/

section Kinds

variable {Out : Type} [Fintype Out] [DecidableEq Out] {W : SelectCircuit Out} {σ : W.Q → Bool}

/-- A fault of the kind `true` is not dephasing. -/
theorem inr_mem_of_circK (hσ : W.IsPhase σ) {Φ : Finset (W.L ⊕ W.L)} (F : (W.biased σ).Real Φ)
    {l : W.L} (h : F.val l ∈ circK W.toCircuit l true) : Sum.inr l ∈ Φ := by
  by_contra hc
  have h1 := (F.property l).1 hc
  have h2 := Circuit.isPhase_iff.mp hσ _ (W.opAt_mem l)
  change (W.opAt l).InFrame _ _ at h2
  rw [circK] at h
  generalize W.opAt l = op at h h1 h2
  cases op with
  | cnot a b hab =>
    obtain ⟨h3, h4⟩ := h1
    rw [h2.2.1] at h3
    rw [h2.2.2] at h4
    exact absurd (h.2.mpr ⟨h3, h4⟩) Bool.noConfusion
  | wait q =>
    change (bif σ q then (F.val l).2.1.1 else (F.val l).1.1.1) = 0 at h1
    rw [show σ q = false from h2] at h1
    exact absurd (h.2.mpr h1) Bool.noConfusion
  | _ => exact absurd h.2 Bool.noConfusion

theorem mem_of_circK {Φ : Finset (W.L ⊕ W.L)} (F : (W.biased σ).Real Φ) {l : W.L} {k : Bool}
    (h : F.val l ∈ circK W.toCircuit l k) : Sum.inl l ∈ Φ ∨ Sum.inr l ∈ Φ := by
  by_contra! hc
  have h1 := (F.property l).2 hc.1 hc.2
  rw [circK] at h
  generalize W.opAt l = op at h
  cases op <;> exact h.1 h1

omit [Fintype Out] [DecidableEq Out] in
/-- A fault has one kind. -/
theorem circK_disjoint {l : W.L} {f : Fault} (h : f ∈ circK W.toCircuit l true) :
    f ∉ circK W.toCircuit l false := by
  intro h'
  rw [circK] at h h'
  generalize W.opAt l = op at h h'
  cases op with
  | cnot a b hab => exact absurd (h.2.mpr (h'.2.mp rfl)) Bool.noConfusion
  | wait q => exact absurd (h.2.mpr (h'.2.mp rfl)) Bool.noConfusion
  | _ => exact absurd h.2 Bool.noConfusion

/-- **The weight of a set of faults with kinds**: under biased noise with the rates `ε` and `ε'`,
faults of the kinds `T` have at most the product of the rates `ε + ε'` of the kind `false` and `ε'`
of the kind `true`. -/
theorem sum_kinds_le (hσ : W.IsPhase σ) {I : Type} [Fintype I] (ν : AdvNoise (W.biased σ) I)
    {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hν : ∀ l, ν.rate (.inl l) ≤ ε)
    (hν' : ∀ l, ν.rate (.inr l) ≤ ε') (T : Finset (W.L × Bool))
    [DecidablePred fun i => ∀ s ∈ T, (ν.real i).val s.1 ∈ circK W.toCircuit s.1 s.2] :
    ∑ i with (∀ s ∈ T, (ν.real i).val s.1 ∈ circK W.toCircuit s.1 s.2), ν.w i ≤
      ∏ s ∈ T, if s.2 then ε' else ε + ε' := by
  classical
  have hp : 0 ≤ ∏ s ∈ T, if s.2 then ε' else ε + ε' :=
    prod_nonneg fun s _ => by split_ifs <;> positivity
  by_cases hT : ∃ l, (l, false) ∈ T ∧ (l, true) ∈ T
  · obtain ⟨l, h1, h2⟩ := hT
    rw [filter_eq_empty_iff.mpr fun i _ h => circK_disjoint (h _ h2) (h _ h1), sum_empty]
    exact hp
  push Not at hT
  set T₀ : Finset W.L := {l | (l, false) ∈ T} with hT₀
  set T₁ : Finset W.L := {l | (l, true) ∈ T} with hT₁
  have hd : Disjoint T₀ T₁ := disjoint_left.mpr fun l h1 h2 =>
    hT l (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hTe : T = T₀.map ⟨fun l => (l, false), fun _ _ h => (Prod.ext_iff.mp h).1⟩ ∪
      T₁.map ⟨fun l => (l, true), fun _ _ h => (Prod.ext_iff.mp h).1⟩ := by
    ext ⟨l, k⟩
    rw [mem_union, mem_map, mem_map]
    constructor
    · intro h
      cases k
      · exact Or.inl ⟨l, mem_filter.mpr ⟨mem_univ l, h⟩, rfl⟩
      · exact Or.inr ⟨l, mem_filter.mpr ⟨mem_univ l, h⟩, rfl⟩
    · rintro (⟨l', h, he⟩ | ⟨l', h, he⟩)
      · exact he ▸ (mem_filter.mp h).2
      · exact he ▸ (mem_filter.mp h).2
  have hprod : ∏ s ∈ T, (if s.2 then ε' else ε + ε') = (ε + ε') ^ #T₀ * ε' ^ #T₁ := by
    conv_lhs => rw [hTe]
    rw [prod_union, prod_map, prod_map]
    · exact congrArg₂ (· * ·) ((prod_congr rfl fun _ _ => ite_eq_right Bool.false_ne_true).trans
        (prod_const _)) ((prod_congr rfl fun _ _ => ite_eq_left rfl).trans (prod_const _))
    · rw [disjoint_left]
      intro s h1 h2
      obtain ⟨l, -, rfl⟩ := mem_map.mp h1
      obtain ⟨l', -, h⟩ := mem_map.mp h2
      exact Bool.noConfusion (Prod.ext_iff.mp h).2
  let Ψ : Finset W.L → Finset (W.L ⊕ W.L) := fun U => U.disjSum (T₀ \ U ∪ T₁)
  calc ∑ i with (∀ s ∈ T, (ν.real i).val s.1 ∈ circK W.toCircuit s.1 s.2), ν.w i
      ≤ ∑ i, ∑ U ∈ T₀.powerset, if Ψ U ⊆ ν.path i then ν.w i else 0 := by
        rw [sum_filter]
        refine sum_le_sum fun i _ => ?_
        have h0 : ∀ U ∈ T₀.powerset, 0 ≤ if Ψ U ⊆ ν.path i then ν.w i else 0 := fun U _ => by
          split_ifs
          · exact ν.w_nonneg i
          · exact le_rfl
        split_ifs with h
        · refine (le_of_eq ?_).trans (single_le_sum h0
            (mem_powerset.mpr (filter_subset (fun l => Sum.inl l ∈ ν.path i) T₀)))
          rw [ite_eq_left]
          rintro (l | l) hl
          · exact (mem_filter.mp (inl_mem_disjSum.mp hl)).2
          · rcases mem_union.mp (inr_mem_disjSum.mp hl) with hl | hl
            · obtain ⟨h1, h2⟩ := mem_sdiff.mp hl
              exact (mem_of_circK (ν.real i) (h _ (mem_filter.mp h1).2)).resolve_left fun h3 =>
                h2 (mem_filter.mpr ⟨h1, h3⟩)
            · exact inr_mem_of_circK hσ (ν.real i) (h _ (mem_filter.mp hl).2)
        · exact sum_nonneg h0
    _ = ∑ U ∈ T₀.powerset, ∑ i with Ψ U ⊆ ν.path i, ν.w i := by
        rw [sum_comm]
        exact sum_congr rfl fun U _ => (sum_filter _ _).symm
    _ ≤ ∑ U ∈ T₀.powerset, ε ^ #U * ε' ^ (#T₀ - #U) * ε' ^ #T₁ := by
        refine sum_le_sum fun U hU => (ν.sum_superset_le (Ψ U)).trans ?_
        have hU' := mem_powerset.mp hU
        rw [prod_disjSum, prod_union (disjoint_of_subset_left sdiff_subset hd), ← mul_assoc,
          ← card_sdiff_of_subset hU']
        have h1 : ∀ (x : ℝ) (e : W.L → W.L ⊕ W.L) (V : Finset W.L), (∀ l, ν.rate (e l) ≤ x) →
            ∏ l ∈ V, ν.rate (e l) ≤ x ^ #V := fun x e V h =>
          (prod_le_prod₀ (fun l _ => ν.rate_nonneg _) fun l _ => h l).trans_eq (prod_const x)
        have h2 : ∀ (e : W.L → W.L ⊕ W.L) (V : Finset W.L), 0 ≤ ∏ l ∈ V, ν.rate (e l) :=
          fun e V => prod_nonneg fun l _ => ν.rate_nonneg _
        exact mul_le_mul (mul_le_mul (h1 ε _ _ hν) (h1 ε' _ _ hν') (h2 _ _) (pow_nonneg hε _))
          (h1 ε' _ _ hν') (h2 _ _) (by positivity)
    _ = ∏ s ∈ T, if s.2 then ε' else ε + ε' := by
        rw [hprod, ← sum_mul, sum_pow_mul_eq_add_pow]

/-- **The rates of the kinds of faults** as extended nonnegative numbers. -/
noncomputable def kindRate (ε ε' : ℝ) (k : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (if k then ε' else ε + ε')

/-- **Events dominated by the kinds of faults** have at most their weight under biased noise. -/
theorem sum_le_of_covK (hσ : W.IsPhase σ) {I : Type} [Fintype I] (ν : AdvNoise (W.biased σ) I)
    {ε ε' v : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hv : 0 ≤ v) (hν : ∀ l, ν.rate (.inl l) ≤ ε)
    (hν' : ∀ l, ν.rate (.inr l) ≤ ε') [∀ A : Set (W.L → Fault), DecidablePred (· ∈ A)]
    {E : Set (W.L → Fault)}
    (h : CovK (circK W.toCircuit) (kindRate ε ε') E (ENNReal.ofReal v)) :
    ∑ i with (ν.real i).val ∈ E, ν.w i ≤ v := by
  classical
  refine sum_le_of_dom ν.w_nonneg (fun i => (ν.real i).val) (fun T => ?_) hv h
  refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_prod_of_nonneg fun s _ => ?_).le
  · convert sum_kinds_le hσ ν hε hε' hν hν' T
    exact Iff.rfl
  · split_ifs <;> positivity

end Kinds

/-! ### The reduction -/

/-- **Biased noise on the encoded circuit is simulated by noise on `D`** with the rate `q'`, if the
simulated faults have the weights of local stochastic noise of rate `q'`. -/
theorem exists_reduce_directEncode {Out : Type} [Fintype Out] [DecidableEq Out] (D : Circuit Out)
    {j t M u : ℕ} {B : SelectCircuit (Bool × Frame j)}
    {out : (Bool × Addr j) × Fin (2 * t + 1) → B.Q} {acc : (B.L → Fault) → Bool}
    {n : (B.L → Fault) → Bool → Bool → Noise j} {cb : (B.L → Fault) → (B.L → Bool) → Bool → Bool}
    {e : (B.L → Fault) → Bool × Addr j → LErr (2 * t + 1)} (hB : IsRepBell B out acc n cb e)
    {σ : (directEncode D B out M u).Q → Bool} (hσ : (directEncode D B out M u).IsPhase σ)
    {ε ε' q' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hq' : 0 ≤ q')
    (h : ∀ S : Finset D.L, CovK (circK (directEncode D B out M u).toCircuit) (kindRate ε ε')
      {F : DirEncL D j M t u B.L → Fault | ∀ l ∈ S, trackF D (errAt D
        (fun i => n (partGot (fun _ => acc) F F i)) fun m l s =>
          leafN (cellBit D (fun x => F (Sum.inr x)) (encE D acc e F) m l s)) l ≠ 0}
      (ENNReal.ofReal q' ^ #S))
    {I : Type} [Fintype I] (ν : AdvNoise ((directEncode D B out M u).biased σ) I)
    (hν : ∀ l, ν.rate (.inl l) ≤ ε) (hν' : ∀ l, ν.rate (.inr l) ≤ ε') :
    ∃ ν' : AdvNoise (CSSTower.noisy D) I, ν'.out = ν.out ∧ ∀ l, ν'.rate l ≤ q' := by
  classical
  refine exists_reduce_of_law ν D (fun i => trackF D (errAt D
    (fun k => n (partGot (fun _ => acc) (ν.real i).val (ν.real i).val k)) fun m l s =>
      leafN (cellBit D (fun x => (ν.real i).val (Sum.inr x)) (encE D acc e (ν.real i).val) m l s)))
        (fun i => lawOf_directEncode D hB (ν.real i).val) fun S => ?_
  have h1 := h S
  rw [← ENNReal.ofReal_pow hq'] at h1
  convert sum_le_of_covK hσ ν hε hε' (pow_nonneg hq' #S) hν hν' h1

/-- The kinds of the faults of the encoded circuit. -/
theorem circK_directEncode {Out : Type} (D : Circuit Out) {j t M u : ℕ}
    {B : SelectCircuit (Bool × Frame j)} {out : (Bool × Addr j) × Fin (2 * t + 1) → B.Q} :
    circK (directEncode D B out M u).toCircuit = encK D (circK B.toCircuit) := by
  refine circK_compose.trans (congrArg (stageK (M := M) _) (funext fun l => ?_))
  exact (circK_transversal _ _ l).trans (congrFun (circK_parCirc _ _) l.2)

end BiasedDirect

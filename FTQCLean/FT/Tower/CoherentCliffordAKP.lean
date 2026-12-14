/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.QubitBathOps
import FTQCLean.FT.Tower.CoherentAKP

/-!
# The Aharonov–Kitaev–Preskill threshold on the quantum Clifford tower

`FTQCLean.FT.Tower.CoherentAKP` proves the threshold for noise from pair interactions with
power-law decaying couplings (Aharonov, Kitaev, Preskill, quant-ph/0510231) on the concatenated
repetition-code tower of *bit* circuits. This file proves it on the **quantum** Clifford tower
(`STower.towerS`, the 7-qubit Steane code), in the coherent model of
`FTQCLean.FT.Tower.CoherentClifford` (register, qubits and a shared bath, `QCoh.wrongProbQ`).

## The model

The evolution of register, qubits and bath is a time-ordered product over a schedule
interleaving the locations of the level-`L` circuit, with ideal operators
`G l = slotOp l (idealK) A_l` (any action on the bath), and **interaction events** `j`, each a fine
step `exp (-i δ H_j)` of a term coupling two qubits `qx j`, `qy j` and the bath
(`QSchedule`, `QAKPNoise`). The term `H_j` is any operator on these two qubits and the bath
(`QCoh.qloc`, the closed algebra of operators on them; for instance `Z_a Z_b ⊗ B` or
`X_a X_b ⊗ B`, `zz_mem_qloc`). Every pair of qubits may interact at every fine step; the couplings
decay as `λ₀ d ^ (-α)`, `α > dim`.

## Results

* `event_step`, `ideal_stepP`, `fault_stepP`, `mem_span_schedProd`: **Lemma 15.6 for interaction
  events between locations, on quantum circuits.** The state is followed as a combination of
  vectors `|s⟩ ⊗ N K_{F, m} |0…0⟩ ⊗ h`: a Pauli-fault branch `K_{F, m}` with faults confined to
  `Ω`, after which a **pending error** `N` acts on the qubits changed by events since their last
  location. An event multiplies the pending error by a local operator (its expansion
  `QCoh.qbW_eq_sum`); a location outside `Ω` commutes with the pending error (disjoint supports,
  `QCoh.IsLocalMat.commute`); a location of `Ω` absorbs the part of the pending error on its
  qubits as a combination of Pauli faults (`QCoh.mul_mem_span_split`, `QCoh.mem_span_skraus`).
  Errors after the last location of a qubit stay pending and are never read.
* `QSchedule.bornLaw_pos_of_coverWeight`: the AKP fault-path operator `W_Ω` maps the initial
  state only to registers whose outcome has positive Born probability for some Pauli fault
  pattern confined to `Ω`.
* `wrongProbQ_le_of_cover`: Theorem 15.5 on the Clifford tower for any locally bounded fault-path
  expansion with this support property.
* `QAKPNoise.wrongProbQ_tower_le`, `exists_level_wrongProbQ_akp`,
  `exists_level_wrongProbQ_akp_strength`: **the AKP threshold on the quantum Clifford tower**: a
  noise strength per location `N δ e^{δ η} λ₀ < akpThreshold cohS 1 c_D α dim` (positive,
  `akpThreshold_cohS_pos`) gives every accuracy.
* `card_loc_le_of_layered`: **a time schedule bounding `N`**: if the circuit runs in layers of
  `d` fine steps and every qubit belongs to a location (a gate or a wait of one layer) in every
  layer, every location contains at most `2 d` pairs (fine step, qubit): `N = 2 d`.

## Restrictions

* The bound is on the outcomes that the ideal circuit never produces (`QCoh.wrongProbQ`), as for
  `QCoh.exists_level_wrongProbQ`.
* Pair interactions with at most one event per ordered pair of qubits and fine step, as in AKP;
  the fine steps are given (the time-ordered exponential of a continuous Hamiltonian is not
  formalized). The locations act ideally on the computer; all noise is in the events.
* The layered schedule bounds `N` for circuits in which every qubit has a location in every layer
  (bounded-duration waits filling the idle steps). The Steane tower `STower.towerS` is a list of
  locations without a parallel schedule; inserting the waits that fill its idle steps changes the
  circuit, and that wait-filled tower is not constructed here.

Sources:
* D. Aharonov, A. Kitaev, J. Preskill, *Fault-tolerant quantum computation with long-range
  correlated noise*, Phys. Rev. Lett. 96, 050504 (2006), `arXiv:quant-ph/0510231`;
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Sections
  15.8 (Lemmas 15.6, 15.7, Theorem 15.5) and 16.3.
-/

open Matrix Finset

namespace QCohAKP

open QCoh CSSTower HTower STower CoherentTower PowerLawThreshold

/-! ## Part 1: schedules of locations and interaction events -/

section Schedule

variable {L Q J : Type} [DecidableEq Q]

/-- The first location of the schedule `σ` acting on the qubit `b` (the location absorbing a
change of `b` made before it). -/
def firstTouch (b : Q) : List ((L × Op Q) ⊕ J) → Option L
  | [] => none
  | Sum.inl x :: σ => if b ∈ opSupp x.2 then some x.1 else firstTouch b σ
  | Sum.inr _ :: σ => firstTouch b σ

/-- The program of locations of a schedule. -/
def progOf (σ : List ((L × Op Q) ⊕ J)) : List (L × Op Q) :=
  σ.filterMap Sum.getLeft?

omit [DecidableEq Q] in
@[simp]
theorem progOf_nil : progOf ([] : List ((L × Op Q) ⊕ J)) = [] := rfl

omit [DecidableEq Q] in
@[simp]
theorem progOf_inl (x : L × Op Q) (σ : List ((L × Op Q) ⊕ J)) :
    progOf (Sum.inl x :: σ) = x :: progOf σ := rfl

omit [DecidableEq Q] in
@[simp]
theorem progOf_inr (j : J) (σ : List ((L × Op Q) ⊕ J)) :
    progOf (Sum.inr j :: σ) = progOf σ := rfl

/-- The time-ordered product of a schedule, later steps to the left. -/
def schedProd {A : Type*} [Monoid A] (G : L → A) (y : J → A) (σ : List ((L × Op Q) ⊕ J)) : A :=
  (σ.map (Sum.elim (fun x => G x.1) y)).reverse.prod

omit [DecidableEq Q] in
theorem schedProd_cons {A : Type*} [Monoid A] (G : L → A) (y : J → A)
    (a : (L × Op Q) ⊕ J) (σ : List ((L × Op Q) ⊕ J)) :
    schedProd G y (a :: σ) = schedProd G y σ * Sum.elim (fun x => G x.1) y a := by
  rw [schedProd, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
  rfl

/-- **The events of the schedule are absorbed by `Φ`**: for every event `j`, the first location
after `j` acting on a qubit of `E j` belongs to `Φ`. -/
def EventsIn (E : J → Finset Q) (Φ : Finset L) (σ : List ((L × Op Q) ⊕ J)) : Prop :=
  ∀ pre j post, σ = pre ++ Sum.inr j :: post → ∀ b ∈ E j, ∀ l, firstTouch b post = some l → l ∈ Φ

theorem EventsIn.tail {E : J → Finset Q} {Φ : Finset L} {a : (L × Op Q) ⊕ J}
    {σ : List ((L × Op Q) ⊕ J)} (h : EventsIn E Φ (a :: σ)) : EventsIn E Φ σ :=
  fun pre j post hσ => h (a :: pre) j post (by rw [hσ, List.cons_append])

theorem EventsIn.head {E : J → Finset Q} {Φ : Finset L} {j : J}
    {σ : List ((L × Op Q) ⊕ J)} (h : EventsIn E Φ (Sum.inr j :: σ)) :
    ∀ b ∈ E j, ∀ l, firstTouch b σ = some l → l ∈ Φ :=
  h [] j σ rfl

end Schedule

/-! ## Part 2: Pauli-fault branches with pending errors -/

section Paths

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (β had ph dg : L → Bool)

variable (H) in
/-- **The Pauli-fault branches with a pending error on `Pd`, after the prefix `P`**:
`|s⟩ ⊗ N K_{F, m} |0…0⟩ ⊗ h`, with Pauli faults `F` confined to `Φ`, a register `s` whose cells
outside `P` are clear and whose record is that of the branch `m`, and a pending error `N` acting
only on the qubits of `Pd`. -/
def gensP (Φ : Finset L) (Pd : Finset Q) (P : List (L × Op Q)) : Set (StateSp (Cfg L Q) H) :=
  {Ψ | ∃ (s : L → Bool) (F : L → Fault) (m : L → Bool) (N : Matrix (Q → F2) (Q → F2) ℂ) (h : H),
    (∀ l, l ∉ Φ → F l = 0) ∧ (∀ l, l ∉ P.map Prod.fst → s l = false) ∧
      qrec β F P m = regRec P s ∧ IsLocalMat Pd N ∧ Ψ = vec s (N *ᵥ kcol β had ph dg F P m) h}

variable (H) in
/-- The branches with any pending error. -/
def gensA (Φ : Finset L) (P : List (L × Op Q)) : Set (StateSp (Cfg L Q) H) :=
  {Ψ | ∃ Pd, Ψ ∈ gensP H β had ph dg Φ Pd P}

variable {β had ph dg}

/-- **An interaction event multiplies the pending error**: an operator on the qubits of `B` and
the bath sends the branches with pending errors on `Pd` into the span of those with pending
errors on `Pd ∪ B`. -/
theorem event_step {Φ : Finset L} {Pd B : Finset Q} {P : List (L × Op Q)}
    {O : CoherentTower.Op (Cfg L Q) H} (hO : O ∈ qloc L H B) {Ψ : StateSp (Cfg L Q) H}
    (hΨ : Ψ ∈ gensP H β had ph dg Φ Pd P) :
    O Ψ ∈ Submodule.span ℂ (gensP H β had ph dg Φ (Pd ∪ B) P) := by
  obtain ⟨s, F, m, N, h, hF, hs, hrec, hN, rfl⟩ := hΨ
  obtain ⟨ι, _, M, h', hM, heq⟩ := exists_sum_vec hO s (N *ᵥ kcol β had ph dg F P m) h
  rw [heq]
  refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
  refine ⟨s, F, m, M i * N, h' i, hF, hs, hrec,
    ((hM i).mono subset_union_right).mul (hN.mono subset_union_left), ?_⟩
  rw [Matrix.mulVec_mulVec]

/-- **An ideal location outside the fault path commutes with the pending error** (their supports
are disjoint) and keeps the branch form. -/
theorem ideal_stepP {Φ : Finset L} {Pd : Finset Q} {P : List (L × Op Q)} (x : L × Op Q)
    (hx : x.1 ∉ P.map Prod.fst) (hxΦ : x.1 ∉ Φ) (hPd : ∀ b ∈ Pd, b ∉ opSupp x.2)
    (A : Bool → H →L[ℂ] H) {Ψ : StateSp (Cfg L Q) H} (hΨ : Ψ ∈ gensP H β had ph dg Φ Pd P) :
    slotOp x.1 (fun b => skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 0 b) A Ψ ∈
      Submodule.span ℂ (gensP H β had ph dg Φ Pd (P ++ [x])) := by
  obtain ⟨s, F, m, N, h, hF, hs, hrec, hN, rfl⟩ := hΨ
  rw [slotOp_vec _ _ _ (hs x.1 hx)]
  refine Submodule.sum_mem _ fun b _ => Submodule.subset_span ?_
  have hF0 : F x.1 = 0 := hF x.1 hxΦ
  refine ⟨Function.update s x.1 b, F, Function.update m x.1 b, N, A b h, hF, fun l hl => ?_, ?_,
    hN, ?_⟩
  · have hne : l ≠ x.1 := fun h => hl (by simp [h])
    rw [Function.update_of_ne hne]
    exact hs l fun h => hl (by simp [h])
  · rw [qrec_snoc, regRec_snoc, Function.update_self, Function.update_self, hF0, flipOf_zero,
      QCoh.bool_add_false, qrec_update _ _ hx, regRec_update hx, hrec]
  · congr 1
    have hcomm : skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 0 b * N =
        N * skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 0 b :=
      (isLocalMat_skraus _ _ _ _ x.2 b).commute hN
        (disjoint_left.mpr fun q hq hqPd => hPd q hqPd hq)
    have h := kcol_snoc β had ph dg F x hx m 0 b
    rw [← hF0, Function.update_eq_self] at h
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, h, hF0]

/-- **A location of the fault path absorbs the pending error on its qubits**: a local operator
on the qubits of the location, its cell and the bath sends the branches with pending errors on
`Pd` into the span of the branches (one more Pauli fault, at this location) with pending errors
on the qubits of `Pd` it does not touch. -/
theorem fault_stepP {Φ : Finset L} {Pd : Finset Q} {P : List (L × Op Q)} (x : L × Op Q)
    (hx : x.1 ∉ P.map Prod.fst) (hxΦ : x.1 ∈ Φ) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (hM : ∀ b, IsLocalMat (opSupp x.2) (M b)) (E : Bool → H →L[ℂ] H)
    {Ψ : StateSp (Cfg L Q) H} (hΨ : Ψ ∈ gensP H β had ph dg Φ Pd P) :
    slotOp x.1 M E Ψ ∈
      Submodule.span ℂ (gensP H β had ph dg Φ (Pd.filter (· ∉ opSupp x.2)) (P ++ [x])) := by
  obtain ⟨s, F, m, N, h, hF, hs, hrec, hN, rfl⟩ := hΨ
  rw [slotOp_vec _ _ _ (hs x.1 hx)]
  refine Submodule.sum_mem _ fun b _ => ?_
  let Λ := (vecL (Function.update s x.1 b) (E b h)).comp (mulVecR (kcol β had ph dg F P m))
  rw [Matrix.mulVec_mulVec]
  change Λ (M b * N) ∈ _
  refine map_mem_span' Λ (fun K hK => ?_) (mul_mem_span_split (hM b) hN)
  obtain ⟨A, B, hA, hB, rfl⟩ := hK
  have hspan := mem_span_skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 b hB
  refine map_mem_span' (Λ.comp (LinearMap.mulLeft ℂ A)) (fun K' hK' => ?_) hspan
  obtain ⟨f, b', hfb, rfl⟩ := hK'
  refine Submodule.subset_span ⟨Function.update s x.1 b, Function.update F x.1 f,
    Function.update m x.1 b', A, E b h, fun l hl => ?_, fun l hl => ?_, ?_, hA, ?_⟩
  · have hne : l ≠ x.1 := fun h => hl (h ▸ hxΦ)
    rw [Function.update_of_ne hne]
    exact hF l hl
  · have hne : l ≠ x.1 := fun h => hl (by simp [h])
    rw [Function.update_of_ne hne]
    exact hs l fun h => hl (by simp [h])
  · rw [qrec_snoc, regRec_snoc, Function.update_self, Function.update_self, Function.update_self,
      qrec_update _ _ hx, qrec_updateF _ _ hx, regRec_update hx, hrec]
    exact qupd_congr x.1 x.2 hfb _
  · rw [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    change vec _ ((A * _) *ᵥ _) _ = _
    rw [← Matrix.mulVec_mulVec, kcol_snoc β had ph dg F x hx m f b']

omit [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] in
theorem nodup_append_cons {P : List (L × Op Q)} {x : L × Op Q} {R : List (L × Op Q)}
    (h : ((P ++ x :: R).map Prod.fst).Nodup) :
    x.1 ∉ P.map Prod.fst ∧ (((P ++ [x]) ++ R).map Prod.fst).Nodup := by
  rw [List.append_assoc, List.singleton_append]
  refine ⟨fun hx => ?_, h⟩
  rw [List.map_append, List.map_cons] at h
  exact (List.nodup_append.mp h).2.2 _ hx _ (List.mem_cons_self) rfl

/-- **Lemma 15.6 for interaction events on quantum circuits.** Let the operator of every location
be ideal (any action on the bath) and the operator `y j` of every event act only on the qubits of
`E j` and the bath, and let the first location after each event acting on one of its qubits
belong to `Φ`. Then the time-ordered product sends a branch with pending errors on `Pd` (whose
next locations are in `Φ`) into the span of the Pauli-fault branches of the whole program with
faults confined to `Φ`. -/
theorem mem_span_schedProd {J : Type} (Φ : Finset L) (E : J → Finset Q)
    (G : L → CoherentTower.Op (Cfg L Q) H) (y : J → CoherentTower.Op (Cfg L Q) H)
    (hy : ∀ j, y j ∈ qloc L H (E j)) :
    ∀ (σ : List ((L × Op Q) ⊕ J)) (P : List (L × Op Q)) (Pd : Finset Q),
      ((P ++ progOf σ).map Prod.fst).Nodup →
      (∀ x ∈ progOf σ, ∃ A : Bool → H →L[ℂ] H,
        G x.1 = slotOp x.1 (fun b => skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 0 b) A) →
      EventsIn E Φ σ → (∀ b ∈ Pd, ∀ l, firstTouch b σ = some l → l ∈ Φ) →
      ∀ Ψ ∈ gensP H β had ph dg Φ Pd P,
        schedProd G y σ Ψ ∈ Submodule.span ℂ (gensA H β had ph dg Φ (P ++ progOf σ))
  | [], P, Pd, _, _, _, _, Ψ, hΨ => by
    rw [progOf_nil, List.append_nil]
    exact Submodule.subset_span ⟨Pd, hΨ⟩
  | Sum.inl x :: σ, P, Pd, hnd, hG, hev, hPd, Ψ, hΨ => by
    rw [progOf_inl] at hnd hG ⊢
    obtain ⟨hx, hnd'⟩ := nodup_append_cons hnd
    have hG' : ∀ z ∈ progOf σ, ∃ A : Bool → H →L[ℂ] H, G z.1 =
        slotOp z.1 (fun b => skraus (β z.1) (had z.1) (ph z.1) (dg z.1) z.2 0 b) A :=
      fun z hz => hG z (List.mem_cons_of_mem _ hz)
    obtain ⟨A, hA⟩ := hG x List.mem_cons_self
    rw [schedProd_cons, mul_apply_eq_comp]
    change schedProd G y σ (G x.1 Ψ) ∈ _
    rw [show P ++ x :: progOf σ = (P ++ [x]) ++ progOf σ by simp]
    by_cases hxΦ : x.1 ∈ Φ
    · have hstep := fault_stepP x hx hxΦ
        (fun b => skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 0 b)
        (fun b => isLocalMat_skraus _ _ _ _ x.2 b) A hΨ
      rw [← hA] at hstep
      refine map_mem_span' (schedProd G y σ).toLinearMap (fun v hv => ?_) hstep
      exact mem_span_schedProd Φ E G y hy σ (P ++ [x]) _ hnd' hG' hev.tail (fun b hb l hl => by
        have hb' := mem_filter.mp hb
        refine hPd b hb'.1 l ?_
        simp only [firstTouch, hb'.2, ite_false]
        exact hl) v hv
    · have hdisj : ∀ b ∈ Pd, b ∉ opSupp x.2 := fun b hb hbs => hxΦ (hPd b hb x.1 (by
        simp only [firstTouch, hbs, ite_true]))
      have hstep := ideal_stepP x hx hxΦ hdisj A hΨ
      rw [← hA] at hstep
      refine map_mem_span' (schedProd G y σ).toLinearMap (fun v hv => ?_) hstep
      exact mem_span_schedProd Φ E G y hy σ (P ++ [x]) Pd hnd' hG' hev.tail (fun b hb l hl => by
        refine hPd b hb l ?_
        simp only [firstTouch, hdisj b hb, ite_false]
        exact hl) v hv
  | Sum.inr j :: σ, P, Pd, hnd, hG, hev, hPd, Ψ, hΨ => by
    rw [progOf_inr] at hnd hG ⊢
    rw [schedProd_cons, mul_apply_eq_comp]
    change schedProd G y σ (y j Ψ) ∈ _
    refine map_mem_span' (schedProd G y σ).toLinearMap (fun v hv => ?_) (event_step (hy j) hΨ)
    exact mem_span_schedProd Φ E G y hy σ P (Pd ∪ E j) hnd hG hev.tail (fun b hb l hl => by
      rcases mem_union.mp hb with hb | hb
      · exact hPd b hb l hl
      · exact hev.head b hb l hl) v hv

/-- **The support of a combination of branches**: a nonzero component at `p` comes from a branch
of the circuit with Pauli faults confined to `Φ` whose record is read from the register `p.1` and
whose Kraus operator does not annihilate `|0…0⟩` (the pending error is never read). -/
theorem exists_branch_of_mem_spanA {Φ : Finset L} {P : List (L × Op Q)}
    {Ψ : StateSp (Cfg L Q) H} (hΨ : Ψ ∈ Submodule.span ℂ (gensA H β had ph dg Φ P))
    (p : Cfg L Q) (hp : Ψ p ≠ 0) :
    ∃ (F : L → Fault) (m : L → Bool), (∀ l, l ∉ Φ → F l = 0) ∧ qrec β F P m = regRec P p.1 ∧
      ∃ u, kcol β had ph dg F P m u ≠ 0 := by
  induction hΨ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨Pd, s, F, m, N, h, hF, -, hrec, -, rfl⟩ := hv
    rw [vec_apply] at hp
    split_ifs at hp with hps
    · refine ⟨F, m, hF, by rw [hps, hrec], ?_⟩
      by_contra hk
      push Not at hk
      have h0 : kcol β had ph dg F P m = 0 := funext hk
      rw [h0, Matrix.mulVec_zero, Pi.zero_apply, zero_smul] at hp
      exact hp rfl
    · exact absurd rfl hp
  | zero => exact absurd rfl hp
  | add v w _ _ hv hw =>
    rw [PiLp.add_apply] at hp
    by_cases h : v p = 0
    · rw [h, zero_add] at hp
      exact hw hp
    · exact hv h
  | smul c v _ hv =>
    rw [PiLp.smul_apply] at hp
    exact hv (right_ne_zero_of_smul hp)

end Paths

/-! ## Part 3: the evolution as a multilinear function of the event factors -/

section Multilinear

variable {L Q J : Type} [DecidableEq L] [DecidableEq J]

omit [DecidableEq L] [DecidableEq J] in
/-- The label of a step of a schedule: a location or an event. -/
def lab : (L × Op Q) ⊕ J → L ⊕ J :=
  Sum.map Prod.fst id

/-- The steps of a schedule, in reverse order of time. -/
def schedEquiv (σ : List ((L × Op Q) ⊕ J)) (hnd : (σ.map lab).Nodup)
    (hc : ∀ i, i ∈ σ.map lab) : Fin (σ.map lab).length ≃ L ⊕ J :=
  Fin.revPerm.trans (List.Nodup.getEquivOfForallMemList _ hnd hc)

/-- The evolution of a schedule as a multilinear function of the operators of all its steps. -/
noncomputable def schedMulti (σ : List ((L × Op Q) ⊕ J)) (hnd : (σ.map lab).Nodup)
    (hc : ∀ i, i ∈ σ.map lab) (A : Type*) [Ring A] [Algebra ℂ A] :
    MultilinearMap (RingHom.id ℂ) (fun _ : L ⊕ J => A) A :=
  (MultilinearMap.mkPiAlgebraFin ℂ _ A).domDomCongr (schedEquiv σ hnd hc)

theorem schedMulti_apply (σ : List ((L × Op Q) ⊕ J)) (hnd : (σ.map lab).Nodup)
    (hc : ∀ i, i ∈ σ.map lab) {A : Type*} [Ring A] [Algebra ℂ A] (z : L ⊕ J → A) :
    schedMulti σ hnd hc A z = ((σ.map lab).map z).reverse.prod := by
  rw [schedMulti, MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply]
  congr 1
  have h1 : (fun i => z (schedEquiv σ hnd hc i)) =
      fun i => (fun j : Fin (σ.map lab).length => z (σ.map lab)[(j : ℕ)]) i.rev := by
    funext i
    rfl
  rw [h1]
  refine (ofFn_rev (fun j : Fin _ => z (σ.map lab)[(j : ℕ)])).trans ?_
  rw [List.ofFn_getElem_eq_map]

theorem norm_schedMulti_le [Fintype L] [Fintype J] (σ : List ((L × Op Q) ⊕ J))
    (hnd : (σ.map lab).Nodup) (hc : ∀ i, i ∈ σ.map lab) {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [NormOneClass A] (z : L ⊕ J → A) :
    ‖schedMulti σ hnd hc A z‖ ≤ ∏ i, ‖z i‖ := by
  rw [schedMulti, MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply]
  refine (List.norm_prod_le _).trans (le_of_eq ?_)
  rw [List.map_ofFn, List.prod_ofFn]
  exact Equiv.prod_comp (schedEquiv σ hnd hc) fun i => ‖z i‖

/-- The evolution as a multilinear function of the event operators, the operators of the
locations being fixed to `G`. -/
noncomputable def schedEvol (σ : List ((L × Op Q) ⊕ J)) (hnd : (σ.map lab).Nodup)
    (hc : ∀ i, i ∈ σ.map lab) {A : Type*} [Ring A] [Algebra ℂ A] (G : L → A) :
    MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A :=
  (schedMulti σ hnd hc A).currySum G

theorem schedEvol_apply (σ : List ((L × Op Q) ⊕ J)) (hnd : (σ.map lab).Nodup)
    (hc : ∀ i, i ∈ σ.map lab) {A : Type*} [Ring A] [Algebra ℂ A] (G : L → A) (y : J → A) :
    schedEvol σ hnd hc G y = schedProd G y σ := by
  rw [schedEvol, MultilinearMap.currySum_apply', schedMulti_apply, List.map_map, schedProd]
  congr 3
  funext a
  cases a <;> rfl

theorem norm_schedEvol_le [Finite L] [Fintype J] (σ : List ((L × Op Q) ⊕ J))
    (hnd : (σ.map lab).Nodup) (hc : ∀ i, i ∈ σ.map lab) {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [NormOneClass A] {G : L → A} (hG : ∀ l, ‖G l‖ ≤ 1) (y : J → A) :
    ‖schedEvol σ hnd hc G y‖ ≤ ∏ j, ‖y j‖ := by
  have := Fintype.ofFinite L
  rw [schedEvol, MultilinearMap.currySum_apply']
  refine (norm_schedMulti_le σ hnd hc _).trans ?_
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  calc (∏ l, ‖G l‖) * ∏ j, ‖y j‖ ≤ 1 * ∏ j, ‖y j‖ :=
        mul_le_mul_of_nonneg_right (prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => hG l)
          (prod_nonneg fun _ _ => norm_nonneg _)
    _ = ∏ j, ‖y j‖ := one_mul _

end Multilinear

/-! ## Part 4: interaction schedules of a Clifford circuit and their fault paths -/

/-- **A schedule of interaction events on a Clifford circuit**: the locations of `D`, in the
order of its program, interleaved with interaction events `j : J`, each occurring once. The
operator `G l` of a location is the ideal location with any (contractive) action on the bath:
all the noise is in the event operators. -/
structure QSchedule {Out : Type} (D : STower.Circuit Out) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (J : Type) where
  /-- The steps in the order of time. -/
  sched : List ((D.L × Op D.Q) ⊕ J)
  /-- The locations occur in the order of the program. -/
  prog_eq : progOf sched = D.prog
  /-- Every step occurs once. -/
  nodup : (sched.map lab).Nodup
  /-- Every event occurs. -/
  mem_events : ∀ j, Sum.inr j ∈ sched
  /-- The ideal location operators on register, qubits and bath. -/
  G : D.L → CoherentTower.Op (Cfg D.L D.Q) H
  /-- They are contractions. -/
  norm_G_le : ∀ l, ‖G l‖ ≤ 1
  /-- They perform the ideal location, with any action on the bath. -/
  ideal : ∀ x ∈ D.prog, ∃ A : Bool → H →L[ℂ] H, G x.1 = slotOp x.1 (idealK D x) A

namespace QSchedule

variable {Out : Type} {D : STower.Circuit Out} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {J : Type}

theorem mem_lab (P : QSchedule D H J) (i : D.L ⊕ J) : i ∈ P.sched.map lab := by
  rcases i with l | j
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete l)
    rw [← P.prog_eq, progOf, List.mem_filterMap] at hx
    obtain ⟨a, ha, hax⟩ := hx
    rcases a with a | a
    · simp only [Sum.getLeft?_inl, Option.some.injEq] at hax
      subst hax
      exact List.mem_map.mpr ⟨Sum.inl a, ha, rfl⟩
    · simp at hax
  · exact List.mem_map.mpr ⟨Sum.inr j, P.mem_events j, rfl⟩

/-- The evolution of register, qubits and bath as a multilinear function of the event
operators. -/
noncomputable def evolM [DecidableEq J] (P : QSchedule D H J) :
    MultilinearMap (RingHom.id ℂ) (fun _ : J => CoherentTower.Op (Cfg D.L D.Q) H)
      (CoherentTower.Op (Cfg D.L D.Q) H) :=
  schedEvol P.sched P.nodup P.mem_lab P.G

theorem evolM_apply [DecidableEq J] (P : QSchedule D H J)
    (y : J → CoherentTower.Op (Cfg D.L D.Q) H) : P.evolM y = schedProd P.G y P.sched :=
  schedEvol_apply _ _ _ _ _

theorem norm_evolM_le [DecidableEq J] [Nontrivial H] [Fintype J] (P : QSchedule D H J)
    (y : J → CoherentTower.Op (Cfg D.L D.Q) H) : ‖P.evolM y‖ ≤ ∏ j, ‖y j‖ :=
  norm_schedEvol_le _ _ _ P.norm_G_le y

/-- **Lemma 15.6 and Lemma 14.5 for the AKP fault paths of a Clifford circuit.** Let every event
`j` act, through `X j - 1`, only on the qubits `bits j` and the bath, and let the first location
after `j` acting on each of these qubits be one of the locations `supp j` of the event. If the
fault-path operator `W_Ω` (the sum over the sets of events making exactly the locations of `Ω`
faulty) maps the initial state to a vector with a nonzero component at the register `p.1`, then
some Pauli fault pattern confined to `Ω` gives the outcome read from `p.1` positive Born
probability. -/
theorem bornLaw_pos_of_coverWeight [DecidableEq Out] [Fintype J] [LinearOrder J]
    (P : QSchedule D H J)
    (supp : J → Finset D.L) (bits : J → Finset D.Q) (X : J → CoherentTower.Op (Cfg D.L D.Q) H)
    (hX : ∀ j, X j - 1 ∈ qloc D.L H (bits j))
    (htouch : ∀ pre j post, P.sched = pre ++ Sum.inr j :: post → ∀ b ∈ bits j, ∀ l,
      firstTouch b post = some l → l ∈ supp j) (Ω : Finset D.L) (h₀ : H) (p : Cfg D.L D.Q)
    (hp : coverWeight P.evolM supp X Ω (initVec D.L D.Q h₀) p ≠ 0) :
    ∃ F : D.L → Fault, (∀ l, l ∉ Ω → F l = 0) ∧
      0 < D.bornLaw F (D.readout (regRec D.prog p.1)) := by
  classical
  unfold coverWeight at hp
  rw [FunLike.coe_sum, Finset.sum_apply, QCoh.sum_apply'] at hp
  obtain ⟨F, hF, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  have hΩ : eventFaultPath supp F = Ω := (mem_filter.mp hF).2
  rw [evolM_apply] at hne
  have hy : ∀ j, F.piecewise (fun j => X j - 1) 1 j ∈
      qloc D.L H (if j ∈ F then bits j else ∅) := by
    intro j
    by_cases hj : j ∈ F
    · rw [Finset.piecewise_eq_of_mem _ _ _ hj, ite_eq_left hj]
      exact hX j
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hj, ite_eq_right hj]
      exact Subalgebra.one_mem _
  have hev : EventsIn (fun j => if j ∈ F then bits j else ∅) Ω P.sched := by
    intro pre j post hσ b hb l hl
    by_cases hj : j ∈ F
    · simp only [hj, ↓reduceIte] at hb
      rw [← hΩ]
      exact mem_eventFaultPath.mpr ⟨j, hj, htouch pre j post hσ b hb l hl⟩
    · simp only [hj, ↓reduceIte] at hb
      exact absurd hb (notMem_empty b)
  have hinit : initVec D.L D.Q h₀ ∈ gensP H D.basis D.had D.ph D.dg Ω ∅ [] := by
    refine ⟨0, 0, 0, 1, h₀, fun _ _ => rfl, fun _ _ => rfl, rfl, isLocalMat_one _, ?_⟩
    rw [Matrix.one_mulVec]
    rfl
  have hmem := mem_span_schedProd (β := D.basis) (had := D.had) (ph := D.ph) (dg := D.dg) Ω _
    P.G _ hy P.sched [] ∅ (by rw [List.nil_append, P.prog_eq]; exact D.nodup)
    (fun x hx => P.ideal x (by rw [← P.prog_eq]; exact hx)) hev (by simp) _ hinit
  rw [List.nil_append, P.prog_eq] at hmem
  obtain ⟨Fl, m, hFl, hrec, u, hu⟩ := exists_branch_of_mem_spanA hmem p hne
  refine ⟨Fl, hFl, ?_⟩
  have h := bornLaw_pos_of_kcol_ne_zero D Fl m hu
  rwa [show D.qrecord Fl m = regRec D.prog p.1 from hrec] at h

end QSchedule

/-! ## Part 5: Theorem 15.5 on the Clifford tower for any register-confined expansion -/

section Tower

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- **Theorem 15.5 on the quantum Clifford tower, for any fault-path expansion.** Let the
evolution `U` of the level-`L` simulation of `C` be a sum of operators `W_Φ` over the sets `Φ` of
its locations, locally bounded with the rate `q₀` (below the threshold), each mapping the initial
state only to registers whose outcome has positive Born probability for some Pauli fault pattern
confined to `Φ`. Then the final state gives an outcome that the ideal circuit never produces with
probability at most `(((1 + p_L) ^ T - 1) ‖h₀‖) ^ 2`. This is `QCoh.wrongProbQ_tower_le` with
the noise model replaced by its two consequences used in the proof. -/
theorem wrongProbQ_le_of_cover (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2)
    (hth : q₀ ≤ thresholdRate cohS 1)
    (W : Finset (towerS C L).L → CoherentTower.Op (Cfg (towerS C L).L (towerS C L).Q) H)
    (U : CoherentTower.Op (Cfg (towerS C L).L (towerS C L).Q) H) (hsum : ∑ Φ, W Φ = U)
    (hW : IsLocallyBounded W fun _ => q₀) (h₀ : H)
    (hsupp : ∀ Φ p, W Φ (initVec _ _ h₀) p ≠ 0 → ∃ F : (towerS C L).L → Fault,
      (∀ l, l ∉ Φ → F l = 0) ∧
        0 < (towerS C L).bornLaw F ((towerS C L).readout (regRec (towerS C L).prog p.1))) :
    wrongProbQ C (towerS C L) (U (initVec _ _ h₀)) ≤
      (((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1) * ‖h₀‖) ^ 2 := by
  set ψ₀ := initVec (towerS C L).L (towerS C L).Q h₀
  set good := ∑ Φ with cbadS C L Φ = ∅, W Φ with hgooddef
  set bad := ∑ Φ with ¬ cbadS C L Φ = ∅, W Φ with hbaddef
  have hev : U = good + bad := by
    rw [← hsum]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hbad : ‖bad‖ ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1 :=
    norm_sum_cbadS_ne_le C hq₀ hsmall hth L W hW
  have hgood : ∀ p, C.bornLaw 0 ((towerS C L).readout (regRec (towerS C L).prog p.1)) = 0 →
      good ψ₀ p = 0 := by
    intro p hp
    rw [hgooddef, FunLike.coe_sum, Finset.sum_apply, QCoh.sum_apply']
    refine sum_eq_zero fun Φ hΦ => ?_
    by_contra hne
    obtain ⟨F, hF, hpos⟩ := hsupp Φ p hne
    rw [bornLaw_eq_of_cbadS_eq_empty C hC L Φ F hF (mem_filter.mp hΦ).2, hp] at hpos
    exact lt_irrefl _ hpos
  rw [hev]
  have h1 : wrongProbQ C (towerS C L) ((good + bad) ψ₀) =
      ∑ p with C.bornLaw 0 ((towerS C L).readout (regRec (towerS C L).prog p.1)) = 0,
        ‖bad ψ₀ p‖ ^ 2 := by
    refine sum_congr rfl fun p hp => ?_
    rw [_root_.add_apply, PiLp.add_apply, hgood p (mem_filter.mp hp).2, zero_add]
  rw [h1]
  calc ∑ p with C.bornLaw 0 ((towerS C L).readout (regRec (towerS C L).prog p.1)) = 0,
        ‖bad ψ₀ p‖ ^ 2 ≤ ∑ p, ‖bad ψ₀ p‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = ‖bad ψ₀‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ _).symm
    _ ≤ (‖bad‖ * ‖ψ₀‖) ^ 2 := by
        gcongr
        exact bad.le_opNorm ψ₀
    _ ≤ _ := by
        rw [norm_initVec]
        gcongr

end Tower

/-! ## Part 6: power-law correlated noise on the Clifford tower -/

section AKP

/-- **Aharonov–Kitaev–Preskill noise with power-law couplings on a Clifford circuit**
(quant-ph/0510231; Gottesman, Section 16.3). The evolution of register, qubits and bath is the
time-ordered product of the ideal location operators of a `QSchedule` and of interaction events
`j`, each a fine step `exp (-i δ H_j)` of a term coupling the qubits `qx j` and `qy j` and the
bath (with arbitrary memory) at the fine time step `time j`:
* `H_j` acts only on the qubits `qx j`, `qy j` and the bath (`QCoh.qloc`);
* the location `loc b τ` of the qubit `b` at the fine step `τ` is the first location after the
  event acting on `b`, and every location contains at most `N` pairs (fine step, qubit);
* at most one event couples a given ordered pair of qubits at a given fine step;
* the couplings decay as a power of the distance: `‖H_j‖ ≤ str (qx j) (qy j)`, with
  `str u v ≤ λ₀ d(u, v) ^ (-α)` for `u ≠ v` and `str u u ≤ λ₀`, in a `dim`-dimensional
  arrangement (at most `c_D r ^ (dim - 1)` qubits at distance `r` from any qubit). -/
structure QAKPNoise {Out : Type} (D : STower.Circuit Out) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (N : ℕ) (δ η lam₀ cD α dim : ℝ) where
  /-- The interaction events. -/
  J : Type
  [fintypeJ : Fintype J]
  [linearOrderJ : LinearOrder J]
  /-- The schedule of locations and events, with the ideal location operators. -/
  sch : QSchedule D H J
  /-- The two qubits coupled by an event. -/
  qx : J → D.Q
  /-- The two qubits coupled by an event. -/
  qy : J → D.Q
  /-- The fine time step of an event. -/
  time : J → ℕ
  /-- The location of a qubit at a fine time step. -/
  loc : D.Q → ℕ → D.L
  /-- The location of a qubit at the time of an event is the first location after the event
  acting on the qubit. -/
  touch : ∀ pre j post, sch.sched = pre ++ Sum.inr j :: post →
    ∀ b ∈ ({qx j, qy j} : Finset D.Q), ∀ l, firstTouch b post = some l → l = loc b (time j)
  /-- The number of fine time steps. -/
  T : ℕ
  time_lt : ∀ j, time j < T
  /-- At most one event per ordered pair of qubits and fine step. -/
  inj : Function.Injective fun j => ((time j, qx j), qy j)
  /-- Every location contains at most `N` pairs (fine step, qubit). -/
  card_loc_le : ∀ l, #((range T ×ˢ univ).filter fun tq : ℕ × D.Q => loc tq.2 tq.1 = l) ≤ N
  /-- The interaction terms. -/
  Ham : J → CoherentTower.Op (Cfg D.L D.Q) H
  /-- An interaction term acts only on the two qubits it couples and the bath. -/
  local_Ham : ∀ j, Ham j ∈ qloc D.L H {qx j, qy j}
  /-- The interaction steps are contractions (for instance, `H_j` self-adjoint on a complete
  bath, `CoherentAKP.norm_stepFactor_le_one`). -/
  norm_step_le : ∀ j, ‖stepFactor δ Ham j‖ ≤ 1
  /-- The distance between qubits. -/
  dist : D.Q → D.Q → ℕ
  dist_symm : ∀ u v, dist u v = dist v u
  one_le_dist : ∀ u v, u ≠ v → 1 ≤ dist u v
  /-- A `dim`-dimensional arrangement. -/
  card_sphere_le : ∀ u (r : ℕ), 1 ≤ r →
    (#(univ.filter fun v => dist u v = r) : ℝ) ≤ cD * (r : ℝ) ^ (dim - 1)
  /-- The coupling strengths. -/
  str : D.Q → D.Q → ℝ
  str_nonneg : ∀ u v, 0 ≤ str u v
  /-- Power-law decay. -/
  str_le : ∀ u v, u ≠ v → str u v ≤ lam₀ * (dist u v : ℝ) ^ (-α)
  str_self : ∀ u, str u u ≤ lam₀
  norm_Ham_le : ∀ j, ‖Ham j‖ ≤ str (qx j) (qy j)
  str_le_eta : ∀ j, str (qx j) (qy j) ≤ η

attribute [instance] QAKPNoise.fintypeJ QAKPNoise.linearOrderJ

namespace QAKPNoise

variable {Out : Type} {D : STower.Circuit Out} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {N : ℕ} {δ η lam₀ cD α dim : ℝ}

/-- The evolution of register, qubits and bath. -/
noncomputable def evolution [CompleteSpace H] (Nz : QAKPNoise D H N δ η lam₀ cD α dim) :
    CoherentTower.Op (Cfg D.L D.Q) H :=
  Nz.sch.evolM (stepFactor δ Nz.Ham)

/-- The fault-path operators `W_Ω` (Aharonov–Kitaev–Preskill, Section III). -/
noncomputable def W [CompleteSpace H] (Nz : QAKPNoise D H N δ η lam₀ cD α dim)
    (Ω : Finset D.L) : CoherentTower.Op (Cfg D.L D.Q) H :=
  coverWeight Nz.sch.evolM (pairSupp Nz.loc Nz.time Nz.qx Nz.qy) (stepFactor δ Nz.Ham) Ω

theorem sum_W [CompleteSpace H] (Nz : QAKPNoise D H N δ η lam₀ cD α dim) :
    ∑ Ω, Nz.W Ω = Nz.evolution :=
  sum_coverWeight _ _ _

/-- The interaction steps act only on the two qubits they couple and the bath. -/
theorem step_sub_one_mem [CompleteSpace H] (Nz : QAKPNoise D H N δ η lam₀ cD α dim) (j : Nz.J) :
    stepFactor δ Nz.Ham j - 1 ∈ qloc D.L H {Nz.qx j, Nz.qy j} :=
  Subalgebra.sub_mem _ (exp_mem_qloc (Subalgebra.smul_mem _ (Nz.local_Ham j) _))
    (Subalgebra.one_mem _)

/-- **Lemma 15.6 and Lemma 14.5 for power-law correlated noise on a Clifford circuit.** -/
theorem bornLaw_pos_of_W [DecidableEq Out] [CompleteSpace H]
    (Nz : QAKPNoise D H N δ η lam₀ cD α dim)
    (Ω : Finset D.L) (h₀ : H) (p : Cfg D.L D.Q) (hp : Nz.W Ω (initVec D.L D.Q h₀) p ≠ 0) :
    ∃ F : D.L → Fault, (∀ l, l ∉ Ω → F l = 0) ∧
      0 < D.bornLaw F (D.readout (regRec D.prog p.1)) := by
  refine Nz.sch.bornLaw_pos_of_coverWeight _ (fun j => {Nz.qx j, Nz.qy j}) _ Nz.step_sub_one_mem
    (fun pre j post hσ b hb l hl => ?_) Ω h₀ p hp
  rw [Nz.touch pre j post hσ b hb l hl]
  simp only [pairSupp, mem_insert, mem_singleton] at hb ⊢
  rcases hb with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The AKP fault-path bound on the circuit**: the operators `W_Ω` are locally bounded with the
rate `√(2 N δ e^{δ η} λ₀ (1 + c_D ∑ r ^ (dim - 1 - α)))`, independent of the size of the
circuit. -/
theorem isLocallyBounded_W [Nontrivial H] [CompleteSpace H]
    (Nz : QAKPNoise D H N δ η lam₀ cD α dim) (hδ : 0 ≤ δ) (hD : dim < α) (hcD : 0 ≤ cD)
    (hlam₀ : 0 ≤ lam₀) (h1 : akpRate N δ η (powerLawSum lam₀ cD α dim) ≤ 1) :
    IsLocallyBounded Nz.W fun _ => √(akpRate N δ η (powerLawSum lam₀ cD α dim)) := by
  have := akp_powerLaw_isLocallyBounded Nz.sch.evolM Nz.sch.norm_evolM_le Nz.loc Nz.time Nz.qx
    Nz.qy
    Nz.inj Nz.time_lt Nz.card_loc_le Nz.Ham hδ Nz.norm_step_le Nz.dist Nz.dist_symm
    Nz.one_le_dist hD hcD hlam₀ Nz.card_sphere_le Nz.str Nz.str_nonneg Nz.str_le Nz.str_self
    Nz.norm_Ham_le Nz.str_le_eta h1
  exact this

end QAKPNoise

end AKP

/-! ## Part 7: the threshold for power-law correlated noise on the Clifford tower -/

section Threshold

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Nontrivial H] [CompleteSpace H]

/-- **The AKP threshold on the quantum Clifford tower, the bound** (quant-ph/0510231, main
theorem; Gottesman, Section 16.3 with Theorem 15.5). Let the level-`L` simulation of a Clifford
circuit `C` (with `T` locations acting on prepared qubits) in the Steane tower undergo noise from
pair interactions with power-law decaying couplings (`QAKPNoise`, `α > dim`), and let the
per-location rate `q₀ = √(2 N δ e^{δ η} Λ)`, `Λ = λ₀ (1 + c_D ∑ r ^ (dim - 1 - α))`, satisfy
`(1 + 4 q₀) ^ 810 ≤ 2` and `q₀ ≤ 1 / 10484640`. From `|0⟩ ⊗ |0…0⟩ ⊗ h₀`, the final state gives an
outcome that the ideal circuit never produces with probability at most
`(((1 + p_L) ^ T - 1) ‖h₀‖) ^ 2`, `p_L = p_th (q₀ / p_th) ^ (2 ^ L)`. -/
theorem QAKPNoise.wrongProbQ_tower_le (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    (L : ℕ) {N : ℕ} {δ η lam₀ cD α dim : ℝ}
    (Nz : QAKPNoise (towerS C L) H N δ η lam₀ cD α dim) (hδ : 0 ≤ δ) (hD : dim < α)
    (hcD : 0 ≤ cD) (hlam₀ : 0 ≤ lam₀)
    (hsmall : (1 + 4 * √(akpRate N δ η (powerLawSum lam₀ cD α dim))) ^ 810 ≤ 2)
    (hth : √(akpRate N δ η (powerLawSum lam₀ cD α dim)) ≤ thresholdRate cohS 1) (h₀ : H) :
    wrongProbQ C (towerS C L) (Nz.evolution (initVec _ _ h₀)) ≤
      (((1 + NonMarkovianLevel.towerRate cohS 1
        (√(akpRate N δ η (powerLawSum lam₀ cD α dim))) L) ^ Fintype.card C.L - 1) * ‖h₀‖) ^ 2 := by
  have h0 := akpRate_nonneg N hδ (powerLawSum_nonneg (α := α) (D := dim) hlam₀ hcD) (η := η)
  have hq := CoherentAKP.le_quarter_of_small (by norm_num) (Real.sqrt_nonneg _) hsmall
  have h1 : akpRate N δ η (powerLawSum lam₀ cD α dim) ≤ 1 :=
    calc akpRate N δ η (powerLawSum lam₀ cD α dim)
        = √(akpRate N δ η (powerLawSum lam₀ cD α dim)) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hq 2
      _ ≤ 1 := by norm_num
  exact wrongProbQ_le_of_cover C hC L (Real.sqrt_nonneg _) hsmall hth Nz.W Nz.evolution
    Nz.sum_W (Nz.isLocallyBounded_W hδ hD hcD hlam₀ h1) h₀
    fun Φ p hp => Nz.bornLaw_pos_of_W Φ h₀ p hp

/-- **The AKP threshold on the quantum Clifford tower**: every power-law correlated noise with
per-location rate `√(2 N δ e^{δ η} Λ) < 1 / 10484640` is below threshold. For every `ε > 0`, from
some level on, every simulation of `C` under every such noise gives an impossible outcome with
probability at most `ε ^ 2 ‖h₀‖ ^ 2`. -/
theorem exists_level_wrongProbQ_akp (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {N : ℕ} {δ η lam₀ cD α dim : ℝ} (hδ : 0 ≤ δ) (hD : dim < α) (hcD : 0 ≤ cD) (hlam₀ : 0 ≤ lam₀)
    (hlt : √(akpRate N δ η (powerLawSum lam₀ cD α dim)) < 1 / 10484640) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (Nz : QAKPNoise (towerS C L) H N δ η lam₀ cD α dim) (h₀ : H),
      wrongProbQ C (towerS C L) (Nz.evolution (initVec _ _ h₀)) ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  set q₀ := √(akpRate N δ η (powerLawSum lam₀ cD α dim))
  have hq₀ : 0 ≤ q₀ := Real.sqrt_nonneg _
  have hlt' : q₀ < thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hlt
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohS_pos one_ne_zero hq₀
    hlt' (Fintype.card C.L) hε
  refine ⟨L₀, fun L hL Nz h₀ => ?_⟩
  refine (Nz.wrongProbQ_tower_le C hC L hδ hD hcD hlam₀ (small_cohS hq₀ hlt.le) hlt'.le
    h₀).trans ?_
  have h0 : 0 ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1 := by
    have := NonMarkovianLevel.towerRate_nonneg (t := 1) cohS_pos hq₀ L
    have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L :=
      one_le_pow₀ (by linarith)
    linarith
  rw [← mul_pow]
  gcongr
  exact (hL₀ L hL).le

/-- The AKP noise-strength threshold of the Clifford tower is positive for every `c_D ≥ 0`. -/
theorem akpThreshold_cohS_pos {cD α dim : ℝ} (hcD : 0 ≤ cD) :
    0 < akpThreshold cohS 1 cD α dim :=
  akpThreshold_pos cohS_pos 1 hcD

/-- **The AKP threshold on the quantum Clifford tower, in terms of the noise strength**
(Aharonov–Kitaev–Preskill, quant-ph/0510231; Gottesman, Section 16.3). For pair interactions of
the qubits and the bath with power-law couplings `λ₀ d ^ (-α)` in `dim < α` dimensions, if the
noise strength per location `N δ e^{δ η} λ₀` is below
`akpThreshold cohS 1 c_D α dim = 10484640 ^ (-2) / (2 (1 + c_D ∑ r ^ (dim - 1 - α))) > 0`, then
for every `ε > 0`, from some level of the Steane tower on, every simulation of `C` gives an
impossible outcome with probability at most `ε ^ 2 ‖h₀‖ ^ 2`: **fault-tolerant quantum
computation is possible with long-range correlated noise decaying faster than `d ^ (-dim)`**. -/
theorem exists_level_wrongProbQ_akp_strength (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {N : ℕ} {δ η lam₀ cD α dim : ℝ} (hδ : 0 ≤ δ)
    (hD : dim < α) (hcD : 0 ≤ cD) (hlam₀ : 0 ≤ lam₀)
    (hlt : N * (δ * Real.exp (δ * η)) * lam₀ < akpThreshold cohS 1 cD α dim) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (Nz : QAKPNoise (towerS C L) H N δ η lam₀ cD α dim) (h₀ : H),
      wrongProbQ C (towerS C L) (Nz.evolution (initVec _ _ h₀)) ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  have hq := sqrt_akpRate_lt (c := cohS) (t := 1) cohS_pos hcD hlt
  rw [thresholdRate_cohS] at hq
  exact exists_level_wrongProbQ_akp C hC hδ hD hcD hlam₀ hq hε

end Threshold

/-! ## Part 8: couplings and a time schedule -/

section Instances

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Two-qubit couplings to the bath**: `Z_a Z_b ⊗ B` and `X_a X_b ⊗ B` (any bath operator `B`)
act only on the qubits `a`, `b` and the bath, as `QAKPNoise.local_Ham` requires. -/
theorem zz_mem_qloc (a b : Q) (B : H →L[ℂ] H) :
    qbOp L (pmat 0 (Pi.single a 1 + Pi.single b 1)) B ∈ qloc L H {a, b} ∧
      qbOp L (pmat (Pi.single a 1 + Pi.single b 1) 0) B ∈ qloc L H {a, b} := by
  have hab : Pi.single a 1 + Pi.single b 1 ∈ supF ({a, b} : Finset Q) :=
    mem_supF.mpr fun q hq => by
      simp only [mem_insert, mem_singleton, not_or] at hq
      simp [hq.1, hq.2]
  exact ⟨qbOp_mem_qloc (isLocalMat_pmat (zero_mem_supF _) hab) B,
    qbOp_mem_qloc (isLocalMat_pmat hab (zero_mem_supF _)) B⟩

/-- **A time schedule bounding the AKP parameter `N`**: if the circuit runs in layers of `d` fine
steps (the location `l` in the layer `lay l`) and at every fine step `τ` every qubit `b` belongs to
a location of the current layer `τ / d` acting on it (a gate, or a wait of bounded duration
filling an idle step), then every location contains at most `2 d` pairs (fine step, qubit). -/
theorem card_loc_le_of_layered {Lc : Type} [DecidableEq Lc] (op : Lc → Op Q) (lay : Lc → ℕ)
    {d : ℕ} (hd : 0 < d)
    (T : ℕ)
    (loc : Q → ℕ → Lc) (hloc : ∀ b τ, b ∈ opSupp (op (loc b τ)) ∧ lay (loc b τ) = τ / d)
    (l : Lc) : #((range T ×ˢ univ).filter fun tq : ℕ × Q => loc tq.2 tq.1 = l) ≤ 2 * d := by
  have hsupp : #(opSupp (op l)) ≤ 2 := by
    cases op l with
    | prep q => simp [opSupp]
    | cnot a c _ => exact card_le_two
    | meas q => simp [opSupp]
    | wait q => simp [opSupp]
  have hinj : Set.InjOn (fun tq : ℕ × Q => (tq.1 % d, tq.2))
      ↑((range T ×ˢ univ).filter fun tq : ℕ × Q => loc tq.2 tq.1 = l) := by
    rintro ⟨τ, b⟩ hτ ⟨τ', b'⟩ hτ' h
    simp only [coe_filter, mem_product, mem_range, mem_univ, and_true,
      Set.mem_ofPred_eq] at hτ hτ'
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨hmod, rfl⟩ := h
    refine ⟨?_, rfl⟩
    have h1 := (hloc b τ).2
    have h2 := (hloc b τ').2
    rw [hτ.2] at h1
    rw [hτ'.2] at h2
    rw [← Nat.div_add_mod τ d, ← Nat.div_add_mod τ' d, ← h1, ← h2, hmod]
  have hmaps : ∀ tq ∈ (range T ×ˢ univ).filter (fun tq : ℕ × Q => loc tq.2 tq.1 = l),
      (tq.1 % d, tq.2) ∈ range d ×ˢ opSupp (op l) := by
    rintro ⟨τ, b⟩ hτ
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hτ
    simp only [mem_product, mem_range]
    refine ⟨Nat.mod_lt _ hd, ?_⟩
    · have := (hloc b τ).1
      rwa [hτ.2] at this
  calc _ ≤ #(range d ×ˢ opSupp (op l)) := card_le_card_of_injOn _ hmaps hinj
    _ = d * #(opSupp (op l)) := by rw [card_product, card_range]
    _ ≤ d * 2 := Nat.mul_le_mul_left d hsupp
    _ = 2 * d := mul_comm d 2

end Instances

end QCohAKP

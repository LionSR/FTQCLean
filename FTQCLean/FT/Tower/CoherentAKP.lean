/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentTruncated
import FTQCLean.FT.Assumptions.PowerLawThreshold

/-!
# The Aharonov–Kitaev–Preskill threshold on the fault paths of the coherent bit tower

`FTQCLean.FT.Assumptions.PowerLawThreshold` proves the operator covering bound of Aharonov,
Kitaev and Preskill (AKP) for noise from pair interactions with power-law decaying couplings
(`akp_powerLaw_isLocallyBounded`) and a threshold in tower form (`akp_threshold`), with the
level reductions as hypotheses. This file instantiates the AKP fault-path operators **on the
actual fault paths of the concatenated repetition-code tower of bit circuits**
(`FTQCLean.FT.Tower.CoherentTruncated`), with no hypothesis on the levels: a threshold theorem
for noise with power-law decaying long-range couplings (Gottesman, Section 16.3).

## The model

The evolution of computer and bath (`ℓ²(St) ⊗ H`, `H` any Banach bath) is a time-ordered product
over a **schedule** interleaving the locations of the level-`L` circuit, with ideal operators
`G l` (any action on the bath), and **interaction events** `j`, each a fine step
`exp (-i δ H_j)` of a term coupling two bits `qx j`, `qy j` (and the bath) at a fine time step
(`PairSchedule`, `AKPNoise`). An event is attributed to the locations of its two bits at its time:
the first locations after it acting on them (`firstTouch`). Every pair of bits may interact at
every fine step; the couplings decay as `λ₀ d ^ (-α)` with `α > dim`.

## Results

* `SuppBy.exp`, `SuppBy.exp_sub_one`: operators moving configurations along a preorder form a
  closed algebra, so the steps `exp (-i δ H_j) - 1` act only on the bits of `H_j`.
* `agreeOff_apply_none`, `exists_agreeOff_apply_some`, `suppBy_schedProd`: **Lemma 15.6 for
  interaction events between locations**: a change of a bit between locations is absorbed by a
  fault of the next location acting on it, so a product of events and ideal locations moves the
  initial configuration only to registers of runs with faults confined to the locations the events
  touch.
* `schedEvol`, `norm_schedEvol_le`: the evolution as a multilinear function of the event factors,
  contractive in each.
* `PairSchedule.suppBy_coverWeight`, `AKPNoise.suppBy_W`, `AKPNoise.isLocallyBounded_W`: the AKP
  fault-path operators `W_Ω` of the circuit are confined to `Ω` and locally bounded with the rate
  `√(2 N δ e^{δ η} λ₀ (1 + c_D ∑ r ^ (dim - 1 - α)))`.
* `wrongProb_le_of_cover`: Theorem 15.5 on the truncated tower for any locally bounded,
  register-confined fault-path expansion.
* `AKPNoise.wrongProb_tower_le`, `exists_level_wrongProb_akp`: **the AKP threshold on the bit
  tower**, for every `t ≥ 1`.
* `exists_level_wrongProb_akp_three`: for the 3-bit repetition code, a noise strength per location
  `N δ e^{δ η} λ₀ < akpThreshold 11232 1 c_D α dim` (positive, `akpThreshold_three_pos`) gives
  every accuracy; `exists_level_wrongProb_akp_seven`: the 7-bit code with rate `≤ 1 / 700`.
* `norm_stepFactor_le_one`: steps of self-adjoint terms are contractions.

## Restrictions

* Bit circuits (the bit-flip model of `FTQCLean.FT.Tower.Circuit`): the ideal gates map basis
  configurations to basis configurations; the interactions are arbitrary operators on the two
  coupled bits and the bath. The quantum Clifford tower (`QCoh`) is not treated: there a change
  of a qubit between locations must be absorbed into the span of Pauli-fault circuits of the next
  location, which needs the Pauli expansion of `QCoh.mem_span_skraus` for operators between
  locations.
* Two-bit (pair) interactions with one event per ordered pair and fine step, as in AKP; the
  time-ordered exponential of a continuous Hamiltonian is not formalized (the fine steps are
  given).
* The number `N` of (fine step, bit) pairs per location is a parameter: for AKP's model every bit
  belongs to a location at every time step (gates or waits of bounded duration); a circuit with
  long idle stretches has large `N`.

Sources:
* D. Aharonov, A. Kitaev, J. Preskill, *Fault-tolerant quantum computation with long-range
  correlated noise*, Phys. Rev. Lett. 96, 050504 (2006), `arXiv:quant-ph/0510231`;
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Sections
  15.8 (Lemmas 15.6, 15.7, Theorem 15.5) and 16.3.
-/

open Finset

/-! ## Part 1: operators moving configurations along a relation, closure properties -/

namespace CoherentTower

section Closure

variable {X : Type*} [Fintype X] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- `SuppBy R M` says that the component of `M ψ` at `x'` depends only on the components of `ψ`
at the configurations `x` with `R x x'`. -/
theorem suppBy_iff {R : X → X → Prop} {M : Op X H} :
    SuppBy R M ↔ ∀ (ψ : StateSp X H) (x' : X), (∀ x, R x x' → ψ x = 0) → M ψ x' = 0 := by
  constructor
  · intro h ψ x' hψ
    by_contra hne
    obtain ⟨x, hx, hR⟩ := h ψ x' hne
    exact hx (hψ x hR)
  · intro h ψ x' hne
    by_contra hcon
    exact hne (h ψ x' fun x hR => by_contra fun h' => hcon ⟨x, h', hR⟩)

/-- The operators moving configurations along `R` form a closed set. -/
theorem isClosed_setOf_suppBy (R : X → X → Prop) :
    IsClosed {M : Op X H | SuppBy R M} := by
  have hset : {M : Op X H | SuppBy R M} = ⋂ ψ : StateSp X H, ⋂ x' : X,
      {M : Op X H | (∀ x, R x x' → ψ x = 0) → M ψ x' = 0} :=
    Set.ext fun M => by
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact suppBy_iff
  rw [hset]
  refine isClosed_iInter fun ψ => isClosed_iInter fun x' => isClosed_imp isOpen_const ?_
  exact isClosed_eq ((PiLp.continuous_apply 2 _ x').comp
    (ContinuousLinearMap.apply ℂ (StateSp X H) ψ).continuous) continuous_const

theorem SuppBy.smul {R : X → X → Prop} {M : Op X H} (h : SuppBy R M) (c : ℂ) :
    SuppBy R (c • M) := fun ψ x' hx => h ψ x' fun h0 => hx (by
  rw [show (c • M) ψ = c • M ψ from rfl, PiLp.smul_apply, h0, smul_zero])

theorem SuppBy.pow {R : X → X → Prop} (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z) {M : Op X H} (h : SuppBy R M) :
    ∀ n : ℕ, SuppBy R (M ^ n)
  | 0 => by
    rw [pow_zero]
    exact suppBy_one.mono fun x _ hx => hx ▸ hrefl x
  | n + 1 => by
    rw [pow_succ]
    exact (h.mul (SuppBy.pow hrefl htrans h n)).mono fun x x'' ⟨x', h1, h2⟩ =>
      htrans x x' x'' h1 h2

variable [CompleteSpace H]

/-- **The exponential of an operator moving configurations along a preorder** moves them along
the same preorder: the partial sums of the exponential series do, and the set of such operators
is closed. -/
theorem SuppBy.exp {R : X → X → Prop} (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z) {M : Op X H} (h : SuppBy R M) :
    SuppBy R (NormedSpace.exp M) :=
  (isClosed_setOf_suppBy R).mem_of_tendsto (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M)
    (Filter.Eventually.of_forall fun s =>
      suppBy_sum s fun n _ => (h.pow hrefl htrans n).smul _)

theorem SuppBy.exp_sub_one {R : X → X → Prop} (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z) {M : Op X H} (h : SuppBy R M) :
    SuppBy R (NormedSpace.exp M - 1) :=
  (h.exp hrefl htrans).sub (suppBy_one.mono fun x _ hx => hx ▸ hrefl x)

end Closure

end CoherentTower

namespace CoherentAKP

open CoherentTower BitTower PowerLawThreshold

/-! ## Part 2: configurations agreeing outside a set of bits -/

section Agree

variable {Q K : Type}

/-- The configurations `s` and `s'` have the same register and agree on every bit outside `B`:
`s'` is obtained from `s` by an operation on the bits of `B` alone. -/
def AgreeOff (B : Finset Q) (s s' : St Q K) : Prop :=
  s.r = s'.r ∧ ∀ b, b ∉ B → s.x b = s'.x b

theorem AgreeOff.refl (B : Finset Q) (s : St Q K) : AgreeOff B s s :=
  ⟨rfl, fun _ _ => rfl⟩

theorem AgreeOff.trans [DecidableEq Q] {B B' : Finset Q} {s s' s'' : St Q K} (h : AgreeOff B s s')
    (h' : AgreeOff B' s' s'') : AgreeOff (B ∪ B') s s'' :=
  ⟨h.1.trans h'.1, fun b hb => by
    rw [mem_union, not_or] at hb
    exact (h.2 b hb.1).trans (h'.2 b hb.2)⟩

theorem AgreeOff.mono {B B' : Finset Q} {s s' : St Q K} (h : AgreeOff B s s') (hB : B ⊆ B') :
    AgreeOff B' s s' :=
  ⟨h.1, fun b hb => h.2 b fun h' => hb (hB h')⟩

theorem agreeOff_trans_same {B : Finset Q} {s s' s'' : St Q K} (h : AgreeOff B s s')
    (h' : AgreeOff B s' s'') : AgreeOff B s s'' := by
  classical
  simpa using h.trans h'

theorem eq_of_agreeOff_empty {s s' : St Q K} (h : AgreeOff ∅ s s') : s = s' := by
  obtain ⟨x, r⟩ := s
  obtain ⟨x', r'⟩ := s'
  obtain ⟨hr, hx⟩ := h
  have : x = x' := funext fun b => hx b (notMem_empty b)
  subst this
  subst hr
  rfl

variable [DecidableEq Q] [DecidableEq K]

/-- **An ideal location not touching the bits of `B` preserves agreement outside `B`.** -/
theorem agreeOff_apply_none {ins : Instr Q K} {B : Finset Q} (hB : ∀ b ∈ B, b ∉ ins.supp)
    {s s' : St Q K} (h : AgreeOff B s s') :
    AgreeOff B (ins.apply none s) (ins.apply none s') := by
  obtain ⟨hr, hx⟩ := h
  have hsupp : ∀ q ∈ ins.supp, s.x q = s'.x q := fun q hq => hx q fun hqB => hB q hqB hq
  refine ⟨?_, fun b hb => ?_⟩
  · cases ins with
    | meas q c =>
      change Function.update s.r c (s.x q) = Function.update s'.r c (s'.x q)
      rw [hr, hsupp q (by simp [Instr.supp])]
    | gate q f => exact hr
    | gate2 a b' hab g => exact hr
  · change ins.qact s.r s.x b = ins.qact s'.r s'.x b
    rw [hr]
    by_cases hbs : b ∈ ins.supp
    · exact Instr.qact_congr hbs s'.r hsupp
    · rw [Instr.qact_of_notMem hbs, Instr.qact_of_notMem hbs]
      exact hx b hb

/-- **A faulty location absorbs every change of its bits**: if `s` and `s'` agree outside `B`,
some faulty outputs of the location `ins` applied to `s` agree with its ideal action on `s'`
outside the bits of `B` not touched by `ins`. -/
theorem exists_agreeOff_apply_some (ins : Instr Q K) {B : Finset Q} {s s' : St Q K}
    (h : AgreeOff B s s') :
    ∃ v : Fault, AgreeOff (B.filter (· ∉ ins.supp)) (ins.apply (some v) s) (ins.apply none s') := by
  obtain ⟨hr, hx⟩ := h
  have hoff : ∀ b, b ∉ B.filter (· ∉ ins.supp) → b ∉ ins.supp → s.x b = s'.x b := by
    intro b hb hbs
    exact hx b fun hbB => hb (mem_filter.mpr ⟨hbB, hbs⟩)
  cases ins with
  | gate q f =>
    refine ⟨(f s'.r (s'.x q), false), hr, fun b hb => ?_⟩
    change Function.update s.x q (f s'.r (s'.x q)) b =
      Function.update s'.x q (f s'.r (s'.x q)) b
    by_cases hbq : b = q
    · subst hbq
      simp
    · rw [Function.update_of_ne hbq, Function.update_of_ne hbq]
      exact hoff b hb (by simp [Instr.supp, hbq])
  | gate2 a c hac g =>
    refine ⟨((g (s'.x a) (s'.x c)).1, (g (s'.x a) (s'.x c)).2), hr, fun b hb => ?_⟩
    change Function.update (Function.update s.x a (g (s'.x a) (s'.x c)).1) c
        (g (s'.x a) (s'.x c)).2 b =
      Function.update (Function.update s'.x a (g (s'.x a) (s'.x c)).1) c
        (g (s'.x a) (s'.x c)).2 b
    by_cases hbc : b = c
    · subst hbc
      simp
    · rw [Function.update_of_ne hbc, Function.update_of_ne hbc]
      by_cases hba : b = a
      · subst hba
        simp
      · rw [Function.update_of_ne hba, Function.update_of_ne hba]
        exact hoff b hb (by simp [Instr.supp, hba, hbc])
  | meas q c =>
    refine ⟨(s'.x q, s'.x q), ?_, fun b hb => ?_⟩
    · change Function.update s.r c (s'.x q) = Function.update s'.r c (s'.x q)
      rw [hr]
    · change Function.update s.x q (s'.x q) b = s'.x b
      by_cases hbq : b = q
      · subst hbq
        simp
      · rw [Function.update_of_ne hbq]
        exact hoff b hb (by simp [Instr.supp, hbq])

end Agree

/-! ## Part 3: schedules interleaving locations and interaction events -/

section Schedule

variable {L Q K J : Type} [DecidableEq Q]

/-- The first location of the schedule `σ` touching the bit `b` (the location that absorbs a
change of `b` made before it). -/
def firstTouch (b : Q) : List ((L × Instr Q K) ⊕ J) → Option L
  | [] => none
  | Sum.inl x :: σ => if b ∈ x.2.supp then some x.1 else firstTouch b σ
  | Sum.inr _ :: σ => firstTouch b σ

/-- The program of locations of a schedule. -/
def progOf (σ : List ((L × Instr Q K) ⊕ J)) : List (L × Instr Q K) :=
  σ.filterMap Sum.getLeft?

omit [DecidableEq Q] in
@[simp]
theorem progOf_nil : progOf ([] : List ((L × Instr Q K) ⊕ J)) = [] := rfl

omit [DecidableEq Q] in
@[simp]
theorem progOf_inl (x : L × Instr Q K) (σ : List ((L × Instr Q K) ⊕ J)) :
    progOf (Sum.inl x :: σ) = x :: progOf σ := rfl

omit [DecidableEq Q] in
@[simp]
theorem progOf_inr (j : J) (σ : List ((L × Instr Q K) ⊕ J)) :
    progOf (Sum.inr j :: σ) = progOf σ := rfl

/-- The time-ordered product of a schedule: the operator `G l` at each location `l`, the operator
`y j` at each event `j`, later steps to the left. -/
def schedProd {A : Type*} [Monoid A] (G : L → A) (y : J → A) (σ : List ((L × Instr Q K) ⊕ J)) :
    A :=
  (σ.map (Sum.elim (fun x => G x.1) y)).reverse.prod

omit [DecidableEq Q] in
theorem schedProd_nil {A : Type*} [Monoid A] (G : L → A) (y : J → A) :
    schedProd G y ([] : List ((L × Instr Q K) ⊕ J)) = 1 := rfl

omit [DecidableEq Q] in
theorem schedProd_cons {A : Type*} [Monoid A] (G : L → A) (y : J → A)
    (a : (L × Instr Q K) ⊕ J) (σ : List ((L × Instr Q K) ⊕ J)) :
    schedProd G y (a :: σ) = schedProd G y σ * Sum.elim (fun x => G x.1) y a := by
  rw [schedProd, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
  rfl

/-- **The events of the schedule are absorbed by `Φ`**: for every event `j`, the first location
after `j` touching any bit of `E j` (the bits on which the event acts) belongs to `Φ`. -/
def EventsIn (E : J → Finset Q) (Φ : Finset L) (σ : List ((L × Instr Q K) ⊕ J)) : Prop :=
  ∀ pre j post, σ = pre ++ Sum.inr j :: post → ∀ b ∈ E j, ∀ l, firstTouch b post = some l → l ∈ Φ

theorem EventsIn.tail {E : J → Finset Q} {Φ : Finset L} {a : (L × Instr Q K) ⊕ J}
    {σ : List ((L × Instr Q K) ⊕ J)} (h : EventsIn E Φ (a :: σ)) : EventsIn E Φ σ :=
  fun pre j post hσ => h (a :: pre) j post (by rw [hσ, List.cons_append])

theorem EventsIn.head {E : J → Finset Q} {Φ : Finset L} {j : J}
    {σ : List ((L × Instr Q K) ⊕ J)} (h : EventsIn E Φ (Sum.inr j :: σ)) :
    ∀ b ∈ E j, ∀ l, firstTouch b σ = some l → l ∈ Φ :=
  h [] j σ rfl

variable [DecidableEq K] [Fintype Q] [Fintype K]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- **Lemma 15.6 for interaction events between locations** (Aharonov–Kitaev–Preskill fault paths
in Hilbert space). Let the operator of every location act ideally and the operator `y j` of every
event change only the bits of `E j`, and let the first location after each event touching one of
its bits belong to `Φ`. Then the time-ordered product moves a configuration `s` (known up to the
pending bits `Pd`, whose next locations are in `Φ`) only to final configurations whose register is
that of a run of the program from `s₀` with faults confined to `Φ`: a change of a bit between
locations is absorbed by a fault of the next location acting on it. -/
theorem suppBy_schedProd (Φ : Finset L) (E : J → Finset Q) (G : L → Op (St Q K) H)
    (y : J → Op (St Q K) H) (hy : ∀ j, SuppBy (AgreeOff (E j)) (y j)) :
    ∀ (σ : List ((L × Instr Q K) ⊕ J)) (Pd : Finset Q), ((progOf σ).map Prod.fst).Nodup →
      (∀ x ∈ progOf σ, SuppBy (idealRel x.2) (G x.1)) → EventsIn E Φ σ →
      (∀ b ∈ Pd, ∀ l, firstTouch b σ = some l → l ∈ Φ) →
      SuppBy (fun s s' => ∀ s₀, AgreeOff Pd s₀ s → ∃ F : L → Option Fault,
        (∀ l, l ∉ Φ → F l = none) ∧ (run (progOf σ) F s₀).r = s'.r) (schedProd G y σ)
  | [], Pd, _, _, _, _ => by
    rw [schedProd_nil]
    refine suppBy_one.mono fun s s' hs s₀ h₀ => ⟨fun _ => none, fun _ _ => rfl, ?_⟩
    rw [progOf_nil, run_nil, ← hs]
    exact h₀.1
  | Sum.inl x :: σ, Pd, hnd, hG, hev, hPd => by
    classical
    rw [progOf_inl, List.map_cons] at hnd
    have hx : x.1 ∉ (progOf σ).map Prod.fst := (List.nodup_cons.mp hnd).1
    have ih := suppBy_schedProd Φ E G y hy σ (Pd.filter (· ∉ x.2.supp))
      (List.nodup_cons.mp hnd).2
      (fun z hz => hG z (by rw [progOf_inl]; exact List.mem_cons_of_mem _ hz))
      hev.tail (fun b hb l hl => by
        have hb' := mem_filter.mp hb
        refine hPd b hb'.1 l ?_
        simp only [firstTouch, hb'.2, ite_false]
        exact hl)
    have hGx : SuppBy (idealRel x.2) (G x.1) := hG x (by rw [progOf_inl]; exact List.mem_cons_self)
    rw [schedProd_cons]
    refine (hGx.mul ih).mono ?_
    rintro s s'' ⟨s₁, rfl, hR⟩ s₀ h₀
    have hcongr : ∀ (F : L → Option Fault) (o : Option Fault) (s' : St Q K),
        run (progOf σ) (Function.update F x.1 o) s' = run (progOf σ) F s' := fun F o s' =>
      run_congr (fun z hz => Function.update_of_ne (fun h : z.1 = x.1 =>
        hx (h ▸ List.mem_map_of_mem (f := Prod.fst) hz)) _ _) s'
    by_cases hxΦ : x.1 ∈ Φ
    · obtain ⟨v, hv⟩ := exists_agreeOff_apply_some x.2 h₀
      obtain ⟨F, hF, hrun⟩ := hR _ hv
      refine ⟨Function.update F x.1 (some v), fun l hl => ?_, ?_⟩
      · rw [Function.update_of_ne (fun h : l = x.1 => hl (h ▸ hxΦ))]
        exact hF l hl
      · rw [progOf_inl, run_cons, Function.update_self, hcongr]
        exact hrun
    · have hdisj : ∀ b ∈ Pd, b ∉ x.2.supp := fun b hb hbs => hxΦ (hPd b hb x.1 (by
        simp only [firstTouch, hbs, ite_true]))
      have hfilter : Pd.filter (· ∉ x.2.supp) = Pd := filter_true_of_mem hdisj
      obtain ⟨F, hF, hrun⟩ := hR _ (by rw [hfilter]; exact agreeOff_apply_none hdisj h₀)
      refine ⟨Function.update F x.1 none, fun l hl => ?_, ?_⟩
      · by_cases hlx : l = x.1
        · rw [hlx, Function.update_self]
        · rw [Function.update_of_ne hlx]
          exact hF l hl
      · rw [progOf_inl, run_cons, Function.update_self, hcongr]
        exact hrun
  | Sum.inr j :: σ, Pd, hnd, hG, hev, hPd => by
    have ih := suppBy_schedProd Φ E G y hy σ (Pd ∪ E j) hnd hG hev.tail (fun b hb l hl => by
      rcases mem_union.mp hb with hb | hb
      · exact hPd b hb l hl
      · exact hev.head b hb l hl)
    rw [schedProd_cons]
    refine ((hy j).mul ih).mono ?_
    rintro s s'' ⟨s₁, h₁, hR⟩ s₀ h₀
    exact hR s₀ (h₀.trans h₁)

end Schedule

/-! ## Part 4: the evolution as a multilinear function of the event factors -/

section Multilinear

variable {L Q K J : Type} [DecidableEq L] [DecidableEq J]

omit [DecidableEq L] [DecidableEq J] in
/-- The label of a step of a schedule: a location or an event. -/
def lab : (L × Instr Q K) ⊕ J → L ⊕ J :=
  Sum.map Prod.fst id

/-- The steps of a schedule, in reverse order of time. -/
def schedEquiv (σ : List ((L × Instr Q K) ⊕ J)) (hnd : (σ.map lab).Nodup)
    (hc : ∀ i, i ∈ σ.map lab) : Fin (σ.map lab).length ≃ L ⊕ J :=
  Fin.revPerm.trans (List.Nodup.getEquivOfForallMemList _ hnd hc)

/-- **The evolution of a schedule** as a multilinear function of the operators of all its steps
(locations and events): the time-ordered product, later steps to the left. -/
noncomputable def schedMulti (σ : List ((L × Instr Q K) ⊕ J)) (hnd : (σ.map lab).Nodup)
    (hc : ∀ i, i ∈ σ.map lab) (A : Type*) [Ring A] [Algebra ℂ A] :
    MultilinearMap (RingHom.id ℂ) (fun _ : L ⊕ J => A) A :=
  (MultilinearMap.mkPiAlgebraFin ℂ _ A).domDomCongr (schedEquiv σ hnd hc)

theorem schedMulti_apply (σ : List ((L × Instr Q K) ⊕ J)) (hnd : (σ.map lab).Nodup)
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

theorem norm_schedMulti_le [Fintype L] [Fintype J] (σ : List ((L × Instr Q K) ⊕ J))
    (hnd : (σ.map lab).Nodup) (hc : ∀ i, i ∈ σ.map lab) {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [NormOneClass A] (z : L ⊕ J → A) :
    ‖schedMulti σ hnd hc A z‖ ≤ ∏ i, ‖z i‖ := by
  rw [schedMulti, MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply]
  refine (List.norm_prod_le _).trans (le_of_eq ?_)
  rw [List.map_ofFn, List.prod_ofFn]
  exact Equiv.prod_comp (schedEquiv σ hnd hc) fun i => ‖z i‖

/-- **The evolution as a multilinear function of the event operators**, the operators of the
locations being fixed to `G`: the map `M` of `PowerLawThreshold.coverWeight`. -/
noncomputable def schedEvol (σ : List ((L × Instr Q K) ⊕ J)) (hnd : (σ.map lab).Nodup)
    (hc : ∀ i, i ∈ σ.map lab) {A : Type*} [Ring A] [Algebra ℂ A] (G : L → A) :
    MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A :=
  (schedMulti σ hnd hc A).currySum G

theorem schedEvol_apply (σ : List ((L × Instr Q K) ⊕ J)) (hnd : (σ.map lab).Nodup)
    (hc : ∀ i, i ∈ σ.map lab) {A : Type*} [Ring A] [Algebra ℂ A] (G : L → A) (y : J → A) :
    schedEvol σ hnd hc G y = schedProd G y σ := by
  rw [schedEvol, MultilinearMap.currySum_apply', schedMulti_apply, List.map_map, schedProd]
  congr 3
  funext a
  cases a <;> rfl

/-- The evolution is contractive in each event factor when the locations are contractions. -/
theorem norm_schedEvol_le [Finite L] [Fintype J] (σ : List ((L × Instr Q K) ⊕ J))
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

/-! ## Part 5: interaction schedules of a bit circuit and their fault paths -/

/-- **A schedule of interaction events on a bit circuit** (the computer and bath of
Aharonov–Kitaev–Preskill at the level of locations). The steps of the evolution of computer and
bath are the locations of `D`, in the order of its program, interleaved with interaction events
`j : J`, each occurring once. The operator `G l` of a location acts ideally on the computer (with
any action on the bath: the bath's own dynamics, with memory); all the noise is in the event
operators, which the theorems take as arguments. -/
structure PairSchedule {Out : Type} (D : BitCircuit Out) [Fintype D.K] (H : Type*)
    [NormedAddCommGroup H] [NormedSpace ℂ H] (J : Type) where
  /-- The steps in the order of time. -/
  sched : List ((D.L × Instr D.Q D.K) ⊕ J)
  /-- The locations occur in the order of the program. -/
  prog_eq : progOf sched = D.prog
  /-- Every step occurs once. -/
  nodup : (sched.map lab).Nodup
  /-- Every event occurs. -/
  mem_events : ∀ j, Sum.inr j ∈ sched
  /-- The ideal location operators on computer and bath. -/
  G : D.L → Op (St D.Q D.K) H
  /-- They are contractions. -/
  norm_G_le : ∀ l, ‖G l‖ ≤ 1
  /-- They act ideally on the computer. -/
  ideal : ∀ x ∈ D.prog, SuppBy (idealRel x.2) (G x.1)

namespace PairSchedule

variable {Out : Type} {D : BitCircuit Out} [Fintype D.K] {H : Type*} [NormedAddCommGroup H]
  [NormedSpace ℂ H] {J : Type}

theorem mem_lab (P : PairSchedule D H J) (i : D.L ⊕ J) : i ∈ P.sched.map lab := by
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

/-- The evolution of computer and bath as a multilinear function of the event operators. -/
noncomputable def evolM [DecidableEq J] (P : PairSchedule D H J) :
    MultilinearMap (RingHom.id ℂ) (fun _ : J => Op (St D.Q D.K) H) (Op (St D.Q D.K) H) :=
  schedEvol P.sched P.nodup P.mem_lab P.G

theorem evolM_apply [DecidableEq J] (P : PairSchedule D H J) (y : J → Op (St D.Q D.K) H) :
    P.evolM y = schedProd P.G y P.sched :=
  schedEvol_apply _ _ _ _ _

theorem norm_evolM_le [DecidableEq J] [Nontrivial H] [Fintype J] (P : PairSchedule D H J)
    (y : J → Op (St D.Q D.K) H) : ‖P.evolM y‖ ≤ ∏ j, ‖y j‖ :=
  norm_schedEvol_le _ _ _ P.norm_G_le y

/-- **Lemma 15.6 for the Aharonov–Kitaev–Preskill fault paths of a bit circuit.** Let every event
`j` change only the bits `bits j` (`X j - 1` moves configurations only within them, with any
action on the bath), and let the first location after `j` touching each of these bits be one of
the locations `supp j` of the event. Then the fault-path operator `W_Ω` (the sum over the sets of
events making exactly the locations of `Ω` faulty) moves a configuration `s` only to
configurations whose register is that of a run of the circuit from `s` with faults confined to
`Ω`. -/
theorem suppBy_coverWeight [Fintype J] [LinearOrder J] (P : PairSchedule D H J)
    (supp : J → Finset D.L) (bits : J → Finset D.Q) (X : J → Op (St D.Q D.K) H)
    (hX : ∀ j, SuppBy (AgreeOff (bits j)) (X j - 1))
    (htouch : ∀ pre j post, P.sched = pre ++ Sum.inr j :: post → ∀ b ∈ bits j, ∀ l,
      firstTouch b post = some l → l ∈ supp j) (Ω : Finset D.L) :
    SuppBy (fun s s' => ∃ F : D.L → Option Fault, D.Confined Ω F ∧ (run D.prog F s).r = s'.r)
      (coverWeight P.evolM supp X Ω) := by
  classical
  unfold coverWeight
  refine suppBy_sum _ fun F hF => ?_
  have hΩ : eventFaultPath supp F = Ω := (mem_filter.mp hF).2
  rw [evolM_apply]
  have hy : ∀ j, SuppBy (AgreeOff (if j ∈ F then bits j else ∅))
      (F.piecewise (fun j => X j - 1) 1 j) := by
    intro j
    by_cases hj : j ∈ F
    · rw [Finset.piecewise_eq_of_mem _ _ _ hj]
      simp only [hj, ↓reduceIte]
      exact hX j
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hj]
      simp only [hj, ↓reduceIte]
      exact suppBy_one.mono fun s s' h => h ▸ AgreeOff.refl _ s
  have hev : EventsIn (fun j => if j ∈ F then bits j else ∅) Ω P.sched := by
    intro pre j post hσ b hb l hl
    by_cases hj : j ∈ F
    · simp only [hj, ↓reduceIte] at hb
      rw [← hΩ]
      exact mem_eventFaultPath.mpr ⟨j, hj, htouch pre j post hσ b hb l hl⟩
    · simp only [hj, ↓reduceIte] at hb
      exact absurd hb (notMem_empty b)
  have h := suppBy_schedProd Ω _ P.G _ hy P.sched ∅ (by rw [P.prog_eq]; exact D.nodup)
    (by rw [P.prog_eq]; exact P.ideal) hev (by simp)
  refine h.mono fun s s' hR => ?_
  obtain ⟨Fl, hFl, hrun⟩ := hR s (AgreeOff.refl _ s)
  rw [P.prog_eq] at hrun
  exact ⟨Fl, hFl, hrun⟩

end PairSchedule

/-! ## Part 6: Theorem 15.5 for any locally bounded family of register-confined fault paths -/

section Tower

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [Nontrivial H] (t : ℕ)

omit [Nontrivial H] in
/-- **Theorem 15.5 on the truncated repetition-code tower, for any fault-path expansion.** Let the
evolution `U` of the level-`L` simulation of `C` be a sum of operators `W_Φ` over the sets `Φ` of
its locations, locally bounded with the rate `q₀` (below the threshold of the truncated level
map), each moving the initial configuration only to configurations whose register is that of a
run with faults confined to `Φ`. Then the final state gives a wrong outcome with probability at
most `(((1 + p_L) ^ T - 1) ‖ψ₀‖) ^ 2`. This is `wrongProb_tower_trunc_le` with the noise model
replaced by its two consequences used in the proof. -/
theorem wrongProb_le_of_cover (C : BitCircuit Out) (L : ℕ) [Fintype (tower t C L).K]
    (ht : 1 ≤ t) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ exRecBound t ≤ 2)
    (hth : q₀ ≤ thresholdRate (truncConst (exRecBound t) t) t)
    (W : Finset (tower t C L).L → Op (St (tower t C L).Q (tower t C L).K) H)
    (U : Op (St (tower t C L).Q (tower t C L).K) H) (hsum : ∑ Φ, W Φ = U)
    (hW : IsLocallyBounded W fun _ => q₀)
    (hsupp : ∀ Φ, SuppBy (fun s s' => ∃ F : (tower t C L).L → Option Fault,
      (tower t C L).Confined Φ F ∧ (run (tower t C L).prog F s).r = s'.r) (W Φ))
    (ψ₀ : StateSp (St (tower t C L).Q (tower t C L).K) H) (hψ₀ : ∀ s, ψ₀ s ≠ 0 → s = St.init) :
    wrongProb (tower t C L) (C.outcome fun _ => none) (U ψ₀) ≤
      (((1 + NonMarkovianLevel.towerRate (truncConst (exRecBound t) t) t q₀ L) ^
        Fintype.card C.L - 1) * ‖ψ₀‖) ^ 2 := by
  set good := ∑ Φ with tcbad t C L Φ = ∅, W Φ with hgooddef
  set bad := ∑ Φ with ¬ tcbad t C L Φ = ∅, W Φ with hbaddef
  have hev : U = good + bad := by
    rw [← hsum]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hbad : ‖bad‖ ≤ (1 + NonMarkovianLevel.towerRate (truncConst (exRecBound t) t) t q₀ L) ^
      Fintype.card C.L - 1 :=
    norm_sum_tcbad_ne_le t C ht hq₀ hsmall hth L W hW
  have hgsupp : SuppBy (fun s s' => ∃ Φ, tcbad t C L Φ = ∅ ∧
      ∃ F : (tower t C L).L → Option Fault, (tower t C L).Confined Φ F ∧
        (run (tower t C L).prog F s).r = s'.r) good :=
    suppBy_sum _ fun Φ hΦ => (hsupp Φ).mono fun _ _ h => ⟨Φ, (mem_filter.mp hΦ).2, h⟩
  have hgood : ∀ s, (tower t C L).readout s.r ≠ C.outcome (fun _ => none) → good ψ₀ s = 0 := by
    intro s' hs'
    by_contra h
    obtain ⟨s, hs, Φ, hΦ, F, hF, hrun⟩ := hgsupp ψ₀ s' h
    obtain rfl := hψ₀ s hs
    refine hs' ?_
    rw [← outcome_eq_of_tcbad_eq_empty t C L Φ F hF hΦ, ← hrun]
    rfl
  rw [hev]
  refine (wrongProb_add_le _ _ good bad ψ₀ hgood).trans ?_
  gcongr

end Tower

/-! ## Part 7: power-law correlated noise on the fault paths of the tower -/

section AKP

/-- **Aharonov–Kitaev–Preskill noise with power-law couplings on a bit circuit**
(quant-ph/0510231; Gottesman, Section 16.3 and eq. (15.30)). The evolution of computer and bath is
the time-ordered product of the ideal location operators of a `PairSchedule` and of interaction
events `j`, each a fine step `exp (-i δ H_j)` of a system-bath term coupling the bits `qx j` and
`qy j` (and the bath, with arbitrary memory) at the fine time step `time j`:
* `H_j` changes only the bits `qx j`, `qy j` (with any action on the bath);
* the location `loc b τ` of the bit `b` at the fine step `τ` is the first location after the
  event touching `b` (the location absorbing a change of `b`), and every location contains at
  most `N` pairs (fine step, bit);
* at most one event couples a given ordered pair of bits at a given fine step;
* the couplings decay as a power of the distance: `‖H_j‖ ≤ str (qx j) (qy j)`, with
  `str u v ≤ λ₀ d(u, v) ^ (-α)` for `u ≠ v` and `str u u ≤ λ₀`, in a `dim`-dimensional
  arrangement (at most `c_D r ^ (dim - 1)` bits at distance `r` from any bit).

Nothing restricts the number of events or the range of the couplings: every pair of bits may be
coupled at every fine step. -/
structure AKPNoise {Out : Type} (D : BitCircuit Out) [Fintype D.K] (H : Type*)
    [NormedAddCommGroup H] [NormedSpace ℂ H] (N : ℕ) (δ η lam₀ cD α dim : ℝ) where
  /-- The interaction events. -/
  J : Type
  [fintypeJ : Fintype J]
  [linearOrderJ : LinearOrder J]
  /-- The schedule of locations and events, with the ideal location operators. -/
  sch : PairSchedule D H J
  /-- The two bits coupled by an event. -/
  qx : J → D.Q
  /-- The two bits coupled by an event. -/
  qy : J → D.Q
  /-- The fine time step of an event. -/
  time : J → ℕ
  /-- The location of a bit at a fine time step. -/
  loc : D.Q → ℕ → D.L
  /-- The location of a bit at the time of an event is the first location after the event acting
  on the bit. -/
  touch : ∀ pre j post, sch.sched = pre ++ Sum.inr j :: post →
    ∀ b ∈ ({qx j, qy j} : Finset D.Q), ∀ l, firstTouch b post = some l → l = loc b (time j)
  /-- The number of fine time steps. -/
  T : ℕ
  time_lt : ∀ j, time j < T
  /-- At most one event per ordered pair of bits and fine step. -/
  inj : Function.Injective fun j => ((time j, qx j), qy j)
  /-- Every location contains at most `N` pairs (fine step, bit). -/
  card_loc_le : ∀ l, #((range T ×ˢ univ).filter fun tq : ℕ × D.Q => loc tq.2 tq.1 = l) ≤ N
  /-- The interaction terms. -/
  Ham : J → Op (St D.Q D.K) H
  /-- An interaction term changes only the two bits it couples. -/
  local_Ham : ∀ j, SuppBy (AgreeOff {qx j, qy j}) (Ham j)
  /-- The interaction steps are contractions (for instance, `H_j` self-adjoint on a Hilbert
  bath, `norm_stepFactor_le_one`). -/
  norm_step_le : ∀ j, ‖stepFactor δ Ham j‖ ≤ 1
  /-- The distance between bits. -/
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

attribute [instance] AKPNoise.fintypeJ AKPNoise.linearOrderJ

/-- On a Hilbert bath, the step `exp (-i δ H)` of a self-adjoint interaction term is unitary,
hence a contraction. -/
theorem norm_stepFactor_le_one {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    [NormedAlgebra ℂ A] [StarModule ℂ A] [CompleteSpace A] [Nontrivial A]
    {J : Type*} (δ : ℝ) {Hm : J → A} (j : J) (hH : IsSelfAdjoint (Hm j)) :
    ‖stepFactor δ Hm j‖ ≤ 1 := by
  have hx : (-(δ : ℂ) * Complex.I) • Hm j ∈ skewAdjoint A := by
    rw [skewAdjoint.mem_iff, star_smul, hH.star_eq, ← neg_smul]
    congr 1
    simp
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [stepFactor, CStarRing.norm_of_mem_unitary
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hx)]

namespace AKPNoise

variable {Out : Type} {D : BitCircuit Out} [Fintype D.K] {H : Type*} [NormedAddCommGroup H]
  [NormedSpace ℂ H] {N : ℕ} {δ η lam₀ cD α dim : ℝ}

/-- The evolution of computer and bath. -/
noncomputable def evolution (Nz : AKPNoise D H N δ η lam₀ cD α dim) : Op (St D.Q D.K) H :=
  Nz.sch.evolM (stepFactor δ Nz.Ham)

/-- The fault-path operators `W_Ω` of the locations (Aharonov–Kitaev–Preskill, Section III):
the sum over the sets of events making exactly the locations of `Ω` faulty. -/
noncomputable def W (Nz : AKPNoise D H N δ η lam₀ cD α dim) (Ω : Finset D.L) :
    Op (St D.Q D.K) H :=
  coverWeight Nz.sch.evolM (pairSupp Nz.loc Nz.time Nz.qx Nz.qy) (stepFactor δ Nz.Ham) Ω

theorem sum_W (Nz : AKPNoise D H N δ η lam₀ cD α dim) : ∑ Ω, Nz.W Ω = Nz.evolution :=
  sum_coverWeight _ _ _

/-- The interaction steps change only the two bits they couple. -/
theorem suppBy_step_sub_one [CompleteSpace H] (Nz : AKPNoise D H N δ η lam₀ cD α dim) (j : Nz.J) :
    SuppBy (AgreeOff {Nz.qx j, Nz.qy j}) (stepFactor δ Nz.Ham j - 1) :=
  ((Nz.local_Ham j).smul _).exp_sub_one (AgreeOff.refl _) fun _ _ _ => agreeOff_trans_same

/-- **Lemma 15.6 for power-law correlated noise**: `W_Ω` moves the initial configuration only to
configurations whose register is that of a run with faults confined to `Ω`. -/
theorem suppBy_W [CompleteSpace H] (Nz : AKPNoise D H N δ η lam₀ cD α dim) (Ω : Finset D.L) :
    SuppBy (fun s s' => ∃ F : D.L → Option Fault, D.Confined Ω F ∧ (run D.prog F s).r = s'.r)
      (Nz.W Ω) := by
  refine Nz.sch.suppBy_coverWeight _ (fun j => {Nz.qx j, Nz.qy j}) _ Nz.suppBy_step_sub_one
    (fun pre j post hσ b hb l hl => ?_) Ω
  rw [Nz.touch pre j post hσ b hb l hl]
  simp only [pairSupp, mem_insert, mem_singleton] at hb ⊢
  rcases hb with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The AKP fault-path bound on the circuit**: the operators `W_Ω` are locally bounded with the
rate `√(2 N δ e^{δ η} λ₀ (1 + c_D ∑ r ^ (dim - 1 - α)))`, independent of the size of the circuit
(`akp_powerLaw_isLocallyBounded`). -/
theorem isLocallyBounded_W [Nontrivial H] [CompleteSpace H]
    (Nz : AKPNoise D H N δ η lam₀ cD α dim) (hδ : 0 ≤ δ) (hD : dim < α) (hcD : 0 ≤ cD)
    (hlam₀ : 0 ≤ lam₀) (h1 : akpRate N δ η (powerLawSum lam₀ cD α dim) ≤ 1) :
    IsLocallyBounded Nz.W fun _ => √(akpRate N δ η (powerLawSum lam₀ cD α dim)) :=
  akp_powerLaw_isLocallyBounded Nz.sch.evolM Nz.sch.norm_evolM_le Nz.loc Nz.time Nz.qx Nz.qy
    Nz.inj Nz.time_lt Nz.card_loc_le Nz.Ham hδ Nz.norm_step_le Nz.dist Nz.dist_symm
    Nz.one_le_dist hD hcD hlam₀ Nz.card_sphere_le Nz.str Nz.str_nonneg Nz.str_le Nz.str_self
    Nz.norm_Ham_le Nz.str_le_eta h1

end AKPNoise

end AKP

/-! ## Part 8: the threshold for power-law correlated noise on the tower -/

section Threshold

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [Nontrivial H] [CompleteSpace H] (t : ℕ)

theorem le_quarter_of_small {A : ℕ} (hA : 1 ≤ A) {q : ℝ} (hq : 0 ≤ q)
    (hsmall : (1 + 4 * q) ^ A ≤ 2) : q ≤ 1 / 4 := by
  have : 1 + 4 * q ≤ (1 + 4 * q) ^ A := le_self_pow₀ (by linarith) (by omega)
  linarith

/-- **The Aharonov–Kitaev–Preskill threshold on the coherent bit tower, the bound**
(quant-ph/0510231, main theorem; Gottesman, Section 16.3 with Theorem 15.5). Let the level-`L`
simulation of a bit circuit `C` (with `T` locations), concatenated with the repetition code of
length `2 t + 1`, `t ≥ 1`, undergo noise from pair interactions with power-law decaying couplings
(`AKPNoise`, `α > dim`) and let the per-location rate `q₀ = √(2 N δ e^{δ η} Λ)`,
`Λ = λ₀ (1 + c_D ∑ r ^ (dim - 1 - α))`, satisfy the conditions of the truncated coherent tower.
Then the final state gives a wrong outcome with probability at most
`(((1 + p_L) ^ T - 1) ‖ψ₀‖) ^ 2`, `p_L = p_th (q₀ / p_th) ^ ((t + 1) ^ L)`.

Nothing is assumed of the levels: the fault paths are the AKP ones (`AKPNoise.W`, every pair of
bits may interact at every fine step), bounded by `akp_powerLaw_isLocallyBounded`, confined by
`AKPNoise.suppBy_W`, and pushed through the tower by `norm_sum_tcbad_ne_le`. -/
theorem AKPNoise.wrongProb_tower_le (C : BitCircuit Out) (L : ℕ) [Fintype (tower t C L).K]
    (ht : 1 ≤ t) {N : ℕ} {δ η lam₀ cD α dim : ℝ}
    (Nz : AKPNoise (tower t C L) H N δ η lam₀ cD α dim) (hδ : 0 ≤ δ) (hD : dim < α)
    (hcD : 0 ≤ cD) (hlam₀ : 0 ≤ lam₀)
    (hsmall : (1 + 4 * √(akpRate N δ η (powerLawSum lam₀ cD α dim))) ^ exRecBound t ≤ 2)
    (hth : √(akpRate N δ η (powerLawSum lam₀ cD α dim)) ≤
      thresholdRate (truncConst (exRecBound t) t) t)
    (ψ₀ : StateSp (St (tower t C L).Q (tower t C L).K) H) (hψ₀ : ∀ s, ψ₀ s ≠ 0 → s = St.init) :
    wrongProb (tower t C L) (C.outcome fun _ => none) (Nz.evolution ψ₀) ≤
      (((1 + NonMarkovianLevel.towerRate (truncConst (exRecBound t) t) t
        (√(akpRate N δ η (powerLawSum lam₀ cD α dim))) L) ^ Fintype.card C.L - 1) * ‖ψ₀‖) ^ 2 := by
  have h0 := akpRate_nonneg N hδ (powerLawSum_nonneg (α := α) (D := dim) hlam₀ hcD) (η := η)
  have hq := le_quarter_of_small (by simp only [exRecBound]; omega) (Real.sqrt_nonneg _) hsmall
  have h1 : akpRate N δ η (powerLawSum lam₀ cD α dim) ≤ 1 := by
    have := Real.sq_sqrt h0
    nlinarith [Real.sqrt_nonneg (akpRate N δ η (powerLawSum lam₀ cD α dim))]
  exact wrongProb_le_of_cover t C L ht (Real.sqrt_nonneg _) hsmall hth Nz.W Nz.evolution
    Nz.sum_W (Nz.isLocallyBounded_W hδ hD hcD hlam₀ h1) Nz.suppBy_W ψ₀ hψ₀

/-- **The AKP threshold on the coherent bit tower** (quant-ph/0510231, main theorem, for the
concatenated repetition code with truncated exRecs): below the threshold of the truncated level
map, for every `ε > 0` there is a level from which on every simulation of `C` under every
power-law correlated noise with these parameters outputs a wrong answer with probability at most
`ε ^ 2 ‖ψ₀‖ ^ 2`. -/
theorem exists_level_wrongProb_akp (C : BitCircuit Out) (ht : 1 ≤ t) {N : ℕ}
    {δ η lam₀ cD α dim : ℝ} (hδ : 0 ≤ δ) (hD : dim < α) (hcD : 0 ≤ cD) (hlam₀ : 0 ≤ lam₀)
    (hsmall : (1 + 4 * √(akpRate N δ η (powerLawSum lam₀ cD α dim))) ^ exRecBound t ≤ 2)
    (hlt : √(akpRate N δ η (powerLawSum lam₀ cD α dim)) <
      thresholdRate (truncConst (exRecBound t) t) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ [Fintype (tower t C L).K]
      (Nz : AKPNoise (tower t C L) H N δ η lam₀ cD α dim)
      (ψ₀ : StateSp (St (tower t C L).Q (tower t C L).K) H), (∀ s, ψ₀ s ≠ 0 → s = St.init) →
        wrongProb (tower t C L) (C.outcome fun _ => none) (Nz.evolution ψ₀) ≤
          ε ^ 2 * ‖ψ₀‖ ^ 2 := by
  set q₀ := √(akpRate N δ η (powerLawSum lam₀ cD α dim))
  have hq₀ : 0 ≤ q₀ := Real.sqrt_nonneg _
  have hc : 0 < truncConst (exRecBound t) t := truncConst_pos (by simp only [exRecBound]; omega)
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt hc (show t ≠ 0 by omega) hq₀
    hlt (Fintype.card C.L) hε
  refine ⟨L₀, fun L hL _ Nz ψ₀ hψ₀ => ?_⟩
  refine (Nz.wrongProb_tower_le t C L ht hδ hD hcD hlam₀ hsmall hlt.le ψ₀ hψ₀).trans ?_
  have h0 : 0 ≤ (1 + NonMarkovianLevel.towerRate (truncConst (exRecBound t) t) t q₀ L) ^
      Fintype.card C.L - 1 := by
    have := NonMarkovianLevel.towerRate_nonneg (t := t) hc hq₀ L
    have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate (truncConst (exRecBound t) t) t q₀
        L) ^ Fintype.card C.L := one_le_pow₀ (by linarith)
    linarith
  rw [← mul_pow]
  gcongr
  exact (hL₀ L hL).le

/-- **The AKP threshold for the 3-bit repetition code, in terms of the noise strength**
(Aharonov–Kitaev–Preskill, quant-ph/0510231; Gottesman, Section 16.3). For pair interactions with
power-law couplings `λ₀ d ^ (-α)` in `dim < α` dimensions, if the noise strength per location
`N δ e^{δ η} λ₀` (duration of a location times the coupling strength) is below
`akpThreshold 11232 1 c_D α dim = 11232 ^ (-2) / (2 (1 + c_D ∑ r ^ (dim - 1 - α))) > 0`, then for
every `ε > 0`, from some level of the 3-bit repetition-code tower on, every simulation of `C`
outputs a wrong answer with probability at most `ε ^ 2 ‖ψ₀‖ ^ 2`: **fault-tolerant computation is
possible with long-range correlated noise decaying faster than `d ^ (-dim)`**. -/
theorem exists_level_wrongProb_akp_three (C : BitCircuit Out) {N : ℕ} {δ η lam₀ cD α dim : ℝ}
    (hδ : 0 ≤ δ) (hD : dim < α) (hcD : 0 ≤ cD) (hlam₀ : 0 ≤ lam₀)
    (hlt : N * (δ * Real.exp (δ * η)) * lam₀ < akpThreshold 11232 1 cD α dim) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ [Fintype (tower 1 C L).K]
      (Nz : AKPNoise (tower 1 C L) H N δ η lam₀ cD α dim)
      (ψ₀ : StateSp (St (tower 1 C L).Q (tower 1 C L).K) H), (∀ s, ψ₀ s ≠ 0 → s = St.init) →
        wrongProb (tower 1 C L) (C.outcome fun _ => none) (Nz.evolution ψ₀) ≤
          ε ^ 2 * ‖ψ₀‖ ^ 2 := by
  have hq := sqrt_akpRate_lt (c := 11232) (t := 1) (by norm_num) hcD hlt
  rw [← truncConst_three, thresholdRate_three] at hq
  exact exists_level_wrongProb_akp 1 C le_rfl hδ hD hcD hlam₀
    (small_three (Real.sqrt_nonneg _) hq.le) (by rw [thresholdRate_three]; exact hq) hε

/-- The AKP noise-strength threshold of the 3-bit tower is positive for every `c_D ≥ 0`. -/
theorem akpThreshold_three_pos {cD α dim : ℝ} (hcD : 0 ≤ cD) : 0 < akpThreshold 11232 1 cD α dim :=
  akpThreshold_pos (by norm_num) 1 hcD

/-- **The AKP threshold for the 7-bit repetition code**: every power-law correlated noise with
per-location rate `√(2 N δ e^{δ η} Λ) ≤ 1 / 700` is below threshold. -/
theorem exists_level_wrongProb_akp_seven (C : BitCircuit Out) {N : ℕ} {δ η lam₀ cD α dim : ℝ}
    (hδ : 0 ≤ δ) (hD : dim < α) (hcD : 0 ≤ cD) (hlam₀ : 0 ≤ lam₀)
    (hle : √(akpRate N δ η (powerLawSum lam₀ cD α dim)) ≤ 1 / 700) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ [Fintype (tower 3 C L).K]
      (Nz : AKPNoise (tower 3 C L) H N δ η lam₀ cD α dim)
      (ψ₀ : StateSp (St (tower 3 C L).Q (tower 3 C L).K) H), (∀ s, ψ₀ s ≠ 0 → s = St.init) →
        wrongProb (tower 3 C L) (C.outcome fun _ => none) (Nz.evolution ψ₀) ≤
          ε ^ 2 * ‖ψ₀‖ ^ 2 :=
  exists_level_wrongProb_akp 3 C (by norm_num) hδ hD hcD hlam₀
    (small_seven (Real.sqrt_nonneg _) hle) (lt_thresholdRate_seven (Real.sqrt_nonneg _) hle) hε

end Threshold

end CoherentAKP

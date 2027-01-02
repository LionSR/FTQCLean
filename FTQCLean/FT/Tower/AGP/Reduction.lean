/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AccuracyTheorem
import FTQCLean.FT.Tower.AGP.Simulation

/-!
# Level reduction for the circuits of Aliferis, Gottesman and Preskill

* `AGP.ClassicalControlCircuit`: a CSS circuit with classical control: the wires may be relabelled
  and corrected as functions of the record, if these choices do not depend on the random outcomes.
* `AGP.ClassicalControlCircuit.ft`: its simulation by the gadgets of the paper.
* `AGP.noisyA`: the circuit with Pauli faults, in the interface of the threshold theorem.
* `AGP.noisyCtx`: the same circuit, where a fault path records the faulty locations with their
  contexts, that is, with the last locations on their inputs. The malignant sets of a location
  depend on its context, since the classical control changes the wiring.
* `AGP.levelReduces`: **level reduction**: noise of rate `q` on the simulation is noise of rate
  at most the enumerator of `AGP.sum_mal_le` on the simulated circuit.

Source: P. Aliferis, D. Gottesman, J. Preskill, arXiv:quant-ph/0504218v3, Sections 3.2 and 8.
-/

open Finset

namespace AGP

open CSSTower

/-- **A CSS circuit with classical control** and outcomes in `Out`. A label which is the label of
no location is harmless. (Formerly `ACircuit`.) -/
structure ClassicalControlCircuit (Out : Type) where
  /-- The qubits. -/
  Q : Type
  /-- The labels of the locations. -/
  L : Type
  [decEqQ : DecidableEq Q]
  [fintypeL : Fintype L]
  [decEqL : DecidableEq L]
  /-- The locations and the classical steps, in the order in which they act. -/
  prog : List (AStep Q L)
  /-- Distinct locations have distinct labels. -/
  nodup : (labels prog).Nodup
  /-- The basis bit of every location. -/
  basis : L → Bool
  /-- The classical readout of the outcome. -/
  readout : (L → Bool) → Out
  /-- The classical control does not depend on the random outcomes. -/
  rigid : ∀ (F : L → Fault) (ω ω' : L → Bool), Agree Prod.mk basis F ω ω' prog St.init St.init

attribute [instance] ClassicalControlCircuit.decEqQ ClassicalControlCircuit.fintypeL
  ClassicalControlCircuit.decEqL

section Init

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {β : L → Bool} {F : FL L → Fault}
  {ω ω' : FL L → Bool}

omit [DecidableEq Q] [DecidableEq L] in
theorem bl_init (p : Bool) (q : Q) :
    bl (St.init : St (FQ Q L) (FL L) (FL L × Bool)) p q = 0 := by
  cases p <;> rfl

omit [DecidableEq Q] [DecidableEq L] in
theorem drec_init : drec (St.init : St (FQ Q L) (FL L) (FL L × Bool)).r =
    (St.init : St Q L (L × Bool)).r :=
  funext fun _ => dec_zero

omit [DecidableEq Q] [DecidableEq L] in
theorem inv_init {P : List (AStep Q L)} (h : (labels P).Nodup) :
    Inv β F ω P St.init fun _ => none where
  nodup := h
  fresh _ _ := rfl
  last _ _ := rfl
  inj _ _ _ h := by simp at h
  done _ _ h := by simp at h
  hist _ _ h := by simp at h
  res q p := ⟨0, by decide, by rw [bl_init, fO, eres_zero, add_zero]⟩

omit [DecidableEq Q] [DecidableEq L] in
theorem dif_init : Dif (St.init : St (FQ Q L) (FL L) (FL L × Bool)) St.init
    (St.init : St Q L (L × Bool)) St.init := fun q p =>
  ⟨0, by decide, by rw [add_zero], by rw [show par 0 = 0 by decide, add_zero]⟩

/-- **The simulation of a circuit from the initial state.** -/
theorem sim_init {P : List (AStep Q L)} (hn : (labels P).Nodup) (β : L → Bool)
    (hr : ∀ (F : L → Fault) (ω ω' : L → Bool), Agree Prod.mk β F ω ω' P St.init St.init)
    {pr : L → Bool} (hpr : ∀ l op, .loc l op ∈ P → pr l = isPrep op) (F : FL L → Fault)
    (ω : FL L → Bool) : ∃ (G : L → Fault) (h : L → Bool) (W : L → Finset (FL L × Cx (FL L))),
      (∀ ω', (brun β G (fun l => h l + (tp β F ω l + tp β F ω' l)) P St.init).r =
        drec (frun β F ω' (ft P) St.init).r) ∧
      (∀ ω', Agree Prod.mk (ftB β) F ω ω' (ft P) St.init St.init) ∧
      (∀ l, G l ≠ 0 → W l ∈ mal (pr l) (β l) l ((brun β G 0 P St.init).ctx l) ∧
        ∀ z ∈ W l, F z.1 ≠ 0 ∧ z.2 = (frun β F ω (ft P) St.init).ctx z.1) ∧
      ∀ l l', l ≠ l' → G l ≠ 0 → G l' ≠ 0 → Disjoint (W l) (W l') := by
  obtain ⟨K, hK⟩ := sim P St.init _ (inv_init (β := β) (F := F) (ω := ω) hn) hpr
  obtain ⟨G, h, W, hT, hW1, hW2⟩ := hK St.init rfl drec_init.symm fun q p _ => by
    rw [bl_init, dec_zero]
    cases p <;> rfl
  have hf := (inv_init (β := β) (F := F) (ω := ω) hn).fresh
  have key := fun ω' => pair (β := β) (F := F) (ω := ω) (ω' := ω') (h := h)
    (h' := fun l => h l + (tp β F ω l + tp β F ω' l)) hn hf hf dif_init
      (fun _ _ => rfl) hT drec_init.symm (hr G _ _)
  refine ⟨G, h, W, fun ω' => (key ω').1.final, fun ω' => (key ω').2, fun l hl => ?_, hW2⟩
  obtain ⟨-, h2, h3⟩ := hW1 l hl
  rw [(agree_ctx (hr G 0 h) rfl rfl).2]
  exact ⟨h2, fun z hz => ⟨(h3 z hz).1, (h3 z hz).2.1⟩⟩

theorem rigid_ft {P : List (AStep Q L)} (hn : (labels P).Nodup) (β : L → Bool)
    (hr : ∀ (F : L → Fault) (ω ω' : L → Bool), Agree Prod.mk β F ω ω' P St.init St.init)
    {pr : L → Bool} (hpr : ∀ l op, .loc l op ∈ P → pr l = isPrep op) (F : FL L → Fault)
    (ω ω' : FL L → Bool) : Agree Prod.mk (ftB β) F ω ω' (ft P) St.init St.init := by
  obtain ⟨-, -, -, -, h, -⟩ := sim_init hn β hr hpr F ω
  exact h ω'

end Init

/-! ### The tape -/

section Tape

variable {L : Type}

theorem exists_tape (b : Bool) : ∃ x : AL, par (aw b (!b) 0 (Pi.single x true)) = true := by
  revert b
  decide +kernel

/-- The tape of the simulated circuit as an additive map. -/
def tpHom (β : L → Bool) (F : FL L → Fault) : (FL L → Bool) →+ (L → Bool) where
  toFun ω := tp β F ω
  map_zero' := by
    funext l
    exact (congrArg par (aw_zero (β l) (!β l))).trans (show par 0 = false by decide)
  map_add' ω ω' := by
    funext l
    rw [Pi.add_apply, tp, tp, tp, ← par_add, ← aw_add, add_zero]
    rfl

theorem tpHom_surjective (β : L → Bool) (F : FL L → Fault) :
    Function.Surjective (tpHom β F) := by
  classical
  intro α
  choose x hx using exists_tape
  refine ⟨fun y => match y with
    | .inl (.inl l, t, y) => if t = pickT β F (.inl l) ∧ y = x (β l) then α l else 0
    | _ => 0, funext fun l => ?_⟩
  change par (aw (β l) (!β l) 0 _) = _
  have : (fun y : AL => if pickT β F (.inl l) = pickT β F (.inl l) ∧ y = x (β l) then α l else 0) =
      if α l then Pi.single (x (β l)) true else 0 := by
    funext y
    cases α l <;> simp [Pi.single_apply]
  refine (congrArg (fun ω => par (aw (β l) (!β l) 0 ω)) this).trans ?_
  cases h : α l
  · simp only [Bool.false_eq_true, ite_false, aw_zero]
    decide
  · simp only [ite_true, hx]

end Tape

/-! ### The circuits -/

namespace ClassicalControlCircuit

variable {Out : Type}

/-- The run of a circuit. -/
def fin (C : ClassicalControlCircuit Out) (F : C.L → Fault) (ω : C.L → Bool) : St C.Q C.L (C.L ×
    Bool) :=
  brun C.basis F ω C.prog St.init

/-- The outcome of a run. -/
def outcome (C : ClassicalControlCircuit Out) (F : C.L → Fault) (ω : C.L → Bool) : Out :=
  C.readout (C.fin F ω).r

/-- **The context of a location**: the last locations on its inputs. -/
def ctx (C : ClassicalControlCircuit Out) (F : C.L → Fault) (l : C.L) : Cx C.L :=
  (C.fin F 0).ctx l

/-- Is the location a preparation? -/
def pr (C : ClassicalControlCircuit Out) (l : C.L) : Bool :=
  C.prog.any fun t => match t with
    | .loc l' op => decide (l' = l) && isPrep op
    | _ => false

theorem pr_eq (C : ClassicalControlCircuit Out) : ∀ l op, .loc l op ∈ C.prog → C.pr l = isPrep op :=
    by
  have key : ∀ P : List (AStep C.Q C.L), (labels P).Nodup → ∀ l op, .loc l op ∈ P →
      ∀ op', .loc l op' ∈ P → op' = op := by
    intro P
    induction P with
    | nil => simp
    | cons a P ih =>
      intro hn l op h op' h'
      have hP : (labels P).Nodup := by
        cases a <;> simp_all
      have hmem : ∀ {op}, .loc l op ∈ P → l ∈ labels P := fun h =>
        List.mem_filterMap.mpr ⟨_, h, rfl⟩
      rcases List.mem_cons.mp h with rfl | m <;> rcases List.mem_cons.mp h' with m' | m'
      · cases m'; rfl
      · exact absurd (hmem m') (List.nodup_cons.mp hn).1
      · subst m'
        exact absurd (hmem m) (List.nodup_cons.mp hn).1
      · exact ih hP l op m op' m'
  intro l op h
  rw [pr, Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨t, ht, h1⟩
    cases t with
    | loc l' op' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨rfl, h1⟩ := h1
      rwa [key _ C.nodup l' op h op' ht] at h1
    | _ => simp at h1
  · exact fun h1 => ⟨_, h, by simpa using h1⟩

/-- **The fault-tolerant simulation of a circuit** by the gadgets of Aliferis, Gottesman and
Preskill, with three attempts for every ancilla. -/
def ft (C : ClassicalControlCircuit Out) : ClassicalControlCircuit Out where
  Q := FQ C.Q C.L
  L := FL C.L
  prog := AGP.ft C.prog
  nodup := nodup_labels_ft C.nodup
  basis := ftB C.basis
  readout r := C.readout (drec r)
  rigid F ω ω' := rigid_ft C.nodup C.basis C.rigid C.pr_eq F ω ω'

end ClassicalControlCircuit

theorem card_FL {L : Type} [Fintype L] : Fintype.card (FL L) = 918 * Fintype.card L := by
  have : Fintype.card AL = 57 := by decide +kernel
  simp only [Fintype.card_sum, Fintype.card_prod, this, Fintype.card_bool, Fintype.card_fin]
  ring

theorem card_ft {Out : Type} (C : ClassicalControlCircuit Out) :
    Fintype.card C.ft.L = 918 * Fintype.card C.L :=
  card_FL

/-! ### Noise -/

section Noise

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The noisy circuit**: a realization confined to the fault path `Φ` is a Pauli fault at
every location of `Φ`; its outcome distribution is the law of the outcome under the uniform
tape. -/
noncomputable def noisyA (C : ClassicalControlCircuit Out) : NoisyCircuit C.L Out :=
  .ofFaults (fun F => lawOf (C.outcome F)) fun _ => isProbDist_lawOf _

/-- **The noisy circuit whose fault paths record the contexts** of the faulty locations. -/
noncomputable def noisyCtx (C : ClassicalControlCircuit Out) : NoisyCircuit (C.L × Cx C.L) Out where
  Real Φ := {F : C.L → Fault // ∀ l, F l ≠ 0 → (l, C.ctx F l) ∈ Φ}
  out F := lawOf (C.outcome F.val)
  ideal := lawOf (C.outcome 0)
  isProbDist_out _ := isProbDist_lawOf _
  isProbDist_ideal := isProbDist_lawOf _
  out_empty F := by
    have : F.val = 0 := funext fun l => by_contra fun h => notMem_empty _ (F.property l h)
    change lawOf (C.outcome F.val) = _
    rw [this]

omit [Fintype Out] in
/-- **The simulation of a faulty run**: the faults `F` of the simulation have the effect of the
faults `G`, and every location with a fault has a malignant set of faulty locations. -/
theorem ClassicalControlCircuit.exists_faults (C : ClassicalControlCircuit Out) (F : C.ft.L → Fault)
    :
    ∃ G : C.L → Fault, lawOf (C.outcome G) = lawOf (C.ft.outcome F) ∧
      ∃ W : C.L → Finset (C.ft.L × Cx C.ft.L), (∀ l, G l ≠ 0 →
        W l ∈ mal (C.pr l) (C.basis l) l (C.ctx G l) ∧
          ∀ z ∈ W l, F z.1 ≠ 0 ∧ z.2 = C.ft.ctx F z.1) ∧
        ∀ l l', l ≠ l' → G l ≠ 0 → G l' ≠ 0 → Disjoint (W l) (W l') := by
  obtain ⟨G, h, W, h1, -, h3, h4⟩ := sim_init C.nodup C.basis C.rigid C.pr_eq F 0
  refine ⟨G, ?_, W, h3, h4⟩
  rw [← lawOf_comp_add (tpHom C.basis F) (tpHom_surjective C.basis F) h (C.outcome G)]
  congr 1
  funext ω'
  have h0 : tp C.basis F 0 = 0 := (tpHom C.basis F).map_zero
  have : (tpHom C.basis F ω' + h) = fun l => h l + (tp C.basis F 0 l + tp C.basis F ω' l) := by
    funext l
    rw [h0, Pi.zero_apply, zero_add, add_comm]
    rfl
  rw [this]
  exact congrArg C.readout (h1 ω')

variable {I : Type*} [Fintype I]

/-- **Level reduction** (Aliferis, Gottesman, Preskill, Lemma 5): if `f` bounds the enumerators of
the malignant sets, noise of rate `q` on the simulation is noise of rate `f` on the simulated
circuit. -/
theorem levelReduces (C : ClassicalControlCircuit Out) {q f : ℝ}
    (hf : ∀ l c, ∑ S ∈ mal (C.pr l) (C.basis l) l c, q ^ #S ≤ f) :
    LevelReduces I (noisyCtx C.ft) (noisyCtx C) q f := by
  classical
  intro ν hν
  choose G hG W hW hd using fun i => C.exists_faults (ν.real i).val
  have hrate : ∀ L : C.L × Cx C.L, ∑ S ∈ mal (C.pr L.1) (C.basis L.1) L.1 L.2,
      ∏ z ∈ S, ν.rate z ≤ f := fun L => by
    refine le_trans (sum_le_sum fun S _ => ?_) (hf L.1 L.2)
    calc ∏ z ∈ S, ν.rate z ≤ ∏ _z ∈ S, q :=
          prod_le_prod₀ (fun z _ => ν.rate_nonneg z) fun z _ => hν z
      _ = q ^ #S := prod_const q
  refine ⟨{
    w := ν.w
    w_nonneg := ν.w_nonneg
    w_sum := ν.w_sum
    path := fun i => {L | G i L.1 ≠ 0 ∧ L.2 = C.ctx (G i) L.1}
    real := fun i => ⟨G i, fun l hl => by simpa using hl⟩
    rate := fun L => ∑ S ∈ mal (C.pr L.1) (C.basis L.1) L.1 L.2, ∏ z ∈ S, ν.rate z
    sum_superset_le := fun T => ?_ }, ?_, hrate⟩
  · set P : Finset (C.ft.L × Cx C.ft.L) → Prop := fun Φ =>
      ∃ g : C.L × Cx C.L → Finset (C.ft.L × Cx C.ft.L),
        (∀ L ∈ T, g L ∈ mal (C.pr L.1) (C.basis L.1) L.1 L.2 ∧ g L ⊆ Φ) ∧
          ∀ L ∈ T, ∀ L' ∈ T, L ≠ L' → Disjoint (g L) (g L')
    refine le_trans (sum_le_sum_of_subset_of_nonneg (t := {i | P (ν.path i)}) (fun i hi => ?_)
      fun i _ _ => ν.w_nonneg i) ?_
    · have hT : ∀ L ∈ T, G i L.1 ≠ 0 ∧ L.2 = C.ctx (G i) L.1 := fun L hL => by
        simpa using (mem_filter.mp hi).2 hL
      refine mem_filter.mpr ⟨mem_univ i, fun L => W i L.1, fun L hL => ⟨?_, fun z hz => ?_⟩,
        fun L hL L' hL' hne => hd i _ _ (fun h => hne ?_) (hT L hL).1 (hT L' hL').1⟩
      · rw [(hT L hL).2]
        exact (hW i L.1 (hT L hL).1).1
      · obtain ⟨h1, h2⟩ := (hW i L.1 (hT L hL).1).2 z hz
        have := (ν.real i).property z.1 h1
        rwa [← h2] at this
      · exact Prod.ext h (by rw [(hT L hL).2, (hT L' hL').2, h])
    · rw [← ν.sum_pathWeight P]
      exact ν.isLocalStochastic_pathWeight.sum_le_prod_of_disjoint_witness T _ P fun Φ h => h
  · funext x
    refine sum_congr rfl fun i _ => ?_
    exact congrArg (fun g => ν.w i * g x) (hG i)

/-- Noise on a circuit as noise which records the contexts. -/
theorem exists_ctx_noise (C : ClassicalControlCircuit Out) (ν : AdvNoise (noisyA C) I) {q : ℝ} (h0 :
    0 ≤ q)
    (hν : ∀ l, ν.rate l ≤ q) :
    ∃ ν' : AdvNoise (noisyCtx C) I, ν'.out = ν.out ∧ ∀ L, ν'.rate L ≤ q := by
  classical
  refine ⟨{
    w := ν.w
    w_nonneg := ν.w_nonneg
    w_sum := ν.w_sum
    path := fun i => {L | (ν.real i).val L.1 ≠ 0 ∧ L.2 = C.ctx (ν.real i).val L.1}
    real := fun i => ⟨(ν.real i).val, fun l hl => by simpa using hl⟩
    rate := fun _ => q
    sum_superset_le := fun T => ?_ }, rfl, fun _ => le_rfl⟩
  by_cases hT : Set.InjOn Prod.fst (T : Set (C.L × Cx C.L))
  · refine le_trans (sum_le_sum_of_subset_of_nonneg
      (t := {i | T.image Prod.fst ⊆ ν.path i}) (fun i hi => ?_) fun i _ _ => ν.w_nonneg i) ?_
    · refine mem_filter.mpr ⟨mem_univ i, fun l hl => ?_⟩
      obtain ⟨L, hL, rfl⟩ := mem_image.mp hl
      have := (mem_filter.mp ((mem_filter.mp hi).2 hL)).2.1
      exact by_contra fun h => this ((ν.real i).property L.1 h)
    · refine (ν.sum_superset_le _).trans ?_
      rw [prod_image hT]
      exact prod_le_prod₀ (fun l _ => ν.rate_nonneg _) fun l _ => hν _
  · rw [sum_eq_zero_iff_of_nonneg (fun i _ => ν.w_nonneg i) |>.mpr]
    · exact prod_nonneg fun _ _ => h0
    · intro i hi
      refine absurd (fun L hL L' hL' h => ?_) hT
      have h1 := (mem_filter.mp ((mem_filter.mp hi).2 hL)).2.2
      have h2 := (mem_filter.mp ((mem_filter.mp hi).2 hL')).2.2
      exact Prod.ext h (by rw [h1, h2, h])

/-- **If the contexts do not depend on the faults**, for example without classical control, noise
which records the contexts is noise on the circuit. -/
theorem exists_noise_of_ctx (C : ClassicalControlCircuit Out) (hC : ∀ F, C.ctx F = C.ctx 0)
    (ν : AdvNoise (noisyCtx C) I) {q : ℝ} (hν : ∀ L, ν.rate L ≤ q) :
    ∃ ν' : AdvNoise (noisyA C) I, ν'.out = ν.out ∧ ∀ l, ν'.rate l ≤ q := by
  classical
  refine ⟨{
    w := ν.w
    w_nonneg := ν.w_nonneg
    w_sum := ν.w_sum
    path := fun i => {l | (ν.real i).val l ≠ 0}
    real := fun i => ⟨(ν.real i).val, fun l hl => by simpa using hl⟩
    rate := fun l => ν.rate (l, C.ctx 0 l)
    sum_superset_le := fun T => ?_ }, rfl, fun _ => hν _⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (t := {i | (T.image fun l => (l, C.ctx 0 l)) ⊆ ν.path i}) (fun i hi => ?_)
      fun i _ _ => ν.w_nonneg i) ?_
  · refine mem_filter.mpr ⟨mem_univ i, fun L hL => ?_⟩
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hL
    have := (ν.real i).property l (mem_filter.mp ((mem_filter.mp hi).2 hl)).2
    rwa [hC] at this
  · refine (ν.sum_superset_le _).trans_eq (prod_image fun l _ l' _ h => ?_)
    exact (Prod.mk.inj h).1

end Noise

end AGP

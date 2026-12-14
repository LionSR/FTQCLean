/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.FreshAncilla
import FTQCLean.FT.Noise.LocalStochastic

/-!
# Classical fault tolerance with the repetition code, without measurement

# Classical fault tolerance with the repetition code, without measurement

Without measurements during the computation, the syndrome processing of the error-correction and
measurement gadgets has to be done by quantum circuits acting on classical data, and these must
be fault-tolerant themselves (Gottesman, Section 15.3.1). Phase errors do not matter on classical
data, so a classical code suffices: the repetition code, with transversal classical gates and
majority voting.

**The model.** A classical gate (`ClassicalFT.CGate`) acts on the bits of its support; the bits of
its control set are read and not changed, so a wrong value can only spread from a control to the
other bits of the support. A faulty gate writes arbitrary values on its whole support: a fault in
a Toffoli gate can corrupt both controls. A faulty run of a circuit is a list of gates, each with
`none` (fault-free) or `some v` (faulty, writing `v`). All statements hold for every choice of the
faulty values.

**Results.**

* Errors stay in a part of the register that the gates do not mix (`ClassicalFT.run_agree`), and
  when every gate touches at most one bit of a register and only reads it, each fault corrupts at
  most one of its bits (`ClassicalFT.card_filter_run_ne_le`): the Toffoli-control caution.
* Recomputing a function `s` times into separate registers (Figure 15.4): every recomputation
  without a fault is right, provided the function does not change under as many input changes as
  there are faults (`ClassicalFT.recompute`, `ClassicalFT.recompute_exists`). The
  copy-then-compute circuit (`ClassicalFT.copyCompute`) copies the inputs one by one into scratch
  bits and so meets the conditions (`ClassicalFT.copyComputeRecomp_valid`); with faults in the
  copying, it computes the function of a view of the input that is wrong only on the copied bits
  touched by faults (`ClassicalFT.run_copyCompute`).
* The repetition code: transversal gates implement the logical circuit
  (`ClassicalFT.ideal_trans_enc`) and a fault spoils one copy (`ClassicalFT.segment`); majority
  error correction by recomputation (`ClassicalFT.ecBlock_run`, `ClassicalFT.ec_run`); and the
  whole computation in rounds decodes to the ideal output whenever every window of two error
  corrections and a segment has fewer than `n / 2` faults (`ClassicalFT.ft_run`,
  `ClassicalFT.decode_run_enc`).
* The Toffoli-control caution: a single faulty Toffoli gate with two controls in one block breaks
  the 3-bit code (`ClassicalFT.toffoli_same_block_fails`), gates touching one bit per block do not
  (`ClassicalFT.decode_run_of_separated`).
* Figure 15.4: the consensus syndrome computed `s` times from the outcome bits is a repetition
  code with at most as many wrong copies as faults (`ClassicalFT.consensus_run`,
  `ClassicalFT.consensus_maj`).
* Figure 15.5, classical part: decoders reading the outcome bits through their own copies compute
  their functions on views that are wrong only on a set of bits which, with the set of faulty
  decoders, is no larger than the number of faults (`ClassicalFT.decoder_view`). The quantum part
  is `FTQCLean.FT.MeasurementFree.SteaneEC`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 15.3.1, pp. 286–290, Figures 15.4 and 15.5.

## Main definitions

* `ClassicalFT.CGate`, `ClassicalFT.FStep`, `ClassicalFT.run`, `ClassicalFT.ideal`,
  `ClassicalFT.nfaults`: gates and faulty runs.
* `ClassicalFT.prep`, `ClassicalFT.cnot`, `ClassicalFT.toffoli`, `ClassicalFT.compute`.
* `ClassicalFT.Recomp`, `ClassicalFT.copyCompute`, `ClassicalFT.maj`.
* `ClassicalFT.Reg`, `ClassicalFT.enc`, `ClassicalFT.decode`, `ClassicalFT.atCopy`,
  `ClassicalFT.trans`, `ClassicalFT.ecBlock`, `ClassicalFT.ec`, `ClassicalFT.WindowsOK`.
* `ClassicalFT.SynReg`, `ClassicalFT.synRecomp`, `ClassicalFT.consensusCircuit`,
  `ClassicalFT.decoderCircuit`.

## Main statements

* `ClassicalFT.run_agree`, `ClassicalFT.card_filter_run_ne_le`.
* `ClassicalFT.recompute`, `ClassicalFT.run_copyCompute`.
* `ClassicalFT.ft_run`, `ClassicalFT.decode_run_enc`: classical fault tolerance with the
  repetition code.
* `ClassicalFT.toffoli_same_block_fails`, `ClassicalFT.decode_run_of_separated`.
* `ClassicalFT.consensus_run`, `ClassicalFT.consensus_maj`: Figure 15.4.
* `ClassicalFT.decoder_view`: the decoders of Figure 15.5.

## Not formalized

The probabilistic form of the classical threshold (the union bound over the windows of `ft_run`
is `IsLocalStochastic.sum_card_inter_le`, but the correspondence between fault paths and faulty
runs is not set up), and the "copy the outcome bits `s` times, then decode fault-tolerantly"
alternative of p. 288.
-/

open Finset

namespace ClassicalFT

/-! ### Classical gates and faulty runs -/

/-- A classical gate on a register of bits indexed by `ι` (Gottesman, Section 15.3.1, p. 287).
It acts on the bits of its support `supp` and leaves the other bits alone; the bits of `ctrl`
are read but not changed (the controls of a CNOT or a Toffoli gate), so a wrong value can only
spread from them to the other bits of the support; and the new values on the support depend on
the old values on the support only. -/
structure CGate (ι : Type*) where
  /-- The bits the gate touches. -/
  supp : Finset ι
  /-- The bits the gate reads without changing them. -/
  ctrl : Finset ι
  /-- The action of the gate on the register. -/
  act : (ι → ZMod 2) → ι → ZMod 2
  act_of_not_mem : ∀ x i, i ∉ supp → act x i = x i
  act_of_mem_ctrl : ∀ x i, i ∈ ctrl → act x i = x i
  act_congr : ∀ x y, (∀ i ∈ supp, x i = y i) → ∀ i ∈ supp, act x i = act y i

variable {ι : Type*}

/-- A location of a faulty run: a gate, and either `none` (the gate is fault-free) or `some v`
(the gate is faulty and writes `v` on its support). -/
abbrev FStep (ι : Type*) := CGate ι × Option (ι → ZMod 2)

/-- The final state of the fault-free circuit. -/
def ideal (c : List (CGate ι)) (x : ι → ZMod 2) : ι → ZMod 2 :=
  c.foldl (fun y g => g.act y) x

/-- The number of faulty locations of a run. -/
def nfaults (l : List (FStep ι)) : ℕ := l.countP fun s => s.2.isSome

@[simp] theorem ideal_nil (x : ι → ZMod 2) : ideal [] x = x := rfl

@[simp] theorem ideal_cons (g : CGate ι) (c : List (CGate ι)) (x : ι → ZMod 2) :
    ideal (g :: c) x = ideal c (g.act x) := rfl

theorem ideal_append (c₁ c₂ : List (CGate ι)) (x : ι → ZMod 2) :
    ideal (c₁ ++ c₂) x = ideal c₂ (ideal c₁ x) := List.foldl_append

@[simp] theorem nfaults_nil : nfaults ([] : List (FStep ι)) = 0 := rfl

theorem nfaults_cons (s : FStep ι) (l : List (FStep ι)) :
    nfaults (s :: l) = nfaults l + if s.2.isSome then 1 else 0 := by
  simp [nfaults, List.countP_cons]

theorem nfaults_append (l₁ l₂ : List (FStep ι)) :
    nfaults (l₁ ++ l₂) = nfaults l₁ + nfaults l₂ := List.countP_append

theorem nfaults_eq_zero {l : List (FStep ι)} : nfaults l = 0 ↔ ∀ s ∈ l, s.2 = none := by
  simp [nfaults, List.countP_eq_zero, Option.isSome_iff_ne_none]

theorem nfaults_flatten (Ls : List (List (FStep ι))) :
    nfaults Ls.flatten = (Ls.map nfaults).sum := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih => simp [nfaults_append, ih]

/-- A bit that every gate of a circuit either leaves alone or only reads keeps its value. -/
theorem ideal_apply_of_ctrl {c : List (CGate ι)} {i : ι} (h : ∀ g ∈ c, i ∈ g.supp → i ∈ g.ctrl)
    (x : ι → ZMod 2) : ideal c x i = x i := by
  induction c generalizing x with
  | nil => rfl
  | cons g c ih =>
    rw [ideal_cons, ih (fun g hg => h g (List.mem_cons_of_mem _ hg))]
    by_cases hi : i ∈ g.supp
    · exact g.act_of_mem_ctrl x i (h g List.mem_cons_self hi)
    · exact g.act_of_not_mem x i hi

variable [DecidableEq ι]

namespace CGate

/-- A faulty gate: the bits of its support take arbitrary values `v`, the other bits are
unchanged (the basic fault model of Gottesman, Section 15.3.1: a fault in a gate can produce
errors on every bit the gate touches, for instance on both controls of a Toffoli gate). -/
def faultAct (g : CGate ι) (v x : ι → ZMod 2) : ι → ZMod 2 :=
  fun i => if i ∈ g.supp then v i else x i

theorem faultAct_of_not_mem (g : CGate ι) (v x : ι → ZMod 2) {i : ι} (hi : i ∉ g.supp) :
    g.faultAct v x i = x i := ite_eq_right_iff.mpr fun h => absurd h hi

end CGate

/-- The action of one location of a faulty run. -/
def applyStep (s : FStep ι) (x : ι → ZMod 2) : ι → ZMod 2 :=
  match s.2 with
  | none => s.1.act x
  | some v => s.1.faultAct v x

/-- The final state of a faulty run. -/
def run (l : List (FStep ι)) (x : ι → ZMod 2) : ι → ZMod 2 :=
  l.foldl (fun y s => applyStep s y) x

@[simp] theorem run_nil (x : ι → ZMod 2) : run [] x = x := rfl

@[simp] theorem run_cons (s : FStep ι) (l : List (FStep ι)) (x : ι → ZMod 2) :
    run (s :: l) x = run l (applyStep s x) := rfl

theorem run_append (l₁ l₂ : List (FStep ι)) (x : ι → ZMod 2) :
    run (l₁ ++ l₂) x = run l₂ (run l₁ x) := List.foldl_append

theorem applyStep_none (g : CGate ι) (x : ι → ZMod 2) : applyStep (g, none) x = g.act x := rfl

theorem applyStep_of_not_mem (s : FStep ι) (x : ι → ZMod 2) {i : ι} (hi : i ∉ s.1.supp) :
    applyStep s x i = x i := by
  obtain ⟨g, _ | v⟩ := s
  · exact g.act_of_not_mem x i hi
  · exact g.faultAct_of_not_mem v x hi

/-- A run without faults is the ideal circuit. -/
theorem run_eq_ideal {l : List (FStep ι)} (h : nfaults l = 0) (x : ι → ZMod 2) :
    run l x = ideal (l.map Prod.fst) x := by
  rw [nfaults_eq_zero] at h
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    obtain ⟨g, o⟩ := s
    have ho : o = none := h _ List.mem_cons_self
    subst ho
    exact ih (fun s hs => h s (List.mem_cons_of_mem _ hs)) _

/-- A bit outside the support of every location of a run keeps its value. -/
theorem run_apply_of_not_mem {l : List (FStep ι)} {i : ι} (h : ∀ s ∈ l, i ∉ s.1.supp)
    (x : ι → ZMod 2) : run l x i = x i := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    rw [run_cons, ih (fun s hs => h s (List.mem_cons_of_mem _ hs)),
      applyStep_of_not_mem s x (h s List.mem_cons_self)]

/-- A bit that every location of a run either leaves alone or reads without a fault keeps its
value. -/
theorem run_apply_of_ctrl {l : List (FStep ι)} {i : ι}
    (h : ∀ s ∈ l, i ∈ s.1.supp → s.2 = none ∧ i ∈ s.1.ctrl) (x : ι → ZMod 2) :
    run l x i = x i := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    rw [run_cons, ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]
    by_cases hi : i ∈ s.1.supp
    · obtain ⟨hn, hc⟩ := h s List.mem_cons_self hi
      obtain ⟨g, o⟩ := s
      simp only at hn hc
      subst hn
      exact g.act_of_mem_ctrl x i hc
    · exact applyStep_of_not_mem s x hi

/-! ### Errors spread along supports only -/

/-- **Errors stay in a closed part of the register.** Let `P` be a set of bits such that every
gate of a run acts either inside `P` or outside `P`, and every faulty location acts outside `P`.
If two states agree on `P`, the faulty run of the one and the ideal run of the other still
agree on `P`. With `P` the bits of one copy of a repetition code, this is the statement that
transversal classical gates keep a copy correct unless one of its own gates is faulty. -/
theorem run_agree (P : ι → Prop) {l : List (FStep ι)}
    (hP : ∀ s ∈ l, (∀ i ∈ s.1.supp, P i) ∨ ∀ i ∈ s.1.supp, ¬ P i)
    (hf : ∀ s ∈ l, s.2.isSome → ∀ i ∈ s.1.supp, ¬ P i) {x y : ι → ZMod 2}
    (h : ∀ i, P i → x i = y i) : ∀ i, P i → run l x i = ideal (l.map Prod.fst) y i := by
  induction l generalizing x y with
  | nil => exact h
  | cons s l ih =>
    refine ih (fun s hs => hP s (List.mem_cons_of_mem _ hs))
      (fun s hs => hf s (List.mem_cons_of_mem _ hs)) ?_
    intro i hi
    obtain ⟨g, _ | v⟩ := s
    · rcases hP _ List.mem_cons_self with hin | hout
      · by_cases his : i ∈ g.supp
        · exact g.act_congr x y (fun j hj => h j (hin j hj)) i his
        · change g.act x i = g.act y i
          rw [g.act_of_not_mem x i his, g.act_of_not_mem y i his]
          exact h i hi
      · have his : i ∉ g.supp := fun his => hout i his hi
        change g.act x i = g.act y i
        rw [g.act_of_not_mem x i his, g.act_of_not_mem y i his]
        exact h i hi
    · have his : i ∉ g.supp := fun his => hf _ List.mem_cons_self rfl i his hi
      change g.faultAct v x i = g.act y i
      rw [g.faultAct_of_not_mem v x his, g.act_of_not_mem y i his]
      exact h i hi

/-- One location changes at most one bit of `In` if it touches at most one bit of `In`, and
none if it is fault-free and only reads the bits of `In` it touches. -/
theorem card_filter_applyStep_ne_le (In : Finset ι) (s : FStep ι)
    (hsep : #(s.1.supp ∩ In) ≤ 1) (hctrl : s.1.supp ∩ In ⊆ s.1.ctrl) (x₀ x : ι → ZMod 2) :
    #(In.filter fun i => applyStep s x i ≠ x₀ i) ≤
      #(In.filter fun i => x i ≠ x₀ i) + if s.2.isSome then 1 else 0 := by
  obtain ⟨g, _ | v⟩ := s
  · have heq : (In.filter fun i => applyStep (g, none) x i ≠ x₀ i) =
        In.filter fun i => x i ≠ x₀ i := by
      refine filter_congr fun i hi => ?_
      have : applyStep (g, none) x i = x i := by
        by_cases his : i ∈ g.supp
        · exact g.act_of_mem_ctrl x i (hctrl (mem_inter.mpr ⟨his, hi⟩))
        · exact g.act_of_not_mem x i his
      rw [this]
    simp [heq]
  · have hsub : (In.filter fun i => applyStep (g, some v) x i ≠ x₀ i) ⊆
        (In.filter fun i => x i ≠ x₀ i) ∪ (g.supp ∩ In) := by
      intro i hi
      obtain ⟨hiIn, hne⟩ := mem_filter.mp hi
      by_cases his : i ∈ g.supp
      · exact mem_union_right _ (mem_inter.mpr ⟨his, hiIn⟩)
      · refine mem_union_left _ (mem_filter.mpr ⟨hiIn, ?_⟩)
        change g.faultAct v x i ≠ x₀ i at hne
        rwa [g.faultAct_of_not_mem v x his] at hne
    simp only [Option.isSome_some, ite_true]
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by simpa using hsep))

/-- **Faults corrupt the read-only bits one at a time** (the Toffoli-control caution of
Gottesman, Section 15.3.1, p. 287). If every gate of a run touches at most one bit of `In`,
and only reads it, the number of bits of `In` that are wrong at the end exceeds the number
wrong at the start by at most the number of faulty locations. -/
theorem card_filter_run_ne_le (In : Finset ι) {l : List (FStep ι)}
    (hsep : ∀ s ∈ l, #(s.1.supp ∩ In) ≤ 1) (hctrl : ∀ s ∈ l, s.1.supp ∩ In ⊆ s.1.ctrl)
    (x₀ x : ι → ZMod 2) :
    #(In.filter fun i => run l x i ≠ x₀ i) ≤ #(In.filter fun i => x i ≠ x₀ i) + nfaults l := by
  induction l generalizing x with
  | nil => exact le_add_right le_rfl
  | cons s l ih =>
    rw [run_cons, nfaults_cons]
    have h1 := ih (fun s hs => hsep s (List.mem_cons_of_mem _ hs))
      (fun s hs => hctrl s (List.mem_cons_of_mem _ hs)) (applyStep s x)
    have h2 := card_filter_applyStep_ne_le In s (hsep s List.mem_cons_self)
      (hctrl s List.mem_cons_self) x₀ x
    omega

/-! ### Recomputing a function many times -/

/-- If two lists are related elementwise, every member of the first is related to a member of
the second. -/
theorem exists_mem_of_forall₂ {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- One recomputation of a recompute gadget (Gottesman, Section 15.3.1 and Figure 15.4,
p. 288): a circuit `gates` that reads a shared input register and writes into its own bits `A`,
leaving the value `F x` (a function of the input) on its output bits `O ⊆ A`. -/
structure Recomp (ι : Type*) where
  /-- The gates of the recomputation. -/
  gates : List (CGate ι)
  /-- The private bits of the recomputation (scratch bits and outputs). -/
  A : Finset ι
  /-- The output bits. -/
  O : Finset ι
  /-- The value the fault-free recomputation leaves on the output bits. -/
  F : (ι → ZMod 2) → ι → ZMod 2

/-- The conditions on a recomputation with input register `In`: it touches only `In` and its
own bits, it touches at most one input bit per gate and only reads it (so a fault corrupts at
most one input bit: the Toffoli-control caution of Section 15.3.1), and the fault-free circuit
computes `F`. -/
structure Recomp.Valid (In : Finset ι) (r : Recomp ι) : Prop where
  supp_subset : ∀ g ∈ r.gates, g.supp ⊆ In ∪ r.A
  O_subset : r.O ⊆ r.A
  disjoint : Disjoint In r.A
  sep : ∀ g ∈ r.gates, #(g.supp ∩ In) ≤ 1
  ctrl : ∀ g ∈ r.gates, g.supp ∩ In ⊆ g.ctrl
  computes : ∀ x, ∀ o ∈ r.O, ideal r.gates x o = r.F x o

/-- **Recomputing a function `s` times** (Gottesman, Figure 15.4 and Section 15.3.1, pp. 287–288).
A list of recomputations with pairwise disjoint private bits runs one after the other on a shared
input register `In`, each with arbitrary faults (`Ls` is the faulty run, recomputation by
recomputation). Suppose the input differs from the reference `x₀` in at most `e` bits, and the
functions computed do not change when at most `D ≥ e + (number of faults)` input bits are
changed. Then every recomputation without faults leaves the right value on its outputs, and the
input register ends up with at most `e + (number of faults)` wrong bits. A fault in one
recomputation spoils that copy only: many wrong copies need many faults. -/
theorem recompute (In : Finset ι) {subs : List (Recomp ι)} {Ls : List (List (FStep ι))}
    (hLs : List.Forall₂ (fun L r => L.map Prod.fst = r.gates) Ls subs)
    (hval : ∀ r ∈ subs, r.Valid In) (hpair : subs.Pairwise fun r r' => Disjoint r.A r'.A)
    (x₀ : ι → ZMod 2) {D : ℕ}
    (hrob : ∀ r ∈ subs, ∀ y, #(In.filter fun i => y i ≠ x₀ i) ≤ D →
      ∀ o ∈ r.O, r.F y o = r.F x₀ o)
    (x : ι → ZMod 2) (hD : #(In.filter fun i => x i ≠ x₀ i) + nfaults Ls.flatten ≤ D) :
    (∀ k (hk : k < Ls.length) (hk' : k < subs.length), nfaults Ls[k] = 0 →
      ∀ o ∈ subs[k].O, run Ls.flatten x o = subs[k].F x₀ o) ∧
    #(In.filter fun i => run Ls.flatten x i ≠ x₀ i) ≤
      #(In.filter fun i => x i ≠ x₀ i) + nfaults Ls.flatten := by
  induction hLs generalizing x with
  | nil => exact ⟨fun k hk => by simp at hk, le_add_right le_rfl⟩
  | @cons L r Ls subs hLr hrest ih =>
    have hvr := hval r List.mem_cons_self
    have hdisj := (List.pairwise_cons.mp hpair).1
    rw [List.flatten_cons, nfaults_append] at hD
    rw [List.flatten_cons, run_append, nfaults_append]
    have hL : ∀ s ∈ L, s.1 ∈ r.gates := fun s hs => hLr ▸ List.mem_map_of_mem hs
    have hy := card_filter_run_ne_le In (fun s hs => hvr.sep _ (hL s hs))
      (fun s hs => hvr.ctrl _ (hL s hs)) x₀ x
    obtain ⟨ih1, ih2⟩ := ih (fun r' hr' => hval r' (List.mem_cons_of_mem _ hr'))
      (List.pairwise_cons.mp hpair).2 (fun r' hr' => hrob r' (List.mem_cons_of_mem _ hr'))
      (run L x) (by omega)
    refine ⟨fun k hk hk' hk0 o ho => ?_, by omega⟩
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hk0 ho ⊢
      have hnot : ∀ s ∈ Ls.flatten, o ∉ s.1.supp := by
        intro s hs hos
        obtain ⟨L', hL', hsL'⟩ := List.mem_flatten.mp hs
        obtain ⟨r', hr', hLr'⟩ := exists_mem_of_forall₂ hrest hL'
        have hg : s.1 ∈ r'.gates := hLr' ▸ List.mem_map_of_mem hsL'
        have hoA : o ∈ r.A := hvr.O_subset ho
        rcases mem_union.mp ((hval r' (List.mem_cons_of_mem _ hr')).supp_subset _ hg hos)
          with hIn | hA'
        · exact disjoint_left.mp hvr.disjoint hIn hoA
        · exact disjoint_left.mp (hdisj r' hr') hoA hA'
      rw [run_apply_of_not_mem hnot, run_eq_ideal hk0, hLr, hvr.computes x o ho]
      exact hrob r List.mem_cons_self x (by omega) o ho
    | succ k =>
      simp only [List.getElem_cons_succ]
      exact ih1 k (by simpa using hk) (by simpa using hk') hk0 o ho

omit [DecidableEq ι] in
/-- The faulty pieces of a run split into pieces form a set of at most as many indices as there
are faults. -/
theorem exists_faulty_indices (Ls : List (List (FStep ι))) :
    ∃ S : Finset ℕ, #S ≤ nfaults Ls.flatten ∧
      ∀ k (hk : k < Ls.length), k ∉ S → nfaults Ls[k] = 0 := by
  induction Ls with
  | nil => exact ⟨∅, by simp, fun k hk => by simp at hk⟩
  | cons L Ls ih =>
    obtain ⟨S, hS, hS'⟩ := ih
    refine ⟨S.map ⟨Nat.succ, Nat.succ_injective⟩ ∪ (if nfaults L = 0 then ∅ else {0}), ?_, ?_⟩
    · rw [List.flatten_cons, nfaults_append]
      refine (card_union_le _ _).trans ?_
      rw [card_map]
      split_ifs with h <;> simp only [card_empty, card_singleton] <;> omega
    · intro k hk hkS
      cases k with
      | zero =>
        by_contra h
        simp only [List.getElem_cons_zero] at h
        exact hkS (mem_union_right _ (by rw [ite_eq_right h]; exact mem_singleton_self 0))
      | succ k =>
        exact hS' k (by simpa using hk) fun h => hkS (mem_union_left _ (mem_map_of_mem _ h))

/-- `recompute` with the faulty recomputations collected in a set of at most as many indices as
there are faults. -/
theorem recompute_exists (In : Finset ι) {subs : List (Recomp ι)} {Ls : List (List (FStep ι))}
    (hLs : List.Forall₂ (fun L r => L.map Prod.fst = r.gates) Ls subs)
    (hval : ∀ r ∈ subs, r.Valid In) (hpair : subs.Pairwise fun r r' => Disjoint r.A r'.A)
    (x₀ : ι → ZMod 2) {D : ℕ}
    (hrob : ∀ r ∈ subs, ∀ y, #(In.filter fun i => y i ≠ x₀ i) ≤ D →
      ∀ o ∈ r.O, r.F y o = r.F x₀ o)
    (x : ι → ZMod 2) (hD : #(In.filter fun i => x i ≠ x₀ i) + nfaults Ls.flatten ≤ D) :
    ∃ S : Finset ℕ, #S ≤ nfaults Ls.flatten ∧
      ∀ k (hk : k < subs.length), k ∉ S → ∀ o ∈ subs[k].O, run Ls.flatten x o = subs[k].F x₀ o :=
  by
  obtain ⟨S, hS, hS'⟩ := exists_faulty_indices Ls
  have hlen := hLs.length_eq
  exact ⟨S, hS, fun k hk hkS => (recompute In hLs hval hpair x₀ hrob x hD).1 k (hlen ▸ hk) hk
    (hS' k (hlen ▸ hk) hkS)⟩

/-! ### Elementary gates and the copy-then-compute recomputation -/

/-- Preparation of a bit in the state `0`. -/
def prep (t : ι) : CGate ι where
  supp := {t}
  ctrl := ∅
  act x := Function.update x t 0
  act_of_not_mem x i hi := Function.update_of_ne (by simpa using hi) _ _
  act_of_mem_ctrl x i hi := by simp at hi
  act_congr x y _ i hi := by rw [mem_singleton.mp hi]; simp

/-- The CNOT gate with control `c` and target `t`. -/
def cnot (c t : ι) (h : c ≠ t) : CGate ι where
  supp := {c, t}
  ctrl := {c}
  act x := Function.update x t (x t + x c)
  act_of_not_mem x i hi := Function.update_of_ne (by
    simp only [mem_insert, mem_singleton, not_or] at hi; exact hi.2) _ _
  act_of_mem_ctrl x i hi := by rw [mem_singleton.mp hi]; exact Function.update_of_ne h _ _
  act_congr x y hxy i hi := by
    by_cases hit : i = t
    · subst hit
      simp [hxy i (by simp), hxy c (by simp)]
    · simp only [Function.update_of_ne hit]
      exact hxy i hi

/-- A gate that writes the value `f x` on the target bits `T`, reading the control bits `C`.
With `#C = 2` and `#T = 1` this is the Toffoli gate (in its reset form); in general it is any
classical subroutine whose result is stored in fresh bits. -/
def compute (C T : Finset ι) (hCT : Disjoint C T) (f : (ι → ZMod 2) → ι → ZMod 2)
    (hf : ∀ x y, (∀ i ∈ C, x i = y i) → ∀ i ∈ T, f x i = f y i) : CGate ι where
  supp := C ∪ T
  ctrl := C
  act x i := if i ∈ T then f x i else x i
  act_of_not_mem x i hi := ite_eq_right fun h => hi (mem_union_right _ h)
  act_of_mem_ctrl x i hi := ite_eq_right (disjoint_left.mp hCT hi)
  act_congr x y hxy i hi := by
    by_cases hiT : i ∈ T
    · simp only [hiT, ite_true]
      exact hf x y (fun j hj => hxy j (mem_union_left _ hj)) i hiT
    · simp only [hiT, ite_false]
      exact hxy i hi

section CopyCompute

variable {m : ℕ}

/-- **The copy-then-compute recomputation** (Gottesman, Section 15.3.1, p. 287: "copy one of the
control bits to an additional ancilla"). Prepare `m` scratch bits `cpy k` in `0`, copy the input
bit `src k` into `cpy k` with a CNOT, and compute `g` of the copies into the output bits `T`.
Each gate touches at most one input bit, so a fault corrupts at most one input bit. -/
def copyCompute (src cpy : Fin m → ι) (hsc : ∀ k k', src k ≠ cpy k') (T : Finset ι)
    (hT : Disjoint (univ.image cpy) T) (g : (Fin m → ZMod 2) → ι → ZMod 2) : List (CGate ι) :=
  (List.finRange m).map (fun k => prep (cpy k)) ++
    (List.finRange m).map (fun k => cnot (src k) (cpy k) (hsc k k)) ++
    [compute (univ.image cpy) T hT (fun x => g fun k => x (cpy k)) fun x y hxy i _ => by
      rw [show (fun k => x (cpy k)) = fun k => y (cpy k) from
        funext fun k => hxy _ (mem_image_of_mem _ (mem_univ k))]]

theorem ideal_map_prep (cpy : Fin m → ι) (ks : List (Fin m)) (x : ι → ZMod 2) (i : ι) :
    ideal (ks.map fun k => prep (cpy k)) x i = if ∃ k ∈ ks, cpy k = i then 0 else x i := by
  induction ks generalizing x with
  | nil => simp
  | cons k ks ih =>
    rw [List.map_cons, ideal_cons, ih]
    change (if ∃ k ∈ ks, cpy k = i then 0 else Function.update x (cpy k) 0 i) = _
    by_cases h : ∃ k ∈ ks, cpy k = i
    · rw [ite_eq_left h, ite_eq_left]
      obtain ⟨k', hk', h'⟩ := h
      exact ⟨k', List.mem_cons_of_mem _ hk', h'⟩
    · rw [ite_eq_right h]
      by_cases hki : cpy k = i
      · subst hki
        rw [Function.update_self, ite_eq_left ⟨k, List.mem_cons_self, rfl⟩]
      · rw [Function.update_of_ne (Ne.symm hki), ite_eq_right]
        rintro ⟨k', hk', h'⟩
        rcases List.mem_cons.mp hk' with rfl | hk'
        · exact hki h'
        · exact h ⟨k', hk', h'⟩

theorem ideal_map_cnot (src cpy : Fin m → ι) (hsc : ∀ k k', src k ≠ cpy k')
    (hinj : Function.Injective cpy) {ks : List (Fin m)} (hnd : ks.Nodup) (x : ι → ZMod 2)
    (h0 : ∀ k ∈ ks, x (cpy k) = 0) :
    ∀ k ∈ ks, ideal (ks.map fun k => cnot (src k) (cpy k) (hsc k k)) x (cpy k) = x (src k) := by
  induction ks generalizing x with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨hkks, hnd'⟩ := List.nodup_cons.mp hnd
    intro k' hk'
    rw [List.map_cons, ideal_cons]
    set x' := (cnot (src k) (cpy k) (hsc k k)).act x
    have hx' : x' = Function.update x (cpy k) (x (src k)) := by
      change Function.update x (cpy k) (x (cpy k) + x (src k)) = _
      rw [h0 k List.mem_cons_self, zero_add]
    rcases List.mem_cons.mp hk' with hkk | hk'
    · rw [hkk, ideal_apply_of_ctrl, hx', Function.update_self]
      intro g hg hgs
      obtain ⟨k'', hk'', rfl⟩ := List.mem_map.mp hg
      exfalso
      simp only [cnot, mem_insert, mem_singleton] at hgs
      rcases hgs with h | h
      · exact hsc k'' k h.symm
      · exact hkks ((hinj h : k = k'') ▸ hk'')
    · rw [ih hnd' x' (fun k'' hk'' => ?_) k' hk', hx',
        Function.update_of_ne (hsc k' k)]
      rw [hx', Function.update_of_ne fun h : cpy k'' = cpy k => hkks ((hinj h) ▸ hk''),
        h0 k'' (List.mem_cons_of_mem _ hk'')]

/-- The fault-free copy-then-compute recomputation leaves `g` of the input on the outputs. -/
theorem ideal_copyCompute (src cpy : Fin m → ι) (hsc : ∀ k k', src k ≠ cpy k')
    (hinj : Function.Injective cpy) (T : Finset ι) (hT : Disjoint (univ.image cpy) T)
    (g : (Fin m → ZMod 2) → ι → ZMod 2) (x : ι → ZMod 2) {o : ι} (ho : o ∈ T) :
    ideal (copyCompute src cpy hsc T hT g) x o = g (fun k => x (src k)) o := by
  rw [copyCompute, ideal_append, ideal_append, ideal_cons, ideal_nil]
  have h1 : ∀ k, ideal ((List.finRange m).map fun k => prep (cpy k)) x (cpy k) = 0 := fun k => by
    rw [ideal_map_prep, ite_eq_left ⟨k, List.mem_finRange k, rfl⟩]
  have h1' : ∀ k, ideal ((List.finRange m).map fun k => prep (cpy k)) x (src k) = x (src k) :=
    fun k => by
      rw [ideal_map_prep, ite_eq_right]
      rintro ⟨k', _, h⟩
      exact hsc k k' h.symm
  have h2 := ideal_map_cnot src cpy hsc hinj (List.nodup_finRange m) _ (fun k _ => h1 k)
  change (if o ∈ T then _ else _) = _
  rw [ite_eq_left ho]
  exact congrArg (fun v => g v o) (funext fun k => by rw [h2 k (List.mem_finRange k), h1'])

/-- In a faulty run of the preparations, a scratch bit that no faulty location touches is `0`. -/
theorem run_map_prep_apply (cpy : Fin m → ι) (hinj : Function.Injective cpy) {ks : List (Fin m)}
    (hks : ks.Nodup) {L : List (FStep ι)} (hL : L.map Prod.fst = ks.map fun k => prep (cpy k))
    (y : ι → ZMod 2) {k : Fin m} (hk : k ∈ ks) (hc : ∀ s ∈ L, s.2.isSome → cpy k ∉ s.1.supp) :
    run L y (cpy k) = 0 := by
  induction ks generalizing L y with
  | nil => simp at hk
  | cons k' ks ih =>
    obtain ⟨hk', hks⟩ := List.nodup_cons.mp hks
    rw [List.map_cons] at hL
    obtain ⟨s, L', rfl, hs, hL'⟩ := List.map_eq_cons_iff.mp hL
    rw [run_cons]
    by_cases hkk : k = k'
    · subst hkk
      have hnone : s.2 = none := by
        rcases h : s.2 with _ | v
        · rfl
        · exact absurd (by rw [hs]; exact mem_singleton_self _)
            (hc s List.mem_cons_self (by simp [h]))
      rw [run_apply_of_not_mem]
      · obtain ⟨g, o⟩ := s
        simp only at hnone hs
        subst hnone hs
        exact Function.update_self _ _ _
      · intro s' hs' hmem
        have : s'.1 ∈ ks.map fun k => prep (cpy k) := hL' ▸ List.mem_map_of_mem hs'
        obtain ⟨k'', hk'', he⟩ := List.mem_map.mp this
        rw [← he] at hmem
        exact hk' ((hinj (mem_singleton.mp hmem)) ▸ hk'')
    · exact ih hks hL' _ ((List.mem_cons.mp hk).resolve_left hkk)
        fun s' hs' => hc s' (List.mem_cons_of_mem _ hs')

/-- In a faulty run of the copies, a scratch bit whose copy and source no faulty location
touches receives the source value. -/
theorem run_map_cnot_apply (src cpy : Fin m → ι) (hsc : ∀ k k', src k ≠ cpy k')
    (hinj : Function.Injective cpy) {ks : List (Fin m)} (hks : ks.Nodup) {L : List (FStep ι)}
    (hL : L.map Prod.fst = ks.map fun k => cnot (src k) (cpy k) (hsc k k)) (y : ι → ZMod 2)
    {k : Fin m} (hk : k ∈ ks)
    (hc : ∀ s ∈ L, s.2.isSome → src k ∉ s.1.supp ∧ cpy k ∉ s.1.supp) :
    run L y (cpy k) = y (cpy k) + y (src k) := by
  induction ks generalizing L y with
  | nil => simp at hk
  | cons k' ks ih =>
    obtain ⟨hk', hks⟩ := List.nodup_cons.mp hks
    rw [List.map_cons] at hL
    obtain ⟨s, L', rfl, hs, hL'⟩ := List.map_eq_cons_iff.mp hL
    rw [run_cons]
    have hsupp : s.1.supp = {src k', cpy k'} := by rw [hs]; rfl
    by_cases hkk : k = k'
    · subst hkk
      have hnone : s.2 = none := by
        rcases h : s.2 with _ | v
        · rfl
        · exact absurd (by rw [hsupp]; simp) (hc s List.mem_cons_self (by simp [h])).2
      rw [run_apply_of_not_mem]
      · obtain ⟨g, o⟩ := s
        simp only at hnone hs
        subst hnone hs
        exact Function.update_self _ _ _
      · intro s' hs' hmem
        have : s'.1 ∈ ks.map fun k => cnot (src k) (cpy k) (hsc k k) :=
          hL' ▸ List.mem_map_of_mem hs'
        obtain ⟨k'', hk'', he⟩ := List.mem_map.mp this
        rw [← he] at hmem
        simp only [cnot, mem_insert, mem_singleton] at hmem
        rcases hmem with h | h
        · exact hsc k'' k h.symm
        · exact hk' ((hinj h) ▸ hk'')
    · have hcpy : applyStep s y (cpy k) = y (cpy k) := by
        refine applyStep_of_not_mem s y ?_
        rw [hsupp]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => hsc k' k h.symm, fun h => hkk (hinj h)⟩
      have hsrc : applyStep s y (src k) = y (src k) := by
        by_cases hm : src k ∈ s.1.supp
        · have hn : s.2 = none := by
            rcases h : s.2 with _ | v
            · rfl
            · exact absurd hm (hc s List.mem_cons_self (by simp [h])).1
          obtain ⟨g, o⟩ := s
          simp only at hn hs hm
          subst hn hs
          refine (cnot (src k') (cpy k') (hsc k' k')).act_of_mem_ctrl y _ ?_
          simp only [cnot, mem_insert, mem_singleton] at hm ⊢
          exact hm.resolve_right (hsc k k')
        · exact applyStep_of_not_mem s y hm
      rw [ih hks hL' _ ((List.mem_cons.mp hk).resolve_left hkk)
        fun s' hs' => hc s' (List.mem_cons_of_mem _ hs'), hcpy, hsrc]

/-- **What a faulty copy-then-compute recomputation computes.** If the final computation is
fault-free (no faulty location touches the outputs), the outputs are `g w` for a view `w` of the
input that is right on every input bit `k` whose source and scratch copy no faulty location
touches: a fault in the copying spoils one bit of the view. -/
theorem run_copyCompute (src cpy : Fin m → ι) (hsc : ∀ k k', src k ≠ cpy k')
    (hinj : Function.Injective cpy) (T : Finset ι) (hT : Disjoint (univ.image cpy) T)
    (g : (Fin m → ZMod 2) → ι → ZMod 2) (hT0 : T.Nonempty) {L : List (FStep ι)}
    (hL : L.map Prod.fst = copyCompute src cpy hsc T hT g)
    (hfree : ∀ s ∈ L, s.2.isSome → ∀ o ∈ T, o ∉ s.1.supp) (x : ι → ZMod 2) :
    ∃ w : Fin m → ZMod 2,
      (∀ k, (∀ s ∈ L, s.2.isSome → src k ∉ s.1.supp ∧ cpy k ∉ s.1.supp) → w k = x (src k)) ∧
      ∀ o ∈ T, run L x o = g w o := by
  rw [copyCompute] at hL
  obtain ⟨L₁₂, L₃, rfl, h₁₂, h₃⟩ := List.map_eq_append_iff.mp hL
  obtain ⟨L₁, L₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.mp h₁₂
  obtain ⟨sc, L₃', rfl, hsc', hnil⟩ := List.map_eq_cons_iff.mp h₃
  have hL₃' : L₃' = [] := by simpa using hnil
  subst hL₃'
  obtain ⟨o₀, ho₀⟩ := hT0
  have hnone : sc.2 = none := by
    rcases h : sc.2 with _ | v
    · rfl
    · exact absurd (by rw [hsc']; exact mem_union_right _ ho₀)
        (hfree sc (by simp) (by simp [h]) o₀ ho₀)
  refine ⟨fun k => run (L₁ ++ L₂) x (cpy k), fun k hk => ?_, fun o ho => ?_⟩
  · simp only [run_append]
    rw [run_map_cnot_apply src cpy hsc hinj (List.nodup_finRange m) h₂ _
      (List.mem_finRange k) fun s hs => hk s (by simp [hs]),
      run_map_prep_apply cpy hinj (List.nodup_finRange m) h₁ _ (List.mem_finRange k)
      fun s hs hsome => (hk s (by simp [hs]) hsome).2, zero_add]
    refine run_apply_of_not_mem (fun s hs hmem => ?_) x
    have : s.1 ∈ (List.finRange m).map fun k => prep (cpy k) := h₁ ▸ List.mem_map_of_mem hs
    obtain ⟨k', -, he⟩ := List.mem_map.mp this
    rw [← he] at hmem
    exact hsc k k' (mem_singleton.mp hmem)
  · rw [run_append, run_cons, run_nil]
    obtain ⟨gc, oc⟩ := sc
    simp only at hnone hsc'
    subst hnone hsc'
    change (if o ∈ T then _ else _) = _
    rw [ite_eq_left ho]

/-- The three kinds of gates of the copy-then-compute recomputation. -/
theorem supp_of_mem_copyCompute (src cpy : Fin m → ι) (hsc : ∀ k k', src k ≠ cpy k')
    (T : Finset ι) (hT : Disjoint (univ.image cpy) T) (g : (Fin m → ZMod 2) → ι → ZMod 2)
    {g' : CGate ι} (hg' : g' ∈ copyCompute src cpy hsc T hT g) :
    (∃ k, g'.supp = {cpy k}) ∨ (∃ k, g'.supp = {src k, cpy k} ∧ g'.ctrl = {src k}) ∨
      g'.supp = univ.image cpy ∪ T := by
  simp only [copyCompute, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton] at hg'
  rcases hg' with (⟨k, rfl⟩ | ⟨k, rfl⟩) | rfl
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr (Or.inl ⟨k, rfl, rfl⟩)
  · exact Or.inr (Or.inr rfl)

/-- The copy-then-compute recomputation as a `Recomp`, computing `g` of the input bits. -/
def copyComputeRecomp (src cpy : Fin m → ι) (hsc : ∀ k k', src k ≠ cpy k') (T : Finset ι)
    (hT : Disjoint (univ.image cpy) T) (g : (Fin m → ZMod 2) → ι → ZMod 2) : Recomp ι where
  gates := copyCompute src cpy hsc T hT g
  A := univ.image cpy ∪ T
  O := T
  F x := g fun k => x (src k)

/-- The copy-then-compute recomputation satisfies the conditions of `recompute` whenever its
input bits lie in `In` and its scratch and output bits do not. -/
theorem copyComputeRecomp_valid (src cpy : Fin m → ι) (hsc : ∀ k k', src k ≠ cpy k')
    (hinj : Function.Injective cpy) (T : Finset ι) (hT : Disjoint (univ.image cpy) T)
    (g : (Fin m → ZMod 2) → ι → ZMod 2) {In : Finset ι} (hsrc : ∀ k, src k ∈ In)
    (hIn : Disjoint In (univ.image cpy ∪ T)) :
    (copyComputeRecomp src cpy hsc T hT g).Valid In := by
  have hcpy : ∀ k, cpy k ∉ In := fun k h =>
    disjoint_left.mp hIn h (mem_union_left _ (mem_image_of_mem _ (mem_univ k)))
  have hgate : ∀ g' ∈ copyCompute src cpy hsc T hT g,
      (∃ k, g' = prep (cpy k)) ∨ (∃ k, g' = cnot (src k) (cpy k) (hsc k k)) ∨
        g'.supp = univ.image cpy ∪ T ∧ g'.ctrl = univ.image cpy := by
    intro g' hg'
    simp only [copyCompute, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hg'
    rcases hg' with (⟨k, rfl⟩ | ⟨k, rfl⟩) | rfl
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr (Or.inl ⟨k, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  refine ⟨fun g' hg' => ?_, subset_union_right, hIn, fun g' hg' => ?_, fun g' hg' => ?_,
    fun x o ho => ideal_copyCompute src cpy hsc hinj T hT g x ho⟩
  · rcases hgate g' hg' with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨hs, -⟩
    · intro i hi
      rw [show i = cpy k from mem_singleton.mp hi]
      exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ k)))
    · intro i hi
      simp only [cnot, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact mem_union_left _ (hsrc k)
      · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ k)))
    · rw [hs]
      exact subset_union_right
  · rcases hgate g' hg' with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨hs, -⟩
    · simp [prep, hcpy k]
    · refine (card_le_card fun i hi => ?_).trans (card_singleton (src k)).le
      simp only [cnot, mem_inter, mem_insert, mem_singleton] at hi ⊢
      rcases hi with ⟨rfl | rfl, hi⟩
      · rfl
      · exact absurd hi (hcpy k)
    · rw [hs, disjoint_iff_inter_eq_empty.mp hIn.symm]
      simp
  · rcases hgate g' hg' with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨hs, hc⟩
    · simp [prep, hcpy k]
    · intro i hi
      simp only [cnot, mem_inter, mem_insert, mem_singleton] at hi ⊢
      rcases hi with ⟨rfl | rfl, hi⟩
      · rfl
      · exact absurd hi (hcpy _)
    · rw [hs, disjoint_iff_inter_eq_empty.mp hIn.symm]
      exact empty_subset _

end CopyCompute

/-! ### Majority -/

/-- The majority of `n` bits: `1` if more than half of them are `1`. -/
def maj {n : ℕ} (v : Fin n → ZMod 2) : ZMod 2 :=
  if n < 2 * #(univ.filter fun k => v k = 1) then 1 else 0

/-- **Majority recovers a bit with fewer than half of its copies wrong.** -/
theorem maj_eq {n : ℕ} {v : Fin n → ZMod 2} {b : ZMod 2}
    (h : 2 * #(univ.filter fun k => v k ≠ b) < n) : maj v = b := by
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun k => v k = 1)
  rw [card_univ, Fintype.card_fin] at hcard
  have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  unfold maj
  rcases hz b with rfl | rfl
  · have he : (univ.filter fun k => v k ≠ 0) = univ.filter fun k => v k = 1 :=
      filter_congr fun k _ => by rcases hz (v k) with h | h <;> simp [h]
    rw [he] at h
    rw [ite_eq_right (by omega)]
  · simp only [ne_eq] at h
    rw [ite_eq_left (by omega)]

omit [DecidableEq ι] in
/-- **Faulty locations of gates that each touch one part.** If every gate of a run touches at
most one of the parts `j : κ` (in the sense of `T j`), the parts touched by faulty locations are
at most as many as the faults. -/
theorem exists_touched_le {κ : Type*} (T : κ → CGate ι → Prop)
    {L : List (FStep ι)} (hT : ∀ s ∈ L, ∀ j j', T j s.1 → T j' s.1 → j = j') :
    ∃ S : Finset κ, #S ≤ nfaults L ∧ ∀ j ∉ S, ∀ s ∈ L, s.2.isSome → ¬ T j s.1 := by
  classical
  induction L with
  | nil => exact ⟨∅, by simp, fun _ _ s hs => by simp at hs⟩
  | cons s L ih =>
    obtain ⟨S, hS, hS'⟩ := ih fun s' hs' => hT s' (List.mem_cons_of_mem _ hs')
    by_cases hs : s.2.isSome ∧ ∃ j, T j s.1
    · obtain ⟨hsome, j, hj⟩ := hs
      refine ⟨insert j S, ?_, fun j' hj' s' hs' hsome' hT' => ?_⟩
      · rw [nfaults_cons, ite_eq_left hsome]
        exact (card_insert_le _ _).trans (by omega)
      · rcases List.mem_cons.mp hs' with rfl | hs'
        · exact hj' (mem_insert.mpr (Or.inl (hT _ List.mem_cons_self j' j hT' hj)))
        · exact hS' j' (fun h => hj' (mem_insert_of_mem h)) s' hs' hsome' hT'
    · refine ⟨S, ?_, fun j' hj' s' hs' hsome' hT' => ?_⟩
      · rw [nfaults_cons]
        omega
      · rcases List.mem_cons.mp hs' with rfl | hs'
        · exact hs ⟨hsome', j', hT'⟩
        · exact hS' j' hj' s' hs' hsome' hT'

omit [DecidableEq ι] in
/-- A faulty run of a circuit made of pieces splits into faulty runs of the pieces. -/
theorem exists_forall₂_of_map_eq_flatMap {α : Type*} (G : α → List (CGate ι)) :
    ∀ (ks : List α) (L : List (FStep ι)), L.map Prod.fst = ks.flatMap G →
      ∃ Ls : List (List (FStep ι)),
        List.Forall₂ (fun L k => L.map Prod.fst = G k) Ls ks ∧ L = Ls.flatten
  | [], L, h => ⟨[], List.Forall₂.nil, by simpa using h⟩
  | k :: ks, L, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨L₁, L₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.mp h
    obtain ⟨Ls, hLs, rfl⟩ := exists_forall₂_of_map_eq_flatMap G ks L₂ h₂
    exact ⟨L₁ :: Ls, List.Forall₂.cons h₁ hLs, rfl⟩

/-! ### The repetition code: transversal gates and majority error correction -/

/-- The register of the `n`-fold repetition code of the logical bits `B`, with the scratch bits
of majority error correction: the copy `j` of the logical bit `b`, the scratch copy `k` of block
`b` used by the `j`-th recomputation of the majority, and the output of that recomputation. -/
inductive Reg (B : Type*) (n : ℕ) where
  | data (b : B) (j : Fin n)
  | scr (b : B) (j k : Fin n)
  | out (b : B) (j : Fin n)
  deriving DecidableEq

section Repetition

variable {B : Type*} [DecidableEq B] {n : ℕ}

/-- The logical bit a register bit belongs to. -/
def Reg.block : Reg B n → B
  | .data b _ => b
  | .scr b _ _ => b
  | .out b _ => b

/-- The `j`-th copy of the logical register. -/
def copyOf (z : Reg B n → ZMod 2) (j : Fin n) : B → ZMod 2 := fun b => z (.data b j)

/-- The encoding of a logical state in the repetition code (scratch bits `0`). -/
def enc (x : B → ZMod 2) : Reg B n → ZMod 2
  | .data b _ => x b
  | _ => 0

/-- Majority decoding of every logical bit. -/
def decode (z : Reg B n → ZMod 2) (b : B) : ZMod 2 := maj fun j => z (.data b j)

omit [DecidableEq B] in
theorem copyOf_enc (x : B → ZMod 2) (j : Fin n) : copyOf (enc x) j = x := rfl

/-- The copy `j` of a logical gate `g`: the same gate on the bits of copy `j`. -/
def atCopy (g : CGate B) (j : Fin n) : CGate (Reg B n) where
  supp := g.supp.image fun b => Reg.data b j
  ctrl := g.ctrl.image fun b => Reg.data b j
  act z i := match i with
    | .data b j' => if j' = j then g.act (copyOf z j) b else z (.data b j')
    | .scr b j' k => z (.scr b j' k)
    | .out b j' => z (.out b j')
  act_of_not_mem z i hi := by
    cases i with
    | data b j' =>
      dsimp only
      split_ifs with h
      · subst h
        exact g.act_of_not_mem _ b fun hb => hi (mem_image_of_mem _ hb)
      · rfl
    | scr => rfl
    | out => rfl
  act_of_mem_ctrl z i hi := by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
    dsimp only
    rw [ite_eq_left rfl]
    exact g.act_of_mem_ctrl _ b hb
  act_congr z w h i hi := by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
    dsimp only
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact g.act_congr _ _ (fun b' hb' => h _ (mem_image_of_mem _ hb')) b hb

theorem copyOf_atCopy_act (g : CGate B) (k j : Fin n) (z : Reg B n → ZMod 2) :
    copyOf ((atCopy g k).act z) j = if j = k then g.act (copyOf z j) else copyOf z j := by
  funext b
  by_cases h : j = k
  · subst h
    simp [copyOf, atCopy]
  · simp [copyOf, atCopy, h]

theorem mem_supp_atCopy {g : CGate B} {k : Fin n} {i : Reg B n} (hi : i ∈ (atCopy g k).supp) :
    ∃ b, i = .data b k := by
  obtain ⟨b, -, rfl⟩ := mem_image.mp hi
  exact ⟨b, rfl⟩

/-- The transversal implementation of a logical circuit: every gate is applied to each copy. -/
def trans (c : List (CGate B)) : List (CGate (Reg B n)) :=
  c.flatMap fun g => (List.finRange n).map (atCopy g)

theorem copyOf_ideal_map_atCopy (g : CGate B) {ks : List (Fin n)} (hks : ks.Nodup)
    (z : Reg B n → ZMod 2) (j : Fin n) :
    copyOf (ideal (ks.map (atCopy g)) z) j = if j ∈ ks then g.act (copyOf z j) else copyOf z j := by
  induction ks generalizing z with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨hk, hks⟩ := List.nodup_cons.mp hks
    rw [List.map_cons, ideal_cons, ih hks, copyOf_atCopy_act]
    by_cases hjk : j = k
    · subst hjk
      simp [hk]
    · simp [hjk]

/-- **Transversal gates implement the logical circuit on the code** (Gottesman, Section 15.3.1,
p. 287: all classical gates can be performed transversally on the repetition code). -/
theorem ideal_trans_enc (c : List (CGate B)) (x : B → ZMod 2) :
    ideal (trans (n := n) c) (enc x) = enc (ideal c x) := by
  induction c generalizing x with
  | nil => rfl
  | cons g c ih =>
    rw [trans, List.flatMap_cons, ideal_append, ideal_cons, ← ih]
    congr 1
    funext i
    cases i with
    | data b j =>
      have := congrFun (copyOf_ideal_map_atCopy g (List.nodup_finRange n) (enc x) j) b
      rw [ite_eq_left (List.mem_finRange j), copyOf_enc] at this
      exact this
    | scr b j k =>
      refine ideal_apply_of_ctrl (fun g' hg' hi => ?_) _
      obtain ⟨k', -, rfl⟩ := List.mem_map.mp hg'
      obtain ⟨b', h⟩ := mem_supp_atCopy hi
      exact absurd h (by simp)
    | out b j =>
      refine ideal_apply_of_ctrl (fun g' hg' hi => ?_) _
      obtain ⟨k', -, rfl⟩ := List.mem_map.mp hg'
      obtain ⟨b', h⟩ := mem_supp_atCopy hi
      exact absurd h (by simp)

/-- **A transversal segment.** Run a faulty transversal implementation of a logical circuit `c`
on a state whose copies outside `Bad` hold the logical state `x`. Then the copies outside `Bad`
and outside a set of at most as many copies as there are faults hold `c` applied to `x`: a fault
in a transversal gate spoils one copy only. -/
theorem segment (c : List (CGate B)) {L : List (FStep (Reg B n))}
    (hL : L.map Prod.fst = trans c) (x : B → ZMod 2) (z : Reg B n → ZMod 2)
    (Bad : Finset (Fin n)) (hz : ∀ j ∉ Bad, ∀ b, z (.data b j) = x b) :
    ∃ S : Finset (Fin n), #S ≤ nfaults L ∧
      ∀ j ∉ Bad ∪ S, ∀ b, run L z (.data b j) = ideal c x b := by
  have hgates : ∀ s ∈ L, ∃ g, ∃ k : Fin n, s.1 = atCopy g k := by
    intro s hs
    have : s.1 ∈ trans (n := n) c := hL ▸ List.mem_map_of_mem hs
    obtain ⟨g, -, hg⟩ := List.mem_flatMap.mp this
    obtain ⟨k, -, hk⟩ := List.mem_map.mp hg
    exact ⟨g, k, hk.symm⟩
  obtain ⟨S, hS, hS'⟩ := exists_touched_le (fun j (g : CGate (Reg B n)) => ∃ b, .data b j ∈ g.supp)
    (L := L) (by
      rintro s hs j j' ⟨b, hb⟩ ⟨b', hb'⟩
      obtain ⟨g, k, hgk⟩ := hgates s hs
      rw [hgk] at hb hb'
      obtain ⟨_, h⟩ := mem_supp_atCopy hb
      obtain ⟨_, h'⟩ := mem_supp_atCopy hb'
      simp only [Reg.data.injEq] at h h'
      rw [h.2, h'.2])
  refine ⟨S, hS, fun j hj b => ?_⟩
  have hjB : j ∉ Bad := fun h => hj (mem_union_left _ h)
  have hjS : j ∉ S := fun h => hj (mem_union_right _ h)
  have key := run_agree (fun i => ∃ b, i = Reg.data b j) (l := L) (x := z) (y := enc x)
    (fun s hs => by
      obtain ⟨g, k, hgk⟩ := hgates s hs
      rw [hgk]
      by_cases hkj : k = j
      · subst hkj
        exact Or.inl fun i hi => mem_supp_atCopy hi
      · refine Or.inr fun i hi ⟨b', hb'⟩ => hkj ?_
        obtain ⟨b'', h⟩ := mem_supp_atCopy hi
        rw [hb'] at h
        exact ((Reg.data.injEq _ _ _ _).mp h).2.symm)
    (fun s hs hsome i hi ⟨b', hb'⟩ => hS' j hjS s hs hsome ⟨b', hb' ▸ hi⟩)
    (fun i ⟨b', hb'⟩ => by rw [hb']; exact hz j hjB b')
    (.data b j) ⟨b, rfl⟩
  rw [key, hL, ideal_trans_enc]
  rfl

/-! #### Majority error correction of one block -/

/-- The `j`-th recomputation of the majority of block `b`: copy the `n` bits of the block into
scratch bits and compute their majority into the output bit `out b j`. -/
def recomp (b : B) (j : Fin n) : Recomp (Reg B n) :=
  copyComputeRecomp (fun k => .data b k) (fun k => .scr b j k) (fun _ _ h => by cases h)
    {.out b j} (by simp) (fun v _ => maj v)

/-- Replace the copy `j` of block `b` by the output of its recomputation. -/
def move (b : B) (j : Fin n) : CGate (Reg B n) :=
  compute {.out b j} {.data b j} (by simp) (fun z _ => z (.out b j))
    (fun _ _ h _ _ => h _ (mem_singleton_self _))

/-- Majority error correction of block `b`: recompute the majority `n` times, then replace the
copies by the recomputed values (Gottesman, Section 15.3.1, p. 287). -/
def ecBlock (b : B) : List (CGate (Reg B n)) :=
  (List.finRange n).flatMap (fun j => (recomp b j).gates) ++ (List.finRange n).map (move b)

/-- The bits of block `b`. -/
def blockBits (b : B) : Finset (Reg B n) := univ.image fun k => .data b k

theorem recomp_valid (b : B) (j : Fin n) : (recomp b j).Valid (blockBits b) :=
  copyComputeRecomp_valid _ _ _ (fun _ _ h => by cases h; rfl) _ _ _
    (fun k => mem_image_of_mem _ (mem_univ k)) (by
      rw [disjoint_left]
      intro i hi hi'
      obtain ⟨k, -, rfl⟩ := mem_image.mp hi
      simp at hi')

theorem recomp_disjoint (b : B) {j j' : Fin n} (h : j ≠ j') :
    Disjoint (recomp b j).A (recomp b j').A := by
  rw [disjoint_left]
  intro i hi hi'
  simp only [recomp, copyComputeRecomp, mem_union, mem_image, mem_univ, true_and,
    mem_singleton] at hi hi'
  rcases hi with ⟨k, rfl⟩ | rfl <;> rcases hi' with ⟨k', h'⟩ | h' <;> simp_all

theorem card_filter_blockBits (b : B) (y : Reg B n → ZMod 2) (v : ZMod 2) :
    #((blockBits b).filter fun i => y i ≠ v) = #(univ.filter fun k => y (.data b k) ≠ v) := by
  rw [blockBits, filter_image, card_image_of_injective]
  intro k k' h
  exact ((Reg.data.injEq _ _ _ _).mp h).2

theorem supp_ecBlock {b : B} {g : CGate (Reg B n)} (hg : g ∈ ecBlock b) {i : Reg B n}
    (hi : i ∈ g.supp) : i.block = b := by
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨j, -, hgj⟩ := List.mem_flatMap.mp hg
    rcases mem_union.mp ((recomp_valid b j).supp_subset g hgj hi) with h | h
    · obtain ⟨k, -, rfl⟩ := mem_image.mp h
      rfl
    · simp only [recomp, copyComputeRecomp, mem_union, mem_image, mem_univ, true_and,
        mem_singleton] at h
      rcases h with ⟨k, rfl⟩ | rfl <;> rfl
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    simp only [move, compute, mem_union, mem_singleton] at hi
    rcases hi with rfl | rfl <;> rfl

/-- The moves put the recomputed values into the copies whose move is fault-free. -/
theorem run_moves (b : B) {ks : List (Fin n)} (hks : ks.Nodup) {L : List (FStep (Reg B n))}
    (hL : L.map Prod.fst = ks.map (move b)) (z : Reg B n → ZMod 2) {j : Fin n} (hj : j ∈ ks)
    (hf : ∀ s ∈ L, s.2.isSome → Reg.data b j ∉ s.1.supp) :
    run L z (.data b j) = z (.out b j) := by
  induction ks generalizing L z with
  | nil => simp at hj
  | cons k ks ih =>
    obtain ⟨hk, hks⟩ := List.nodup_cons.mp hks
    rw [List.map_cons] at hL
    obtain ⟨s, L', rfl, hs, hL'⟩ := List.map_eq_cons_iff.mp hL
    rw [run_cons]
    have hsupp : s.1.supp = {Reg.out b k, Reg.data b k} := by rw [hs]; rfl
    rcases List.mem_cons.mp hj with rfl | hj'
    · have hnone : s.2 = none := by
        rcases h : s.2 with _ | v
        · rfl
        · exact absurd (by rw [hsupp]; simp) (hf s List.mem_cons_self (by simp [h]))
      have hstep : applyStep s z (.data b j) = z (.out b j) := by
        obtain ⟨g, o⟩ := s
        simp only at hnone hs
        subst hnone hs
        change (if Reg.data b j ∈ ({Reg.data b j} : Finset (Reg B n)) then _ else _) = _
        rw [ite_eq_left (mem_singleton_self _)]
      rw [run_apply_of_not_mem, hstep]
      intro s' hs' hmem
      have : s'.1 ∈ ks.map (move b) := hL' ▸ List.mem_map_of_mem hs'
      obtain ⟨k', hk', hk'e⟩ := List.mem_map.mp this
      rw [← hk'e] at hmem
      simp only [move, compute, mem_union, mem_singleton, Reg.data.injEq, true_and,
        reduceCtorEq, false_or] at hmem
      exact hk (hmem ▸ hk')
    · rw [ih hks hL' _ hj' fun s' hs' => hf s' (List.mem_cons_of_mem _ hs')]
      refine applyStep_of_not_mem s z ?_
      rw [hsupp]
      simp only [mem_insert, mem_singleton, Reg.out.injEq, true_and, reduceCtorEq, or_false]
      rintro rfl
      exact hk hj'

/-- **Majority error correction of one block** (Gottesman, Section 15.3.1, p. 287). Suppose
block `b` has at most `e` copies differing from `v`, and the faulty run of its error correction
has `f` faults with `2 (e + f) < n`. Then all copies of block `b` hold `v` afterwards except at
most `f` of them; the other blocks are untouched. A fault in a recomputation or a move spoils
one copy, and a fault corrupting an input bit is absorbed by the majority of the later
recomputations. -/
theorem ecBlock_run (b : B) {L : List (FStep (Reg B n))} (hL : L.map Prod.fst = ecBlock b)
    (v : ZMod 2) (z : Reg B n → ZMod 2)
    (hz : 2 * (#(univ.filter fun j => z (.data b j) ≠ v) + nfaults L) < n) :
    ∃ S : Finset (Fin n), #S ≤ nfaults L ∧ (∀ j ∉ S, run L z (.data b j) = v) ∧
      ∀ b', b' ≠ b → ∀ j, run L z (.data b' j) = z (.data b' j) := by
  classical
  obtain ⟨L₁, L₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.mp hL
  obtain ⟨Ls, hLs, rfl⟩ := exists_forall₂_of_map_eq_flatMap (fun j => (recomp (n := n) b j).gates)
    (List.finRange n) L₁ h₁
  have hLs' : List.Forall₂ (fun L r => L.map Prod.fst = r.gates) Ls
      ((List.finRange n).map (recomp b)) := List.forall₂_map_right_iff.mpr hLs
  rw [nfaults_append] at hz
  have hn : 0 < n := by omega
  have hmaj : maj (fun _ : Fin n => v) = v := maj_eq (by simpa using hn)
  obtain ⟨S₁, hS₁, hS₁'⟩ := recompute_exists (blockBits b) hLs'
    (fun r hr => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
      exact recomp_valid b j)
    (List.pairwise_map.mpr (List.Pairwise.imp (fun h => recomp_disjoint b h)
      (List.nodup_finRange n)))
    (fun _ => v) (D := #(univ.filter fun j => z (.data b j) ≠ v) + nfaults Ls.flatten)
    (fun r hr y hy o _ => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
      change maj (fun k => y (.data b k)) = maj (fun _ => v)
      rw [hmaj]
      refine maj_eq ?_
      have := card_filter_blockBits b y v
      omega)
    z (by rw [card_filter_blockBits])
  obtain ⟨S₂, hS₂, hS₂'⟩ := exists_touched_le (fun j (g : CGate (Reg B n)) => .data b j ∈ g.supp)
    (L := L₂) (by
      intro s hs j j' hj hj'
      have : s.1 ∈ (List.finRange n).map (move b) := h₂ ▸ List.mem_map_of_mem hs
      obtain ⟨k, -, hk⟩ := List.mem_map.mp this
      rw [← hk] at hj hj'
      simp only [move, compute, mem_union, mem_singleton, Reg.data.injEq, true_and,
        reduceCtorEq, false_or] at hj hj'
      rw [hj, hj'])
  refine ⟨univ.filter (fun j : Fin n => j.val ∈ S₁) ∪ S₂, ?_, fun j hj => ?_, fun b' hb' j => ?_⟩
  · rw [nfaults_append]
    refine (card_union_le _ _).trans (add_le_add ?_ hS₂)
    refine (card_le_card_of_injOn Fin.val (fun j hj => (mem_filter.mp hj).2)
      Fin.val_injective.injOn).trans hS₁
  · rw [run_append, run_moves b (List.nodup_finRange n) h₂ _ (List.mem_finRange j)
      fun s hs hsome hmem => hS₂' j (fun h => hj (mem_union_right _ h)) s hs hsome hmem]
    have hlt : j.val < ((List.finRange n).map (recomp (n := n) b)).length := by simp
    have hget : ((List.finRange n).map (recomp (n := n) b))[j.val] = recomp b j := by simp
    have := hS₁' j.val hlt (fun h => hj (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
      (.out b j) (by rw [hget]; exact mem_singleton_self _)
    rw [this, hget]
    exact hmaj
  · refine run_apply_of_not_mem (fun s hs hmem => hb' ?_) z
    have hg : s.1 ∈ ecBlock (n := n) b := hL ▸ List.mem_map_of_mem hs
    exact supp_ecBlock hg hmem

/-! #### Error correction of all blocks, and the whole computation -/

/-- One round of error correction of every block, block after block. -/
theorem ec_run_aux (v : B → ZMod 2) : ∀ (bs : List B), bs.Nodup →
    ∀ (L : List (FStep (Reg B n))), L.map Prod.fst = bs.flatMap ecBlock →
    ∀ z : Reg B n → ZMod 2,
    (∀ b ∈ bs, 2 * (#(univ.filter fun j => z (.data b j) ≠ v b) + nfaults L) < n) →
    ∃ S : Finset (Fin n), #S ≤ nfaults L ∧ (∀ b ∈ bs, ∀ j ∉ S, run L z (.data b j) = v b) ∧
      ∀ b ∉ bs, ∀ j, run L z (.data b j) = z (.data b j)
  | [], _, L, hL, z, _ => by
    have : L = [] := by simpa using hL
    subst this
    exact ⟨∅, by simp, by simp, fun _ _ _ => rfl⟩
  | b :: bs, hnd, L, hL, z, hz => by
    obtain ⟨hb, hnd⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons] at hL
    obtain ⟨L₁, L₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.mp hL
    simp only [nfaults_append] at hz
    obtain ⟨S₁, hS₁, hgood, hother⟩ := ecBlock_run b h₁ (v b) z
      (by have := hz b List.mem_cons_self; omega)
    obtain ⟨S₂, hS₂, hgood₂, hother₂⟩ := ec_run_aux v bs hnd L₂ h₂ (run L₁ z) (fun b' hb' => by
      have hne : b' ≠ b := fun h => hb (h ▸ hb')
      have := hz b' (List.mem_cons_of_mem _ hb')
      simp only [hother b' hne]
      omega)
    refine ⟨S₁ ∪ S₂, ?_, ?_, ?_⟩
    · rw [nfaults_append]
      exact (card_union_le _ _).trans (add_le_add hS₁ hS₂)
    · intro b' hb' j hj
      rw [run_append]
      rcases List.mem_cons.mp hb' with rfl | hb'
      · rw [hother₂ b' hb, hgood j fun h => hj (mem_union_left _ h)]
      · exact hgood₂ b' hb' j fun h => hj (mem_union_right _ h)
    · intro b' hb' j
      rw [run_append, hother₂ b' fun h => hb' (List.mem_cons_of_mem _ h),
        hother b' (fun h => hb' (h ▸ List.mem_cons_self)) j]

/-- Majority error correction of every logical bit (Gottesman, Section 15.3.1, p. 287). -/
noncomputable def ec [Fintype B] : List (CGate (Reg B n)) :=
  (univ : Finset B).toList.flatMap ecBlock

/-- **Error correction of the whole register.** If every block has at most `e` copies differing
from `v` and the faulty run of the error correction has `f` faults with `2 (e + f) < n`, then
afterwards all copies of all blocks hold `v` except for a set of at most `f` copies. -/
theorem ec_run [Fintype B] {L : List (FStep (Reg B n))} (hL : L.map Prod.fst = ec) (v : B → ZMod 2)
    (z : Reg B n → ZMod 2)
    (hz : ∀ b, 2 * (#(univ.filter fun j => z (.data b j) ≠ v b) + nfaults L) < n) :
    ∃ S : Finset (Fin n), #S ≤ nfaults L ∧ ∀ b, ∀ j ∉ S, run L z (.data b j) = v b := by
  obtain ⟨S, hS, hS', -⟩ := ec_run_aux v _ (nodup_toList univ) L hL z fun b _ => hz b
  exact ⟨S, hS, fun b => hS' b (mem_toList.mpr (mem_univ b))⟩

/-- The fault counts of a computation in rounds, round `r` being a transversal segment followed
by error correction: with `a` the number of copies spoiled before the first round, every window
(the error correction before a segment, the segment, and the error correction after it) has
fewer than `n / 2` faults. For `n = 2 t + 1` this says that every window has at most `t`
faults. -/
def WindowsOK (n : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | a, [] => 2 * a < n
  | a, f :: fs => 2 * (a + f.1 + f.2) < n ∧ WindowsOK n f.2 fs

theorem WindowsOK.mono {n a a' : ℕ} (h : a' ≤ a) : ∀ {fs : List (ℕ × ℕ)},
    WindowsOK n a fs → WindowsOK n a' fs
  | [], hw => by
    simp only [WindowsOK] at hw ⊢
    omega
  | _ :: _, hw => ⟨by have := hw.1; omega, hw.2⟩

/-- **Classical fault tolerance with the repetition code** (Gottesman, Section 15.3.1, p. 287:
"Perform three (or more) copies of the computation and periodically compare the current states
of the copies, taking the majority for any bit where they disagree"). A classical computation
`segs.flatten` runs on the `n`-fold repetition code in rounds: round `r` is the transversal
implementation of the segment `segs[r]` followed by majority error correction of every bit.
Let the copies outside `Bad` hold the logical input `x`. If in every window of the faulty run
(the error correction of the previous round, the segment, and the error correction of the
round) there are fewer than `n / 2` faults, then majority decoding of the final state is the
output of the ideal computation, whatever the faulty gates do. -/
theorem ft_run [Fintype B] (segs : List (List (CGate B)))
    {rounds : List (List (FStep (Reg B n)) × List (FStep (Reg B n)))}
    (hr : List.Forall₂ (fun p c => p.1.map Prod.fst = trans c ∧ p.2.map Prod.fst = ec)
      rounds segs)
    (x : B → ZMod 2) (z : Reg B n → ZMod 2) (Bad : Finset (Fin n))
    (hz : ∀ j ∉ Bad, ∀ b, z (.data b j) = x b)
    (hok : WindowsOK n #Bad (rounds.map fun p => (nfaults p.1, nfaults p.2))) :
    decode (run (rounds.flatMap fun p => p.1 ++ p.2) z) = ideal segs.flatten x := by
  induction hr generalizing x z Bad with
  | nil =>
    funext b
    simp only [WindowsOK, List.map_nil] at hok
    refine maj_eq ((Nat.mul_le_mul_left 2 (card_le_card fun j hj => ?_)).trans_lt hok)
    by_contra hjB
    exact (mem_filter.mp hj).2 (hz j hjB b)
  | @cons p c rounds segs hpc hrest ih =>
    simp only [List.map_cons, WindowsOK] at hok
    obtain ⟨hok1, hok2⟩ := hok
    obtain ⟨S, hS, hS'⟩ := segment c hpc.1 x z Bad hz
    obtain ⟨S₂, hS₂, hS₂'⟩ := ec_run hpc.2 (ideal c x) (run p.1 z) (fun b => by
      have : #(univ.filter fun j => run p.1 z (.data b j) ≠ ideal c x b) ≤ #Bad + nfaults p.1 :=
        (card_le_card fun j hj => by
          by_contra hj'
          exact (mem_filter.mp hj).2 (hS' j hj' b)).trans
          ((card_union_le _ _).trans (by omega))
      omega)
    rw [List.flatMap_cons, run_append, run_append, List.flatten_cons, ideal_append]
    exact ih (ideal c x) _ S₂ (fun j hj b => hS₂' b j hj) (WindowsOK.mono hS₂ hok2)

/-- **Classical fault tolerance from a perfect encoding.** With the input perfectly encoded, the
computation in rounds decodes to the ideal output when every window has fewer than `n / 2`
faults (`WindowsOK n 0`). -/
theorem decode_run_enc [Fintype B] (segs : List (List (CGate B)))
    {rounds : List (List (FStep (Reg B n)) × List (FStep (Reg B n)))}
    (hr : List.Forall₂ (fun p c => p.1.map Prod.fst = trans c ∧ p.2.map Prod.fst = ec)
      rounds segs)
    (x : B → ZMod 2) (hok : WindowsOK n 0 (rounds.map fun p => (nfaults p.1, nfaults p.2))) :
    decode (run (rounds.flatMap fun p => p.1 ++ p.2) (enc x)) = ideal segs.flatten x :=
  ft_run segs hr x (enc x) ∅ (fun _ _ _ => rfl) (by simpa using hok)

/-! #### The Toffoli-control caution -/

/-- The Toffoli gate with controls `c₁`, `c₂` and target `t`. -/
def toffoli {ι : Type*} [DecidableEq ι] (c₁ c₂ t : ι) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) : CGate ι where
  supp := {c₁, c₂, t}
  ctrl := {c₁, c₂}
  act x := Function.update x t (x t + x c₁ * x c₂)
  act_of_not_mem x i hi := Function.update_of_ne (by
    simp only [mem_insert, mem_singleton, not_or] at hi; exact hi.2.2) _ _
  act_of_mem_ctrl x i hi := by
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Function.update_of_ne h₁ _ _
    · exact Function.update_of_ne h₂ _ _
  act_congr x y hxy i hi := by
    have e₁ := hxy c₁ (by simp)
    have e₂ := hxy c₂ (by simp)
    have e₃ := hxy t (by simp)
    by_cases hit : i = t
    · subst hit
      simp [e₁, e₂, e₃]
    · simp only [Function.update_of_ne hit]
      exact hxy i hi

/-- **The Toffoli-control caution, negative part** (Gottesman, Section 15.3.1, p. 287: "a fault
in the gate itself could produce errors in both control bits"). For the 3-bit repetition code of
one logical bit `0`, a single faulty Toffoli gate whose two controls are two copies of the same
block makes the majority wrong. -/
theorem toffoli_same_block_fails :
    decode (run [(toffoli (Reg.data () (0 : Fin 3)) (.data () 1) (.out () 0) (by simp) (by simp),
      some fun _ => 1)] (enc fun _ => 0)) () = 1 := by
  decide

/-- **The Toffoli-control caution, positive part** (Gottesman, Section 15.3.1, p. 287: "make sure
that either the two control bits are in separate blocks of a repetition code or copy one of the
control bits to an additional ancilla"). If every gate of a run touches at most one bit of block
`b`, and only reads it, then block `b` gains at most one wrong copy per fault, and its majority
stays right as long as twice the number of wrong copies and faults is below `n`. -/
theorem decode_run_of_separated {L : List (FStep (Reg B n))} (b : B)
    (hsep : ∀ s ∈ L, #(s.1.supp ∩ blockBits b) ≤ 1)
    (hctrl : ∀ s ∈ L, s.1.supp ∩ blockBits b ⊆ s.1.ctrl) (z : Reg B n → ZMod 2) (v : ZMod 2)
    (h : 2 * (#(univ.filter fun j => z (.data b j) ≠ v) + nfaults L) < n) :
    decode (run L z) b = v := by
  have := card_filter_run_ne_le (blockBits b) hsep hctrl (fun _ => v) z
  rw [card_filter_blockBits, card_filter_blockBits] at this
  exact maj_eq (by omega)

end Repetition

/-! ### Figure 15.4: the consensus syndrome recomputed into a repetition code -/

/-- The register of Figure 15.4: the `m` bits that would have been measurement outcomes, the
scratch copies of them used by the `j`-th recomputation, and the `j`-th copy of the `r`-bit
consensus syndrome. -/
inductive SynReg (m s r : ℕ) where
  | meas (k : Fin m)
  | scr (j : Fin s) (k : Fin m)
  | syn (j : Fin s) (q : Fin r)
  deriving DecidableEq

section Consensus

variable {m s r : ℕ}

/-- The value the `j`-th recomputation writes: `f j v` on the syndrome register `syn j`. -/
def synOut (f : Fin s → (Fin m → ZMod 2) → Fin r → ZMod 2) (j : Fin s) (v : Fin m → ZMod 2) :
    SynReg m s r → ZMod 2
  | .syn _ q => f j v q
  | _ => 0

/-- The `j`-th computation of the function `f j` of the outcome bits (the consensus syndrome of
Figure 15.4, or the decoder `g_j` of Figure 15.5), as a copy-then-compute recomputation (the
scratch bits of the figures are the copies of the outcome bits). -/
def synRecomp (f : Fin s → (Fin m → ZMod 2) → Fin r → ZMod 2) (j : Fin s) :
    Recomp (SynReg m s r) :=
  copyComputeRecomp SynReg.meas (SynReg.scr j) (fun _ _ h => by cases h)
    (univ.image (SynReg.syn j)) (by
      rw [disjoint_left]
      intro i hi hi'
      obtain ⟨k, -, rfl⟩ := mem_image.mp hi
      simp at hi')
    (synOut f j)

/-- The circuit of Figure 15.4: the consensus syndrome computed `s` times, each time from the
outcome bits, into `s` separate registers. -/
def consensusCircuit (f : (Fin m → ZMod 2) → Fin r → ZMod 2) : List (CGate (SynReg m s r)) :=
  (List.finRange s).flatMap fun j => (synRecomp (fun _ => f) j).gates

/-- **Figure 15.4: the consensus syndrome in a repetition code** (Gottesman, Section 15.3.1,
pp. 287–288). The consensus syndrome `f` of the outcome bits is computed `s` times. Suppose the
outcome bits differ from the ideal outcomes `o` in `e` places, the faulty run has `N` faults, and
`f` does not change when at most `D ≥ e + N` outcome bits change (for Shor error correction this
is its own fault tolerance: a corrupted outcome bit is a fault of the measurement). Then all `s`
copies of the syndrome equal `f o`, except for at most `N` of them: "a single fault in one
calculation of the consensus syndrome can result in a wrong value, but to get many wrong values
requires either faults in many of the syndrome calculations or multiple faults in the stored
measurement outcome bits". -/
theorem consensus_run (f : (Fin m → ZMod 2) → Fin r → ZMod 2) {L : List (FStep (SynReg m s r))}
    (hL : L.map Prod.fst = consensusCircuit f) (o : Fin m → ZMod 2) {D : ℕ}
    (hrob : ∀ o' : Fin m → ZMod 2, #(univ.filter fun k => o' k ≠ o k) ≤ D → f o' = f o)
    (z : SynReg m s r → ZMod 2)
    (hD : #(univ.filter fun k => z (.meas k) ≠ o k) + nfaults L ≤ D) :
    ∃ S : Finset (Fin s), #S ≤ nfaults L ∧ ∀ j ∉ S, ∀ q, run L z (.syn j q) = f o q := by
  classical
  obtain ⟨Ls, hLs, rfl⟩ := exists_forall₂_of_map_eq_flatMap
    (fun j => (synRecomp (s := s) (fun _ => f) j).gates) (List.finRange s) L hL
  have hLs' : List.Forall₂ (fun L r => L.map Prod.fst = r.gates) Ls
      ((List.finRange s).map (synRecomp fun _ => f)) := List.forall₂_map_right_iff.mpr hLs
  let x₀ : SynReg m s r → ZMod 2 := fun i => match i with
    | .meas k => o k
    | _ => 0
  have hcard : ∀ y : SynReg m s r → ZMod 2,
      #((univ.image SynReg.meas).filter fun i => y i ≠ x₀ i) =
        #(univ.filter fun k => y (.meas k) ≠ o k) := fun y => by
    rw [filter_image, card_image_of_injective _ fun k k' h => SynReg.meas.inj h]
  obtain ⟨S, hS, hS'⟩ := recompute_exists (univ.image SynReg.meas) hLs'
    (fun r hr => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
      refine copyComputeRecomp_valid _ _ _ (fun _ _ h => by cases h; rfl) _ _ _
        (fun k => mem_image_of_mem _ (mem_univ k)) ?_
      rw [disjoint_left]
      intro i hi hi'
      obtain ⟨k, -, rfl⟩ := mem_image.mp hi
      simp at hi')
    (List.pairwise_map.mpr (List.Pairwise.imp (fun {j j'} (h : j ≠ j') => by
      rw [disjoint_left]
      intro i hi hi'
      simp only [synRecomp, copyComputeRecomp, mem_union, mem_image, mem_univ, true_and]
        at hi hi'
      rcases hi with ⟨k, rfl⟩ | ⟨q, rfl⟩ <;> rcases hi' with ⟨k', h'⟩ | ⟨q', h'⟩ <;>
        simp_all) (List.nodup_finRange s)))
    x₀ (D := D)
    (fun r hr y hy i hi => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
      obtain ⟨q, -, rfl⟩ := mem_image.mp hi
      change f (fun k => y (.meas k)) q = f (fun k => o k) q
      rw [hcard] at hy
      rw [hrob _ hy])
    z (by rw [hcard]; exact hD)
  refine ⟨univ.filter (fun j : Fin s => j.val ∈ S), (card_le_card_of_injOn Fin.val
    (fun j hj => (mem_filter.mp hj).2) Fin.val_injective.injOn).trans hS, fun j hj q => ?_⟩
  have hlt : j.val < ((List.finRange s).map (synRecomp (r := r) fun _ => f)).length := by simp
  have hget : ((List.finRange s).map (synRecomp (r := r) fun _ => f))[j.val] =
      synRecomp (fun _ => f) j := by simp
  have := hS' j.val hlt (fun h => hj (mem_filter.mpr ⟨mem_univ _, h⟩)) (.syn j q)
    (by rw [hget]; exact mem_image_of_mem _ (mem_univ q))
  rw [this, hget]
  rfl

/-- **The consensus syndrome by majority.** If moreover fewer than half of the `s` copies can be
spoiled (`2 N < s`), the majority of the copies of each syndrome bit is the consensus syndrome:
the `s` copies form a repetition code from which the rest of the gadget proceeds with standard
repetition-code fault tolerance. -/
theorem consensus_maj (f : (Fin m → ZMod 2) → Fin r → ZMod 2) {L : List (FStep (SynReg m s r))}
    (hL : L.map Prod.fst = consensusCircuit f) (o : Fin m → ZMod 2) {D : ℕ}
    (hrob : ∀ o' : Fin m → ZMod 2, #(univ.filter fun k => o' k ≠ o k) ≤ D → f o' = f o)
    (z : SynReg m s r → ZMod 2)
    (hD : #(univ.filter fun k => z (.meas k) ≠ o k) + nfaults L ≤ D) (hs : 2 * nfaults L < s)
    (q : Fin r) : maj (fun j => run L z (.syn j q)) = f o q := by
  obtain ⟨S, hS, hS'⟩ := consensus_run f hL o hrob z hD
  refine maj_eq ((Nat.mul_le_mul_left 2 ((card_le_card fun j hj => ?_).trans hS)).trans_lt hs)
  by_contra hjS
  exact (mem_filter.mp hj).2 (hS' j hjS q)

/-! ### Figure 15.5: decoders that read the outcome bits through their own copies -/

/-- The classical part of the measurement-free error correction of Figure 15.5: the functions
`f j` of the outcome bits (for the seven-qubit code, `f j` is the decoder `g_j` of the Hamming
code saying whether qubit `j` has an error), each computed by its own copy-then-compute
recomputation into its own output bits. -/
def decoderCircuit (f : Fin s → (Fin m → ZMod 2) → Fin r → ZMod 2) :
    List (CGate (SynReg m s r)) :=
  (List.finRange s).flatMap fun j => (synRecomp f j).gates

theorem supp_synRecomp {f : Fin s → (Fin m → ZMod 2) → Fin r → ZMod 2} {j : Fin s}
    {g : CGate (SynReg m s r)} (hg : g ∈ (synRecomp f j).gates) :
    (∃ k, g.supp = {.scr j k}) ∨
      (∃ k, g.supp = {.meas k, .scr j k} ∧ g.ctrl = {.meas k}) ∨
      g.supp = univ.image (SynReg.scr j) ∪ univ.image (SynReg.syn j) := by
  exact supp_of_mem_copyCompute SynReg.meas (SynReg.scr j) _ _ _ (synOut f j) hg

/-- What the recomputations of `decoderCircuit` see, one by one. -/
theorem decoder_view_aux (f : Fin s → (Fin m → ZMod 2) → Fin r → ZMod 2) (hr : 0 < r) :
    ∀ {Ls : List (List (FStep (SynReg m s r)))} {ks : List (Fin s)}, ks.Nodup →
    List.Forall₂ (fun L j => L.map Prod.fst = (synRecomp f j).gates) Ls ks →
    ∀ (y : SynReg m s r → ZMod 2), ∀ j ∈ ks,
    (∀ st ∈ Ls.flatten, st.2.isSome → ∀ q, SynReg.syn j q ∉ st.1.supp) →
    ∃ w : Fin m → ZMod 2,
      (∀ k, (∀ st ∈ Ls.flatten, st.2.isSome →
          SynReg.meas k ∉ st.1.supp ∧ SynReg.scr j k ∉ st.1.supp) → w k = y (.meas k)) ∧
      ∀ q, run Ls.flatten y (.syn j q) = f j w q := by
  intro Ls ks hnd hLs
  induction hLs with
  | nil => intro y j hj; simp at hj
  | @cons L j' Ls ks hLj hrest ih =>
    intro y j hj hfree
    obtain ⟨hj'ks, hnd⟩ := List.nodup_cons.mp hnd
    rw [List.flatten_cons] at hfree ⊢
    rw [run_append]
    by_cases hjj : j = j'
    · subst hjj
      obtain ⟨w, hw, hout⟩ := run_copyCompute SynReg.meas (SynReg.scr j) (fun _ _ h => by cases h)
        (fun _ _ h => (SynReg.scr.inj h).2) _ _ (synOut f j)
        ⟨.syn j ⟨0, hr⟩, mem_image_of_mem _ (mem_univ _)⟩ hLj
        (fun st hst hsome o ho => by
          obtain ⟨q, -, rfl⟩ := mem_image.mp ho
          exact hfree st (List.mem_append_left _ hst) hsome q) y
      refine ⟨w, fun k hk => hw k fun st hst hsome =>
        hk st (List.mem_append_left _ hst) hsome, fun q => ?_⟩
      rw [run_apply_of_not_mem, hout _ (mem_image_of_mem _ (mem_univ q))]
      · rfl
      intro st hst hmem
      obtain ⟨L', hL', hstL'⟩ := List.mem_flatten.mp hst
      obtain ⟨j'', hj'', hLj''⟩ := exists_mem_of_forall₂ hrest hL'
      have hg : st.1 ∈ (synRecomp f j'').gates := hLj'' ▸ List.mem_map_of_mem hstL'
      rcases supp_synRecomp hg with ⟨k, hk⟩ | ⟨k, hk, -⟩ | hk <;> rw [hk] at hmem
      · simp at hmem
      · simp at hmem
      · simp only [mem_union, mem_image, mem_univ, true_and, reduceCtorEq, exists_false,
          SynReg.syn.injEq, false_or] at hmem
        obtain ⟨q', rfl, -⟩ := hmem
        exact hj'ks hj''
    · obtain ⟨w, hw, hout⟩ := ih hnd (run L y) j ((List.mem_cons.mp hj).resolve_left hjj)
        fun st hst => hfree st (List.mem_append_right _ hst)
      refine ⟨w, fun k hk => ?_, hout⟩
      rw [hw k fun st hst hsome => hk st (List.mem_append_right _ hst) hsome]
      refine run_apply_of_ctrl (fun st hst hmem => ?_) y
      have hg : st.1 ∈ (synRecomp f j').gates := hLj ▸ List.mem_map_of_mem hst
      have hnone : st.2 = none := by
        rcases h : st.2 with _ | v
        · rfl
        · exact absurd hmem (hk st (List.mem_append_left _ hst) (by simp [h])).1
      refine ⟨hnone, ?_⟩
      rcases supp_synRecomp hg with ⟨k', hk'⟩ | ⟨k', hk', hc'⟩ | hk' <;> rw [hk'] at hmem
      · simp at hmem
      · simp only [mem_insert, mem_singleton, SynReg.meas.injEq, reduceCtorEq, or_false]
          at hmem
        rw [hc', hmem]
        exact mem_singleton_self _
      · simp at hmem

/-- **Figures 15.4 and 15.5: what the faulty decoders compute** (Gottesman, Section 15.3.1,
pp. 287–289). Run the decoders `f j` of the outcome bits one after the other, each reading the
outcome bits through its own copies, with arbitrary faults. Then there are a set `U` of outcome
bits and a set `J` of decoders, together no more than the faults, such that every decoder
outside `J` leaves on its outputs `f j w` for a view `w` of the outcome bits that is right
outside `U`. A fault in the final computation of a decoder spoils that decoder's output (`J`);
a fault in a copy or a preparation spoils one outcome bit of the views (`U`), as a fault of the
measurement would. -/
theorem decoder_view (f : Fin s → (Fin m → ZMod 2) → Fin r → ZMod 2) (hr : 0 < r)
    {L : List (FStep (SynReg m s r))} (hL : L.map Prod.fst = decoderCircuit f)
    (z : SynReg m s r → ZMod 2) :
    ∃ U : Finset (Fin m), ∃ J : Finset (Fin s), #U + #J ≤ nfaults L ∧
      ∀ j ∉ J, ∃ w : Fin m → ZMod 2, (∀ k ∉ U, w k = z (.meas k)) ∧
        ∀ q, run L z (.syn j q) = f j w q := by
  classical
  have hgate : ∀ st ∈ L, ∃ j, st.1 ∈ (synRecomp f j).gates := by
    intro st hst
    have : st.1 ∈ decoderCircuit (r := r) f := hL ▸ List.mem_map_of_mem hst
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp this
    exact ⟨j, hj⟩
  let T : Fin m ⊕ Fin s → CGate (SynReg m s r) → Prop := fun x g => match x with
    | .inl k => (SynReg.meas k ∈ g.supp ∨ ∃ j, SynReg.scr j k ∈ g.supp) ∧
        ∀ j q, SynReg.syn j q ∉ g.supp
    | .inr j => ∃ q, SynReg.syn j q ∈ g.supp
  have hcls : ∀ st ∈ L, (∃ k, ∀ x, T x st.1 ↔ x = .inl k) ∨ ∃ j, ∀ x, T x st.1 ↔ x = .inr j := by
    intro st hst
    obtain ⟨j₀, hj₀⟩ := hgate st hst
    rcases supp_synRecomp hj₀ with ⟨k₀, hk⟩ | ⟨k₀, hk, -⟩ | hk
    · refine Or.inl ⟨k₀, fun x => ?_⟩
      rcases x with k | j <;> simp [T, hk, eq_comm]
    · refine Or.inl ⟨k₀, fun x => ?_⟩
      rcases x with k | j <;> simp [T, hk, eq_comm]
    · have hsyn : ∀ q, SynReg.syn j₀ q ∈ st.1.supp := fun q => by
        rw [hk]; exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
      refine Or.inr ⟨j₀, fun x => ?_⟩
      rcases x with k | j
      · constructor
        · rintro ⟨-, h⟩
          exact absurd (hsyn ⟨0, hr⟩) (h j₀ ⟨0, hr⟩)
        · intro h
          cases h
      · constructor
        · rintro ⟨q, hq⟩
          rw [hk] at hq
          rcases mem_union.mp hq with h | h <;> obtain ⟨_, -, h'⟩ := mem_image.mp h
          · cases h'
          · cases h'
            rfl
        · intro h
          cases h
          exact ⟨⟨0, hr⟩, hsyn _⟩
  obtain ⟨S, hS, hS'⟩ := exists_touched_le T (L := L) (by
    intro st hst x y hx hy
    rcases hcls st hst with ⟨k, hk⟩ | ⟨j, hj⟩
    · rw [(hk x).mp hx, (hk y).mp hy]
    · rw [(hj x).mp hx, (hj y).mp hy])
  obtain ⟨Ls, hLs, rfl⟩ := exists_forall₂_of_map_eq_flatMap (fun j => (synRecomp f j).gates)
    (List.finRange s) L hL
  refine ⟨univ.filter (fun k => Sum.inl k ∈ S), univ.filter (fun j => Sum.inr j ∈ S), ?_,
    fun j hj => ?_⟩
  · have hdisj : Disjoint ((univ.filter fun k => Sum.inl k ∈ S).map Function.Embedding.inl)
        ((univ.filter fun j => Sum.inr j ∈ S).map Function.Embedding.inr) := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨k, -, rfl⟩ := mem_map.mp hx
      obtain ⟨j, -, h⟩ := mem_map.mp hx'
      cases h
    calc #(univ.filter fun k => Sum.inl k ∈ S) + #(univ.filter fun j => Sum.inr j ∈ S)
        = #((univ.filter fun k => Sum.inl k ∈ S).map Function.Embedding.inl) +
          #((univ.filter fun j => Sum.inr j ∈ S).map Function.Embedding.inr) := by
          rw [card_map, card_map]
      _ = #((univ.filter fun k => Sum.inl k ∈ S).map Function.Embedding.inl ∪
          (univ.filter fun j => Sum.inr j ∈ S).map Function.Embedding.inr) :=
          (card_union_of_disjoint hdisj).symm
      _ ≤ #S := card_le_card fun x hx => by
          rcases mem_union.mp hx with hx | hx <;> obtain ⟨_, hy, rfl⟩ := mem_map.mp hx <;>
            exact (mem_filter.mp hy).2
      _ ≤ _ := hS
  · have hjS : Sum.inr j ∉ S := fun h => hj (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨w, hw, hout⟩ := decoder_view_aux f hr (List.nodup_finRange s) hLs z j
      (List.mem_finRange j) (fun st hst hsome q hmem => hS' _ hjS st hst hsome ⟨q, hmem⟩)
    refine ⟨w, fun k hk => hw k fun st hst hsome => ?_, hout⟩
    have hkS : Sum.inl k ∉ S := fun h => hk (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hnT := hS' _ hkS st hst hsome
    obtain ⟨j₀, hj₀⟩ := hgate st hst
    have hnosyn : (∀ j' q, SynReg.syn j' q ∉ st.1.supp) →
        SynReg.meas k ∉ st.1.supp ∧ SynReg.scr j k ∉ st.1.supp := fun h =>
      ⟨fun hm => hnT ⟨Or.inl hm, h⟩, fun hm => hnT ⟨Or.inr ⟨j, hm⟩, h⟩⟩
    rcases supp_synRecomp hj₀ with ⟨k₀, hk₀⟩ | ⟨k₀, hk₀, -⟩ | hk₀
    · exact hnosyn fun j' q => by rw [hk₀]; simp
    · exact hnosyn fun j' q => by rw [hk₀]; simp
    · refine ⟨by rw [hk₀]; simp, fun hm => ?_⟩
      rw [hk₀] at hm
      rcases mem_union.mp hm with h | h <;> obtain ⟨_, -, h'⟩ := mem_image.mp h
      · cases h'
        exact hS' _ hjS st hst hsome ⟨⟨0, hr⟩, by
          rw [hk₀]; exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))⟩
      · cases h'

end Consensus

end ClassicalFT

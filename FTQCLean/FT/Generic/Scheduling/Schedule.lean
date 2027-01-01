/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Scheduling.Regroup
import FTQCLean.FT.Generic.Kit.Seq
import FTQCLean.FT.Generic.Kit.UnivTower
import FTQCLean.FT.Generic.Scheduling.RegisterPlacement

/-!
# Simulations in time steps with a wait location on every idle system (Definition 10.1)

A circuit in the basic model of Gottesman, Definition 10.1, runs in time steps: the locations of one
step act on different qubits, and a qubit that takes part in no gate during a step has a wait
location in this step. The circuits over an alphabet are lists of locations. A **schedule** assigns
a time step to every location. It is valid if two locations that are not in the order of the list in
time act on different systems and can be exchanged for the classical controller, and it is full if
between the first and the last location of a system the system has a location in every step.

If the gadgets of a table run in time steps of the same number for all shapes, with every system of
their blocks in a location in every step, the simulation of a circuit with a valid and full schedule
has such a schedule.

## Main definitions

* `Kit.Prog.IsSched`, `Kit.Prog.IsFull`: valid schedules; schedules without idle systems.
* `Kit.KSpec.InTimeSteps`: a circuit in time steps with a wait location on every idle system;
  `Kit.KSpec.InTimeStepsCut`: with a position between two time steps; `Kit.KSpec.InStepsCut`: in a
  given number of time steps.
* `Kit.InTimeSteps`: a gadget table whose gadgets run in time steps with every system in a location.

## Main statements

* `Kit.InTimeSteps.ftSpec`: **the simulation of a circuit in time steps is a circuit in time
  steps**, wait locations included.
* `Kit.InTimeSteps.towerF`, `Kit.inTimeSteps_levSeq`: the same for the levels of a concatenation.
* `Kit.InTimeSteps.regroup`: grouping the systems of a table into registers.
* `Kit.KSpec.InTimeSteps.toReg`: circuits on registers.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.5, 10.6.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

/-! ### Schedules -/

section Defs

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {V C Mm Out : Type} {n : ℕ}

/-- **A valid schedule of a program** (Gottesman, Definition 10.1): `τ i` is the time step of the
location `i`. If `i` precedes `j` in the list but not in time, the two locations act on different
registers, where `f` gives the register of a system, and the choices of the controller and its
memory after both locations do not depend on their order. In particular the locations of one step
act on different registers. -/
def Prog.IsSched [DecidableEq C] (P : Prog A V Mm n) (f : V → C) (τ : Fin (n + 2) → ℕ) : Prop :=
  ∀ i j, i < j → τ j ≤ τ i → Disjoint ((P.blk i).image f) ((P.blk j).image f) ∧
    (∀ m v, P.sel j (P.upd i m v) = P.sel j m) ∧ (∀ m w, P.sel i (P.upd j m w) = P.sel i m) ∧
      ∀ m v w, P.upd j (P.upd i m v) w = P.upd i (P.upd j m w) v

/-- **A schedule without idle systems** (Gottesman, Definition 10.1): a system on which a location
acts after another one has a location in the time step before. Hence between its first and its last
location every system has a location, possibly a wait location, in every time step. -/
def Prog.IsFull (P : Prog A V Mm n) (τ : Fin (n + 2) → ℕ) : Prop :=
  ∀ i j x, x ∈ P.blk i → x ∈ P.blk j → τ i < τ j → ∃ k, x ∈ P.blk k ∧ τ k + 1 = τ j

/-- **A circuit in time steps with a wait location on every idle system** (Gottesman,
Definition 10.1): it has a valid schedule in which between its first and its last location every
system has a location in every time step. -/
def KSpec.InTimeSteps (s : KSpec A Out) : Prop :=
  ∃ τ : Fin (s.n + 2) → ℕ, s.circ.prog.IsSched id τ ∧ s.circ.prog.IsFull τ

/-- **A circuit in time steps with the position `k` between two time steps** (Gottesman,
Definition 10.1): the locations before the position `k` are those before a time. -/
def KSpec.InTimeStepsCut (s : KSpec A Out) (k : ℕ) : Prop :=
  ∃ (τ : Fin (s.n + 2) → ℕ) (c : ℕ), s.circ.prog.IsSched id τ ∧ s.circ.prog.IsFull τ ∧
    ∀ i, i.val < k ↔ τ i < c

theorem KSpec.InTimeStepsCut.inTimeSteps {s : KSpec A Out} {k : ℕ} (h : s.InTimeStepsCut k) :
    s.InTimeSteps :=
  h.imp fun _ ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩

/-- **A circuit in at most `D` time steps with the position `k` between two time steps** (Gottesman,
Definition 10.1), with a wait location on every idle system. -/
def KSpec.InStepsCut (s : KSpec A Out) (k D : ℕ) : Prop :=
  ∃ (τ : Fin (s.n + 2) → ℕ) (c : ℕ), s.circ.prog.IsSched id τ ∧ s.circ.prog.IsFull τ ∧
    (∀ i, i.val < k ↔ τ i < c) ∧ ∀ i, τ i < D

theorem KSpec.InStepsCut.inTimeStepsCut {s : KSpec A Out} {k D : ℕ} (h : s.InStepsCut k D) :
    s.InTimeStepsCut k :=
  h.imp fun _ => Exists.imp fun _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩

theorem KSpec.InStepsCut.mono {s : KSpec A Out} {k D D' : ℕ} (h : s.InStepsCut k D) (hD : D ≤ D') :
    s.InStepsCut k D' :=
  h.imp fun _ => Exists.imp fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun i => (h4 i).trans_le hD⟩

/-- **The number of locations is at most the number of systems times the number of time steps**
(Gottesman, Section 14.3), as the locations of one step act on different systems. -/
theorem KSpec.InStepsCut.card_le {s : KSpec A Out} {k D : ℕ} (h : s.InStepsCut k D)
    (har : ∀ σ, 0 < A.ar σ) : s.n + 2 ≤ Fintype.card s.B * D := by
  obtain ⟨τ, c, h1, -, -, h4⟩ := h
  have hf : Function.Injective fun i : Fin (s.n + 2) =>
      ((s.circ.prog.pos i ⟨0, har _⟩, ⟨τ i, h4 i⟩) : s.B × Fin D) := by
    intro i j hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have h5 := (h1 i j hlt (le_of_eq (congrArg (fun x => x.2.val) hij.symm))).1
    rw [image_id, image_id] at h5
    exact disjoint_left.1 h5 (mem_map_of_mem _ (mem_univ ⟨0, har _⟩))
      (mem_map.2 ⟨⟨0, har _⟩, mem_univ _, (congrArg Prod.fst hij).symm⟩)
  simpa using Fintype.card_le_of_injective _ hf

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]

/-- **A gadget table whose gadgets run in time steps with every system in a location** (Gottesman,
Definitions 10.1, 10.5), where `f` gives the register of a system. The error correction and all
gadgets take the same number `D` of steps; in every step every register of their blocks is in a
location, possibly a wait location. The locations of the last step of a gadget other than the last
location of the list are wait locations: their choices depend neither on the parameter of the gadget
nor on the memory, and they do not change the outcome of the gadget. -/
def InTimeSteps [DecidableEq C] (K : Kit A' A W Sc Rb) (f : W → C) : Prop :=
  ∃ (D : ℕ) (te : Fin (K.ne + 2) → ℕ) (tg : ∀ σ, Fin (K.ng σ + 2) → ℕ),
    ((∀ i, te i < D) ∧ K.ec.IsSched f te ∧
      ∀ c : W, ∀ q < D, ∃ i, te i = q ∧ f c ∈ (K.ec.blk i).image f) ∧
    ∀ σ, (∀ i, tg σ i < D) ∧ (∀ p, (K.gadAt σ p).IsSched (Prod.map id f) (tg σ)) ∧
      (∀ x : Fin (A'.ar σ) × W, ∀ q < D, ∃ i, tg σ i = q ∧
        Prod.map id f x ∈ (univ.map (K.gpos σ i)).image (Prod.map id f)) ∧
      ∀ i, i ≠ Fin.last _ → tg σ (Fin.last _) ≤ tg σ i → ∀ p p' m,
        (∀ m', K.gsel σ i p m = K.gsel σ i p' m') ∧ ∀ v, K.gupd σ i p m v = K.gupd σ i p' m v ∧
          ∀ w, K.fin σ (K.gupd σ (Fin.last _) p (K.gupd σ i p m v) w) =
            K.fin σ (K.gupd σ (Fin.last _) p m w)

end Defs

/-! ### The compiled circuit -/

section Compile

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A' A W Sc Rb)
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A' n B M Out)

/-- The location of `C` in whose segment a location of the compiled circuit runs. -/
def csrc : K.CLoc C → Fin (n + 2)
  | .inl ⟨j, _⟩ => j
  | .inr (k, _) => k.val.1

/-- The time step of a location of the compiled circuit in its segment: the gadget takes the first
`D` steps, the error correction of its blocks the next `D`. -/
def cphase (D : ℕ) (te : Fin (K.ne + 2) → ℕ) (tg : ∀ σ, Fin (K.ng σ + 2) → ℕ) : K.CLoc C → ℕ
  | .inl ⟨j, i⟩ => tg (C.prog.sh j) i
  | .inr (_, i) => D + te i

variable {K C}

/-- A location of the compiled circuit acts on the blocks of its location of `C`. -/
theorem fst_mem_of_mem_cpos {l : K.CLoc C} {x : B × W} (h : x ∈ univ.map (K.cpos C l)) :
    x.1 ∈ C.prog.blk (K.csrc C l) := by
  obtain ⟨a, -, rfl⟩ := mem_map.1 h
  obtain ⟨j, i⟩ | ⟨k, i⟩ := l
  · exact mem_map_of_mem _ (mem_univ _)
  · exact k.property.1

/-- **The locations of a segment read and change the memory as their location of `C`, and otherwise
only the scratch of its blocks.** -/
theorem exists_cupd_form (l : K.CLoc C) :
    ∃ (φ : A'.P (C.prog.sh (K.csrc C l)) → (B → Sc) → A.Ov (K.csh C l) →
        Option (A'.Ov (C.prog.sh (K.csrc C l))))
      (ψ : A'.P (C.prog.sh (K.csrc C l)) → (B → Sc) → A.Ov (K.csh C l) → B → Sc)
      (χ : A'.P (C.prog.sh (K.csrc C l)) → (B → Sc) → A.P (K.csh C l)),
      (∀ m v, K.cupd C l m v =
        ((φ (C.prog.sel (K.csrc C l) m.1) m.2 v).elim m.1 (C.prog.upd (K.csrc C l) m.1),
          ψ (C.prog.sel (K.csrc C l) m.1) m.2 v)) ∧
      (∀ m, K.csel C l m = χ (C.prog.sel (K.csrc C l) m.1) m.2) ∧
      (∀ p s v b, b ∉ C.prog.blk (K.csrc C l) → ψ p s v b = s b) ∧
      ∀ p s s', (∀ b ∈ C.prog.blk (K.csrc C l), s b = s' b) → (∀ v, φ p s v = φ p s' v) ∧
        (∀ v, ∀ b ∈ C.prog.blk (K.csrc C l), ψ p s v b = ψ p s' v b) ∧ χ p s = χ p s' := by
  obtain ⟨j, i⟩ | ⟨k, i⟩ := l
  · refine ⟨fun p s v => if i = Fin.last _ then some (K.fin (C.prog.sh j)
        (K.gupd (C.prog.sh j) i p (fun c => s (C.prog.pos j c)) v)) else none,
      fun p s v => Function.extend (C.prog.pos j)
        (K.gupd (C.prog.sh j) i p (fun c => s (C.prog.pos j c)) v) s,
      fun p s => K.gsel (C.prog.sh j) i p fun c => s (C.prog.pos j c), fun m v => ?_, fun _ => rfl,
      fun p s v b hb => ?_, fun p s s' h => ?_⟩
    · refine Prod.ext ?_ rfl
      change (if i = Fin.last _ then _ else _) = Option.elim (if i = Fin.last _ then _ else _) _ _
      split_ifs <;> rfl
    · exact Function.extend_apply' _ _ _ fun ⟨c, hc⟩ => hb (hc ▸ mem_map_of_mem _ (mem_univ c))
    · have e : (fun c => s (C.prog.pos j c)) = fun c => s' (C.prog.pos j c) :=
        funext fun c => h _ (mem_map_of_mem _ (mem_univ c))
      refine ⟨fun v => by simp only [e], fun v b hb => ?_, congrArg (K.gsel _ i p) e⟩
      obtain ⟨c, -, rfl⟩ := mem_map.1 hb
      exact ((C.prog.pos j).injective.extend_apply _ _ c).trans
        ((congrArg (fun g => K.gupd _ i p g v c) e).trans
          ((C.prog.pos j).injective.extend_apply _ _ c).symm)
  · refine ⟨fun _ _ _ => none, fun _ s v => Function.update s k.val.2 (K.ec.upd i (s k.val.2) v),
      fun _ s => K.ec.sel i (s k.val.2), fun _ _ => rfl, fun _ => rfl, fun p s v b hb => ?_,
      fun p s s' h => ⟨fun _ => rfl, fun v b hb => ?_, congrArg _ (h _ k.property.1)⟩⟩
    · refine Function.update_of_ne (fun e => hb ?_) _ _
      rw [e]
      exact k.property.1
    · simp only [h _ k.property.1]
      by_cases e : b = k.val.2
      · rw [e, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne e, Function.update_of_ne e, h b hb]

/-- The choices of a location are not changed by a location of another segment. -/
theorem csel_cupd {l l' : K.CLoc C}
    (hd : Disjoint (C.prog.blk (K.csrc C l)) (C.prog.blk (K.csrc C l')))
    (h : ∀ m v, C.prog.sel (K.csrc C l') (C.prog.upd (K.csrc C l) m v) =
      C.prog.sel (K.csrc C l') m) (m : M × (B → Sc)) (v) :
    K.csel C l' (K.cupd C l m v) = K.csel C l' m := by
  obtain ⟨φ, ψ, χ, h1, -, h3, -⟩ := K.exists_cupd_form l
  obtain ⟨φ', ψ', χ', -, h2', -, h4'⟩ := K.exists_cupd_form l'
  rw [h2', h2', h1]
  have e : C.prog.sel (K.csrc C l') ((φ (C.prog.sel (K.csrc C l) m.1) m.2 v).elim m.1
      (C.prog.upd (K.csrc C l) m.1)) = C.prog.sel (K.csrc C l') m.1 := by
    cases φ (C.prog.sel (K.csrc C l) m.1) m.2 v with
    | none => rfl
    | some a => exact h _ _
  simp only [e]
  exact (h4' _ _ _ fun b hb => h3 _ _ _ _ (disjoint_right.1 hd hb)).2.2

/-- The updates of the memory by locations of different segments commute. -/
theorem cupd_comm {l l' : K.CLoc C}
    (hd : Disjoint (C.prog.blk (K.csrc C l)) (C.prog.blk (K.csrc C l')))
    (h : ∀ m v, C.prog.sel (K.csrc C l') (C.prog.upd (K.csrc C l) m v) =
      C.prog.sel (K.csrc C l') m)
    (h' : ∀ m v, C.prog.sel (K.csrc C l) (C.prog.upd (K.csrc C l') m v) =
      C.prog.sel (K.csrc C l) m)
    (hu : ∀ m v w, C.prog.upd (K.csrc C l') (C.prog.upd (K.csrc C l) m v) w =
      C.prog.upd (K.csrc C l) (C.prog.upd (K.csrc C l') m w) v) (m : M × (B → Sc)) (v w) :
    K.cupd C l' (K.cupd C l m v) w = K.cupd C l (K.cupd C l' m w) v := by
  obtain ⟨φ, ψ, χ, h1, -, h3, h4⟩ := K.exists_cupd_form l
  obtain ⟨φ', ψ', χ', h1', -, h3', h4'⟩ := K.exists_cupd_form l'
  have e : ∀ o : Option _, C.prog.sel (K.csrc C l') (o.elim m.1 (C.prog.upd (K.csrc C l) m.1)) =
      C.prog.sel (K.csrc C l') m.1 := fun o => by
    cases o with
    | none => rfl
    | some a => exact h _ _
  have e' : ∀ o : Option _, C.prog.sel (K.csrc C l) (o.elim m.1 (C.prog.upd (K.csrc C l') m.1)) =
      C.prog.sel (K.csrc C l) m.1 := fun o => by
    cases o with
    | none => rfl
    | some a => exact h' _ _
  have s₁ := h4' (C.prog.sel (K.csrc C l') m.1) (ψ (C.prog.sel (K.csrc C l) m.1) m.2 v) m.2
    fun b hb => h3 _ _ _ _ (disjoint_right.1 hd hb)
  have s₂ := h4 (C.prog.sel (K.csrc C l) m.1) (ψ' (C.prog.sel (K.csrc C l') m.1) m.2 w) m.2
    fun b hb => h3' _ _ _ _ (disjoint_left.1 hd hb)
  rw [h1', h1, h1, h1']
  simp only [e, e']
  refine Prod.ext ?_ (funext fun b => ?_)
  · simp only [s₁.1, s₂.1]
    cases φ (C.prog.sel (K.csrc C l) m.1) m.2 v <;>
      cases φ' (C.prog.sel (K.csrc C l') m.1) m.2 w <;> first | rfl | exact hu _ _ _
  · simp only
    by_cases hb : b ∈ C.prog.blk (K.csrc C l)
    · rw [h3' _ _ _ _ (disjoint_left.1 hd hb), s₂.2.1 _ _ hb]
    · by_cases hb' : b ∈ C.prog.blk (K.csrc C l')
      · rw [s₁.2.1 _ _ hb', h3 _ _ _ _ hb]
      · rw [h3' _ _ _ _ hb', h3 _ _ _ _ hb, h3 _ _ _ _ hb, h3' _ _ _ _ hb']

variable {D : ℕ} {te : Fin (K.ne + 2) → ℕ} {tg : ∀ σ, Fin (K.ng σ + 2) → ℕ}

/-- Two locations of one gadget in the same time step. -/
theorem cupd_gadget {j : Fin (n + 2)} {i i' : Fin (K.ng (C.prog.sh j) + 2)} (hi : i < i')
    (hS : ∀ p, (K.gadAt (C.prog.sh j) p).IsSched id (tg (C.prog.sh j)))
    (hlast : ∀ i, i ≠ Fin.last _ → tg (C.prog.sh j) (Fin.last _) ≤ tg (C.prog.sh j) i →
      ∀ p p' m, (∀ m', K.gsel (C.prog.sh j) i p m = K.gsel (C.prog.sh j) i p' m') ∧
        ∀ v, K.gupd (C.prog.sh j) i p m v = K.gupd (C.prog.sh j) i p' m v ∧
          ∀ w, K.fin (C.prog.sh j) (K.gupd (C.prog.sh j) (Fin.last _) p
              (K.gupd (C.prog.sh j) i p m v) w) =
            K.fin (C.prog.sh j) (K.gupd (C.prog.sh j) (Fin.last _) p m w))
    (hle : tg (C.prog.sh j) i' ≤ tg (C.prog.sh j) i) :
    Disjoint (univ.map (K.cpos C (.inl ⟨j, i⟩))) (univ.map (K.cpos C (.inl ⟨j, i'⟩))) ∧
      (∀ m v, K.csel C (.inl ⟨j, i'⟩) (K.cupd C (.inl ⟨j, i⟩) m v) = K.csel C (.inl ⟨j, i'⟩) m) ∧
      (∀ m w, K.csel C (.inl ⟨j, i⟩) (K.cupd C (.inl ⟨j, i'⟩) m w) = K.csel C (.inl ⟨j, i⟩) m) ∧
      ∀ m v w, K.cupd C (.inl ⟨j, i'⟩) (K.cupd C (.inl ⟨j, i⟩) m v) w =
        K.cupd C (.inl ⟨j, i⟩) (K.cupd C (.inl ⟨j, i'⟩) m w) v := by
  have hne : i ≠ Fin.last _ := fun h => absurd (Fin.le_last i') (not_le.2 (h ▸ hi))
  have hext : ∀ (g : Fin (A'.ar (C.prog.sh j)) → Sc) (s : B → Sc),
      (fun c => Function.extend (C.prog.pos j) g s (C.prog.pos j c)) = g := fun g s =>
    funext fun c => (C.prog.pos j).injective.extend_apply g s c
  have hext' : ∀ (g g' : Fin (A'.ar (C.prog.sh j)) → Sc) (s : B → Sc),
      Function.extend (C.prog.pos j) g (Function.extend (C.prog.pos j) g' s) =
        Function.extend (C.prog.pos j) g s := fun g g' s => by
    funext b
    by_cases hb : ∃ c, C.prog.pos j c = b
    · obtain ⟨c, rfl⟩ := hb
      rw [(C.prog.pos j).injective.extend_apply, (C.prog.pos j).injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ hb, Function.extend_apply' _ _ _ hb,
        Function.extend_apply' _ _ _ hb]
  have h1 : ∀ m v, K.cupd C (.inl ⟨j, i⟩) m v = (m.1, Function.extend (C.prog.pos j)
      (K.gupd (C.prog.sh j) i (C.prog.sel j m.1) (fun c => m.2 (C.prog.pos j c)) v) m.2) :=
    fun m v => Prod.ext (ite_eq_right hne) rfl
  have hd := (hS (C.prog.sel j C.m0) i i' hi hle).1
  rw [image_id, image_id] at hd
  refine ⟨?_, fun m v => ?_, fun m w => ?_, fun m v w => ?_⟩
  · change Disjoint (univ.map ((K.gpos (C.prog.sh j) i).trans _))
      (univ.map ((K.gpos (C.prog.sh j) i').trans _))
    rw [← Finset.map_map, ← Finset.map_map]
    exact (disjoint_map _).2 hd
  · rw [h1]
    refine Eq.trans ?_ ((hS (C.prog.sel j m.1) i i' hi hle).2.1 _ v)
    exact congrArg (K.gsel (C.prog.sh j) i' (C.prog.sel j m.1)) (hext _ _)
  · by_cases hl : i' = Fin.last _
    · subst hl
      exact ((hlast i hne hle _ _ _).1 _)
    · refine Eq.trans ?_ ((hS (C.prog.sel j m.1) i i' hi hle).2.2.1 _ w)
      have h2 : K.cupd C (.inl ⟨j, i'⟩) m w = (m.1, Function.extend (C.prog.pos j)
          (K.gupd (C.prog.sh j) i' (C.prog.sel j m.1) (fun c => m.2 (C.prog.pos j c)) w) m.2) :=
        Prod.ext (ite_eq_right hl) rfl
      rw [h2]
      exact congrArg (K.gsel (C.prog.sh j) i (C.prog.sel j m.1)) (hext _ _)
  · have h3 := (hS (C.prog.sel j m.1) i i' hi hle).2.2.2 (fun c => m.2 (C.prog.pos j c)) v w
    change K.gupd _ _ _ (K.gupd _ _ _ _ _) _ = K.gupd _ _ _ (K.gupd _ _ _ _ _) _ at h3
    rw [h1, h1]
    by_cases hl : i' = Fin.last _
    · subst hl
      have h2 : ∀ m w, K.cupd C (.inl ⟨j, Fin.last _⟩) m w = (C.prog.upd j m.1 (K.fin (C.prog.sh j)
          (K.gupd (C.prog.sh j) (Fin.last _) (C.prog.sel j m.1)
            (fun c => m.2 (C.prog.pos j c)) w)), Function.extend (C.prog.pos j)
          (K.gupd (C.prog.sh j) (Fin.last _) (C.prog.sel j m.1)
            (fun c => m.2 (C.prog.pos j c)) w) m.2) := fun m w => Prod.ext (ite_eq_left rfl) rfl
      rw [h2, h2]
      simp only [hext, hext']
      refine congrArg₂ Prod.mk ?_ ?_
      · exact congrArg _ (((hlast i hne hle _ (C.prog.sel j m.1) _).2 v).2 w)
      · refine congrArg (Function.extend (C.prog.pos j) · m.2) (h3.trans ?_)
        exact ((hlast i hne hle _ _ _).2 v).1
    · have h2 : ∀ m w, K.cupd C (.inl ⟨j, i'⟩) m w = (m.1, Function.extend (C.prog.pos j)
          (K.gupd (C.prog.sh j) i' (C.prog.sel j m.1) (fun c => m.2 (C.prog.pos j c)) w) m.2) :=
        fun m w => Prod.ext (ite_eq_right hl) rfl
      rw [h2, h2]
      simp only [hext, hext']
      exact Prod.ext rfl (congrArg (Function.extend (C.prog.pos j) · m.2) h3)

/-- Two locations of error corrections of one segment. -/
theorem cupd_ec {k k' : Layout.ULink C.blk} {i i' : Fin (K.ne + 2)} (hj : k.val.1 = k'.val.1)
    (h : k.val.2 = k'.val.2 → i < i' ∧ te i' ≤ te i) (hS : K.ec.IsSched id te) :
    Disjoint (univ.map (K.cpos C (.inr (k, i)))) (univ.map (K.cpos C (.inr (k', i')))) ∧
      (∀ m v, K.csel C (.inr (k', i')) (K.cupd C (.inr (k, i)) m v) = K.csel C (.inr (k', i')) m) ∧
      (∀ m w, K.csel C (.inr (k, i)) (K.cupd C (.inr (k', i')) m w) = K.csel C (.inr (k, i)) m) ∧
      ∀ m v w, K.cupd C (.inr (k', i')) (K.cupd C (.inr (k, i)) m v) w =
        K.cupd C (.inr (k, i)) (K.cupd C (.inr (k', i')) m w) v := by
  by_cases hb : k.val.2 = k'.val.2
  · obtain rfl : k = k' := Subtype.ext (Prod.ext hj hb)
    obtain ⟨hi, hle⟩ := h rfl
    obtain ⟨h1, h2, h3, h4⟩ := hS i i' hi hle
    rw [image_id, image_id] at h1
    refine ⟨?_, fun m v => ?_, fun m w => ?_, fun m v w => ?_⟩
    · change Disjoint (univ.map ((K.ec.pos i).trans _)) (univ.map ((K.ec.pos i').trans _))
      rw [← Finset.map_map, ← Finset.map_map]
      exact (disjoint_map _).2 h1
    · refine Eq.trans ?_ (h2 (m.2 k.val.2) v)
      exact congrArg (K.ec.sel i') (Function.update_self _ _ _)
    · refine Eq.trans ?_ (h3 (m.2 k.val.2) w)
      exact congrArg (K.ec.sel i) (Function.update_self _ _ _)
    · simp only [cupd, Function.update_self, Function.update_idem]
      exact congrArg (fun a => (m.1, Function.update m.2 k.val.2 a)) (h4 _ v w)
  · refine ⟨disjoint_left.2 fun x hx hx' => hb ?_, fun m v => ?_, fun m w => ?_, fun m v w => ?_⟩
    · obtain ⟨a, -, rfl⟩ := mem_map.1 hx
      obtain ⟨a', -, h'⟩ := mem_map.1 hx'
      exact (congrArg Prod.fst h').symm
    · exact congrArg (K.ec.sel i') (Function.update_of_ne (Ne.symm hb) _ _)
    · exact congrArg (K.ec.sel i) (Function.update_of_ne hb _ _)
    · simp only [cupd, Function.update_of_ne hb, Function.update_of_ne (Ne.symm hb)]
      exact Prod.ext rfl (Function.update_comm hb _ _ _)

/-- Every system of a block of a location has a location in every time step of the gadget. -/
theorem exists_gadget_step {j : Fin (n + 2)}
    (hc : ∀ x : Fin (A'.ar (C.prog.sh j)) × W, ∀ q < D, ∃ i, tg (C.prog.sh j) i = q ∧
      Prod.map id id x ∈ (univ.map (K.gpos (C.prog.sh j) i)).image (Prod.map id id))
    {x : B × W} (hx : x.1 ∈ C.prog.blk j) {q : ℕ} (hq : q < D) :
    ∃ l, K.csrc C l = j ∧ K.cphase C D te tg l = q ∧ x ∈ univ.map (K.cpos C l) := by
  obtain ⟨b, w⟩ := x
  obtain ⟨c, -, rfl⟩ := mem_map.1 hx
  obtain ⟨i, hi, h⟩ := hc (c, w) q hq
  rw [Prod.map_id, image_id] at h
  obtain ⟨a, -, ha⟩ := mem_map.1 h
  refine ⟨.inl ⟨j, i⟩, rfl, hi, mem_map.2 ⟨a, mem_univ _, ?_⟩⟩
  have ha' : K.gpos (C.prog.sh j) i a = (c, w) := ha
  change (C.prog.pos j (K.gpos (C.prog.sh j) i a).1, (K.gpos (C.prog.sh j) i a).2) = _
  rw [ha']

/-- Every system of a block with an error correction has a location in every one of its time
steps. -/
theorem exists_ec_step (hc : ∀ c : W, ∀ q < D, ∃ i, te i = q ∧ id c ∈ (K.ec.blk i).image id)
    (k : Layout.ULink C.blk) {x : B × W} (hx : x.1 = k.val.2) {q : ℕ} (hq : q < D) :
    ∃ l, K.csrc C l = k.val.1 ∧ K.cphase C D te tg l = D + q ∧ x ∈ univ.map (K.cpos C l) := by
  obtain ⟨b, w⟩ := x
  obtain ⟨i, hi, h⟩ := hc w q hq
  rw [image_id] at h
  obtain ⟨a, -, ha⟩ := mem_map.1 h
  refine ⟨.inr (k, i), rfl, congrArg (D + ·) hi, mem_map.2 ⟨a, mem_univ _, ?_⟩⟩
  exact Prod.ext hx.symm ha

/-- **The compiled circuit of a circuit in time steps runs in time steps**, wait locations
included (Gottesman, Definitions 10.1, 10.6). The gadgets of a time step of the circuit and the
error corrections after them take `T` time steps, at most twice the number of locations of the error
correction. -/
theorem InTimeSteps.compile (hK : K.InTimeSteps id) {τ : Fin (n + 2) → ℕ}
    (hs : C.prog.IsSched id τ) (hf : C.prog.IsFull τ) :
    ∃ τ' T, (K.compile C).prog.IsSched id τ' ∧ (K.compile C).prog.IsFull τ' ∧
      (0 < T ∧ (Nonempty W → T ≤ 2 * (K.ne + 2))) ∧
        ∀ x, τ' x / T = τ (K.csrc C (K.locE C x)) := by
  obtain ⟨D, te, tg, ⟨he1, he2, he3⟩, hg⟩ := hK
  have hD : 0 < D := (Nat.zero_le _).trans_lt (he1 0)
  have hD' : Nonempty W → 2 * D ≤ 2 * (K.ne + 2) := fun ⟨w⟩ => Nat.mul_le_mul_left 2 <| by
    have h : range D ⊆ univ.image te := fun q hq =>
      let ⟨i, hi, _⟩ := he3 w q (mem_range.1 hq)
      mem_image.2 ⟨i, mem_univ _, hi⟩
    simpa using (card_le_card h).trans card_image_le
  have hph : ∀ l, K.cphase C D te tg l < 2 * D := by
    rintro (⟨j, i⟩ | ⟨k, i⟩)
    · exact ((hg _).1 i).trans_le (by omega)
    · have := he1 i
      simp only [cphase]
      omega
  have hlt : ∀ {a b q q' : ℕ}, q < 2 * D → q' < 2 * D → a * (2 * D) + q ≤ b * (2 * D) + q' →
      a ≤ b := fun {a b q q'} h h' h'' => by
    by_contra hab
    have := Nat.mul_le_mul_right (2 * D) (Nat.succ_le_of_lt (not_le.1 hab))
    rw [Nat.succ_mul] at this
    omega
  refine ⟨fun x => τ (K.csrc C (K.locE C x)) * (2 * D) + K.cphase C D te tg (K.locE C x), 2 * D,
    fun x y hxy hle => ?_, fun x y z hx hy hxy => ?_, ⟨by omega, hD'⟩, fun x => by
      dsimp only
      rw [Nat.mul_comm _ (2 * D), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (hph _),
        Nat.add_zero]⟩
  · rw [image_id, image_id]
    suffices key : ∀ l l' : K.CLoc C, K.ckey C l < K.ckey C l' →
        τ (K.csrc C l') * (2 * D) + K.cphase C D te tg l' ≤
          τ (K.csrc C l) * (2 * D) + K.cphase C D te tg l →
        Disjoint (univ.map (K.cpos C l)) (univ.map (K.cpos C l')) ∧
          (∀ m v, K.csel C l' (K.cupd C l m v) = K.csel C l' m) ∧
          (∀ m w, K.csel C l (K.cupd C l' m w) = K.csel C l m) ∧
          ∀ m v w, K.cupd C l' (K.cupd C l m v) w = K.cupd C l (K.cupd C l' m w) v from
      key _ _ ((K.ckey_locE_lt C x y).2 hxy) hle
    intro l l' hkey hle
    have hne : K.csrc C l < K.csrc C l' → _ := fun h => by
      obtain ⟨h1, h2, h3, h4⟩ := hs _ _ h (hlt (hph l') (hph l) hle)
      rw [image_id, image_id] at h1
      exact And.intro (disjoint_left.2 fun z hz hz' => disjoint_left.1 h1
        (fst_mem_of_mem_cpos hz) (fst_mem_of_mem_cpos hz'))
          (And.intro (csel_cupd h1 h2) (And.intro (csel_cupd h1.symm h3) (cupd_comm h1 h2 h3 h4)))
    obtain ⟨j, i⟩ | ⟨k, i⟩ := l <;> obtain ⟨j', i'⟩ | ⟨k', i'⟩ := l'
    · rcases Prod.Lex.toLex_lt_toLex.1 hkey with h | ⟨h, h'⟩
      · exact hne h
      · obtain rfl : j = j' := Fin.ext h
        rcases Prod.Lex.toLex_lt_toLex.1 h' with h' | ⟨-, h'⟩
        · exact absurd h' (lt_irrefl _)
        · exact cupd_gadget h' (hg _).2.1 (hg _).2.2.2 (by simpa [csrc, cphase] using hle)
    · rcases Prod.Lex.toLex_lt_toLex.1 hkey with h | ⟨h, h'⟩
      · exact hne h
      · have h1 : k'.val.1 = j := (Fin.ext h).symm
        have h2 := (hg (C.prog.sh j)).1 i
        simp only [csrc, cphase, h1] at hle
        omega
    · rcases Prod.Lex.toLex_lt_toLex.1 hkey with h | ⟨h, h'⟩
      · exact hne h
      · rcases Prod.Lex.toLex_lt_toLex.1 h' with h' | ⟨h', -⟩
        · exact absurd h' (Nat.not_lt_zero _)
        · exact absurd h' (Nat.succ_ne_zero _)
    · rcases Prod.Lex.toLex_lt_toLex.1 hkey with h | ⟨h, h'⟩
      · exact hne h
      · have h1 : k.val.1 = k'.val.1 := Fin.ext h
        refine cupd_ec h1 (fun hb => ?_) he2
        rcases Prod.Lex.toLex_lt_toLex.1 h' with h' | ⟨-, h'⟩
        · exact absurd h' (by simp [h1, hb])
        · refine ⟨h', ?_⟩
          simp only [csrc, cphase, h1] at hle
          omega
  · suffices key : ∀ l l' : K.CLoc C, z ∈ univ.map (K.cpos C l) → z ∈ univ.map (K.cpos C l') →
        τ (K.csrc C l) * (2 * D) + K.cphase C D te tg l <
          τ (K.csrc C l') * (2 * D) + K.cphase C D te tg l' →
        ∃ l₀, z ∈ univ.map (K.cpos C l₀) ∧ τ (K.csrc C l₀) * (2 * D) + K.cphase C D te tg l₀ + 1 =
          τ (K.csrc C l') * (2 * D) + K.cphase C D te tg l' by
      obtain ⟨l, h1, h2⟩ := key _ _ hx hy hxy
      obtain ⟨w, rfl⟩ := (K.locE C).surjective l
      exact ⟨w, h1, h2⟩
    clear hx hy hxy
    intro l l' hx hy hxy
    have hb := fst_mem_of_mem_cpos hx
    have hb' := fst_mem_of_mem_cpos hy
    rcases Nat.eq_zero_or_pos (K.cphase C D te tg l') with h0 | h0
    · -- the first step of a segment
      have h1 : τ (K.csrc C l) < τ (K.csrc C l') := by
        by_contra h
        have := Nat.mul_le_mul_right (2 * D) (not_lt.1 h)
        omega
      obtain ⟨j, hj, hj'⟩ := hf _ _ _ hb hb' h1
      have hjl : j < K.csrc C l' := by
        rcases lt_trichotomy j (K.csrc C l') with h | h | h
        · exact h
        · rw [h] at hj'
          omega
        · have h2 := (hs _ _ h (by omega)).1
          rw [image_id, image_id] at h2
          exact absurd hj (disjoint_left.1 h2 hb')
      obtain ⟨l₀, h2, h3, h4⟩ := exists_ec_step (tg := tg) he3 ⟨(j, z.1), hj, _, hjl, hb'⟩
        (x := z) rfl (Nat.sub_one_lt_of_lt hD)
      refine ⟨l₀, h4, ?_⟩
      have h5 : (τ j + 1) * (2 * D) = τ j * (2 * D) + 2 * D := Nat.succ_mul _ _
      rw [h2, h3, h0, ← hj', h5]
      simp only
      omega
    · obtain ⟨j, i⟩ | ⟨k, i⟩ := l'
      · have h1 := (hg (C.prog.sh j)).1 i
        obtain ⟨l₀, h2, h3, h4⟩ := exists_gadget_step (te := te) (hg _).2.2.1 hb'
          (q := tg (C.prog.sh j) i - 1) (by omega)
        refine ⟨l₀, h4, ?_⟩
        rw [h2, h3]
        simp only [csrc, cphase] at h0 ⊢
        omega
      · have hz : z.1 = k.val.2 := by
          obtain ⟨a, -, rfl⟩ := mem_map.1 hy
          rfl
        rcases Nat.eq_zero_or_pos (te i) with h1 | h1
        · obtain ⟨l₀, h2, h3, h4⟩ := exists_gadget_step (te := te) (hg _).2.2.1 hb'
            (Nat.sub_one_lt_of_lt hD)
          refine ⟨l₀, h4, ?_⟩
          rw [h2, h3]
          simp only [cphase, h1]
          omega
        · obtain ⟨l₀, h2, h3, h4⟩ := exists_ec_step (tg := tg) he3 k hz (q := te i - 1) (by
            have := he1 i
            omega)
          refine ⟨l₀, h4, ?_⟩
          rw [h2, h3]
          simp only [cphase, csrc]
          omega

end Compile

/-! ### Concatenations -/

section Levels

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb]
  [DecidableEq Rb] [Nonempty W] [Fintype Sc] [DecidableEq Sc] {Out : Type}

omit [Nonempty W] [Fintype Sc] [DecidableEq Sc] in
/-- **A gadget in time steps acts on every system of its blocks.** -/
theorem InTimeSteps.exists_mem_gpos {K : Kit A' A W Sc Rb} (hK : K.InTimeSteps id) (σ : A'.Sh)
    (x : Fin (A'.ar σ) × W) : ∃ i, x ∈ univ.map (K.gpos σ i) := by
  obtain ⟨D, te, tg, ⟨h, -⟩, hg⟩ := hK
  obtain ⟨i, -, hi⟩ := (hg σ).2.2.1 x 0 ((Nat.zero_le _).trans_lt (h 0))
  rw [Prod.map_id, image_id] at hi
  exact ⟨i, hi⟩

/-- **The simulation of a circuit in time steps is a circuit in time steps**, wait locations
included (Gottesman, Definitions 10.1, 10.6), if the gadgets run in time steps. -/
theorem InTimeSteps.ftSpec {K : Kit A' A W Sc Rb} (hK : K.InTimeSteps id) {s : KSpec A' Out}
    (hs : s.InTimeSteps) : (K.ftSpec s).InTimeSteps := by
  obtain ⟨τ, h1, h2⟩ := hs
  obtain ⟨τ', _, h3, h4, -⟩ := hK.compile h1 h2
  exact ⟨τ', h3, h4⟩

/-- **Every level of the concatenation runs in time steps**, wait locations included. -/
theorem InTimeSteps.towerF [Inhabited Lb] {K : Kit A A W Sc Rb} (hK : K.InTimeSteps id)
    {s : KSpec A Out} (hs : s.InTimeSteps) : ∀ l, (K.towerF s l).InTimeSteps
  | 0 => hs
  | l + 1 => hK.ftSpec (hK.towerF hs l)

/-- **The simulation by the gadget tables of several levels runs in time steps**, wait locations
included. -/
theorem inTimeSteps_levSeq {Lb : ℕ → Type} [∀ m, Fintype (Lb m)] [∀ m, DecidableEq (Lb m)]
    {A : ∀ m, Alphabet (Lb m)} {W Sc Rb : ℕ → Type} [∀ m, Fintype (W m)] [∀ m, DecidableEq (W m)]
    [∀ m, Fintype (Rb m)] [∀ m, DecidableEq (Rb m)] [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)]
    [∀ m, DecidableEq (Sc m)] {K : ∀ m, Kit (A (m + 1)) (A m) (W m) (Sc m) (Rb m)}
    (hK : ∀ m, (K m).InTimeSteps id) :
    ∀ L {s : KSpec (A L) Out}, s.InTimeSteps → (levSeq K L s).InTimeSteps
  | 0, _, hs => hs
  | L + 1, _, hs => inTimeSteps_levSeq hK L ((hK L).ftSpec hs)

end Levels

/-! ### Registers -/

section Registers

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb}

/-- **A circuit in time steps as a circuit on registers** runs in the same time steps. -/
theorem KSpec.InTimeSteps.toReg {lam : Type} [Fintype lam] [DecidableEq lam] [Inhabited Lb]
    {Out : Type} {s : KSpec A Out} (hs : s.InTimeSteps) (j₀ : lam) : (s.toReg j₀).InTimeSteps :=
  hs

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {W Vb Sc Rb : Type} [Fintype W] [DecidableEq W]
  [Fintype Vb] [DecidableEq Vb] [Fintype Rb] [DecidableEq Rb] {V V' Mm : Type} [Fintype V]
  [DecidableEq V] [Fintype V'] [DecidableEq V'] {n : ℕ}

omit [Fintype V] [Fintype V'] [DecidableEq V'] [Fintype Λ] [DecidableEq Λ] in
/-- The registers of a location after the grouping of the systems. -/
theorem map_regPos (f : V' ≃ V × Λ) {m : ℕ} (e : Fin m ↪ V') :
    univ.map (regPos f e) = (univ.map e).image fun v => (f v).1 := by
  classical
  have h : (univ.map e).image (fun v => (f v).1) = regSet f e := by
    rw [map_eq_image, image_image]
    rfl
  rw [h]
  ext w
  refine ⟨fun hw => ?_, fun hw => mem_map.2 ⟨(regSet f e).equivFin ⟨w, hw⟩, mem_univ _, by
    simp [regPos]⟩⟩
  obtain ⟨a, -, rfl⟩ := mem_map.1 hw
  exact ((regSet f e).equivFin.symm a).property

omit [Fintype V] [Fintype V'] [DecidableEq V'] in
/-- A schedule of a program with its systems grouped into registers. -/
theorem Prog.IsSched.regroup [Nonempty Lb] {P : Prog A V' Mm n} (f : V' ≃ V × Λ)
    {τ : Fin (n + 2) → ℕ} (h : P.IsSched (fun v => (f v).1) τ) : (P.regroup f).IsSched id τ := by
  have e : ∀ i, (P.regroup f).blk i = (P.blk i).image fun v => (f v).1 := fun i =>
    map_regPos f (P.pos i)
  refine fun i j hij hle => ⟨?_, (h i j hij hle).2⟩
  rw [image_id, image_id, e, e]
  exact (h i j hij hle).1

/-- **Grouping the systems of a gadget table into registers**: if in every time step every register
is in a location, the table on the registers runs in the same time steps. -/
theorem InTimeSteps.regroup [Nonempty Lb] [Nonempty Λ] {K : Kit A' A Vb Sc Rb} (e : Vb ≃ W × Λ)
    (hK : K.InTimeSteps fun v => (e v).1) : (K.regroup e).InTimeSteps id := by
  obtain ⟨D, te, tg, ⟨h1, h2, h3⟩, hg⟩ := hK
  refine ⟨D, te, tg, ⟨h1, h2.regroup e, fun c q hq => ?_⟩, fun σ => ⟨(hg σ).1, fun p => ?_,
    fun x q hq => ?_, (hg σ).2.2.2⟩⟩
  · obtain ⟨i, hi, h⟩ := h3 (e.symm (c, Classical.arbitrary Λ)) q hq
    refine ⟨i, hi, ?_⟩
    rw [image_id]
    refine ((map_regPos e (K.ec.pos i)).symm ▸ ?_ : c ∈ univ.map (regPos e (K.ec.pos i)))
    simpa [Prog.blk] using h
  · exact ((hg σ).2.1 p).regroup (blkE e _)
  · obtain ⟨i, hi, h⟩ := (hg σ).2.2.1 (x.1, e.symm (x.2, Classical.arbitrary Λ)) q hq
    refine ⟨i, hi, ?_⟩
    rw [Prod.map_id, image_id]
    refine ((map_regPos (blkE e _) (K.gpos σ i)).symm ▸ ?_ :
      x ∈ univ.map (regPos (blkE e _) (K.gpos σ i)))
    obtain ⟨v, hv, h⟩ := mem_image.1 h
    refine mem_image.2 ⟨v, hv, h.trans ?_⟩
    simp

end Registers

end Kit

end HilbertMB

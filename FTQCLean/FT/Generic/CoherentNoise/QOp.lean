/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.DistSpec
import FTQCLean.FT.Generic.CoherentNoise.Slices

/-!
# Fault runs of circuits of the qubit family

Gottesman, Section 15.8.3, Lemma 15.7, for circuits whose locations are those of `MemEC.QOp`: the
fault runs through a list of such locations (`Kit.LocData.ops`), written without the shapes of the
alphabet. A step of a run is a location, whether it is faulty, and the bit its outcome shows; the
operators of a run with given bits form a space of matrices, the memory after it is a function of
the bits.

## Main definitions

* `MemEC.QOp.bit`, `MemEC.QOp.next`, `MemEC.QOp.sp`: the bit shown by an outcome, the memory after a
  bit, the operators that a location may perform with a given bit.
* `MemEC.runMem`, `MemEC.runOps`: the memory and the operators of a run.
* `MemEC.QOp.IsPlaced`: a location is another one placed on other qubits.

## Main statements

* `SteaneKit.ops_eq_runOps`: the fault runs over the alphabet are those of the locations `QOp`.
* `MemEC.runOps_placed`: the runs of placed locations are the placed runs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip BlockCode SteaneCh Kit

namespace MemEC

namespace QOp

section Bits

variable {V R : Type}

/-- **The bit shown by an outcome**: the measured bit, and `0` for a location that is not a
measurement. -/
def bit : (a : QOp V R) → a.O → F2
  | prep _, _ => 0
  | had _, _ => 0
  | cx _ _, _ => 0
  | meas _ _, o => o
  | measX _ _, o => o
  | pauli _ _, _ => 0
  | phase _ _, _ => 0
  | inj _, _ => 0

/-- **The memory after a location that shows the bit `x`.** -/
def next : QOp V R → R → F2 → R
  | meas _ w, r, x => w r x
  | measX _ w, r, x => w r x
  | prep _, r, _ => r
  | had _, r, _ => r
  | cx _ _, r, _ => r
  | pauli _ _, r, _ => r
  | phase _ _, r, _ => r
  | inj _, r, _ => r

theorem upd_eq_next : ∀ (a : QOp V R) (r : R) (o : a.O), a.upd r o = a.next r (a.bit o)
  | prep _, _, _ => rfl
  | had _, _, _ => rfl
  | cx _ _, _, _ => rfl
  | meas _ _, _, _ => rfl
  | measX _ _, _, _ => rfl
  | pauli _ _, _, _ => rfl
  | phase _ _, _, _ => rfl
  | inj _, _, _ => rfl

theorem next_of_noMeas : ∀ {a : QOp V R}, a.NoMeas → ∀ (r : R) (x : F2), a.next r x = r
  | prep _, _, _, _ => rfl
  | had _, _, _, _ => rfl
  | cx _ _, _, _, _ => rfl
  | meas _ _, h, _, _ => absurd h id
  | measX _ _, h, _, _ => absurd h id
  | pauli _ _, _, _, _ => rfl
  | phase _ _, _, _, _ => rfl
  | inj _, _, _, _ => rfl

theorem bit_of_noMeas : ∀ {a : QOp V R}, a.NoMeas → ∀ o : a.O, a.bit o = 0
  | prep _, _, _ => rfl
  | had _, _, _ => rfl
  | cx _ _, _, _ => rfl
  | meas _ _, h, _ => absurd h id
  | measX _ _, h, _ => absurd h id
  | pauli _ _, _, _ => rfl
  | phase _ _, _, _ => rfl
  | inj _, _, _ => rfl

/-- **A bit that a location can show**: any bit for a measurement, `0` otherwise. -/
def CanShow (a : QOp V R) (x : F2) : Prop := a.NoMeas → x = 0

theorem canShow_bit (a : QOp V R) (o : a.O) : a.CanShow (a.bit o) := fun h => bit_of_noMeas h o

end Bits

section Sp

variable {V R : Type} [Fintype V] [DecidableEq V]

/-- **The operators that a location may perform** when it shows the bit `x`, the memory being `r`:
any operator on its qubits if it is faulty (`F`), and otherwise the combinations of the Kraus
operators of its outcomes with the bit `x`. -/
noncomputable def sp (a : QOp V R) (F : Prop) (r : R) (x : F2) :
    Submodule ℂ (Matrix (V → F2) (V → F2) ℂ) :=
  Submodule.span ℂ {N | (F ∧ Matrix.IsSupportedOn (X := fun _ : V => F2) N a.supp) ∨
    ∃ o, a.bit o = x ∧ N = a.gate r o}

theorem mem_sp_of_fault {a : QOp V R} {F : Prop} (hF : F) {r : R} {x : F2}
    {N : Matrix (V → F2) (V → F2) ℂ}
    (hN : Matrix.IsSupportedOn (X := fun _ : V => F2) N a.supp) : N ∈ a.sp F r x :=
  Submodule.subset_span (Or.inl ⟨hF, hN⟩)

theorem gate_mem_sp (a : QOp V R) (F : Prop) (r : R) (o : a.O) :
    a.gate r o ∈ a.sp F r (a.bit o) :=
  Submodule.subset_span (Or.inr ⟨o, rfl, rfl⟩)

/-- **The operators of a location act on its qubits.** -/
theorem isSupportedOn_of_mem_sp {a : QOp V R} {F : Prop} {r : R} {x : F2}
    {N : Matrix (V → F2) (V → F2) ℂ} (hN : N ∈ a.sp F r x) :
    Matrix.IsSupportedOn (X := fun _ : V => F2) N a.supp := by
  induction hN using Submodule.span_induction with
  | mem N hN =>
    rcases hN with ⟨-, hN⟩ | ⟨o, -, rfl⟩
    · exact hN
    · exact a.isSupportedOn_gate r o
  | zero => exact Matrix.IsSupportedOn.zero _
  | add N N' _ _ h h' => exact h.add h'
  | smul c N _ h => exact h.smul c

theorem sp_mono {a : QOp V R} {F F' : Prop} (h : F → F') (r : R) (x : F2) :
    a.sp F r x ≤ a.sp F' r x :=
  Submodule.span_mono fun _ hN => hN.imp_left fun h' => ⟨h h'.1, h'.2⟩

end Sp

end QOp

/-! ### Runs -/

section Runs

variable {V R : Type}

/-- **A step of a run**: a location, whether it is faulty, and the bit it shows. -/
abbrev Step (V R : Type) : Type := QOp V R × Prop × F2

/-- The memory after a list of steps. -/
def runMem (l : List (Step V R)) (r : R) : R :=
  l.foldl (fun r s => s.1.next r s.2.2) r

theorem runMem_nil (r : R) : runMem ([] : List (Step V R)) r = r := rfl

theorem runMem_cons (s : Step V R) (l : List (Step V R)) (r : R) :
    runMem (s :: l) r = runMem l (s.1.next r s.2.2) := rfl

theorem runMem_append (l l' : List (Step V R)) (r : R) :
    runMem (l ++ l') r = runMem l' (runMem l r) :=
  List.foldl_append

/-- A run without measurements keeps the memory. -/
theorem runMem_of_noMeas : ∀ {l : List (Step V R)}, (∀ s ∈ l, s.1.NoMeas) → ∀ r, runMem l r = r
  | [], _, _ => rfl
  | s :: l, h, r => by
    rw [runMem_cons, QOp.next_of_noMeas (h s List.mem_cons_self),
      runMem_of_noMeas fun s' hs' => h s' (List.mem_cons_of_mem _ hs')]

variable [Fintype V] [DecidableEq V]

/-- **The operators of the runs through a list of steps**, the memory being `r` before the first
one: the span of the products, in time order, of the operators of the steps. -/
noncomputable def runOps : List (Step V R) → R → Submodule ℂ (Matrix (V → F2) (V → F2) ℂ)
  | [], _ => 1
  | s :: l, r => runOps l (s.1.next r s.2.2) * s.1.sp s.2.1 r s.2.2

theorem runOps_nil (r : R) : runOps ([] : List (Step V R)) r = 1 := rfl

theorem runOps_cons (s : Step V R) (l : List (Step V R)) (r : R) :
    runOps (s :: l) r = runOps l (s.1.next r s.2.2) * s.1.sp s.2.1 r s.2.2 := rfl

theorem runOps_singleton (s : Step V R) (r : R) : runOps [s] r = s.1.sp s.2.1 r s.2.2 :=
  one_mul _

theorem runOps_append : ∀ (l l' : List (Step V R)) (r : R),
    runOps (l ++ l') r = runOps l' (runMem l r) * runOps l r
  | [], _, _ => (mul_one _).symm
  | s :: l, l', r => by
    rw [List.cons_append, runOps_cons, runOps_cons, runOps_append l l', mul_assoc]
    rfl

/-- **The operators of a run act on the qubits of its locations.** -/
theorem isSupportedOn_of_mem_runOps {S : Finset V} : ∀ {l : List (Step V R)},
    (∀ s ∈ l, s.1.supp ⊆ S) → ∀ {r : R} {N : Matrix (V → F2) (V → F2) ℂ}, N ∈ runOps l r →
      Matrix.IsSupportedOn (X := fun _ : V => F2) N S
  | [], _, _, N, hN => by
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hN
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Matrix.isSupportedOn_one S).smul c
  | s :: l, h, _, _, hN => Submodule.mul_induction_on hN
      (fun _ hM _ hM' => (isSupportedOn_of_mem_runOps
        (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')) hM).mul
          ((QOp.isSupportedOn_of_mem_sp hM').mono (h s List.mem_cons_self)))
      fun _ _ h h' => h.add h'

/-- **A run of trivial steps** performs only multiples of the identity. -/
theorem runOps_le_one : ∀ {l : List (Step V R)}, (∀ s ∈ l, ∀ r, s.1.sp s.2.1 r s.2.2 ≤ 1) →
    ∀ r, runOps l r ≤ 1
  | [], _, _ => le_rfl
  | s :: _, h, r => (mul_le_mul' (runOps_le_one
      (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')) _) (h s List.mem_cons_self r)).trans
        (mul_one _).le

end Runs

/-! ### Placed locations -/

section Placed

variable {V V' R R' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

/-- **The location `a'` is `a` placed along `ι`**, its controls and its records read through `ρ`. -/
def QOp.IsPlaced (ι : V ↪ V') (ρ : R' → R) : QOp V R → QOp V' R' → Prop
  | .prep q, .prep q' => q' = ι q
  | .had q, .had q' => q' = ι q
  | .cx a b, .cx a' b' => a' = ι a ∧ b' = ι b
  | .meas q w, .meas q' w' => q' = ι q ∧ ∀ r x, ρ (w' r x) = w (ρ r) x
  | .measX q w, .measX q' w' => q' = ι q ∧ ∀ r x, ρ (w' r x) = w (ρ r) x
  | .pauli q f, .pauli q' f' => q' = ι q ∧ ∀ r, f' r = f (ρ r)
  | .phase q f, .phase q' f' => q' = ι q ∧ ∀ r, f' r = f (ρ r)
  | .inj q, .inj q' => q' = ι q
  | _, _ => False

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] in
/-- The memory after a placed location. -/
theorem QOp.IsPlaced.next {ι : V ↪ V'} {ρ : R' → R} {a : QOp V R} {a' : QOp V' R'}
    (h : a.IsPlaced ι ρ a') (r : R') (x : F2) : ρ (a'.next r x) = a.next (ρ r) x := by
  cases a <;> cases a' <;> first | exact False.elim h | exact h.2 r x | rfl

omit [Fintype V] [Fintype V'] in
theorem QOp.IsPlaced.supp {ι : V ↪ V'} {ρ : R' → R} {a : QOp V R} {a' : QOp V' R'}
    (h : a.IsPlaced ι ρ a') : a'.supp = a.supp.map ι := by
  cases a <;> cases a' <;> first
    | exact False.elim h
    | (obtain ⟨rfl, rfl⟩ := h; simp [QOp.supp])
    | (obtain ⟨rfl, -⟩ := h; simp [QOp.supp])

omit [DecidableEq V] in
/-- **An operator supported on the image of `S`** is an operator on `S` placed along the
embedding. -/
theorem exists_lift_of_isSupportedOn (ι : V ↪ V') {S : Finset V}
    {N' : Matrix (V' → F2) (V' → F2) ℂ}
    (h : Matrix.IsSupportedOn (X := fun _ : V' => F2) N' (S.map ι)) :
    ∃ N : Matrix (V → F2) (V → F2) ℂ,
      Matrix.IsSupportedOn (X := fun _ : V => F2) N S ∧ lift ι N = N' := by
  let g : (V → F2) → V' → F2 := fun x => Function.extend ι x 0
  have hg : ∀ x v, g x (ι v) = x v := fun x v => ι.injective.extend_apply x 0 v
  have hg' : ∀ x b, (∀ v, ι v ≠ b) → g x b = 0 := fun x b hb =>
    Function.extend_apply' x (0 : V' → F2) b fun ⟨v, hv⟩ => hb v hv
  have hout : ∀ x y b, (∀ v ∉ S, x v = y v) → b ∉ S.map ι → g x b = g y b := by
    intro x y b hxy hb
    by_cases hr : ∃ v, ι v = b
    · obtain ⟨v, rfl⟩ := hr
      rw [hg, hg]
      exact hxy v fun hv => hb (mem_map_of_mem ι hv)
    · push Not at hr
      rw [hg' x b hr, hg' y b hr]
  refine ⟨Matrix.of fun x y => N' (g x) (g y), ⟨fun x y ⟨v, hv, hne⟩ => ?_,
    fun x y x' y' h1 h2 h3 h4 => ?_⟩, ?_⟩
  · refine h.1 _ _ ⟨ι v, fun hm => hv ?_, by rw [hg, hg]; exact hne⟩
    obtain ⟨v', hv', he⟩ := mem_map.1 hm
    rwa [← ι.injective he]
  · refine h.2 _ _ _ _ (fun b hb => ?_) (fun b hb => ?_) (fun b hb => hout _ _ b h3 hb)
      fun b hb => hout _ _ b h4 hb
    · obtain ⟨v, hv, rfl⟩ := mem_map.1 hb
      rw [hg, hg]
      exact h1 v hv
    · obtain ⟨v, hv, rfl⟩ := mem_map.1 hb
      rw [hg, hg]
      exact h2 v hv
  · ext σ τ
    rw [lift_apply]
    split_ifs with hd
    · refine h.apply_eq (fun b hb => ?_) (fun b hb => ?_) fun b hb => ?_
      · obtain ⟨v, -, rfl⟩ := mem_map.1 hb
        exact hg _ v
      · obtain ⟨v, -, rfl⟩ := mem_map.1 hb
        exact hg _ v
      · by_cases hr : ∃ v, ι v = b
        · obtain ⟨v, rfl⟩ := hr
          exact iff_of_eq (congrArg₂ (· = ·) (hg _ v) (hg _ v))
        · push Not at hr
          exact iff_of_true ((hg' _ b hr).trans (hg' _ b hr).symm) (hd b hr)
    · push Not at hd
      obtain ⟨b, hb, hne⟩ := hd
      refine (h.1 σ τ ⟨b, fun hm => ?_, hne⟩).symm
      obtain ⟨v, -, rfl⟩ := mem_map.1 hm
      exact hb v rfl

/-- **The instrument of a placed location is the placed instrument**, outcome by outcome. -/
theorem QOp.IsPlaced.gate {ι : V ↪ V'} {ρ : R' → R} {a : QOp V R} {a' : QOp V' R'}
    (h : a.IsPlaced ι ρ a') (r : R') (N : Matrix (V' → F2) (V' → F2) ℂ) (x : F2) :
    (∃ o, a'.bit o = x ∧ N = a'.gate r o) ↔
      ∃ o, a.bit o = x ∧ N = lift ι (a.gate (ρ r) o) := by
  have hp : ∀ q u, place1 (ι q) u = lift ι (place1 q u) := fun q u =>
    (liftI_place1 ι.injective q u).symm.trans (SteaneKit.lift_eq_liftI ι _).symm
  have hc : ∀ q q', cxQ (ι q) (ι q') = lift ι (cxQ q q') := fun q q' =>
    (liftI_cxQ ι.injective q q').symm.trans (SteaneKit.lift_eq_liftI ι _).symm
  cases a <;> cases a' <;> first
    | exact False.elim h
    | (obtain ⟨rfl, rfl⟩ := h
       simp only [QOp.gate, hc]
       exact Iff.rfl)
    | (obtain ⟨rfl, h⟩ := h
       simp only [QOp.gate, h, hp]
       exact Iff.rfl)
    | (obtain rfl := h
       simp only [QOp.gate, hp]
       exact Iff.rfl)

/-- **The operators of a placed location are the placed operators.** -/
theorem QOp.IsPlaced.sp {ι : V ↪ V'} {ρ : R' → R} {a : QOp V R} {a' : QOp V' R'}
    (h : a.IsPlaced ι ρ a') (F : Prop) (r : R') (x : F2) :
    a'.sp F r x = (a.sp F (ρ r) x).map (liftA ι).toLinearMap := by
  rw [QOp.sp, QOp.sp, Submodule.map_span]
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq, Set.mem_image, h.gate, h.supp]
  constructor
  · rintro (⟨hF, hN⟩ | ⟨o, ho, rfl⟩)
    · obtain ⟨N₀, h₀, rfl⟩ := exists_lift_of_isSupportedOn ι hN
      exact ⟨N₀, Or.inl ⟨hF, h₀⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨o, ho, rfl⟩, rfl⟩
  · rintro ⟨N, ⟨hF, hN⟩ | ⟨o, ho, rfl⟩, rfl⟩
    · refine Or.inl ⟨hF, ?_⟩
      change Matrix.IsSupportedOn (X := fun _ : V' => F2) (lift ι N) (a.supp.map ι)
      rw [SteaneKit.lift_eq_liftI]
      exact isSupportedOn_liftI ι.injective hN
    · exact Or.inr ⟨o, ho, rfl⟩

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] in
/-- The memory after a run of placed locations. -/
theorem runMem_placed {ι : V ↪ V'} {ρ : R' → R} : ∀ {l : List (Step V R)} {l' : List (Step V' R')},
    List.Forall₂ (fun s s' => s.1.IsPlaced ι ρ s'.1 ∧ s'.2 = s.2) l l' → ∀ r,
      ρ (runMem l' r) = runMem l (ρ r)
  | [], [], _, _ => rfl
  | s :: l, s' :: l', .cons ⟨h, he⟩ hl, r => by
    rw [runMem_cons, runMem_cons, runMem_placed hl, h.next, he]

/-- **The runs of placed locations are the placed runs**, with the memory read through `ρ`. -/
theorem runOps_placed {ι : V ↪ V'} {ρ : R' → R} : ∀ {l : List (Step V R)} {l' : List (Step V' R')},
    List.Forall₂ (fun s s' => s.1.IsPlaced ι ρ s'.1 ∧ s'.2 = s.2) l l' → ∀ r,
      runOps l' r = (runOps l (ρ r)).map (liftA ι).toLinearMap ∧
        ρ (runMem l' r) = runMem l (ρ r)
  | [], [], _, _ => ⟨(Submodule.map_one _).symm, rfl⟩
  | s :: l, s' :: l', .cons ⟨h, he⟩ hl, r => by
    obtain ⟨h1, h2⟩ := runOps_placed hl (s'.1.next r s'.2.2)
    rw [h.next, he] at h1 h2
    refine ⟨?_, by rw [runMem_cons, runMem_cons, he, h2]⟩
    rw [runOps_cons, runOps_cons, Submodule.map_mul, he, h1, h.sp]

end Placed

end MemEC

/-! ### The locations of the alphabet -/

namespace SteaneKit

open MemEC

variable {u : Prop}

/-- **The bit of a visible outcome.** -/
def ovb : ∀ σ : SSh u, σ.Ov → F2
  | .prep, _ => 0
  | .had, _ => 0
  | .cx, _ => 0
  | .measZ, v => v
  | .measX, v => v
  | .pauli, _ => 0
  | .phase, _ => 0
  | .inj _, _ => 0

theorem ovb_injective : ∀ σ : SSh u, Function.Injective (ovb σ)
  | .prep => fun _ _ _ => rfl
  | .had => fun _ _ _ => rfl
  | .cx => fun _ _ _ => rfl
  | .measZ => fun _ _ h => h
  | .measX => fun _ _ h => h
  | .pauli => fun _ _ _ => rfl
  | .phase => fun _ _ _ => rfl
  | .inj _ => fun _ _ _ => rfl

section Loc

variable {V R : Type}

theorem bit_toO : ∀ (a : QOp V R) (h : InjOK u a) (o : (shOf a h).O),
    a.bit (toO a h o) = ovb _ (SSh.vis _ o)
  | .prep _, _, _ => rfl
  | .had _, _, _ => rfl
  | .cx _ _, _, _ => rfl
  | .meas _ _, _, _ => rfl
  | .measX _ _, _, _ => rfl
  | .pauli _ _, _, _ => rfl
  | .phase _ _, _, _ => rfl
  | .inj _, _, _ => rfl

theorem updOf_eq_next : ∀ (a : QOp V R) (h : InjOK u a) (r : R) (v : (shOf a h).Ov),
    updOf a h r v = a.next r (ovb _ v)
  | .prep _, _, _, _ => rfl
  | .had _, _, _, _ => rfl
  | .cx _ _, _, _, _ => rfl
  | .meas _ _, _, _, _ => rfl
  | .measX _ _, _, _, _ => rfl
  | .pauli _ _, _, _, _ => rfl
  | .phase _ _, _, _, _ => rfl
  | .inj _, _, _, _ => rfl

/-- The bit of a visible outcome is one the location can show. -/
theorem canShow_ovb : ∀ (a : QOp V R) (h : InjOK u a) (v : (shOf a h).Ov),
    a.CanShow (ovb _ v)
  | .prep _, _, _ => fun _ => rfl
  | .had _, _, _ => fun _ => rfl
  | .cx _ _, _, _ => fun _ => rfl
  | .meas _ _, _, _ => fun h => absurd h id
  | .measX _ _, _, _ => fun h => absurd h id
  | .pauli _ _, _, _ => fun _ => rfl
  | .phase _ _, _, _ => fun _ => rfl
  | .inj _, _, _ => fun _ => rfl

/-- **Every bit a location can show is shown by an outcome of its shape.** -/
theorem exists_ovb_eq : ∀ (a : QOp V R) (h : InjOK u a) {x : F2}, a.CanShow x →
    ∃ o : (shOf a h).O, ovb _ (SSh.vis _ o) = x
  | .prep _, _, _, hx => ⟨(0 : F2), (hx trivial).symm⟩
  | .had _, _, _, hx => ⟨(), (hx trivial).symm⟩
  | .cx _ _, _, _, hx => ⟨(), (hx trivial).symm⟩
  | .meas _ _, _, x, _ => ⟨x, rfl⟩
  | .measX _ _, _, x, _ => ⟨x, rfl⟩
  | .pauli _ _, _, _, hx => ⟨(), (hx trivial).symm⟩
  | .phase _ _, _, _, hx => ⟨(), (hx trivial).symm⟩
  | .inj _, _, _, hx => ⟨(0 : F2), (hx trivial).symm⟩

variable [Fintype V] [DecidableEq V]

/-- **The operators of a location of the alphabet are those of the location `QOp`.** -/
theorem locSp_shOf (a : QOp V R) (h : InjOK u a) (hc : MemTower.CxNe a) (F : Prop) (r : R)
    (v : (shOf a h).Ov) :
    (Kit.locSp (A := alphabet u) (shOf a h) F (selOf a h r) v).map
      (liftA (posOf a h hc)).toLinearMap = a.sp F r (ovb _ v) := by
  by_cases hF : F
  · ext N
    refine (Kit.mem_locSp_map_iff_of_fault (A := alphabet u) (posOf a h hc) hF _ v N).trans ?_
    exact (iff_of_eq (congrArg (Matrix.IsSupportedOn (X := fun _ : V => F2) N)
      (map_posOf a h hc))).trans ⟨QOp.mem_sp_of_fault hF, QOp.isSupportedOn_of_mem_sp⟩
  · refine (Submodule.map_span _ _).trans ?_
    unfold QOp.sp
    congr 1
    ext N
    simp only [Set.mem_ofPred_eq, hF, false_and, false_or]
    constructor
    · rintro ⟨_, ⟨o, ho, rfl⟩, rfl⟩
      exact ⟨toO a h o, (bit_toO a h o).trans (congrArg _ ho), lift_gate_shOf a h hc r o⟩
    · rintro ⟨o, ho, rfl⟩
      refine ⟨_, ⟨ofO a h o, ovb_injective _ ?_, rfl⟩, ?_⟩
      · refine Eq.trans ?_ ho
        exact (bit_toO a h _).symm.trans (congrArg a.bit (toO_ofO a h o))
      · exact (lift_gate_shOf a h hc r _).trans (congrArg (a.gate r) (toO_ofO a h o))

end Loc

section Data

variable {V R Mm I : Type} [Fintype V] [DecidableEq V] {D : LocData (alphabet u) V Mm I}
  {q : I → QOp V R} (π : Mm → R)

omit [Fintype V] [DecidableEq V] in
/-- The memory of a run over the alphabet is that of the run of the locations `QOp`. -/
theorem memL_eq_runMem
    (hu : ∀ i m v, π (D.upd i m v) = (q i).next (π m) (ovb (D.sh i) v)) (F : I → Prop)
    (v : ∀ i, (alphabet u).Ov (D.sh i)) : ∀ (l : List I) (m : Mm),
    π (D.memL v l m) = runMem (l.map fun i => (q i, F i, ovb (D.sh i) (v i))) (π m)
  | [], _ => rfl
  | i :: l, m => by
    rw [List.map_cons, runMem_cons, ← hu]
    exact memL_eq_runMem hu F v l _

/-- **The fault runs over the alphabet are those of the locations `QOp`**, for locations of the
alphabet given by the locations `q i`, with the memory read through `π`. -/
theorem ops_eq_runOps
    (hs : ∀ i m (F : Prop) v, (Kit.locSp (D.sh i) F (D.sel i m) v).map
      (liftA (D.pos i)).toLinearMap = (q i).sp F (π m) (ovb (D.sh i) v))
    (hu : ∀ i m v, π (D.upd i m v) = (q i).next (π m) (ovb (D.sh i) v)) (F : I → Prop)
    (v : ∀ i, (alphabet u).Ov (D.sh i)) : ∀ (l : List I) (m : Mm),
    D.ops F v l m = runOps (l.map fun i => (q i, F i, ovb (D.sh i) (v i))) (π m)
  | [], _ => rfl
  | i :: l, m => by
    rw [List.map_cons, runOps_cons, LocData.ops_cons, hs, ← hu, ops_eq_runOps hs hu F v l]

end Data

end SteaneKit

end HilbertMB

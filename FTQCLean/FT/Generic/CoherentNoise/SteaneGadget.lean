/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Steane.Kit
import FTQCLean.FT.Generic.CoherentNoise.Segment
import FTQCLean.FT.Generic.CoherentNoise.Blocks
import FTQCLean.FT.ExRec.Hilbert.Memory.RectsReadout

/-!
# The gadgets of the compiled circuits of the qubit family are those of the Steane kit

Gottesman, Definitions 10.5, 10.6 and Section 15.8.3. The compilation of the circuits of the qubit
family writes the gadget and the error correction of every location as a list of locations. Location
by location these are the gadgets of the Steane kit, placed on the blocks of the location: the
operators of the runs through them agree, and so do the memories, the decoded memory of the
compiled circuit being the memory of the circuit. The encoded inputs are the same.

## Main statements

* `SteaneKit.encIn_eq_encInput`: the encoded inputs agree.
* `SteaneKit.isPlaced_gq`, `SteaneKit.isPlaced_ecQ`: the locations of the gadgets agree.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definitions 10.5, 10.6; Section 15.8.3, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip BlockCode SteaneCh Kit

namespace MemEC

/-- A location of a gadget read through one embedding after another. -/
theorem isPlaced_conv_comp {α V V' R : Type} [DecidableEq V] [DecidableEq V'] (ι : V ↪ V')
    (j : α → V) (rd : (V → F2) → R) (a : QOp α R) :
    (MemTower.conv j rd a).op.IsPlaced ι (fun m => m ∘ ι)
      (MemTower.conv (ι ∘ j) (fun m => rd (m ∘ ι)) a).op := by
  cases a with
  | cx _ _ => exact ⟨rfl, rfl⟩
  | meas x w => exact ⟨rfl, fun r o => Function.update_comp_eq_of_injective r ι.injective (j x) o⟩
  | measX x w => exact ⟨rfl, fun r o => Function.update_comp_eq_of_injective r ι.injective (j x) o⟩
  | pauli _ _ => exact ⟨rfl, fun _ => rfl⟩
  | phase _ _ => exact ⟨rfl, fun _ => rfl⟩
  | _ => exact rfl

end MemEC

namespace MemTower

open MemEC

namespace QK

variable {V : Type} [DecidableEq V]

/-- A location keeps the slots it does not write. -/
theorem next_apply_of_notMem (a : QK V) (r : V → F2) (b : F2) {x : V} (hx : x ∉ a.wr) :
    a.op.next r b x = r x := by
  cases a with
  | measZ q => exact Function.update_of_ne (fun h => hx (mem_singleton.2 h)) _ _
  | measX q => exact Function.update_of_ne (fun h => hx (mem_singleton.2 h)) _ _
  | _ => rfl

end QK

/-- A run keeps the slots that its locations do not write. -/
theorem runMem_apply_of_notMem {V I : Type} [DecidableEq V] (k : I → QK V) (F : I → Prop)
    (b : I → F2) {x : V} : ∀ {l : List I}, (∀ i ∈ l, x ∉ (k i).wr) → ∀ r : V → F2,
      runMem (l.map fun i => ((k i).op, F i, b i)) r x = r x
  | [], _, _ => rfl
  | i :: l, h, r => by
    rw [List.map_cons, runMem_cons,
      runMem_apply_of_notMem k F b (fun i' hi' => h i' (List.mem_cons_of_mem _ hi'))]
    exact QK.next_apply_of_notMem (k i) r (b i) (h i List.mem_cons_self)

end MemTower

namespace SteaneKit

open MemEC MemTower

variable {u : Prop}

/-! ### The encoded inputs -/

section Input

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The \*-decoder of a block of the Steane kit is that of the data qubits, the workspace
unchanged. -/
theorem steaneCode_D (l : F2) (s : κS → F2) (w : MemTower.QSpec.WSM) (σ : MQ → F2) :
    steaneCode.D (l, (s, w)) σ = sCodeF.D (l, s) (eqW σ).1 * if w = (eqW σ).2 then 1 else 0 :=
  rfl

omit [Fintype Q] [DecidableEq Q] in
/-- The workspace of the blocks is in the zero state when that of every block is. -/
theorem wsZero_iff (σ : Q × MQ → F2) : WsZero σ ↔ ∀ q, (eqW fun x => σ (q, x)).2 = 0 := by
  constructor
  · intro h q
    refine Prod.ext (funext fun i => h q (.inl (1, i)) fun i' h' => ?_)
      (Prod.ext (funext fun i => h q (.inl (2, i)) fun i' h' => ?_)
        (funext fun p => h q (.inr p) fun i' h' => ?_))
    · exact absurd (congrArg Prod.fst (Sum.inl_injective h')) (show (1 : Fin 3) ≠ 0 by decide)
    · exact absurd (congrArg Prod.fst (Sum.inl_injective h')) (show (2 : Fin 3) ≠ 0 by decide)
    · exact absurd h' (by simp [dq])
  · rintro h q (⟨c, i⟩ | p) hx
    · fin_cases c
      · exact absurd rfl (hx i)
      · exact congrFun (congrArg Prod.fst (h q)) i
      · exact congrFun (congrArg (fun w : MemTower.QSpec.WSM => w.2.1) (h q)) i
    · exact congrFun (congrArg (fun w : MemTower.QSpec.WSM => w.2.2) (h q)) p

/-- **The encoded input of the Steane kit is that of the compilation of the qubit family.** -/
theorem encIn_eq_encInput (ψ : (Q → F2) → ℂ) : (steaneKit u).encIn ψ = encInput ψ := by
  funext σ
  have h1 : (steaneKit u).encIn ψ σ =
      ∑ l : Q → F2, star (∏ q, steaneCode.D (l q, (DepthOne.sCode.zero, 0)) fun x => σ (q, x)) *
        ψ l := by
    change ∑ x : (Q → F2) × (Q → (κS → F2) × MemTower.QSpec.WSM), _ = _
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single fun _ => (DepthOne.sCode.zero, (0 : MemTower.QSpec.WSM))]
    · refine congrArg₂ (· * ·) rfl ?_
      exact (congrArg (ψ l * ·) (ite_eq_left rfl)).trans (mul_one _)
    · intro s _ hs
      refine (congrArg (_ * ·) ?_).trans (mul_zero _)
      exact (congrArg (ψ l * ·) (ite_eq_right hs)).trans (mul_zero _)
    · exact fun h => absurd (mem_univ _) h
  have h2 : ∀ y : Q → Fin 7 → F2, DepthOne.encIn (in1 ψ) y =
      ∑ l : Q → F2, star (∏ q, sCodeF.D (l q, DepthOne.sCode.zero) (y q)) * ψ l := by
    intro y
    change ∑ x : (Q → Fin 1 → F2) × (Q → κS → F2), _ = _
    rw [Fintype.sum_prod_type, ← (e1 (Q := Q)).symm.sum_comp]
    refine sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single fun _ => DepthOne.sCode.zero]
    · refine congrArg₂ (· * ·) rfl ?_
      change ψ l * DepthOne.synZ Q (fun _ => DepthOne.sCode.zero) = ψ l
      rw [DepthOne.synZ, Pi.single_eq_same, mul_one]
    · intro s _ hs
      refine (congrArg (_ * ·) ?_).trans (mul_zero _)
      change ψ l * DepthOne.synZ Q s = 0
      rw [DepthOne.synZ, Pi.single_eq_of_ne hs, mul_zero]
    · exact fun h => absurd (mem_univ _) h
  rw [h1, encInput]
  split_ifs with hw
  · rw [h2]
    refine sum_congr rfl fun l _ => congrArg (star · * ψ l) (prod_congr rfl fun q _ => ?_)
    rw [steaneCode_D, ite_eq_left ((wsZero_iff σ).1 hw q).symm, mul_one]
    rfl
  · rw [wsZero_iff] at hw
    push Not at hw
    obtain ⟨q, hq⟩ := hw
    refine sum_eq_zero fun l _ => ?_
    rw [prod_eq_zero (mem_univ q), star_zero, zero_mul]
    rw [steaneCode_D, ite_eq_right (Ne.symm hq), mul_zero]

end Input

/-! ### The locations of the gadgets -/

section Gadget

variable {Q : Type} [DecidableEq Q]

/-- The number of locations of the gadget of a location. -/
abbrev glen (a : QK Q) (h : InjOK u a.op) : ℕ := ngS (shOf a.op h) + 2

/-- The qubits of the blocks of a location. -/
def gemb (a : QK Q) (h : InjOK u a.op) (hc : CxNe a.op) :
    Fin (shOf a.op h).ar × MQ ↪ Q × MQ :=
  (posOf a.op h hc).prodMap (Function.Embedding.refl MQ)

/-- The memory of the gadget of a location, read off the memory of the compiled circuit: the
parameter chosen from the decoded memory, and the slots of the blocks of the location. -/
def grd (a : QK Q) (h : InjOK u a.op) (hc : CxNe a.op) (m : Q × MQ → F2) :
    GM (shOf a.op h) :=
  (selOf a.op h (memDecQ m), m ∘ gemb a h hc)

/-- A location with one slot of memory per qubit, beside a trivial parameter. -/
theorem isPlaced_wrap {P V V' : Type} [Subsingleton P] {ι : V ↪ V'} {a : QOp V (V → F2)}
    {a' : QOp V' (V' → F2)} (h : a.IsPlaced ι (fun m => m ∘ ι) a') (p : (V' → F2) → P) :
    (wrap a).IsPlaced ι (fun m => (p m, m ∘ ι)) a' := by
  cases a <;> cases a' <;> first
    | exact False.elim h
    | exact h
    | exact ⟨h.1, fun r x => Prod.ext (Subsingleton.elim _ _) (h.2 r x)⟩

/-- The position in the gadget of a location of the qubit family of the location `i` of the gadget
of the Steane kit: the seven locations of the logical `X` in the gadget of a measurement come in
another order. -/
def gord : QK Q → ℕ → ℕ
  | .measZ _, i => if i < 99 then i else 99 + i % 7
  | .measX _, i => if i < 99 then i else 99 + i % 7
  | _, i => i

/-- A location of the Steane kit read through one more embedding is a location of the compiled
circuits. -/
theorem isPlaced_slotOp_comp {α V V' R : Type} [DecidableEq V] [DecidableEq V'] (ι : V ↪ V')
    (j : α → V) (rd : (V → F2) → R) (a : QOp α R) :
    (slotOp j rd a).IsPlaced ι (fun m => m ∘ ι)
      (MemTower.conv (ι ∘ j) (fun m => rd (m ∘ ι)) a).op := by
  rw [slotOp_eq_conv]
  exact isPlaced_conv_comp ι j rd a

/-- **The locations of the gadgets are those of the Steane kit**, placed on the blocks of the
location; the locations with an injection are left out. -/
theorem isPlaced_gq (hu : ¬ u) {a : QK Q} (h : InjOK u a.op) (hc : CxNe a.op) {i : ℕ}
    (hi : i < glen a h) :
    (gq (shOf a.op h) i).IsPlaced (gemb a h hc) (grd a h hc) (segOp a (gord a i)).op := by
  cases a with
  | prep q =>
    have hi' : i < 92 := hi
    have h1 : segOp (QK.prep q) (gord (QK.prep q) i) = vK q i := ite_eq_left hi'
    rw [h1]
    exact isPlaced_wrap (P := Unit) (isPlaced_slotOp_comp (gemb (.prep q) h hc)
      (fun p => ((0 : Fin 1), Sum.inl p))
        (fun m p => m ((0 : Fin 1), Sum.inl (p.1.succ, p.2))) (vOp i)) _
  | had q =>
    have hi' : i < 7 := hi
    have h1 : segOp (QK.had q) (gord (QK.had q) i) = .had (q, dq (fin7 i)) := ite_eq_left hi'
    rw [h1]
    exact rfl
  | cx q q' =>
    have hi' : i < 7 := hi
    have h1 : segOp (QK.cx q q') (gord (QK.cx q q') i) =
        .cx (q, dq (fin7 i)) (q', dq (fin7 i)) := ite_eq_left hi'
    rw [h1]
    exact ⟨rfl, rfl⟩
  | measZ q =>
    have hi' : i < 106 := hi
    change (measG (P := Unit) false i).IsPlaced _ _
      (segMeas QK.measZ q (if i < 99 then i else 99 + i % 7)).op
    by_cases h99 : i < 99
    · rw [ite_eq_left h99]
      unfold measG segMeas
      by_cases h1 : i < 7
      · rw [ite_eq_left h1, ite_eq_left h1]
        refine isPlaced_wrap (P := Unit) (a := measQ false (0 : Fin 1) i) ?_ _
        exact ⟨rfl, fun r o => Function.update_comp_eq_of_injective r
          (gemb (.measZ q) h hc).injective ((0 : Fin 1), dq (fin7 i)) o⟩
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h99, ite_eq_left h99]
        exact isPlaced_wrap (P := Unit) (isPlaced_slotOp_comp (gemb (.measZ q) h hc)
          (fun p => ((0 : Fin 1), Sum.inl p)) (fun m p => m ((0 : Fin 1), Sum.inl (p.1.succ, p.2)))
            (vOp (i - 7))) _
    · have h7 : i % 7 < 7 := Nat.mod_lt _ (by norm_num)
      rw [ite_eq_right h99]
      unfold measG segMeas
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
      refine ⟨congrArg (fun j => (q, dq j)) (Fin.ext ?_), fun _ => rfl⟩
      exact Nat.mod_mod _ _
  | measX q =>
    have hi' : i < 106 := hi
    change (measG (P := Unit) true i).IsPlaced _ _
      (segMeas QK.measX q (if i < 99 then i else 99 + i % 7)).op
    by_cases h99 : i < 99
    · rw [ite_eq_left h99]
      unfold measG segMeas
      by_cases h1 : i < 7
      · rw [ite_eq_left h1, ite_eq_left h1]
        refine isPlaced_wrap (P := Unit) (a := measQ true (0 : Fin 1) i) ?_ _
        exact ⟨rfl, fun r o => Function.update_comp_eq_of_injective r
          (gemb (.measX q) h hc).injective ((0 : Fin 1), dq (fin7 i)) o⟩
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h99, ite_eq_left h99]
        exact isPlaced_wrap (P := Unit) (isPlaced_slotOp_comp (gemb (.measX q) h hc)
          (fun p => ((0 : Fin 1), Sum.inl p)) (fun m p => m ((0 : Fin 1), Sum.inl (p.1.succ, p.2)))
            (vOp (i - 7))) _
    · have h7 : i % 7 < 7 := Nat.mod_lt _ (by norm_num)
      rw [ite_eq_right h99]
      unfold measG segMeas
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
      refine ⟨congrArg (fun j => (q, dq j)) (Fin.ext ?_), fun _ => rfl⟩
      exact Nat.mod_mod _ _
  | pauli q f =>
    have hi' : i < 7 := hi
    have h1 : segOp (QK.pauli q f) (gord (QK.pauli q f) i) =
        .pauli (q, dq (fin7 i)) (f ∘ memDecQ) := ite_eq_left hi'
    rw [h1]
    exact ⟨rfl, fun _ => rfl⟩
  | phase q f =>
    have hi' : i < 7 := hi
    have h1 : segOp (QK.phase q f) (gord (QK.phase q f) i) =
        .phase (q, dq (fin7 i)) (fun m => -f (memDecQ m)) :=
      ite_eq_left hi'
    rw [h1]
    exact ⟨rfl, fun _ => rfl⟩
  | inj q => exact absurd h hu

/-- **The locations of the EC gadgets are those of the Steane kit**, placed on the block. -/
theorem isPlaced_ecQ (q : Q) (i : ℕ) :
    (ecQ i).IsPlaced (blkEmb MQ q) (fun m => m ∘ blkEmb MQ q) (ecK q i).op := by
  exact isPlaced_slotOp_comp (blkEmb MQ q) id ecRd1 (ecOp i)

end Gadget

end SteaneKit

end HilbertMB

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.DistSpec
import FTQCLean.FT.Generic.Scheduling.Schedule
import FTQCLean.FT.Generic.Stabilizer.Univ
import FTQCLean.FT.Universal.Program.FreshPrep

/-!
# The schedule of a circuit of the qubit family over the qubit alphabet

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (L8054–8083). A
circuit of the qubit family with a valid schedule (`QSpec.IsSched`) and without idle steps is a
circuit in time steps over the qubit alphabet (`Kit.KSpec.InTimeSteps`): two locations of which
neither reads what the other writes choose the same parameters and leave the same memory in both
orders.

## Main statements

* `SteaneKit.isSched_ofQSpec`: a schedule of the circuit is a schedule over the qubit alphabet.
* `SteaneKit.inTimeSteps_ofQSpec`: **a scheduled circuit without idle steps is a circuit in time
  steps over the qubit alphabet**.
* `Kit.KSpec.InTimeSteps.withRd`: the schedule does not depend on the final readout.
-/

open Finset

namespace HilbertMB

open HilbertStrip MemEC MemTower Kit

namespace SteaneKit

variable {Q : Type} [Fintype Q] [DecidableEq Q] {u : Prop}

/-- **A location that reads the memory on `S` only chooses its parameter on `S`.** -/
theorem selOf_eq_of_readsOn {a : QK Q} (h : InjOK u a.op) {S : Set Q} (hS : a.ReadsOn S)
    {m m' : Q → F2} (hm : ∀ x ∈ S, m x = m' x) : selOf a.op h m = selOf a.op h m' := by
  cases a with
  | pauli q f => exact pauli_eq_of_gate_eq rfl (hS m m' hm)
  | phase q f => exact phase_eq_of_gate_eq rfl (hS m m' hm)
  | _ => rfl

omit [Fintype Q] in
/-- A location changes only the memory slots that it writes. -/
theorem updOf_apply_of_notMem (a : QK Q) (h : InjOK u a.op) (m : Q → F2) (v : (shOf a.op h).Ov)
    {x : Q} (hx : x ∉ a.wr) : updOf a.op h m v x = m x := by
  cases a with
  | measZ q => exact Function.update_of_ne (fun e => hx (mem_singleton.2 e)) _ _
  | measX q => exact Function.update_of_ne (fun e => hx (mem_singleton.2 e)) _ _
  | _ => rfl

omit [Fintype Q] in
/-- Locations that write different slots leave the same memory in both orders. -/
theorem updOf_comm (a b : QK Q) (ha : InjOK u a.op) (hb : InjOK u b.op) (hd : Disjoint a.wr b.wr)
    (m : Q → F2) (v : (shOf a.op ha).Ov) (w : (shOf b.op hb).Ov) :
    updOf b.op hb (updOf a.op ha m v) w = updOf a.op ha (updOf b.op hb m w) v := by
  cases a <;> cases b <;> first
    | rfl
    | exact Function.update_comm (fun e => disjoint_left.1 hd (mem_singleton_self _)
        (mem_singleton.2 e)) _ _ _

variable {n : ℕ} {Out : Type} [Nonempty Q]

/-- **A schedule of a circuit of the qubit family is a schedule over the qubit alphabet**
(Gottesman, Definition 10.1). -/
theorem isSched_ofQSpec {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ) :
    (ofQSpec A).circ.prog.IsSched id τ := by
  have hb : ∀ i, (ofQSpec A).circ.prog.blk i = A.blk i := fun i => progOf_blk _ _ _ i
  intro i j hij hji
  obtain ⟨hd, h1, h2⟩ := h i j hij hji
  have hd' : Disjoint ((A.blk i).image id) ((A.blk j).image id) := by
    rwa [image_id, image_id]
  refine ⟨by rw [hb, hb]; exact hd', fun m v => ?_, fun m w => ?_, fun m v w => ?_⟩
  · exact selOf_eq_of_readsOn _ h2 fun x hx => updOf_apply_of_notMem _ _ _ _ hx
  · exact selOf_eq_of_readsOn _ h1 fun x hx => updOf_apply_of_notMem _ _ _ _ hx
  · exact updOf_comm _ _ _ _
      (hd.mono (QK.wr_subset_supp _) (QK.wr_subset_supp _)) m v w

/-- **A scheduled circuit of the qubit family without idle steps is a circuit in time steps over the
qubit alphabet** (Gottesman, Definition 10.1). -/
theorem inTimeSteps_ofQSpec {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ)
    (hf : ∀ i j x, x ∈ A.blk i → x ∈ A.blk j → τ i < τ j → ∃ k, x ∈ A.blk k ∧ τ k + 1 = τ j) :
    (ofQSpec A).InTimeSteps := by
  have hb : ∀ i, (ofQSpec A).circ.prog.blk i = A.blk i := fun i => progOf_blk _ _ _ i
  refine ⟨τ, isSched_ofQSpec h, fun i j x hi hj hlt => ?_⟩
  rw [hb] at hi hj
  obtain ⟨k, hk, hkt⟩ := hf i j x hi hj hlt
  exact ⟨k, (hb k).symm ▸ hk, hkt⟩

end SteaneKit

/-- **The schedule of a circuit does not depend on its final readout.** -/
theorem Kit.KSpec.InTimeSteps.withRd {Lb Rd : Type} [Fintype Lb] [DecidableEq Lb]
    {A : Alphabet Lb} {Out : Type} {s : KSpec A Out} (hs : s.InTimeSteps) (rdL : Lb → Rd)
    (f : s.M → (s.B → Rd) → Out) : (s.withRd rdL f).InTimeSteps := hs

end HilbertMB

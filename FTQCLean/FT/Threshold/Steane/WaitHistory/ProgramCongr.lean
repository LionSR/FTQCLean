/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.WaitHistory.Program
import FTQCLean.FT.Threshold.Steane.WaitHistory.Layout

/-! # Replacing equal EC instruments inside a resident schedule

A missing slot has a singleton transcript. A present slot retains all raw
records. Equal branch maps therefore give a record-by-record equivalence of
the full physical programs, including the final reference and readout.
-/

open Finset Steane713.Syndrome.Wiring Steane713.Syndrome.CNOT
open Steane713.Syndrome.PauliHistory

namespace Steane713.Syndrome.WaitHistory

private def Related (a b : Slot) : Prop := ∃ e : a.Raw ≃ b.Raw, ∀ r, a.run r = b.run (e r)

private theorem same_none : Related none none := ⟨Equiv.refl _, fun _ => rfl⟩

private theorem same_some {a b : EC} (eq : ∀ r, a.branch r = b.branch r) :
    Related (some a) (some b) := ⟨Equiv.refl _, eq⟩

private theorem banks_related {a b : Banks} (hr : ∀ j, Related (a j) (b j)) :
    ∃ e : a.Raw ≃ b.Raw, ∀ r, a.run r = b.run (e r) := by
  obtain ⟨f,hf⟩ := hr false
  obtain ⟨g,hg⟩ := hr true
  exact ⟨f.prodCongr g, fun r => congrArg₂ blocks (hf r.1) (hg r.2)⟩

variable {E : Type*} [DecidableEq E] {n : ℕ} (s : Schedule E n) (l : Resident s)

private theorem vertex_related {a b : History E n} (gate : a.gates = b.gates)
    (eq : ∀ e r, (a.ec e).branch r = (b.ec e).branch r) (i : Fin n) :
    let v := assembly s l a i
    let w := assembly s l b i
    ∃ e : v.Raw ≃ w.Raw, ∀ r, v.branch r = w.branch (e r) := by
  have start (j : Bool) : Related ((assembly s l a i).start j) ((assembly s l b i).start j) := by
    cases h : edgeAt s l false i j with
    | none => simpa only [assembly,h,Option.bind_none] using same_none
    | some e =>
      by_cases initial : (s.wire e).source.isNone = true
      · simpa only [assembly,h,Option.bind_some,initial,ite_true] using same_some (eq e)
      · simpa only [assembly,h,Option.bind_some,ite_eq_right initial] using same_none
  have trail (j : Bool) : Related ((assembly s l a i).trail j) ((assembly s l b i).trail j) := by
    cases h : edgeAt s l true i j with
    | none => simpa only [assembly,h,Option.map_none] using same_none
    | some e => simpa only [assembly,h,Option.map_some] using same_some (eq e)
  obtain ⟨f,hf⟩ := banks_related start
  obtain ⟨g,hg⟩ := banks_related trail
  refine ⟨f.prodCongr g, fun r => ?_⟩
  simp only [Vertex.branch, Equiv.prodCongr_apply, hf, hg]
  rw [show (assembly s l a i).labels = (assembly s l b i).labels from congrFun gate i]
  rfl

private theorem program_related {v w : Fin n → Vertex}
    (eq : ∀ i, ∃ e : (v i).Raw ≃ (w i).Raw, ∀ r, (v i).branch r = (w i).branch (e r))
    (k : ℕ) (hk : k ≤ n) :
    ∃ e : records v k hk ≃ records w k hk, ∀ r, physical v k hk r = physical w k hk (e r) := by
  induction k with
  | zero => exact ⟨Equiv.refl Unit,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨f,hf⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨g,hg⟩ := eq ⟨k,hk⟩
    exact ⟨f.prodCongr g, fun (t,r) => congrArg₂ LinearMap.comp (hg r) (hf t)⟩

theorem distribution_congr {a b : History E n} (gate : a.gates = b.gates)
    (eq : ∀ e r, (a.ec e).branch r = (b.ec e).branch r)
    {Ref Out : Type*} [Fintype Ref] [DecidableEq Out] (decode : Registers → Out) (d : Input Ref) :
    distribution (assembly s l a) decode d = distribution (assembly s l b) decode d := by
  obtain ⟨e,h⟩ := program_related (vertex_related s l gate eq) n le_rfl
  funext o
  exact Fintype.sum_equiv e _ _ (fun r => by rw [h r])

end Steane713.Syndrome.WaitHistory

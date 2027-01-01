/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Preparation.NestedReset

/-! # Signed inner frames through the nine outer CNOTs

An outer gate touches one common inner coordinate at a time. Moving a
Pauli frame through this gate preserves its full signed action and never
introduces a different inner coordinate. -/

open Finset Matrix QuantumCircuit Steane713.Ancilla.QIC Steane713.Syndrome
open Steane713.Syndrome.CNOT Steane713.Syndrome.Extraction
open GateTeleportation (tensorBlock)

namespace Steane713.Ancilla.Preparation.Nested

abbrev Frames := Wire → Pauli Wire

noncomputable def applyFrames (E : Frames) (v : Vector) : Vector := fun u =>
  (∏ j, coefficient (E j) (u j)) * v (fun j => u j - (E j).x)

def pair (g : Wire × Wire) (E : Frames) (b : Bool) := E (if b then g.2 else g.1)

def moved (g : Wire × Wire) (E : Frames) : Frames :=
  let f := WaitHistory.Gate.cnot.propagate (pair g E)
  Function.update (Function.update E g.1 (f false)) g.2 (f true)

private theorem u_row (v : State) (c t : Word) : (U *ᵥ v) (pack c t) = v (pack c (t+c)) := by
  let p : Gate.ideal.circuit.Index := ⟨(onsite Gate.ideal.siteOp).index,()⟩
  simpa only [Gate.kraus_eq,Gate.matrix_ideal] using gate_row p v c t

theorem pair_phase (P : WaitHistory.Frames) (c t : Word) :
    coefficient (P false) c * coefficient (P true) (t+c) =
      coefficient (WaitHistory.Gate.cnot.propagate P false) c *
        coefficient (WaitHistory.Gate.cnot.propagate P true) t := by
  let ones : Ket := fun _ => 1
  have inv : U *ᵥ tensorBlock ones ones = tensorBlock ones ones := by
    funext y
    have rep : y = pack (fun j => y (false,j)) (fun j => y (true,j)) := by
      funext ⟨b,j⟩; cases b <;> rfl
    rw [rep,u_row]
    rfl
  have coord (F : Pauli Wire) (w : Word) : act F ones w = coefficient F w := by
    simpa only [basisMap,inBasis,LinearMap.id_apply,ones,mul_one] using
      measured_pauli .bit F ones w
  have eq := congrFun (WaitHistory.Gate.conjugate .cnot P (tensorBlock ones ones)) (pack c t)
  change (U *ᵥ errorOp _ _ (tensorBlock ones ones)) (pack c t) =
    errorOp _ _ (U *ᵥ tensorBlock ones ones) (pack c t) at eq
  rw [inv,u_row,error_product,error_product] at eq
  change act _ ones c * act _ ones (t+c) = act _ ones c * act _ ones t at eq
  simpa only [coord] using eq

theorem conjugate_step (g : Wire × Wire) (ne : g.1 ≠ g.2) (E : Frames) (v : Vector) :
    step g (applyFrames E v) = applyFrames (moved g E) (step g v) := by
  funext u
  apply congrArg₂ (· * ·)
  · rw [separate g ne,separate g ne]
    apply congrArg₂ (· * ·)
    · apply prod_congr rfl
      intro j hj
      have nc := (mem_erase.mp hj).1
      have nt := (mem_erase.mp (mem_erase.mp hj).2).1
      simp [updated,moved,Function.update_of_ne nc,Function.update_of_ne nt]
    · simpa [updated,moved,pair,Function.update_of_ne ne] using
        pair_phase (pair g E) (u g.1) (u g.2)
  · apply congrArg v
    funext j
    by_cases t : j = g.2
    · subst j
      simp [updated,moved,pair,WaitHistory.Gate.propagate,Function.update_of_ne ne]
      abel_nf
      simp [two_mul,F2.vec_add_self]
    · by_cases c : j = g.1
      · subst j
        simp [updated,moved,pair,WaitHistory.Gate.propagate,Function.update_of_ne ne]
      · simp [updated,moved,Function.update_of_ne t,Function.update_of_ne c]

theorem moved_support (g : Wire × Wire) (E : Frames) (S : Finset Wire)
    (sub : ∀ j, (E j).support ⊆ S) (j : Wire) : (moved g E j).support ⊆ S := by
  have prop (b : Bool) := WaitHistory.Gate.prop_support .cnot (pair g E) b
    (fun i _ => sub _) (by rfl)
  by_cases ht : j = g.2
  · simpa [moved,ht] using prop true
  · by_cases hc : j = g.1
    · subst j
      simpa [moved,Function.update_of_ne ht] using prop false
    · simpa [moved,Function.update_of_ne ht,Function.update_of_ne hc] using sub j

def transported (E : Frames) := encoderGates.foldl (fun f g => moved g f) E

theorem outer_frames (E : Frames) (v : Vector) :
    outer (applyFrames E v) = applyFrames (transported E) (outer v) := by
  have all (gs : List (Wire × Wire)) (hg : ∀ g ∈ gs, g.1 ≠ g.2) (f : Frames) (z : Vector) :
      gs.foldl (fun w g => step g w) (applyFrames f z) =
        applyFrames (gs.foldl (fun w g => moved g w) f) (gs.foldl (fun w g => step g w) z) := by
    induction gs generalizing f z with
    | nil => rfl
    | cons g tail ih =>
      simp only [List.foldl_cons]
      rw [conjugate_step g (hg _ (List.mem_cons_self ..))]
      exact ih (fun i hi => hg _ (List.mem_cons_of_mem _ hi)) _ _
  exact all _ cnots_distinct E v

theorem transported_support (E : Frames) (S : Finset Wire) (sub : ∀ j, (E j).support ⊆ S) :
    ∀ j, (transported E j).support ⊆ S := by
  have all (gs : List (Wire × Wire)) (f : Frames) (small : ∀ j, (f j).support ⊆ S) :
      ∀ j, (gs.foldl (fun w g => moved g w) f j).support ⊆ S := by
    induction gs generalizing f with
    | nil => exact small
    | cons g tail ih => exact ih _ (moved_support g f S small)
  exact all _ E sub

end Steane713.Ancilla.Preparation.Nested

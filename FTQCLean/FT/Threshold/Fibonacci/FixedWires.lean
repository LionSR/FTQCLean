/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.ComposeUses
import FTQCLean.FT.Threshold.Fibonacci.EncodedLevel

/-!
# The choices and the wires of the Fibonacci scheme

The circuits of the Fibonacci scheme choose the first accepted attempt of every input. A choice
reads records made before it, the acceptance is a function of the faults alone, and every wire of a
circuit is used at one place, whatever the choices are: a qubit of a Bell pair is used in the one
place of the circuit into which its attempt is moved. These are the properties under which a
circuit can be encoded in a repetition code against biased noise.

## Main definitions

* `FibonacciScheme.IsFixed`: the properties, for a preparation of Bell pairs.

## Main statements

* `FibonacciScheme.isFixed_pairCirc`: the preparations of Bell pairs.
* `FibonacciScheme.checksBefore_fibEncode`, `FibonacciScheme.tapeFree_fibEncode`,
  `FibonacciScheme.onceUsed_fibEncode`: the encoded circuits.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section III; P. Aliferis and J. Preskill, *Fault-tolerant quantum computation
against biased noise*, arXiv:0710.1301, Section V; D. Gottesman, *Surviving as a Quantum Computer
in a Classical World* (draft of 31 March 2026), Section 13.1.
-/

open Finset CSSTower
open CSSTower.SelectCircuit

namespace FibonacciScheme

/-- **A preparation of Bell pairs with fixed uses**: its choices read earlier records and do not
depend on the tape, and every wire is used once. -/
structure IsFixed {j : ℕ} (S : Σ S : SelectCircuit (Bool × Frame j), Bool × Addr j → S.Q) :
    Prop where
  /-- The circuit prepares Bell pairs with errors. -/
  bell : ∃ acc n cb, IsBell S.1 S.2 acc n cb
  /-- The choices read earlier records. -/
  checks : S.1.ChecksBefore
  /-- The choices do not depend on the tape. -/
  tape : S.1.TapeFree
  /-- Every wire is used once. -/
  once : S.1.OnceUsed S.2

/-- The uses of the wires of the physical Bell pair. -/
def bellUse (w : Fin 3 × Bool) : (Fin 3 × Bool) ⊕ (Bool × Addr 0) :=
  if w.1 = 2 then .inr (w.2, ()) else .inl (2, decide (w.1 = 1))

/-- **The physical Bell pair.** -/
theorem isFixed_bell₀ : IsFixed (j := 0) ⟨bell₀, Prod.fst⟩ where
  bell := ⟨_, _, _, isBell_bell₀⟩
  checks := fun _ _ _ _ _ hg => absurd hg List.not_mem_nil
  tape := fun _ _ _ _ _ hg => absurd hg List.not_mem_nil
  once := by
    refine ⟨bellUse, fun c => ⟨⟨?_, ?_, ?_, trivial⟩, ?_⟩⟩
    · exact fun _ _ _ _ h => (Option.some_ne_none _ h.symm).elim
    · rintro (_ | _) j w hj hw
      · exact (Option.some_ne_none _ hj.symm).elim
      · exact (Option.some_ne_none _ hw.symm).elim
    · rintro (_ | _) j w hj hw
      · obtain rfl := Option.some.inj hj
        obtain rfl := Option.some.inj hw
        rfl
      · obtain rfl := Option.some.inj hj
        obtain rfl := Option.some.inj hw
        rfl
    · rintro ⟨_ | _, ⟨⟩⟩ w hw
      · obtain rfl := Option.some.inj hw
        rfl
      · obtain rfl := Option.some.inj hw
        rfl

variable {j : ℕ}

/-- **Block teleportation.** -/
theorem IsFixed.block {S : Σ S : SelectCircuit (Bool × Frame j), Bool × Addr j → S.Q}
    (h : IsFixed S) (o : Bool) (M : ℕ) : IsFixed ⟨blockStage o M S.1 S.2, blockOut o⟩ := by
  obtain ⟨acc, n, cb, hB⟩ := h.bell
  refine ⟨⟨_, _, _, isBell_blockStage o M hB⟩, checksBefore_compose fun _ => h.checks,
    tapeFree_compose pairSlot_injective (fun _ => hB.ne_nil) (fun _ => h.tape) (fun _ => acc)
      fun _ => hB.accept, onceUsed_compose (fun _ => hB.ne_nil) (fun _ => h.once) ?_⟩
  rintro ⟨h, a⟩ ⟨h', a'⟩ he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he, -⟩ := he
  cases h <;> cases h' <;> first | rfl | exact absurd he (by decide)

/-- **Subblock teleportation.** -/
theorem IsFixed.sub {R : Σ S : SelectCircuit (Bool × Frame (j + 1)), Bool × Addr (j + 1) → S.Q}
    {S : Σ S : SelectCircuit (Bool × Frame j), Bool × Addr j → S.Q} (hR : IsFixed R)
    (hS : IsFixed S) (M : ℕ) : IsFixed ⟨subStage M R.1 R.2 S.1 S.2, subOut⟩ := by
  obtain ⟨aP, nP, cP, hP⟩ := hR.bell
  obtain ⟨aB, n, cb, hB⟩ := hS.bell
  have hne : ∀ i, (subPart R.1 S.1 i).prog ≠ [] := by
    rintro (i | i)
    · exact hP.ne_nil
    · exact hB.ne_nil
  refine ⟨⟨_, _, _, isBell_subStage M hP hB⟩, checksBefore_compose ?_,
    tapeFree_compose subSlot_injective hne ?_ (subA aP aB) ?_, onceUsed_compose hne ?_ ?_⟩
  · rintro (i | i)
    · exact hR.checks
    · exact hS.checks
  · rintro (i | i)
    · exact hR.tape
    · exact hS.tape
  · rintro (i | i)
    · exact hP.accept
    · exact hB.accept
  · rintro (i | i)
    · exact hR.once
    · exact hS.once
  · exact fun x x' he => (Prod.ext_iff.mp he).1

/-- **The preparations of Bell pairs of the Fibonacci scheme.** -/
theorem isFixed_pairCirc : ∀ n, IsFixed (pairCirc n)
  | 0 => isFixed_bell₀.block false 3
  | 1 => isFixed_bell₀.block false 3 |>.block true 3
  | n + 2 => ((isFixed_pairCirc (n + 1)).block true 3).sub (isFixed_pairCirc (n + 1)) 3

section Encode

variable {Out : Type} (D : Circuit Out)

theorem checksBefore_fibEncode : (fibEncode D).ChecksBefore :=
  checksBefore_compose fun _ => (isFixed_pairCirc 13).checks

theorem tapeFree_fibEncode : (fibEncode D).TapeFree := by
  obtain ⟨acc, n, cb, hB⟩ := (isFixed_pairCirc 13).bell
  exact tapeFree_compose (bellSlot_injective D) (fun _ => hB.ne_nil)
    (fun _ => (isFixed_pairCirc 13).tape) (fun _ => acc) fun _ => hB.accept

/-- **Every wire of the encoded circuit is used once.** The encoded circuit has no output
qubits. -/
theorem onceUsed_fibEncode : (fibEncode D).OnceUsed fun x : Empty => x.elim := by
  obtain ⟨acc, n, cb, hB⟩ := (isFixed_pairCirc 13).bell
  obtain ⟨cons, h⟩ := onceUsed_compose (S := fun _ : D.L × Bool => (pairCirc 13).1)
    (out := fun _ => (pairCirc 13).2) (ok := fun _ o => o.1) (M := 3)
    (W := (encoded D).transversal (Addr 14) fun r => decoder D (testRec D r))
    (slot := bellSlot D) (out' := fun x : Empty => x.elim) (fun _ => hB.ne_nil)
    (fun _ => (isFixed_pairCirc 13).once) fun x => x.elim
  exact ⟨cons, fun c => ⟨(h c).1, fun x => x.elim⟩⟩

end Encode

end FibonacciScheme

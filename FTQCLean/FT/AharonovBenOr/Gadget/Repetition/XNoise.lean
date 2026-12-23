/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.Covariance

/-!
# Physical instruments that preserve the unknown basis amplitudes

A reversible gate or fanout records no input information. The correction
instrument retains the XOR of each input with its corrected output.
Marked ports allow arbitrary CPTP X noise with translation-invariant
individual Kraus matrices, including coherent sums of bit flips.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.Repetition.Quantum

open SupportedChannel

noncomputable section

variable {I O : Type} {m : ℕ}

def pivot (y : O → Bool) : Bool := by
  classical
  exact if h : Nonempty O then y (Classical.choice h) else false

def garbage (g : Gate I O) (x : I → Bool) : I → Bool := by
  classical
  exact if Function.Injective g then fun _ => false else fun i => x i ^^ pivot (g x)

theorem garbage_injective (g : Gate I O) (x y : I → Bool)
    (hg : g x = g y) (ht : garbage g x = garbage g y) : x = y := by
  classical
  by_cases h : Function.Injective g
  · exact h hg
  funext i
  have he := congrFun ht i
  simp only [garbage, ite_eq_right h, hg] at he
  exact Bool.xor_left_inj.mp he

structure Compatible (g : Gate I O) (a : I → Bool) (b : O → Bool) : Prop where
  map : ∀ x, g (flip a x) = flip b (g x)
  clean : Function.Injective g ∨ (Nonempty O ∧ ∀ i o, a i = b o)

theorem Compatible.tag {g : Gate I O} {a : I → Bool} {b : O → Bool}
    (h : Compatible g a b) (x : I → Bool) : garbage g (flip a x) = garbage g x := by
  classical
  by_cases hi : Function.Injective g
  · simp [garbage, hi]
  obtain ⟨hne, ha⟩ := h.clean.resolve_left hi
  funext i
  simp only [garbage, ite_eq_right hi, h.map, pivot, dite_eq_left hne, flip,
    ha i (Classical.choice hne)]
  cases x i <;> cases g x (Classical.choice hne) <;> cases b (Classical.choice hne) <;> rfl

theorem fan_compatible (j : Fin m) (b : Bool) :
    Compatible (fan m) (fun _ => b) (fun _ => b) :=
  ⟨fun _ => rfl, .inl fun _ _ h => funext fun _ => congrFun h j⟩

theorem correct_compatible (j : Fin m) (b : Bool) :
    Compatible (correct j) (fun _ => b) (fun _ => b) := by
  refine ⟨fun x => ?_, .inr ⟨inferInstance, fun _ _ => rfl⟩⟩
  have he : syndrome j (flip (fun _ => b) x) = syndrome j x := by
    funext i
    simp only [syndrome, flip]
    cases x i <;> cases x j <;> cases b <;> rfl
  funext u
  simp only [correct, he, flip]
  exact Bool.xor_right_comm _ _ _

structure XNoise (O : Type) [Fintype O] [DecidableEq O] where
  channel : KrausFamily (O → Bool) (O → Bool)
  tp : channel.IsTP
  commutes : ∀ b, Cov channel (flip b) (flip b)

/-- A concrete adversarial error can flip any subset of the output
ports together. The choice can depend on the physical fault draw. -/
def flips [Fintype O] [DecidableEq O] (u : O → Bool) : XNoise O where
  channel := (embed ⟨flip u, (flip_involutive u).injective⟩).channel
  tp := (embed ⟨flip u, (flip_involutive u).injective⟩).tp
  commutes b := by
    intro j y x
    have hc : flip u (flip b x) = flip b (flip u x) := by
      funext i
      exact Bool.xor_right_comm _ _ _
    change (if flip b y = flip u (flip b x) then (1 : ℂ) else 0) =
      if y = flip u x then 1 else 0
    simp only [hc, (flip_involutive b).injective.eq_iff]

abbrev Model := ∀ {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O],
  Gate I O → XNoise O

def active (K : Model) : Local := fun {_ _} _ _ _ _ g f =>
  let B := tagged g (garbage g) (garbage_injective g)
  if h : f = false then B.weaken (fun _ _ he _ => he)
  else (B.thenDo (arbitrary (K g).channel (K g).tp)).weaken fun _ _ _ hf => (h hf).elim

theorem active_cov [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (K : Model) (g : Gate I O) {a : I → Bool} {b : O → Bool} (h : Compatible g a b)
    (f : Bool) : Cov (active K g f).channel (flip a) (flip b) := by
  have hc := tagged_cov g (garbage g) (garbage_injective g) (flip a) (flip b)
    (flip_involutive b).injective h.map h.tag
  cases f
  · exact hc
  · exact hc.comp ((K g).commutes b) (flip_involutive b)

end

end FTQCLean.AharonovBenOr.Repetition.Quantum

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.Network

/-!
# Exact coherence for unknown data in a repetition circuit

A Kraus matrix commutes with the logical X action *for each environment
label*. This stronger property prevents the syndrome environment from
learning the logical basis string. It holds for a separate, restricted
physical model of X noise. Arbitrary CPTP replacements need not have it.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.Repetition.Quantum

open SupportedChannel

noncomputable section

variable {X Y Z : Type}

def Cov (K : KrausFamily X Y) (a : X → X) (b : Y → Y) : Prop :=
  ∀ j y x, K.op j (b y) (a x) = K.op j y x

theorem Cov.comp [Fintype Y] {K : KrausFamily X Y} {L : KrausFamily Y Z}
    {a : X → X} {b : Y → Y} {c : Z → Z}
    (hK : Cov K a b) (hL : Cov L b c) (hb : Function.Involutive b) :
    Cov (L.comp K) a c := by
  rintro ⟨i, j⟩ z x
  change (L.op i * K.op j) (c z) (a x) = (L.op i * K.op j) z x
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (hb.toPerm)]
  exact sum_congr rfl fun y _ => congrArg₂ (· * ·) (hL i z y) (hK j y x)

theorem Cov.reindex {U V : Type} {K : KrausFamily X Y} {a : X → X} {b : Y → Y}
    (hK : Cov K a b) (u : U ≃ X) (v : V ≃ Y) {f : U → U} {g : V → V}
    (hu : ∀ x, u (f x) = a (u x)) (hv : ∀ y, v (g y) = b (v y)) :
    Cov (K.reindex u v) f g := by
  intro i y x
  change K.op i (v (g y)) (u (f x)) = K.op i (v y) (u x)
  rw [hu, hv]
  exact hK i _ _

theorem Cov.parallel {ι : Type} [Fintype ι] [DecidableEq ι] {K : ι → KrausFamily X Y}
    (a : ι → X → X) (b : ι → Y → Y) (h : ∀ i, Cov (K i) (a i) (b i)) :
    Cov (KrausFamily.pi K) (fun x i => a i (x i)) (fun y i => b i (y i)) := by
  intro j y x
  change (∏ i, (K i).op (j i) (b i (y i)) (a i (x i))) =
    ∏ i, (K i).op (j i) (y i) (x i)
  exact prod_congr rfl fun i _ => h i _ _ _

theorem involutive_pi {ι : Type} (f : ι → X → X) (h : ∀ i, Function.Involutive (f i)) :
    Function.Involutive (fun x i => f i (x i)) := fun x => funext (fun i => h i (x i))

/-- The state of the discarded register is explicit, so the map is
specified on superpositions as well as on diagonal inputs. -/
def tagged [DecidableEq X] [DecidableEq Y] [Fintype Y] [DecidableEq Z] [Fintype Z]
    (g : X → Y) (tag : X → Z) (h : ∀ x y, g x = g y → tag x = tag y → x = y) :
    SupportedChannel (fun x y => y = g x) where
  channel := ⟨Z, fun z => Matrix.of fun y x => if y = g x ∧ z = tag x then 1 else 0⟩
  tp := by
    let B (z : Z) := Matrix.of fun (y : Y) (x : X) =>
      if y = g x ∧ z = tag x then (1 : ℂ) else 0
    change ∑ z, (B z)ᴴ * B z = 1
    ext x y
    rw [Matrix.sum_apply]
    by_cases hxy : x = y
    · subst y
      simp [B, Matrix.mul_apply, ite_and]
    · rw [Matrix.one_apply_ne hxy]
      refine sum_eq_zero fun z _ => ?_
      rw [Matrix.mul_apply]
      refine sum_eq_zero fun t _ => ?_
      by_cases hx : t = g x ∧ z = tag x
      · have hy : ¬(t = g y ∧ z = tag y) :=
          fun hy => hxy (h x y (hx.1.symm.trans hy.1) (hx.2.symm.trans hy.2))
        simp [B, hy]
      · simp [B, hx]
  support j x y h' := by
    change (if y = g x ∧ j = tag x then (1 : ℂ) else 0) ≠ 0 at h'
    by_contra hn
    simp [hn] at h'

theorem tagged_cov [DecidableEq X] [DecidableEq Y] [Fintype Y] [DecidableEq Z] [Fintype Z]
    (g : X → Y) (tag : X → Z) (h : ∀ x y, g x = g y → tag x = tag y → x = y)
    (a : X → X) (b : Y → Y) (hb : Function.Injective b)
    (hg : ∀ x, g (a x) = b (g x)) (ht : ∀ x, tag (a x) = tag x) :
    Cov (tagged g tag h).channel a b := by
  intro j y x
  change Z at j
  change (if b y = g (a x) ∧ j = tag (a x) then (1 : ℂ) else 0) =
    if y = g x ∧ j = tag x then 1 else 0
  simp only [hg, ht, hb.eq_iff]

variable {m r : ℕ} {I : Type}

def flip (b x : I → Bool) : I → Bool := fun i => x i ^^ b i

theorem flip_involutive (b : I → Bool) : Function.Involutive (flip b) := by
  intro x
  funext i
  simp [flip]

def shift (b : Bool) (x : Labels m r) : Labels m r :=
  Labels.zip Bool.xor x (Labels.constant b r)

theorem shift_involutive (b : Bool) : Function.Involutive (shift (m := m) (r := r) b) := by
  intro x
  induction r with
  | zero => cases b <;> cases x <;> rfl
  | succ r ih => exact funext fun i => ih (x i)

def slide (b : I → Bool) (x : Bundle m r I) : Bundle m r I := fun i => shift (b i) (x i)

theorem slide_involutive (b : I → Bool) :
    Function.Involutive (slide (m := m) (r := r) b) :=
  involutive_pi _ (fun i => shift_involutive (b i))

theorem slide_succ (b : I → Bool) (x : Bundle m (r + 1) I) (i : I) (j : Fin m) :
    slide b x i j = shift (b i) (x i j) := rfl

end

end FTQCLean.AharonovBenOr.Repetition.Quantum

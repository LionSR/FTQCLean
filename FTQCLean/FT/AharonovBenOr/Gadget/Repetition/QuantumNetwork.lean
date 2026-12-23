/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.QuantumCompiler

/-!
# Reversible affine quantum networks

Every parallel bank can perform its own affine permutation, including
a CNOT, with arbitrary inter-bank routing. Translation identities are
propagated through the actual execution, using the same physical draws
and devices on both sides of each identity.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.Repetition.Quantum

open SupportedChannel

noncomputable section

variable {n m t r : ℕ} {I : Type}

def delta (x y : I → Bool) := flip x y

theorem flip_delta (x y : I → Bool) : flip (delta x y) x = y := by
  funext i
  simp only [delta, flip]
  cases x i <;> cases y i <;> rfl

structure Affine (g : Gate I I) : Prop where
  inj : Function.Injective g
  translate : ∀ x y z, g (flip (delta x y) z) = flip (delta (g x) (g y)) (g z)

theorem Affine.compatible {g : Gate I I} (h : Affine g) (x y : I → Bool) :
    Compatible g (delta x y) (delta (g x) (g y)) := ⟨h.translate x y, .inl h.inj⟩

theorem affine_id : Affine (id : Gate I I) := ⟨Function.injective_id, fun _ _ _ => rfl⟩

def cnot [DecidableEq I] (i j : I) : Gate I I :=
  fun x k => if k = j then x j ^^ x i else x k

theorem affine_cnot [DecidableEq I] (i j : I) (h : i ≠ j) : Affine (cnot i j) where
  inj := by
    refine Function.Involutive.injective ?_
    intro x
    funext k
    by_cases hk : k = j
    · simp [cnot, hk, h]
    · simp [cnot, hk]
  translate x y z := by
    funext k
    by_cases hk : k = j
    · subst k
      simp only [flip, delta, cnot, ite_true]
      cases x i <;> cases x j <;> cases y i <;> cases y j <;> cases z i <;> cases z j <;> rfl
    · simp [flip, delta, cnot, hk]

def Reversible (p : Program n m t) : Prop := ∀ j i, Affine ((p j).gate i)

theorem eval_inj (v : Layer n m) (h : ∀ i, Affine (v.gate i)) :
    Function.Injective v.eval := by
  intro x y he
  funext i
  obtain ⟨⟨a, j⟩, rfl⟩ := v.route.surjective i
  have hh : v.gate a (fun b => x (v.route (a, b))) =
      v.gate a (fun b => y (v.route (a, b))) := funext (fun b => congrFun he (a, b))
  exact congrFun ((h a).inj hh) j

theorem compute_inj {p : Program n m t} (hp : Reversible p) :
    Function.Injective (computeProgram p) := by
  induction t with
  | zero => exact Function.injective_id
  | succ t ih =>
    exact (ih (p := fun j => p j.succ) (fun j => hp j.succ)).comp
      (eval_inj (p 0) (hp 0))

abbrev Rack (n m r : ℕ) := Fin n → Field m r

def plant (d : Rack n m r) : Hardware n m r := fun i => install (d i)

theorem layer_cov (v : Layer n m) (hv : ∀ i, Affine (v.gate i))
    (F : Marks n m r) (d : Rack n m r) (x y : Data n m) :
    Cov (layer v F (plant d)).channel (slide (delta x y))
      (slide (delta (v.eval x) (v.eval y))) := by
  let G (i : Fin n) :=
    compile m r (Function.Embedding.refl _) (v.gate i) (F i) (install (d i))
  let row (x : Data n m) (i : Fin n) : Fin m → Bool := fun j => x (v.route (i, j))
  have ha := Cov.parallel (K := fun i => (G i).channel)
    (fun i => slide (delta (row x i) (row y i)))
    (fun i => slide (delta (v.gate i (row x i)) (v.gate i (row y i))))
    (fun i => compile_cov _ _ _ _ ((hv i).compatible (row x i) (row y i)))
  exact ha.reindex (banks v.route r) (banks (Equiv.refl _) r) (fun _ => rfl) (fun _ => rfl)

theorem execute_cov {p : Program n m t} (hp : Reversible p)
    (F : Fin t → Marks n m r) (d : Fin t → Rack n m r) (x y : Data n m) :
    Cov (execute p F (fun a => plant (d a))).channel
      (slide (delta x y)) (slide (delta (computeProgram p x) (computeProgram p y))) := by
  induction t generalizing x y with
  | zero =>
    intro i v u
    change (if slide (delta x y) v = slide (delta x y) u then (1 : ℂ) else 0) =
      if v = u then 1 else 0
    simp only [(slide_involutive (m := m) (r := r) (delta x y)).injective.eq_iff]
  | succ t ih =>
    exact (layer_cov (p 0) (hp 0) (F 0) (d 0) x y).comp
      (ih (p := fun j => p j.succ) (fun j => hp j.succ) (fun j => F j.succ)
        (fun j => d j.succ) ((p 0).eval x) ((p 0).eval y))
      (slide_involutive _)

end

end FTQCLean.AharonovBenOr.Repetition.Quantum

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Basic

/-!
# Merkle trees and the Merkle–Damgård construction

Security reductions from collision resistance of a compression function: any break of the
derived scheme yields an explicit collision of the compression function.

**Merkle trees.** With a two-to-one hash `H : α → α → α`, the root of a perfect binary tree of
height `h` with leaves indexed by addresses `Fin h → Bool` is computed recursively.

* `MerkleTree.collision_of_root_eq`: two different leaf assignments with the same root yield a
  collision of `H`;
* `MerkleTree.verify_open`: honest authentication paths verify (completeness);
* `MerkleTree.collision_of_verify`: two openings of the same position to different leaves
  against the same root yield a collision (binding).

**Merkle–Damgård.** Iterating a compression function `f : σ → β → σ` with length
strengthening gives a hash of block lists.

* `MerkleDamgard.collision_of_eq`: a collision of the iterated hash yields a collision of `f`.
-/

/-- A collision of a two-argument function. -/
def Collision {α β γ : Type*} (f : α → β → γ) : Prop :=
  ∃ a b a' b', (a, b) ≠ (a', b') ∧ f a b = f a' b'

theorem collision_or_eq {α β γ : Type*} {f : α → β → γ} {a a' : α} {b b' : β}
    (h : f a b = f a' b') : Collision f ∨ (a = a' ∧ b = b') := by
  by_cases hab : (a, b) = (a', b')
  · exact Or.inr (Prod.ext_iff.mp hab)
  · exact Or.inl ⟨a, b, a', b', hab, h⟩

namespace MerkleTree

variable {α : Type*} (H : α → α → α)

/-- The Merkle root of the leaves `v`, indexed by addresses of length `h`. -/
def root : (h : ℕ) → ((Fin h → Bool) → α) → α
  | 0, v => v Fin.elim0
  | h + 1, v => H (root h fun a => v (Fin.cons false a)) (root h fun a => v (Fin.cons true a))

/-- **Binding of the root**: different leaves with the same root give a collision of `H`. -/
theorem collision_of_root_eq :
    ∀ (h : ℕ) (v w : (Fin h → Bool) → α), v ≠ w → root H h v = root H h w → Collision H
  | 0, v, w, hvw, hr => by
    exfalso
    apply hvw
    funext a
    have : a = Fin.elim0 := funext fun i => i.elim0
    subst this
    exact hr
  | h + 1, v, w, hvw, hr => by
    rcases collision_or_eq hr with hc | ⟨h0, h1⟩
    · exact hc
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hvw
    rw [← Fin.cons_self_tail a] at ha
    cases hb : a 0
    · rw [hb] at ha
      exact collision_of_root_eq h _ _ (fun he => ha (congrFun he _)) h0
    · rw [hb] at ha
      exact collision_of_root_eq h _ _ (fun he => ha (congrFun he _)) h1

/-- Recompute the root from a leaf `x` at address `a` and the sibling hashes `p`
(an authentication path, top level first). -/
def verify : (h : ℕ) → α → (Fin h → Bool) → (Fin h → α) → α
  | 0, x, _, _ => x
  | h + 1, x, a, p =>
    if a 0 then H (p 0) (verify h x (Fin.tail a) (Fin.tail p))
    else H (verify h x (Fin.tail a) (Fin.tail p)) (p 0)

/-- The honest authentication path for address `a`. -/
def openPath : (h : ℕ) → ((Fin h → Bool) → α) → (Fin h → Bool) → (Fin h → α)
  | 0, _, _ => Fin.elim0
  | h + 1, v, a =>
    Fin.cons (root H h fun b => v (Fin.cons (!a 0) b))
      (openPath h (fun b => v (Fin.cons (a 0) b)) (Fin.tail a))

/-- **Completeness**: honest authentication paths verify against the root. -/
theorem verify_open :
    ∀ (h : ℕ) (v : (Fin h → Bool) → α) (a : Fin h → Bool),
      verify H h (v a) a (openPath H h v a) = root H h v
  | 0, v, a => by
    have : a = Fin.elim0 := funext fun i => i.elim0
    subst this
    rfl
  | h + 1, v, a => by
    have ih := verify_open h (fun b => v (Fin.cons (a 0) b)) (Fin.tail a)
    simp only [Fin.cons_self_tail] at ih
    simp only [verify, openPath, Fin.cons_zero, Fin.tail_cons, ih, root]
    cases a 0 <;> rfl

/-- **Binding of openings**: two openings of the same address to different leaves that verify
against the same root give a collision of `H`. -/
theorem collision_of_verify :
    ∀ (h : ℕ) (a : Fin h → Bool) (x x' : α) (p p' : Fin h → α), x ≠ x' →
      verify H h x a p = verify H h x' a p' → Collision H
  | 0, _, x, x', _, _, hx, he => absurd he hx
  | h + 1, a, x, x', p, p', hx, he => by
    simp only [verify] at he
    split_ifs at he
    · rcases collision_or_eq he with hc | ⟨-, h1⟩
      · exact hc
      · exact collision_of_verify h _ x x' _ _ hx h1
    · rcases collision_or_eq he with hc | ⟨h0, -⟩
      · exact hc
      · exact collision_of_verify h _ x x' _ _ hx h0

end MerkleTree

namespace MerkleDamgard

variable {σ β : Type*} (f : σ → β → σ) (iv : σ)

/-- The chaining state after processing a block list (most recent block first). -/
def chain : List β → σ
  | [] => iv
  | b :: m => f (chain m) b

/-- Equal chaining states of equal-length different messages give a collision. -/
theorem collision_of_chain_eq :
    ∀ m m' : List β, m.length = m'.length → m ≠ m' → chain f iv m = chain f iv m' →
      Collision f
  | [], [], _, hm, _ => absurd rfl hm
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | b :: m, b' :: m', hl, hm, he => by
    simp only [chain] at he
    rcases collision_or_eq he with hc | ⟨h0, h1⟩
    · exact hc
    · subst h1
      exact collision_of_chain_eq m m' (by simpa using hl) (fun h => hm (by rw [h])) h0

/-- The Merkle–Damgård hash with length strengthening: the length is fed as a final block. -/
def hash (enc : ℕ → β) (m : List β) : σ := f (chain f iv m) (enc m.length)

/-- **Merkle–Damgård**: if the length encoding is injective, a collision of the hash gives a
collision of the compression function. -/
theorem collision_of_eq {enc : ℕ → β} (henc : enc.Injective) {m m' : List β} (hm : m ≠ m')
    (he : hash f iv enc m = hash f iv enc m') : Collision f := by
  unfold hash at he
  rcases collision_or_eq he with hc | ⟨h0, h1⟩
  · exact hc
  · exact collision_of_chain_eq f iv m m' (henc h1) hm h0

end MerkleDamgard

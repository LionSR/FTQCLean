/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Basic

/-!
# Lamport one-time signatures

For a one-way function `f : S → P` and `n`-bit messages, the secret key is a table
`sk : Fin n → Bool → S`, the public key is `pk i b = f (sk i b)`, and the signature of a
message `m` reveals `sk i (m i)` for each position.

* `Lamport.verify_sign`: honest signatures verify;
* `Lamport.forgery_inverts`: **security reduction** — from a signature of `m` and a valid
  signature on any other message `m'`, one reads off a preimage under `f` of a public value
  `pk i (m' i)` whose secret was never revealed (`m' i ≠ m i`). Thus forging after one
  signature inverts `f` on an unrevealed value; planting a challenge at a random unrevealed
  position gives a one-wayness adversary losing at most a factor `2 n`;
* `Lamport.forgery_collision_or_secret`: the forger's value is either a second preimage
  (a collision for `f`) or the secret itself.
-/

namespace Lamport

variable {S P : Type*} (f : S → P) {n : ℕ}

/-- The public key. -/
def pk (sk : Fin n → Bool → S) : Fin n → Bool → P := fun i b => f (sk i b)

/-- The signature of `m`. -/
def sign (sk : Fin n → Bool → S) (m : Fin n → Bool) : Fin n → S := fun i => sk i (m i)

/-- Verification. -/
def Verify (pk : Fin n → Bool → P) (m : Fin n → Bool) (σ : Fin n → S) : Prop :=
  ∀ i, f (σ i) = pk i (m i)

theorem verify_sign (sk : Fin n → Bool → S) (m : Fin n → Bool) :
    Verify f (pk f sk) m (sign sk m) := fun _ => rfl

/-- The revealed secrets after signing `m` are exactly the entries `sk i (m i)`. -/
theorem sign_reveals (sk : Fin n → Bool → S) (m : Fin n → Bool) (i : Fin n) :
    sign sk m i = sk i (m i) := rfl

/-- **Forging inverts `f` on an unrevealed public value.** -/
theorem forgery_inverts {sk : Fin n → Bool → S} {m m' : Fin n → Bool} {σ' : Fin n → S}
    (hne : m' ≠ m) (hv : Verify f (pk f sk) m' σ') :
    ∃ i, m' i ≠ m i ∧ f (σ' i) = pk f sk i (m' i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact ⟨i, hi, hv i⟩

/-- At the position found, the forger produced either a collision for `f` with the hidden
secret, or the hidden secret itself. -/
theorem forgery_collision_or_secret {sk : Fin n → Bool → S} {m m' : Fin n → Bool}
    {σ' : Fin n → S} (hne : m' ≠ m) (hv : Verify f (pk f sk) m' σ') :
    ∃ i, m' i ≠ m i ∧ (σ' i = sk i (m' i) ∨ (σ' i ≠ sk i (m' i) ∧ f (σ' i) = f (sk i (m' i)))) := by
  obtain ⟨i, hi, h⟩ := forgery_inverts f hne hv
  refine ⟨i, hi, ?_⟩
  by_cases hs : σ' i = sk i (m' i)
  · exact Or.inl hs
  · exact Or.inr ⟨hs, h⟩

/-- **Key reuse is insecure**: signing two complementary messages reveals the whole secret
key, so any message can then be signed. -/
theorem reuse_breaks (sk : Fin n → Bool → S) (m : Fin n → Bool) (m' : Fin n → Bool) :
    Verify f (pk f sk) m'
      (fun i => if m' i = m i then sign sk m i else sign sk (fun j => !m j) i) := by
  intro i
  by_cases h : m' i = m i
  · simp only [h, ↓reduceIte, sign, pk]
  · simp only [h, ↓reduceIte, sign, pk]
    cases hm : m i <;> cases hm' : m' i <;> simp_all

end Lamport

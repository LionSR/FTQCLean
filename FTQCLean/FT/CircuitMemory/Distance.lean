/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Memory

/-!
# Circuit distances from cuts

A *cut certificate* for a detector error model with a single observable is a family of `d`
vectors `cut i`, each the observable plus a combination of detectors, whose supports are pairwise
disjoint. Every undetected logical fault flips the observable and no detector, so it meets the
support of every `cut i`; the supports being disjoint, it has weight at least `d`
(`DistProblem.distGE_of_cuts`).

For a circuit-level memory the cuts are the final readout parities of representatives `z i` of the
logical `Z`. A fault on a `CNOT` of an `X`-check spreads to the data qubits of the later slots, a
*hook* error, and flips the parity on `z i` by `hookFlip S (z i) a k u v`; the cuts are disjoint
if no hook flips two of them. This is the circuit-level distance argument for the surface code with
the column cuts (Dennis–Kitaev–Landahl–Preskill `quant-ph/0110143`, Section IV; Tomita–Svore
`1404.3747`, hook errors).

## Main results

* `DistProblem.distGE_of_cuts`: a cut certificate of size `d` gives distance at least `d`.
* `CSSExtraction.hookFlip`: the flip of a readout parity by a hook.
* `CSSExtraction.hookFlip_of_hook`: representatives that no `X`-check meets twice are hook-safe in
  every order of the slots.
-/

open Matrix

namespace DistProblem

variable {Con ι : Type*} [Fintype Con] [Fintype ι]

/-- **Distance from a cut certificate.** If each of `d` vectors `cut i` is the observable plus a
combination of the checks, and no coordinate lies in two of their supports, then every
nontrivial logical has weight at least `d`. -/
theorem distGE_of_cuts (P : DistProblem Con Unit ι) {d : ℕ} (a : Fin d → Con → F2)
    (cut : Fin d → ι → F2) (hcut : ∀ i μ, ∑ c, a i c * P.H c μ + P.L () μ = cut i μ)
    (hdisj : ∀ μ i j, cut i μ ≠ 0 → cut j μ ≠ 0 → i = j) : P.DistGE d := by
  classical
  intro f ⟨hH, hL⟩
  have hL' : (P.L *ᵥ f) () ≠ 0 := fun h => hL (funext fun u => by cases u; exact h)
  have hdot : ∀ i, cut i ⬝ᵥ f ≠ 0 := by
    intro i
    have : cut i ⬝ᵥ f = ∑ c, a i c * (P.H *ᵥ f) c + (P.L *ᵥ f) () := by
      calc cut i ⬝ᵥ f = ∑ μ, (∑ c, a i c * P.H c μ + P.L () μ) * f μ := by
            simp only [dotProduct, hcut]
        _ = ∑ c, a i c * (P.H *ᵥ f) c + (P.L *ᵥ f) () := by
            simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mulVec, dotProduct,
              Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
    rw [this, hH]
    simpa using hL'
  have hex : ∀ i, ∃ μ, cut i μ ≠ 0 ∧ f μ ≠ 0 := by
    intro i
    obtain ⟨μ, -, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hdot i)
    exact ⟨μ, left_ne_zero_of_mul hμ, right_ne_zero_of_mul hμ⟩
  choose g hg using hex
  have hinj : Function.Injective g := fun i j h =>
    hdisj (g i) i j (hg i).1 (h ▸ (hg j).1)
  unfold hammingNorm
  calc d = (Finset.univ : Finset (Fin d)).card := by simp
    _ ≤ (Finset.univ.filter fun μ => f μ ≠ 0).card :=
      Finset.card_le_card_of_injOn g (fun i _ => by simpa using (hg i).2) hinj.injOn

end DistProblem

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

omit [DecidableEq V] [Fintype V] in
theorem eq_of_zAt_ne {d : ℕ} {z : Fin d → V → F2}
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j) {o : Option V} {i j : Fin d}
    (hi : zAt (z i) o ≠ 0) (hj : zAt (z j) o ≠ 0) : i = j := by
  cases o with
  | none => exact absurd rfl hi
  | some q => exact hdisj q i j hi hj

/-- The flip of the readout parity on `z` by a fault on the `CNOT` in slot `k` of `X`-check
`a`: `u` flags an `X` on the ancilla, which spreads to the data qubits of the later slots (a
*hook*), and `v` an `X` on the data qubit of slot `k`. -/
def hookFlip (S : Sched V) (z : V → F2) (a : Fin S.nX) (k : Fin S.W) (u v : F2) : F2 :=
  u * (∑ k', if k < k' then zAt z (S.sX a k') else 0) + v * zAt z (S.sX a k)

omit [DecidableEq V] [Fintype V] in
theorem exists_zAt_ne_of_hookFlip {z : V → F2} {a : Fin S.nX} {k : Fin S.W} {u v : F2}
    (h : hookFlip S z a k u v ≠ 0) : ∃ k', zAt z (S.sX a k') ≠ 0 := by
  by_contra hne
  push Not at hne
  simp [hookFlip, hne] at h

omit [DecidableEq V] [Fintype V] in
/-- Representatives no `X`-check meets twice satisfy the ordered hook condition, whatever the
order of the slots. -/
theorem hookFlip_of_hook {d : ℕ} {z : Fin d → V → F2}
    (hhook : ∀ a k k' i j, zAt (z i) (S.sX a k) ≠ 0 → zAt (z j) (S.sX a k') ≠ 0 → i = j)
    (a : Fin S.nX) (k : Fin S.W) (u v : F2) (i j : Fin d) (hi : hookFlip S (z i) a k u v ≠ 0)
    (hj : hookFlip S (z j) a k u v ≠ 0) : i = j := by
  obtain ⟨k₁, h₁⟩ := exists_zAt_ne_of_hookFlip hi
  obtain ⟨k₂, h₂⟩ := exists_zAt_ne_of_hookFlip hj
  exact hhook a k₁ k₂ i j h₁ h₂

end CSSExtraction

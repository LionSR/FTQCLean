/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Memory

/-!
# The circuit-level distance of the CSS `Z`-memory

A *cut certificate* for a detector error model with a single observable is a family of `d`
vectors `cut i`, each the observable plus a combination of detectors, whose supports are pairwise
disjoint. Every undetected logical fault flips the observable and no detector, so it meets the
support of every `cut i`; the supports being disjoint, it has weight at least `d`
(`DistProblem.distGE_of_cuts`).

For the circuit-level `Z`-memory of `FT/CircuitMemory/Memory.lean` the cuts are the final readout
parities `Σ_q z_i q · M_q` of `Z`-logical representatives `z_i = zL + Σ_b λ_i b · hZ b`. By
telescoping (`sum_detRow`) each such parity is the observable plus the detectors of the checks
in `λ_i`, and the flip of each parity under every fault mechanism was computed in
`Memory.lean`. The cuts are disjoint when

* the representatives `z_i` have disjoint supports, and
* every `X`-check meets the support of at most one representative (no *hook* error of an
  `X`-check ancilla spreads to two cuts), and
* every `X`-check commutes with every representative.

This is the circuit-level distance argument for the surface code with the column cuts (Dennis–
Kitaev–Landahl–Preskill `quant-ph/0110143`, Section IV; Tomita–Svore `1404.3747`, hook errors).

## Main results

* `DistProblem.distGE_of_cuts`: a cut certificate of size `d` gives distance at least `d`.
* `CSSExtraction.sum_lam_H_add_L`: a detector combination plus the observable is a readout
  parity.
* `CSSExtraction.distGE_memDem`: the circuit-level distance from disjoint, hook-safe cuts.
* `CSSExtraction.distGE_memDem_hook`: the same with the ordered hook condition (`hookFlip`):
  every suffix hook meets at most one cut oddly.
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

theorem memDem_H_apply (zL : V → F2) (c : Fin (T + 2) × Fin S.nZ)
    (μ : Mech V S.nX S.nZ S.W T) :
    (memDem S T zL).H c μ = detRow c ⬝ᵥ (faultModel S T).flipVec μ := rfl

theorem memDem_L_apply (zL : V → F2) (μ : Mech V S.nX S.nZ S.W T) :
    (memDem S T zL).L () μ = obsRow zL ⬝ᵥ (faultModel S T).flipVec μ := rfl

/-- **Detectors plus observable is a readout parity.** Summing, for every check `b` with
`λ b = 1`, all detectors of `b`, and adding the observable, gives the flip of the final readout
parity on `zL + Σ_b λ b · hZ b`. -/
theorem sum_lam_H_add_L (zL : V → F2) (lam : Fin S.nZ → F2) (μ : Mech V S.nX S.nZ S.W T) :
    ∑ c : Fin (T + 2) × Fin S.nZ, lam c.2 * (memDem S T zL).H c μ + (memDem S T zL).L () μ =
      readoutFlip (zL + ∑ b, lam b • S.hZ b) μ := by
  simp only [memDem_H_apply, memDem_L_apply, readoutFlip]
  generalize (faultModel S T).flipVec μ = w
  rw [Fintype.sum_prod_type_right]
  simp only [← smul_eq_mul, ← smul_dotProduct, ← Finset.smul_sum, ← sum_dotProduct,
    ← add_dotProduct, sum_detRow]
  congr 1
  simp only [obsRow, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_smul,
    Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [add_comm, Finset.sum_comm]

omit [DecidableEq V] [Fintype V] in
theorem exists_zAt_ne_of_xg {z : V → F2} {a : Fin S.nX} {k : Fin S.W}
    {τa τq : Option SinglePauliType}
    (h : oxBit τa * (∑ k', if k < k' then zAt z (S.sX a k') else 0) +
      oxBit τq * zAt z (S.sX a k) ≠ 0) : ∃ k', zAt z (S.sX a k') ≠ 0 := by
  by_contra hne
  push Not at hne
  simp [hne] at h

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

/-- **Disjoint cuts**: under the hypotheses of `distGE_memDem_hook`, no fault mechanism flips the
readout parities of two of the representatives. -/
theorem readoutFlip_disj {d : ℕ} {z : Fin d → V → F2}
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k u v i j, hookFlip S (z i) a k u v ≠ 0 → hookFlip S (z j) a k u v ≠ 0 → i = j)
    (hXz : ∀ i a, S.hX a ⬝ᵥ z i = 0) (μ : Mech V S.nX S.nZ S.W T) (i j : Fin d)
    (hi : readoutFlip (z i) μ ≠ 0) (hj : readoutFlip (z j) μ ≠ 0) : i = j := by
  cases μ with
  | idle r q τ =>
      rw [readoutFlip_idle] at hi hj
      exact hdisj q i j (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj)
  | xg r a k τa τq =>
      rw [readoutFlip_xg] at hi hj
      exact hhook a k _ _ i j hi hj
  | zg r b k τq τb =>
      rw [readoutFlip_zg] at hi hj
      exact eq_of_zAt_ne hdisj (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj)
  | prepX r a τ =>
      rw [readoutFlip_prepX, hXz, mul_zero] at hi
      exact absurd rfl hi
  | prepZ r b τ =>
      rw [readoutFlip_prepZ] at hi
      exact absurd rfl hi
  | roZ r b =>
      rw [readoutFlip_roZ] at hi
      exact absurd rfl hi
  | roF q =>
      rw [readoutFlip_roF] at hi hj
      exact hdisj q i j hi hj

/-- **The circuit-level distance of the CSS `Z`-memory, with ordered hooks.** Let
`z i = zL + Σ_b λ i b · hZ b` (`i < d`) be `Z`-logical representatives with pairwise disjoint
supports, each commuting with every `X`-check, such that every hook of an `X`-check (the data
qubits of a suffix of its slots, possibly with the data qubit of the first of them removed)
meets at most one of them oddly. Then every undetected logical fault of the circuit-level
`Z`-memory has at least `d` faulty locations. This is the condition met by the rotated surface
code with a hook-aware `CNOT` order (Tomita–Svore `1404.3747`). -/
theorem distGE_memDem_hook {d : ℕ} (zL : V → F2) (z : Fin d → V → F2)
    (lam : Fin d → Fin S.nZ → F2) (hz : ∀ i, z i = zL + ∑ b, lam i b • S.hZ b)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k u v i j, hookFlip S (z i) a k u v ≠ 0 → hookFlip S (z j) a k u v ≠ 0 → i = j)
    (hXz : ∀ i a, S.hX a ⬝ᵥ z i = 0) : (memDem S T zL).DistGE d :=
  DistProblem.distGE_of_cuts _ (fun i c => lam i c.2) (fun i μ => readoutFlip (z i) μ)
    (fun i μ => by rw [hz]; exact sum_lam_H_add_L zL (lam i) μ) (readoutFlip_disj hdisj hhook hXz)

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

/-- **The circuit-level distance of the CSS `Z`-memory.** Let `z i = zL + Σ_b λ i b · hZ b`
(`i < d`) be `Z`-logical representatives with pairwise disjoint supports, each commuting with
every `X`-check, such that no `X`-check meets two of them. Then every undetected logical fault of
the circuit-level `Z`-memory has at least `d` faulty locations. -/
theorem distGE_memDem {d : ℕ} (zL : V → F2) (z : Fin d → V → F2) (lam : Fin d → Fin S.nZ → F2)
    (hz : ∀ i, z i = zL + ∑ b, lam i b • S.hZ b)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k k' i j, zAt (z i) (S.sX a k) ≠ 0 → zAt (z j) (S.sX a k') ≠ 0 → i = j)
    (hXz : ∀ i a, S.hX a ⬝ᵥ z i = 0) : (memDem S T zL).DistGE d :=
  distGE_memDem_hook zL z lam hz hdisj (hookFlip_of_hook hhook) hXz

/-- A representative `zL + Σ_b λ b · hZ b` commutes with every `X`-check when `zL` does and the
checks are orthogonal. -/
theorem hX_dotProduct_rep (zL : V → F2) (lam : Fin S.nZ → F2)
    (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) (a : Fin S.nX) :
    S.hX a ⬝ᵥ (zL + ∑ b, lam b • S.hZ b) = 0 := by
  simp [dotProduct_add, dotProduct_sum, dotProduct_smul, horth, hzL]

/-- **The circuit-level distance of the CSS `Z`-memory**, with the commutation of the
representatives derived from the orthogonality of the checks. -/
theorem distGE_memDem_of_orth {d : ℕ} (zL : V → F2) (z : Fin d → V → F2)
    (lam : Fin d → Fin S.nZ → F2) (hz : ∀ i, z i = zL + ∑ b, lam i b • S.hZ b)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k k' i j, zAt (z i) (S.sX a k) ≠ 0 → zAt (z j) (S.sX a k') ≠ 0 → i = j)
    (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) :
    (memDem S T zL).DistGE d :=
  distGE_memDem zL z lam hz hdisj hhook fun i a => by
    rw [hz]; exact hX_dotProduct_rep zL (lam i) horth hzL a

/-- **The circuit-level distance of the CSS `Z`-memory with ordered hooks**, with the commutation
of the representatives derived from the orthogonality of the checks. -/
theorem distGE_memDem_hook_of_orth {d : ℕ} (zL : V → F2) (z : Fin d → V → F2)
    (lam : Fin d → Fin S.nZ → F2) (hz : ∀ i, z i = zL + ∑ b, lam i b • S.hZ b)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k u v i j, hookFlip S (z i) a k u v ≠ 0 → hookFlip S (z j) a k u v ≠ 0 → i = j)
    (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) :
    (memDem S T zL).DistGE d :=
  distGE_memDem_hook zL z lam hz hdisj hhook fun i a => by
    rw [hz]; exact hX_dotProduct_rep zL (lam i) horth hzL a

end CSSExtraction

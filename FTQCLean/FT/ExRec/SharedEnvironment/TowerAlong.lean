/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SharedEnvironment.Tower
import FTQCLean.FT.Threshold.Noise.RealizedDrop

/-!
# Theorem 14.7 for towers whose levels drop locations

`HilbertMB.toleratesRate_envTower` asks that the circuit compiled from the level `k` be the level
`k + 1` itself. In a tower with attempts, the level `k + 1` has locations that the compiled
circuit leaves out, such as the placeholders at the end of the attempts, which act on qubits no
later location reads. Here the circuit `C' k` compiled from `C k` by gadgets is only asked to
be realized in the level `k + 1` after dropping these locations
(`NoisyCircuit.RealizedDrop`): every realization of the level `k + 1` confined to a fault path
is a realization of `C' k` confined to the faults at the kept locations. The level reductions
of the compiled circuits are carried to the tower by `LevelReduction.comapDrop`, which keeps the
sizes of the malignant sets and their enumerator.

## Main statements

* `HilbertMB.toleratesRate_envTower_alongFr`: **Theorem 14.7 for a tower of levels with
  environment blocks and frames whose compiled circuits drop locations of the next level.**
* `HilbertMB.toleratesRate_envTower_along`: the same without frames.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 14.1, Lemma 14.5, Theorems 14.6, 14.7, eq. (14.61).
-/

open Finset

namespace HilbertMB

open HilbertStrip Compile

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n n' : ℕ → ℕ}
  {B Lb M Lk Le Lg W Rb B' Lb' M' : ℕ → Type} [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ k, Fintype (Lb k)] [∀ k, DecidableEq (Lb k)]
  [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
  [∀ k, Fintype (Lk k)] [∀ k, DecidableEq (Lk k)] [∀ k, Fintype (Le k)]
  [∀ k, DecidableEq (Le k)] [∀ k, Fintype (Lg k)] [∀ k, DecidableEq (Lg k)]
  [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)] [∀ k, Fintype (Rb k)] [∀ k, DecidableEq (Rb k)]
  [∀ k, Fintype (B' k)] [∀ k, DecidableEq (B' k)] [∀ k, Fintype (Lb' k)]
  [∀ k, DecidableEq (Lb' k)] [∀ k, Fintype (M' k)] [∀ k, DecidableEq (M' k)]
  [∀ k, Nonempty (B' k)]

/-- **Theorem 14.7 for towers with environment blocks and frames whose compiled circuits drop
locations** (Gottesman, Theorem 14.7, p. 273, with Theorem 14.6 for an environment shared by
the gadgets). Let `C k` be circuits laid out in blocks `Λ k` with environment blocks `En k`, and
let `C' k` be compiled from `C k` by gadgets (`SegLevel`) with frames, fault tolerant in the
frames of the level (`SegLevel.IsFTEFr`) for a code correcting `t ≥ 1` errors inside the
realizations that reach the environment blocks through their environments only. If
every realization of `C (k + 1)` is a realization of `C' k` with the locations outside the image
of `g k` dropped, and the exRec of every location of every level contains at most `A` locations
of the compiled circuit, the tower `C` tolerates, for the noise with block-local faults reaching
the environment blocks through their environments only, every rate below the threshold of
eq. (14.61) for the numbers `A.choose r`. -/
theorem toleratesRate_envTower_alongFr {Fr : ℕ → Type} [∀ k, Fintype (Fr k)]
    [∀ k, DecidableEq (Fr k)] [∀ k, Inhabited (Fr k)]
    (C : ∀ k, CMCircuit (n k) (B k → Lb k) (M k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k)) (En : ∀ k, Finset (B k))
    (C' : ∀ k, CMCircuit (n' k) (B' k → Lb' k) (M' k) Out)
    (blk' : ∀ k, Fin (n' k + 2) → Finset (B' k))
    (H : ∀ k, SegLevel (C k) (Λ k) (C' k) (blk' k) (W k) (Le k) (Lg k) (Rb k) (Fr k))
    (g : ∀ k, Fin (n' k + 2) ↪ Fin (n (k + 1) + 2))
    (h₁ : ∀ k, ((C (k + 1)).noisyEnvAny (Λ (k + 1)).blk (En (k + 1))).RealizedDrop
      ((C' k).noisyEnvAny (blk' k) ((H k).envSys (En k))) (g k))
    {t : ℕ} (ht : 1 ≤ t) (hft : ∀ k, (H k).IsFTEFr t (En k))
    (hlay : ∀ k, (H k).IsEnvLayout (En k)) {A : ℕ}
    (hA : ∀ k j, #(univ.filter fun x =>
      (Λ k).W.inExRec (Le := Le k) (Lg := fun _ => Lg k) j (fun _ => false) ((H k).e x) = true)
        ≤ A)
    (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < MalignantEnumerator.fixedThreshold (fun r => (A.choose r : ℝ)) t A) :
    ToleratesRate I (fun k => (C k).noisyEnvAny (Λ k).blk (En k)) p := by
  have hc : ∀ k, (H k).ECorrectBy (En k) t := fun k => (H k).eCorrectByFr (hft k) (hlay k)
  have hmal : ∀ k j, ∀ S ∈ (H k).decSim.pre ((H k).eMinMal (En k) t j), t + 1 ≤ #S :=
    fun k j S hS => by
      simpa using SegLevel.lt_card_of_mem_eMinMal (hc k) ((H k).decSim.mem_pre.mp hS)
  refine MalignantEnumerator.toleratesRate_of_nonneg_of_lt_fixedThreshold _
    (fun k => ((H k).envLevelReduction (hlay k) (hc k)).comapDrop (h₁ k))
    (fun (_ : Unit) r => (A.choose r : ℝ)) (fun _ _ => Nat.cast_nonneg _) ht
    (fun k j S hS => ?_) (fun k j => ⟨(), fun q hq => ?_⟩) hp0 fun _ => hp
  · obtain ⟨S', hS', rfl⟩ := (LevelReduction.mem_malignant_comapDrop _ _).mp hS
    rw [card_map]
    exact hmal k j S' hS'
  rw [LevelReduction.enumerator_comapDrop]
  refine MalignantEnumerator.sum_pow_card_le_poly_choose (hA k j)
    (fun S hS => ⟨fun x hx => ?_, hmal k j S hS⟩) hq
  exact mem_filter.mpr ⟨mem_univ x, (Λ k).W.mem_exRec.mp
    ((SegLevel.mem_eMinMal.mp ((H k).decSim.mem_pre.mp hS)).1 (mem_map_of_mem _ hx))⟩

/-- **Theorem 14.7 for towers with environment blocks whose compiled circuits drop locations**
(Gottesman, Theorem 14.7, p. 273, with Theorem 14.6 for an environment shared by the gadgets).
Let `C k` be circuits laid out in blocks `Λ k` with environment blocks `En k`, and let `C' k` be
compiled from `C k` by gadgets (`SegLevel`), fault tolerant for a code correcting `t ≥ 1` errors
inside the realizations that reach the environment blocks through their environments only. If
every realization of `C (k + 1)` is a realization of `C' k` with the locations outside the image
of `g k` dropped, and the exRec of every location of every level contains at most `A` locations
of the compiled circuit, the tower `C` tolerates, for the noise with block-local faults reaching
the environment blocks through their environments only, every rate below the threshold of
eq. (14.61) for the numbers `A.choose r`. -/
theorem toleratesRate_envTower_along (C : ∀ k, CMCircuit (n k) (B k → Lb k) (M k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k)) (En : ∀ k, Finset (B k))
    (C' : ∀ k, CMCircuit (n' k) (B' k → Lb' k) (M' k) Out)
    (blk' : ∀ k, Fin (n' k + 2) → Finset (B' k))
    (H : ∀ k, SegLevel (C k) (Λ k) (C' k) (blk' k) (W k) (Le k) (Lg k) (Rb k))
    (g : ∀ k, Fin (n' k + 2) ↪ Fin (n (k + 1) + 2))
    (h₁ : ∀ k, ((C (k + 1)).noisyEnvAny (Λ (k + 1)).blk (En (k + 1))).RealizedDrop
      ((C' k).noisyEnvAny (blk' k) ((H k).envSys (En k))) (g k))
    {t : ℕ} (ht : 1 ≤ t) (hft : ∀ k, (H k).IsFTE t (En k))
    (hlay : ∀ k, (H k).IsEnvLayout (En k)) {A : ℕ}
    (hA : ∀ k j, #(univ.filter fun x =>
      (Λ k).W.inExRec (Le := Le k) (Lg := fun _ => Lg k) j (fun _ => false) ((H k).e x) = true)
        ≤ A)
    (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < MalignantEnumerator.fixedThreshold (fun r => (A.choose r : ℝ)) t A) :
    ToleratesRate I (fun k => (C k).noisyEnvAny (Λ k).blk (En k)) p :=
  toleratesRate_envTower_alongFr C Λ En C' blk' H g h₁ ht (fun k => (hft k).isFTEFr) hlay hA I
    hp0 hp

end HilbertMB

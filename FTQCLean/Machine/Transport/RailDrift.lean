/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/


import FTQCLean.Machine.Transport.RailStock
import FTQCLean.Machine.Transport.RailGates

/-!
# A phase carried by a reused partner word

A computational word in the secondary register need not be fresh.
Its only effect in a permitted flight is a phase on specified
primaries. Their rotations commute through all intervening layers
on a control wire.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat
open scoped Kronecker

namespace AtomArray.Transport.Rail

noncomputable section

open Cat.Timeline (select)
open Echo (rotation rotation_add rotation_zero)
open Code

variable {A B Φ : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- `G` is implemented up to a scalar and a phase on `S` acting
before `G`. Scalars in distinct trajectories are kept separate. -/
def Drift (S : Finset A) (G : Quantum.Op A) (L : List (Quantum.Op (A ⊕ B))) (x : B → F2) :=
  ∃ (c : ℂ) (θ : A → ℝ), OnSites S θ ∧ Carries (c • (G * rotation θ)) L x

def CommutesAt (S : Finset A) (G : Quantum.Op A) :=
  ∀ θ, OnSites S θ → rotation θ * G = G * rotation θ

variable {S : Finset A} {G H : Quantum.Op A} {L N : List (Quantum.Op (A ⊕ B))}
  {x : B → F2}

theorem CommutesAt.empty (G : Quantum.Op A) : CommutesAt ∅ G := by
  intro θ h
  simp [h.empty, rotation_zero]

theorem CommutesAt.mul (hg : CommutesAt S G) (hh : CommutesAt S H) :
    CommutesAt S (G * H) := by
  intro θ h
  rw [← Matrix.mul_assoc, hg _ h, Matrix.mul_assoc, hh _ h, Matrix.mul_assoc]

theorem Drift.of_carries (S : Finset A) (h : Carries G L x) : Drift S G L x := by
  refine ⟨1,0,OnSites.zero _,?_⟩
  simpa only [rotation_zero, Matrix.mul_one, one_smul] using h

theorem Drift.append (h : Drift S G L x) (g : Drift S H N x) (hc : CommutesAt S G) :
    Drift S (H * G) (L ++ N) x := by
  obtain ⟨c,θ,hθ,h⟩ := h
  obtain ⟨d,φ,hφ,g⟩ := g
  refine ⟨d * c,φ + θ,hφ.add hθ,?_⟩
  have he := h.append g
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc _ G,
    Matrix.mul_assoc H _ G, hc _ hφ, ← Matrix.mul_assoc H, Matrix.mul_assoc,
    ← rotation_add] at he
  exact he

variable (R : Shield A B Φ)

/-- Condition on one chosen word, without any operator restriction
on the other secondary sectors. -/
def Shield.Shifts (x : B → F2) (S : Finset A) :=
  ∀ f, ∃ (c : ℂ) (θ : A → ℝ), OnSites S θ ∧
    R.phase f * (R.gate * (select A x)ᴴ) =
      c • (R.gate * (select A x)ᴴ * rotation θ)

theorem Shield.shifts_fresh (S : Finset A) : R.Shifts R.word S := by
  intro f
  refine ⟨1,0,OnSites.zero _,?_⟩
  simpa only [rotation_zero, Matrix.mul_one, one_smul] using R.fixed f

variable {R} (h : R.Shifts x S)

include h in
theorem Shield.Shifts.path (l : List Φ) :
    ∃ (c : ℂ) (θ : A → ℝ), OnSites S θ ∧
      total (journey R l) * (R.gate * (select A x)ᴴ) =
        c • (R.gate * (select A x)ᴴ * rotation θ) := by
  induction l with
  | nil =>
    exact ⟨1,0,OnSites.zero _, by simp [total, journey, rotation_zero]⟩
  | cons f l ih =>
    obtain ⟨c,θ,hθ,hc⟩ := h f
    obtain ⟨d,φ,hφ,hd⟩ := ih
    refine ⟨c * d,φ + θ,hφ.add hθ,?_⟩
    rw [show total (journey R (f :: l)) = total (journey R l) * R.phase f by
      simp [total, journey], Matrix.mul_assoc, hc, Matrix.mul_smul, ← Matrix.mul_assoc,
      hd, Matrix.smul_mul, smul_smul, Matrix.mul_assoc _ (rotation φ), rotation_add]

include h in
theorem Shield.Shifts.visit (l r : List Φ) (g : (A → F2) → ℂ) :
    ∃ (c : ℂ) (θ : A → ℝ), OnSites S θ ∧
      R.gate * total (journey R r) * lift B (diagonal g) * total (journey R l) *
        R.gate * (select A x)ᴴ =
        (select A x)ᴴ * (c • (diagonal g * rotation θ)) := by
  obtain ⟨c,θ,hθ,hc⟩ := h.path (l ++ r)
  refine ⟨c,θ,hθ,?_⟩
  have hm : R.gate * total (journey R r) * lift B (diagonal g) =
      lift B (diagonal g) * (R.gate * total (journey R r)) :=
    ((R.commutes g).mul_left (commute_journey R r g)).eq
  rw [show journey R (l ++ r) = journey R l ++ journey R r by simp [journey],
    total_append] at hc
  rw [hm]
  simp only [Matrix.mul_assoc] at hc ⊢
  rw [hc, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc R.gate,
    show R.gate * R.gate = 1 from R.twice, Matrix.one_mul, ← Matrix.mul_assoc,
    select_lift, Matrix.mul_smul, Matrix.mul_assoc]

variable {ps : List (A × A)} {qs : List A} (n : (A ↪ B) → ℕ) (f g : ℕ → Φ)

include h in
theorem Shield.Shifts.cz (u v : ℕ) (hd : (ps.flatMap fun p => [p.1, p.2]).Nodup) :
    Drift S (zeroOp (emitRydberg ps)) (run R f (Code.cz R n u v ps)) x := by
  obtain ⟨l,hl⟩ := total_outbound R f n u v
  obtain ⟨r,hr⟩ := total_inbound R (fun i => f (i + (outbound R n u v ++
    pulse (emitRydberg (edges B ps))).length)) n u v
  obtain ⟨c,θ,hθ,hc⟩ := h.visit l r (sign ps)
  refine ⟨c,θ,hθ,?_⟩
  rw [Carries, Code.cz, run_append, run_append, total_append, total_append, total_pulse,
    hl, hr, matching_lift hd, diagonal_eq hd]
  simpa only [Matrix.mul_assoc] using hc

include h in
theorem Shield.Shifts.detector (u v : ℕ) :
    Drift S 1 (run R f (outbound R n u v) ++ run R g (inbound R n u v)) x := by
  obtain ⟨l,hl⟩ := total_outbound R f n u v
  obtain ⟨r,hr⟩ := total_inbound R g n u v
  obtain ⟨c,θ,hθ,hc⟩ := h.path (l ++ r)
  refine ⟨c,θ,hθ,?_⟩
  rw [show journey R (l ++ r) = journey R l ++ journey R r by simp [journey],
    total_append, Matrix.mul_assoc] at hc
  rw [Carries, total_append, hl, hr]
  simp only [Matrix.mul_assoc]
  rw [hc, Matrix.mul_smul, ← Matrix.mul_assoc R.gate, ← Matrix.mul_assoc R.gate,
    show R.gate * R.gate = 1 from R.twice]
  simp [Matrix.mul_smul]

theorem Drift.hadamards (R : Shield A B Φ) (f : ℕ → Φ) (x : B → F2) (hd : qs.Nodup) :
    Drift S (zeroOp (hadamards qs)) (run R f (Code.h B qs)) x := by
  apply Drift.of_carries
  rw [Carries, Code.h, total_pulse, hadamards_lift hd, select_lift]

theorem CommutesAt.hadamards (hd : qs.Nodup) (hs : ∀ i ∈ S, i ∉ qs) :
    CommutesAt S (zeroOp (AtomArray.Transport.hadamards qs)) := by
  intro θ hθ
  rw [zeroOp_hadamards hd, rotation, piKron_mul, piKron_mul]
  refine congrArg piKron (funext fun i => ?_)
  by_cases hi : i ∈ S
  · simp [hs i hi]
  · simp [hθ i hi, Echo.turn_zero]

theorem CommutesAt.cz (S : Finset A) (hd : (ps.flatMap fun p => [p.1, p.2]).Nodup) :
    CommutesAt S (zeroOp (emitRydberg ps)) := by
  intro θ _
  rw [diagonal_eq hd, Echo.rotation_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun _ => mul_comm _ _)

end

end AtomArray.Transport.Rail

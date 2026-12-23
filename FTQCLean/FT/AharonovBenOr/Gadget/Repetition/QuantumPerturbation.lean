/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.SignedQuantumOutput
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.QuantumThreshold

/-!
# Coherent threshold for the affine quantum compiler

Every device comparison is an equality on one set of physical ports.
The proof carries this identity through the entire computation, including
the ideal boundary encoder, decoder and untouched reference system.
-/

open Matrix Finset Function

open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.Repetition.Quantum

open SignedClock PhysicalClock

noncomputable section

/-- The device at each leaf is specified for the four comparison modes.
Only the response at this one leaf appears in the hypothesis. -/
structure Noise (n m t r : ℕ) where
  scale : Sites n m t r → ℝ
  nonneg : ∀ a, 0 ≤ scale a
  device : Sites n m t r → Mode → Model
  compare : ∀ a, Compare (scale a) (fun u => active (device a u))

variable {n m t r k : ℕ}

theorem bit (x : Sites n m t r → Mode) (v : Fin t) (i : Fin n) (a : Address (width m) r) :
    Address.get (marked (Repetition.marked x) v i) a = flag (x ((v, i), a)) := by
  rw [marked, Address.faultLabels, Address.get_label]
  simp [Repetition.marked]
  rfl

theorem empty (n m t r k : ℕ) : classify k (∅ : Finset (Sites n m t r)) = ∅ := by
  apply (sparse _).mpr
  intro j i
  have he : marked (∅ : Finset (Sites n m t r)) j i = Labels.constant false r := by
    have h (u : ℕ) : Address.label (fun _ : Address (width m) u => false) =
        Labels.constant false u := by
      induction u with
      | zero => rfl
      | succ u ih => exact funext fun _ => ih
    simp [marked, Address.faultLabels, h]
  rw [he]
  exact Labels.sparse_empty

namespace Noise

variable (b : Noise n m t r) (p : Program n m t)

def devices (x : Sites n m t r → Mode) : Fin t → Rack n m r :=
  fun j i a => b.device ((j, i), a) (x ((j, i), a))

def channel (hm : 0 < m) (x : Sites n m t r → Mode) :=
  transfer hm p (marked (Repetition.marked x)) (b.devices x)

theorem response (hm : 0 < m) (x : Sites n m t r → Mode) (s : Sites n m t r) :
    Response True (b.scale s) (fun u => b.channel p hm (update x s u)) := by
  let P (w : Fin t × Fin n × Address (width m) r) := ((w.1, w.2.1), w.2.2) = s
  have hf : Focus P := by
    rintro ⟨j, i, a⟩ ⟨j', i', a'⟩ h g
    have he := Prod.mk.inj (h.trans g.symm)
    exact Prod.ext (Prod.mk.inj he.1).1 (Prod.ext (Prod.mk.inj he.1).2 he.2)
  have he := execute_response p P
    (fun u => marked (Repetition.marked (update x s u)))
    (fun u v => plant (b.devices (update x s u) v)) hf (by
      intro v i a I O _ _ _ _ g
      exact one_change_flag x s ((v, i), a) b.scale
        (fun u f => (active (b.device ((v, i), a) u) g f).channel)
        (b.compare _ g) _ (fun u => bit _ _ _ a))
  have hl := (Response.const False (b.scale s) (encoder n r hm).channel).comp he False.elim
  exact (hl.comp (Response.const False (b.scale s) (decoder n m r).channel)
    (fun _ => id)).extend (fun _ => trivial)

variable {E : Type} [Fintype E] [DecidableEq E] {u : ℕ}
  (e : Fin u ≃ Data n m × E) (ρ : Matrix (Data n m × E) (Data n m × E) ℂ)

def observe (hm : 0 < m) (x : Sites n m t r → Mode) := joint e ρ (b.channel p hm x)

theorem difference (hm : 0 < m) : Difference (b.observe p e ρ hm) b.scale := by
  intro i x
  ext a a'
  exact (((b.response p hm x i).tensorRight E).output ρ (e a) (e a')).diff

theorem clean (hm : 4 * k < m) (hp : Reversible p) (F : Finset (Sites n m t r))
    (hf : classify k F = ∅) :
    b.observe p e ρ (by omega) (mask (fun _ => .actual) F) = joint e ρ (logical p) := by
  unfold observe channel joint
  rw [marked_mask, transfer_exact hm hp _ _ ((sparse _).mp hf)]

theorem error (hk : 0 < k) (hm : 4 * k < m) (hp : Reversible p)
    (hd : ∀ i, 2 * b.scale i ≤ limit (width m)) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    traceNorm (b.observe p e ρ (by omega) (fun _ => .actual) - joint e ρ (logical p)) ≤
      (1 + rate (width m) k (limit (width m)) r) ^ (t * n) - 1 := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    quantum_le _ hk (b.difference p e ρ (by omega)) b.nonneg hd
      (fun x => joint_psd _ hρ _) (fun x => joint_trace _ ht (transfer_tp _ _ _ _))
      (empty _ _ _ _ _) _ (b.clean p e ρ hm hp)

end Noise

/-- Joint trace norm, with arbitrary finite entangled inputs. The
circuit and its physical clock are fixed before the perturbation. -/
theorem signed_threshold (hk : 0 < k) (hm : 4 * k < m)
    {p : Program n m t} (hp : Reversible p) {ε : ℝ} (hε : 0 < ε) :
    let r := SignedClock.depth k (t * n) ε
    0 < limit (width m) ∧ Budget k (min (ε / 2) (1 / 2)) r p ∧
    ∀ (b : Noise n m t r), (∀ i, 2 * b.scale i ≤ limit (width m)) →
      ∀ (E : Type) [Fintype E] [DecidableEq E] (u : ℕ) (e : Fin u ≃ Data n m × E)
        (ρ : Matrix (Data n m × E) (Data n m × E) ℂ), ρ.PosSemidef → ρ.trace = 1 →
        traceNorm (b.observe p e ρ (by omega) (fun _ => .actual) - joint e ρ (logical p)) ≤
          ε := by
  intro r
  refine ⟨limit_pos _, resources hk (by omega) p _, ?_⟩
  intro b hd E _ _ u e ρ hρ ht
  exact (b.error p e ρ hk hm hp hd hρ ht).trans (rate_at_depth _ _ hk hε)

end

end FTQCLean.AharonovBenOr.Repetition.Quantum

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.Calibration
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Backend

/-!
# The same schedule for location-specific diamond noise

The post-gate model is a special case of arbitrary close replacement
channels. Interchanging simultaneous gates preserves the whole map
for the actual locations, including the waits.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

variable (d : Hardware G J)

theorem Net.powered_seq (u : Net G J A B) (v : Net G J B C) :
    ((u.thenDo v).powered d).adjoint.map =
      (u.powered d).adjoint.map.comp (v.powered d).adjoint.map :=
  LinearMap.ext (pull_comp _ _)

theorem Net.powered_par (u : Net G J A B) (v : Net G J C D) :
    ((u.both v).powered d).adjoint.map =
      pullPair (u.powered d).adjoint.map (v.powered d).adjoint.map :=
  (pullPair_pull _ _).symm

theorem Net.powered_ports (u : Net G J A B) (i : C ≃ A) (o : D ≃ B) :
    ((u.wires i o).powered d).adjoint.map = realign i o (u.powered d).adjoint.map :=
  (realign_pull _ _ _).symm

theorem Reorders.powered {u v : Net G J A B} (h : Reorders u v) :
    (u.powered d).adjoint.map = (v.powered d).adjoint.map := by
  induction h with
  | refl => rfl
  | trans _ _ a b => exact a.trans b
  | seq _ _ a b => rw [Net.powered_seq, Net.powered_seq, a, b]
  | par _ _ a b => rw [Net.powered_par, Net.powered_par, a, b]
  | ports _ _ _ a => rw [Net.powered_ports, Net.powered_ports, a]
  | assoc => simp only [Net.powered_seq, LinearMap.comp_assoc]
  | swap => simp only [Net.powered_seq, Net.powered_par, pullPair_comp]
  | spread =>
    simp only [Net.powered_seq, Net.powered_ports]
    exact realign_comp _ _ _ _ _

theorem Reorders.run {u v : Net G J A B} (h : Reorders u v) :
    (v.run (fun _ => true) d).map = (u.run (fun _ => true) d).map :=
  map_of_pull (h.powered d).symm

theorem Implementation.Calibration.close {L : Implementation G H s}
    (c : L.Calibration δ) (hd : 0 ≤ δ) : L.Approximates (2 * δ) := by
  intro g
  have he : (L.body g).ideal.map - (G.gate g).map =
      (↑δ : ℂ) • ((c.residual g).map - (G.gate g).map) := by
    rw [c.identity, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
    abel
  rw [he]
  have hp := ((Diamond.tp (c.complete g)).sub (Diamond.tp (G.complete g))).scale (↑δ : ℂ)
  exact hp.mono (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]; linarith)

theorem Implementation.Schedule.local_output {L : Implementation G H s}
    {u : Net G J A B} (p : L.Schedule u true)
    (hl : L.Fits t w) (c : L.Calibration δ) (hd : 0 ≤ δ)
    [Fintype O] [DecidableEq O] {x : Wire A Q} {f : Wire B Q → O} {ideal : O → ℝ}
    (h : u.LocalOutput x f ideal q ε) :
    p.rows.net.LocalOutput x f ideal (reducedRate q (2 * δ) s) ε := by
  intro η hη hr d' hh
  have hx := h _ (by positivity : 0 ≤ (s : ℝ) * η + 2 * δ)
    (effective_rate hη hr) _ (hl.contract_close (c.close hd) hη hh)
  rw [Net.noisy, p.orders.run d', L.run_expand]
  exact hx

end

end FTQCLean.AharonovBenOr.LevelReduction

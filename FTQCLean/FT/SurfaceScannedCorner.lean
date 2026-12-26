/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceScannedGood

/-!
# The off-code factory handoff on the native circuit

A single corner fault fires at a preassigned feedback address.
Every positive joint tape hands the corresponding off-code state
to the controller. The output law remains exactly ideal.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Relay (Packet)
open Sweep.Latency.Concurrent.Live (rate)
open Sweep.Latency (selectSite)

namespace Corner

variable {K r n k : ℕ} {Y : Type} [DecidableEq Y]

theorem shipped (pay : Relay.budget K (r + 1) n k < rate) (j : Fin (8 * k))
    {i : Fin 4} {l : List (Fin 4)} (last : (univ : Finset (Fin 4)).toList = i :: l) :
    (root (path K r n j i) (labels K r n k) true j).Ensures
      (fun v => v.ket ∉ (surfaceCode (K + 1)).toStabCode.codeSpace) := by
  let f := path K r n j i
  let L := labels K r n k
  let a := comparePath f
  let b := compareLabels f L
  have ok := certified K r n j i pay true
  have all := Relay.Ledger.valid a b (not_or.mp ok).1
  let H := Relay.panel a b true j
  let F := Relay.leaves a b true j
  have internal (x : Relay.Tree.Ports (r + 1)) : (H x).Valid (ends f L true) := all _
  have ready (x : Relay.Tree.Seeds (r + 1)) :
      Bell.Allowed (ends f L true) (Relay.Stages.outputFrame (F x).path) :=
    Relay.Ledger.leaf_frame a b true _
  have hit := Relay.Corner.tree_marked (ends f L true) H F i l last (seen K r n j i)
    internal ready (fun _ => leaf_clear K r n j i _)
  refine (root_same f L true j).ensures hit ?_
  intro v w h no inside
  obtain ⟨c, _, e⟩ := h
  exact no (e.symm ▸ Submodule.smul_mem _ c inside)

theorem delivered (pay : Relay.budget K (r + 1) n k < rate) (j : Fin (8 * k))
    {i : Fin 4} {l : List (Fin 4)} (last : (univ : Finset (Fin 4)).toList = i :: l) :
    let f := path K r n j i
    let L := labels K r n k
    (roots f L true).Ensures (fun R => Packet.Good (ends f L true) (R j) ∧
      Target.supply (R j).ket .t ∉ (surfaceCode (K + 1)).toStabCode.codeSpace) := by
  intro f L
  have ok := certified K r n j i pay true
  have hit := shipped pay j last
  have each (a : Fin (8 * k)) : (root f L true a).Ensures (fun v =>
      a = j → v.ket ∉ (surfaceCode (K + 1)).toStabCode.codeSpace) := by
    intro t ht he
    subst a
    exact hit t ht
  have all := Draw.ensures_all (F := root f L true) (P := fun a v =>
    a = j → v.ket ∉ (surfaceCode (K + 1)).toStabCode.codeSpace) each
  intro t ht
  refine ⟨all_good f L ok t ht j, ?_⟩
  rw [Packet.supply_t]
  exact all t ht j rfl

theorem correct (pay : Relay.budget K (r + 1) n k < rate) (j : Fin (8 * k)) (i : Fin 4)
    (hn : 0 < n) (P : Logical.Circuit n Y k) (p : ℝ) (ψ : Logical.State n) :
    output (path K r n j i) (labels K r n k) hn P (Bell.LastPulse.weight p) ψ = P.law ψ := by
  funext y
  unfold output
  rw [Fintype.sum_bool, good_eq _ _ hn P (certified K r n j i pay true),
    good_eq _ _ hn P (certified K r n j i pay false), ← add_mul]
  simp [Bell.LastPulse.weight]

/-- The atom where the pulse fires has mass p, counting all private
records. Its selected packet is off-code. The fully averaged output
law is exactly the ideal adaptive law, for any Bernoulli parameter. -/
theorem experiment (hn : 0 < n) (hk : 0 < k) :
    ∃ (K r : ℕ) (i : Fin 4), ∀ (j : Fin (8 * k)) (p : ℝ), 0 < p → p ≤ 1 →
      let f := path K r n j i
      let L := labels K r n k
      let S := roots f L true
      IsLocalStochastic (pathLaw f (Bell.LastPulse.weight p)) (fun _ => p) ∧
      (∑ t, Bell.LastPulse.weight p true * S.weight t) = p ∧
      S.Ensures (fun R => Packet.Good (ends f L true) (R j) ∧
        Target.supply (R j).ket .t ∉ (surfaceCode (K + 1)).toStabCode.codeSpace) ∧
      ∀ {Z : Type} [DecidableEq Z] (P : Logical.Circuit n Z k),
        (∀ b, Clock.Executes hn K (Timing.ticks K (r + 1)) k (driver f L b)
          (root f L b) (P.compile selectSite) 0 (evaluate f L hn P b)) ∧
        ∀ ψ, output f L hn P (Bell.LastPulse.weight p) ψ = P.law ψ := by
  obtain ⟨K, r, pay⟩ := Relay.Corner.fit n k hk
  obtain ⟨i, l, last⟩ := Relay.Corner.first_probe
  refine ⟨K, r, i, ?_⟩
  intro j p hp h1 f L S
  refine ⟨Bell.LastPulse.coin _ hp.le h1, ?_, delivered pay j last, ?_⟩
  · rw [← Finset.mul_sum, S.total, mul_one]
    rfl
  · intro Z _ P
    exact ⟨scheduled f L hn P, correct pay j i hn P p⟩

end Corner

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

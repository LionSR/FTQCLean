/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SlotSched
import FTQCLean.FT.Tower.PadSound

/-!
# The composite of the slot measurements padded with the waits of the pair qubits

In Gottesman's basic model a time step in which a qubit experiences nothing is a location of its
own, a wait (`arXiv:1310.2984v3`, l.95): while the slots are measured, the pair qubits carry wait
locations. Let `σ` be a schedule of a circuit `X'` with output qubits `O ⊕ S`, of depth `d`, wait
complete for all of them, and let `τ = σ.slotTail` be the schedule of the composite `slotTail X'`
(`FTQCLean.Tower.Frag.Sched.slotTail`), whose outputs are the pair qubits `O`. The wait completion
of `τ` for the pair qubits (`Frag.Sched.wc`) is the composite padded with one wait on every pair
qubit at each of the time steps `d` and `d + 1` at which it is idle, each inserted after its owner
(`OutCirc.pad` with the waits `τ.Wait`, owners `τ.own`, qubits `τ.wq` and keys `τ.wt`). This file
states what the padding of the composite adds to it:

* the schedule of the padded composite, `τ.wcSched`, is wait complete for the pair qubits
  (`Frag.Sched.isWaitComplete_wc`) and has depth `d + 2` (`depth_wcSched_slotTail`);
* there are at most two waits per pair qubit (`card_wait_slotTail_le`), so the padded composite
  has at most `2 |O|` more locations and the same qubits (`card_pad_slotTail_le`);
* the padded composite is well formed (`wellFormed_wc_slotTail`).

Conventions, stated here once: all slot measurements are in one time step; the preparation of the
placeholder of the decoded class is in the same time step and its measurement one step later; the
schedule is data (`FTQCLean.Tower.Frag.Sched`).

The transport of a tower through this padding needs nothing beyond `FTQCLean.Tower.PairTower.pad`
and its lemmas, with the waits `τ.Wait`, the owners `τ.own`, the qubits `τ.wq` and the keys `τ.wt`:
every wait acts on a qubit of its owner (`Frag.Sched.wq_mem_support_own`), every location owns
fewer than `5` waits (`card_own_slotTail_lt`), and no owner is a measurement when the pair qubits
are never measured (`not_isMeas_own_slotTail`).

## Main statements

* `FTQCLean.Tower.depth_wcSched_slotTail`: the depth of the padded schedule.
* `FTQCLean.Tower.card_wait_slotTail_le`, `FTQCLean.Tower.card_pad_slotTail_le`: the number of
  waits and the size of the padded composite.
* `FTQCLean.Tower.wellFormed_wc_slotTail`: the padded composite is well formed.
-/

open Finset

namespace FTQCLean.Tower

variable {Out O S : Type} [Fintype O] [Fintype S] [DecidableEq S] {X' : OutCirc Out (O ⊕ S)}
  {σ : X'.circ.frag.Sched}

omit [Fintype O] in
variable (σ) in
/-- **The depth of the padded schedule** of the composite is the depth of `σ` plus `2`: the waits
are inserted at idle time steps before the depth. -/
theorem depth_wcSched_slotTail (out : Finset (slotTail X').circ.Q) :
    (σ.slotTail.wcSched out).depth = σ.depth + 2 :=
  (σ.slotTail.depth_wcSched out).trans (depth_slotTail σ)

/-- **At most two waits per pair qubit** (Gottesman, `arXiv:1310.2984v3`, l.95), for `σ` wait
complete for all outputs of `X'`: every wait of the composite schedule is on a pair qubit at the
time step `d` or `d + 1`. -/
theorem card_wait_slotTail_le (hσ : σ.IsWaitComplete (univ.map X'.out)) :
    Fintype.card (σ.slotTail.Wait (univ.map (slotTail X').out)) ≤ 2 * Fintype.card O := by
  choose o ho using wq_slotTail hσ
  have hinj : Function.Injective fun w => (o w,
      (⟨σ.slotTail.wt w - σ.depth, by have := wt_slotTail_lt w; omega⟩ : Fin 2)) := by
    intro w w' h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    have h1 := depth_le_wt_slotTail hσ w
    have h2 := depth_le_wt_slotTail hσ w'
    have ht : σ.slotTail.wt w = σ.slotTail.wt w' := by omega
    refine Subtype.ext (Prod.ext ?_ (Fin.ext ht))
    exact (ho w).trans ((congrArg _ h.1).trans (ho w').symm)
  calc Fintype.card (σ.slotTail.Wait (univ.map (slotTail X').out))
      ≤ Fintype.card (O × Fin 2) := Fintype.card_le_of_injective _ hinj
    _ = 2 * Fintype.card O := by rw [Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- **The size of the padded composite**, for `σ` wait complete for all outputs of `X'`: the same
qubits and at most `2 |O|` more locations, the waits of the pair qubits. -/
theorem card_pad_slotTail_le (hσ : σ.IsWaitComplete (univ.map X'.out)) :
    Fintype.card ((slotTail X').pad (σ.slotTail.Wait (univ.map (slotTail X').out))
        σ.slotTail.own σ.slotTail.wq σ.slotTail.wt).circ.Q +
      Fintype.card ((slotTail X').pad (σ.slotTail.Wait (univ.map (slotTail X').out))
        σ.slotTail.own σ.slotTail.wq σ.slotTail.wt).circ.Loc ≤
    Fintype.card (slotTail X').circ.Q + Fintype.card (slotTail X').circ.Loc +
      2 * Fintype.card O := by
  have hL : Fintype.card ((slotTail X').pad (σ.slotTail.Wait (univ.map (slotTail X').out))
        σ.slotTail.own σ.slotTail.wq σ.slotTail.wt).circ.Loc =
      Fintype.card (slotTail X').circ.Loc +
        Fintype.card (σ.slotTail.Wait (univ.map (slotTail X').out)) :=
    (Fintype.card_congr' (β := (slotTail X').circ.Loc ⊕
      σ.slotTail.Wait (univ.map (slotTail X').out)) rfl).trans (Fintype.card_sum ..)
  have hQ : Fintype.card ((slotTail X').pad (σ.slotTail.Wait (univ.map (slotTail X').out))
        σ.slotTail.own σ.slotTail.wq σ.slotTail.wt).circ.Q = Fintype.card (slotTail X').circ.Q :=
    rfl
  have := card_wait_slotTail_le hσ
  omega

/-- **The padded composite is well formed** (Gottesman, Definition 10.1), if `X'` is well formed,
every slot is acted on in `X'`, and no slot and no pair qubit is measured in `X'`: the composite is
well formed (`wellFormed_slotTail`) and no location on a pair qubit is a measurement. -/
theorem wellFormed_wc_slotTail (hW : X'.circ.frag.WellFormed)
    (hS : ∀ j, ∃ l, X'.out (.inr j) ∈ (X'.circ.frag.op l).support)
    (hSm : ∀ j l, X'.out (.inr j) ∈ (X'.circ.frag.op l).support →
      ¬ (X'.circ.frag.op l).kind.IsMeas)
    (hO : ∀ o l, X'.out (.inl o) ∈ (X'.circ.frag.op l).support →
      ¬ (X'.circ.frag.op l).kind.IsMeas) :
    (σ.slotTail.wc (univ.map (slotTail X').out)).WellFormed :=
  σ.slotTail.wellFormed_wc _ (wellFormed_slotTail hW hS hSm) (not_isMeas_slotTail_out hO)

end FTQCLean.Tower

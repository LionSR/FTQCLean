/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.GadWaits
import FTQCLean.FT.MeasurementFree.General.Kit.Universal

/-!
# Fault tolerance without measurement from gadgets with measurements (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291): in a fault-tolerant protocol the measurements and the
classical processing can be replaced by quantum circuits, and there is still a threshold.

A kit `MeasKit t` of gadgets with measurements and classical processing that tolerates `t`
faults, for any code of one qubit per block and any `t`, gives a kit `MFKit t` of gadgets
without measurement that tolerates `t` faults (`MeasKit.toMFKit`): every outcome is copied onto
the bits of `2 L` processors, which repeat it by `t + 1` rounds of majority votes; every classical
function of the outcomes is computed by the processor of the location that uses it. The
threshold theorems for kits without measurement then hold for every such protocol.

## Main statements

* `MeasKit.toMFKit`: the kit without measurement.
* `MeasKit.threshold_gateSet`: universal computation without measurement.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Definitions 10.10, 10.11, 10.17, 10.18,
Theorems 10.4, 15.1.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire WRun KitCode MFGad MagicRealize CRec MemTower.FProg

namespace MeasKit

variable {t : ℕ} (K : MeasKit t)

/-- **The locations of the EC gadgets are well formed**, for the bits of a block that holds a
bit (`b = true`) or a qubit. -/
theorem mem_ecL {b : Bool} {k : WLoc K.X} (hk : k ∈ K.ecL b) :
    k ∈ mfDom (fun x : K.X => b || x.isRight) ∧ k.supp.card ≤ 3 * K.L + 3 := by
  cases b with
  | true =>
    have hk' : k ∈ K.votesE.rounds (t + 1) := hk
    refine ⟨VoteWires.mem_mfDom _ (fun _ _ => rfl) hk',
      (VoteWires.mem_rounds _ hk').2.1.trans ?_⟩
    rw [Fintype.card_fin]
    omega
  | false =>
    have hk' : k ∈ Prog.compileP K.embE (meas K.ecP) (t + 1) 0 K.ecP := hk
    obtain ⟨m, hm, i, hi⟩ := Prog.mem_compileP hk'
    have hT : Prog.Typed K.embE (fun x : K.X => false || x.isRight) :=
      ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun b => b.elim⟩
    refine ⟨?_, (Prog.card_supp_compile hi).trans ?_⟩
    · rcases Prog.mem_compile hT (fun a b h => by subst h; exact K.ecP_ok _ hm) hi with
        h | ⟨a, rfl, -⟩
      · exact h.1
      · exact absurd hm (K.ecP_prepT a)
    · have h1 : (univ.filter fun i : Fin K.L => meas K.ecP i = true).card ≤ K.L :=
        (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
      rw [Fintype.card_empty, Fintype.card_fin]
      omega

/-- The copies of the EC gadgets are fresh. -/
theorem copyFresh_ecL (b : Bool) : CopyFresh (K.ecL b) := by
  cases b with
  | true => exact VoteWires.copyFresh_rounds _ _
  | false => exact Prog.copyFresh_compileP _

/-- **The table of the gadgets without measurement** (Gottesman, Section 15.3.1), padded by idle
locations on no wire. -/
noncomputable def toMFTable : MFTable where
  X := K.X
  Rb := K.Rb
  code := kitCode (cpB K.L) K.odd_card K.code
  N := max (K.ecL false).length (K.ecL true).length
  M := K.gadM
  xbit := Sum.isRight
  ec b l := (K.ecL b).getD l (WLoc.idle ∅)
  gad k l := (K.gadL k).getD l (WLoc.idle ∅)

variable {W : Type} [Fintype W] [DecidableEq W] {bit : W → Bool}

/-- The locations of the gadgets have gadgets. -/
theorem getD_gadL_mem {k : WLoc W} (hk : k ∈ mfDomT bit) (l : ℕ) :
    (K.gadL k).getD l (WLoc.idle ∅) ∈ mfDomT (K.nbit bit) := by
  rcases getD_mem_or (K.gadL k) l (WLoc.idle ∅) with h | h
  · exact (K.goodL_gadL hk).mem _ h
  · rw [h]
    exact idle_empty_mem_mfDomT _

/-- The wires of the locations of the gadgets. -/
theorem supp_getD_gadL {k : WLoc W} (hk : k ∈ mfDomT bit) (l : ℕ) :
    ((K.gadL k).getD l (WLoc.idle ∅)).supp ⊆ k.supp ×ˢ univ := by
  rcases getD_mem_or (K.gadL k) l (WLoc.idle ∅) with h | h
  · exact fun v hv => mem_product.2 ⟨(K.goodL_gadL hk).supp _ h v hv, mem_univ _⟩
  · rw [h]
    exact empty_subset _

/-- The locations of the EC gadgets have gadgets. -/
theorem getD_ecL_mem (b : Bool) (l : ℕ) :
    (K.ecL b).getD l (WLoc.idle ∅) ∈ mfDom (fun x : K.X => b || x.isRight) := by
  rcases getD_mem_or (K.ecL b) l (WLoc.idle ∅) with h | h
  · exact (K.mem_ecL h).1
  · rw [h]
    exact ⟨fun _ hw => absurd hw (notMem_empty _), fun _ _ e => nomatch e⟩

/-- **The gadgets are well formed.** -/
theorem wf (bit : W → Bool) : (K.toMFTable.gadget W).WF bit (mfDomT bit) where
  ec_ok b l := (K.getD_ecL_mem b l).1
  gad_ok _ hk _ l := ok_of_mem_mfDomT (K.getD_gadL_mem hk l)
  gad_supp _ hk l := K.supp_getD_gadL hk l
  ec_fresh b l q c h := K.copyFresh_ecL b l q c h
  gad_fresh _ hk l q c h := (K.goodL_gadL hk).fresh l q c h

/-- **The gadgets are correct with at most `t` faults** (Gottesman, Section 15.3.1,
Definitions 10.10, 10.11, 10.17, 10.18), that of the preparation of a magic state without
fault. -/
theorem correct (bit : W → Bool) :
    (K.toMFTable.gadget W).CorrectDF K.toMFTable.code.code bit (mfDomT bit) tFr t where
  ec := by
    intro b Eb _ _ e₀ f a0 F hloc hid p
    cases b with
    | true =>
      exact ⟨isECd_chain (cpB K.L) K.odd_card K.code K.two_mul_lt_card (Nat.lt_succ_self t)
        K.votesE (fun _ => rfl) e₀ f a0 _ (le_max_right _ _) F hloc hid p, nofun⟩
    | false =>
      have h := isECb_chain K.code K.filt_eq K.pass_mono K.ecRunsOK e₀ f a0 _
        (le_max_left _ _) F hloc hid p
      exact ⟨h.isECd, fun _ => h⟩
  gad := by
    intro k hk hf Eb _ _ e f a0 F hloc hid p
    obtain ⟨qs, hqs, hq, hr⟩ := K.runsOK_gadL hk (m := F.card) fun h => absurd h hf
    exact isGaCoh_of_runs (cpB K.L) K.odd_card K.code K.filt_eq K.pass_mono K.two_mul_lt_card
      (WLoc.isProj_fam (ok_of_mem_mfDomT hk)).tp hqs hq hr (K.supp_getD_gadL hk) e f a0 _
      ((K.length_gadL_le k).trans (Nat.le_succ _)) F le_rfl
      (fun l hl => hloc l (Nat.lt_succ_iff.1 hl)) (fun l hl => hid l (Nat.lt_succ_iff.1 hl)) p
  gad0 := by
    intro k hk hf Eb _ _ e f a0 hloc hid p
    obtain ⟨qs, hqs, hq, hr⟩ := K.runsOK_gadL hk (m := 0) fun _ => rfl
    exact isGaCoh_of_runs (cpB K.L) K.odd_card K.code K.filt_eq K.pass_mono K.two_mul_lt_card
      (WLoc.isProj_fam (ok_of_mem_mfDomT hk)).tp hqs hq hr (K.supp_getD_gadL hk) e f a0 _
      ((K.length_gadL_le k).trans (Nat.le_succ _)) ∅ le_rfl
      (fun l hl => hloc l (Nat.lt_succ_iff.1 hl)) (fun l hl _ => hid l (Nat.lt_succ_iff.1 hl)) p

/-- No idle location on no wire prepares a magic state. -/
theorem idle_notMem_tFr {V : Type} : (WLoc.idle ∅ : WLoc V) ∉ (tFr : Set (WLoc V)) :=
  fun ⟨_, ha⟩ => nomatch ha

/-- **A kit of gadgets with measurements gives a kit of gadgets without measurement** with the
same number of tolerated faults (Gottesman, Section 15.3.1): the outcomes are copied onto the
bits of processors that repeat them by votes, and the classical functions of the outcomes are
computed by the processors that use them. -/
noncomputable def toMFKit : MFKit t where
  toMFTable := K.toMFTable
  m₀ := 3 * K.L + 3
  encN := K.gadM + 1
  wf bit := K.wf bit
  correct bit := K.correct bit
  gad_mem hk l := K.getD_gadL_mem hk l
  ec_mem {W _ _} bit w l := map_mem_mfDomT (Function.Embedding.sectR w K.X)
    (bit := fun x : K.X => bit w || x.isRight) (fun _ => rfl)
    (mem_mfDomT_of_mem_mfDom (K.getD_ecL_mem (bit w) l))
  gad_notMem {W _ _ bit k} hk hf l := by
    rcases getD_mem_or (K.gadL k) l (WLoc.idle ∅) with h | h
    · exact (K.goodL_gadL hk).notT hf _ h
    · exact fun h' => idle_notMem_tFr (Set.mem_of_eq_of_mem h.symm h')
  gad_unique {W _ _ k} hk l l' h h' := by
    obtain ⟨a, rfl⟩ := hk
    exact eq_of_pairwise_tFr (K.pairwise_gadL_prepT a) h h'
  gad_encN _ := ⟨range (K.gadM + 1), (card_range _).le, fun _ hl _ =>
    mem_range.2 (Nat.lt_succ_of_le hl)⟩
  ec_notMem {W} b w l := map_notMem_tFr (Function.Embedding.sectR w K.X)
    (mem_mfDomT_of_mem_mfDom (K.getD_ecL_mem b l)) (notMem_tFr_of_mem_mfDom (K.getD_ecL_mem b l))
  card_supp_gad {W _ _ bit k} hk l := by
    rcases getD_mem_or (K.gadL k) l (WLoc.idle ∅) with h | h
    · exact (K.goodL_gadL hk).card _ h
    · exact (congrArg (fun k => k.supp.card) h).le.trans (Nat.zero_le _)
  card_supp_ec b l := by
    rcases getD_mem_or (K.ecL b) l (WLoc.idle ∅) with h | h
    · exact (K.mem_ecL h).2
    · exact (congrArg (fun k => k.supp.card) h).le.trans (Nat.zero_le _)

universe u

/-- **The threshold theorem without measurement for a general fault-tolerant protocol**
(Gottesman, Section 15.3.1, pp. 286–291, with Section 15.1.1 and Theorem 15.1). For every code of
one qubit per block with gadgets with measurements and classical processing that tolerate
`t ≥ 1` faults, and every finite gate set, there is a positive error rate `K.toMFKit.threshold 2`
below which every circuit over the gate set is simulated with total variation error at most
`ε` by a circuit of unitary gates, reversible gates on bits, preparations and copies of qubits
onto bits, whose bits are read at the end only; every location of the circuit, the classical
processing and the final copies included, fails with probability at most `p` under adversarial
stochastic noise. `MFKit.threshold_adaptive` applies to `K.toMFKit` in the same way and gives the
statement for adaptive circuits. -/
theorem threshold_gateSet (ht : 1 ≤ t) {G : Type} [Finite G] {κ : G → Type}
    [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ Ks : ℝ, 0 ≤ Ks ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ K.toMFKit.threshold 2 →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, κ g ↪ ι))
        (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (gl : List (RGate ι)) (k l₀ : ℕ),
          (gl.length : ℝ) ≤ polyBound Ks 4 c.length (ε / 2) ∧
          ∀ l, l₀ ≤ l →
            ∀ ν : AdvNoise (K.toMFKit.tower (distN (wordMF gl).comp k) l).Ws.noisy I,
              (∀ x, ν.rate x ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε :=
  K.toMFKit.threshold_gateSet ht U

end MeasKit

end HilbertMB

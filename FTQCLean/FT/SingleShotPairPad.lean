/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotTowerLawRefine
import FTQCLean.FT.Tower.PadWaits
import FTQCLean.FT.Tower.PadWaitsNoise
import FTQCLean.FT.Noise.FaultSetBound

/-!
# Towers of ancilla pairs padded with wait locations

In Gottesman's model a wait is a location, faulty like every other one (`arXiv:1310.2984v3`,
l.95). This file pads a tower of ancilla pairs (`FTQCLean.Tower.PairTower`) with wait
locations: every wait `w` of a finite type `W` has an owner `own w`, a location of the circuit of
the tower, and acts on a qubit `wq w` of the owner, and it is inserted directly after its owner
(`FTQCLean.Tower.Frag.padAfter`). A Pauli fault at a wait is the same operator injected right
after its owner, so the faults of the padded tower are absorbed into faults of the original one
(`FTQCLean.Tower.Frag.absorb`) and the fault paths are read through the map `Sum.elim id own`,
which sends a wait to its owner. The frame of the padded tower reads the record of the original
locations, its unencoding gadget is the original one pulled back along that map, and its residual
is the original residual of the absorbed faults.

If every location owns fewer than `k` waits, every fibre of `Sum.elim id own` has at most `k`
points, so a local stochastic fault path of rate `p` of the padded tower gives one of rate `k p`
of the original tower. The quality of the tower is therefore kept with the threshold divided by
`k`, the constant multiplied by `k` and the failure bound read at `k p`; delivered outputs,
families of outputs, agreement up to a probability and refinements are kept as well, the outputs
vanishing at records where a wait records `1`.

This is a generic layer. To give a wait to every idle qubit and time step of the present
towers, `k` must be at least the longest stretch of a physical qubit without a location, which
grows with the level of concatenation: the loss factor `k` is not bounded uniformly in the level,
so the padding here does not give the basic model for those towers. A wait inserted directly
after its owner stands for a wait at a later time step only when no location acts on its qubit in
between; placing waits at time steps belongs to a schedule of the circuit, which is not
considered here.

## Main definitions

* `CircuitMemory.UnencodeGadget.pull`: an unencoding gadget pulled back along a map of locations.
* `FTQCLean.Tower.PairTower.pad`: the tower padded with waits after their owners.
* `FTQCLean.Tower.PairTower.padOut`: the family of outputs of the padded tower given by a family
  of outputs of the tower.

## Main statements

* `FTQCLean.Tower.Frag.card_fibre_absorb`: the fibre of `Sum.elim id own` over a location has one
  point more than the number of its waits.
* `FTQCLean.Tower.PairTower.Quality.pad`: the quality of the padded tower, with threshold
  `θ / k`, constant `c k` and failure bound `φ (k p)`.
* `FTQCLean.Tower.PairTower.Delivers.pad`: delivered outputs of the padded tower, for owners
  that are not measurements.
* `FTQCLean.Tower.PairTower.IsOutput.pad`, `FTQCLean.Tower.PairTower.AgreeUpTo.pad`,
  `FTQCLean.Tower.PairTower.Refines.pad`: families of outputs, agreement up to a probability (at
  threshold `θ / k` and bound `ψ (k p)`) and refinements of the padded tower.
-/

open Finset SmallSetFlip CircuitMemory

open scoped ComplexOrder

namespace CircuitMemory.UnencodeGadget

variable {Λ Λ' Q : Type*} [Fintype Λ'] [DecidableEq Λ] [DecidableEq Λ']

/-- **An unencoding gadget pulled back along a map of locations** `π : Λ' → Λ`: the output
qubit `q` gets the locations of `Λ'` sent into its locations and the pulled back bad family
(`BadFamily.pull`), the sets of locations with one point in the fibre of each location of a bad
set of `q`. -/
def pull (U : UnencodeGadget Λ Q) (π : Λ' → Λ) : UnencodeGadget Λ' Q where
  loc q := univ.filter fun b => π b ∈ U.loc q
  bad q := (U.bad q).pull π
  bad_subset q g hg b hb := by
    obtain ⟨f, hf, hg⟩ := mem_biUnion.1 hg
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hg
    obtain ⟨⟨i, hi⟩, -, hbi⟩ := mem_biUnion.1 hb
    obtain ⟨b', hb', hbc⟩ := mem_image.1 (mem_pi.1 (mem_filter.1 hc).1 i hi)
    rw [← hbc, mem_singleton] at hbi
    subst hbi
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hb').2 ▸ U.bad_subset q f hf hi⟩
  disjoint q q' h := disjoint_filter.2 fun _ _ hb hb' =>
    disjoint_left.1 (U.disjoint q q' h) hb hb'

/-- **The bad region of a pulled back gadget** at a fault path is the bad region of the gadget
at the image of the fault path. -/
theorem region_pull [Fintype Q] (U : UnencodeGadget Λ Q) (π : Λ' → Λ)
    (Φ : Finset Λ') : (U.pull π).region Φ = U.region (Φ.image π) := by
  ext q
  simp only [region, pull, mem_filter, mem_univ, true_and, BadFamily.avoiding_pull_iff]

end CircuitMemory.UnencodeGadget

namespace FTQCLean.Tower

namespace Frag

/-- **The fibres of the absorbing map**: the locations of the padded fragment absorbed into the
location `l` are `l` itself and its waits. -/
theorem card_fibre_absorb {Q : Type} (P : Frag Q) {W : Type} [Fintype W]
    (own : W → P.Loc) (l : P.Loc) :
    #{b | Sum.elim id own b = l} = #{w | own w = l} + 1 := by
  have e : (univ.filter fun b => Sum.elim id own b = l) =
      ({l} : Finset P.Loc).disjSum (univ.filter fun w => own w = l) := by
    ext b
    classical
    rcases b with b | b <;> simp
  rw [e, card_disjSum, card_singleton, add_comm]

end Frag

namespace PairTower

variable {Out P : Type} [Fintype P] [DecidableEq P]

/-- **A tower padded with waits after their owners** (Gottesman `arXiv:1310.2984v3`, l.95: a
wait is a location): the circuit with the wait `w` on the qubit `wq w` inserted directly after its
owner `own w`, the waits of one owner in nondecreasing order of `key` (`Frag.padAfter`), and the
classical output of the original locations; the frame reads the record of the original
locations, the unencoding gadget is pulled back along the map
`Sum.elim id own` that sends a wait to its owner, and the residual is the residual of the faults
absorbed into the owners (`Frag.absorb`) at the record of the original locations. -/
noncomputable abbrev pad (Z : PairTower Out P) (W : Type) [Fintype W] [DecidableEq W]
    (own : W → Z.out.circ.Loc) (wq : W → Z.out.circ.Q) (key : W → ℕ) : PairTower Out P where
  out :=
    { circ :=
        { Q := Z.out.circ.Q
          frag := Z.out.circ.frag.padAfter W own wq key
          post := fun s => Z.out.circ.post (s ∘ Sum.inl) }
      out := Z.out.out }
  fr s := Z.fr (s ∘ Sum.inl)
  gadget := Z.gadget.pull (Sum.elim id own)
  res F' s := Z.res (Z.out.circ.frag.absorb W own F') (s ∘ Sum.inl)

variable {Z : PairTower Out P} {W : Type} [Fintype W] [DecidableEq W]
  {own : W → Z.out.circ.Loc} {wq : W → Z.out.circ.Q} {key : W → ℕ}

/-- The rate `k p` of a rate `0 ≤ p ≤ θ / k`, for `k > 0`, lies between `0` and `θ`. -/
private theorem pad_rate {θ p : ℝ} {k : ℕ} (hk0 : 0 < k) (hp : 0 ≤ p) (hpθ : p ≤ θ / k) :
    0 ≤ k * p ∧ k * p ≤ θ := by
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  exact ⟨mul_nonneg hk0'.le hp, (le_div_iff₀' hk0').1 hpθ⟩

omit [DecidableEq P] in
/-- **The quality of a padded tower** (Gottesman `arXiv:1310.2984v3`, l.95: a wait is a
location). Let every wait act on a qubit of its owner and let every location own fewer than
`k > 0` waits. If the tower has quality modulo `Sp` for the failure event `fail`, threshold `θ`,
constant `c` and failure bound `φ`, the padded tower has quality modulo `Sp` for the failure event
`fail` of the image of the fault path under `Sum.elim id own`, threshold `θ / k`, constant `c k`
and failure bound `φ (k p)`: the fibres of that map have at most `k` points, so a local stochastic
fault path of rate `p` maps to one of rate `k p`. -/
theorem Quality.pad {Sp : Submodule F2 ((P ⊕ P) ⊕ (P ⊕ P) → F2)}
    {fail : Finset Z.out.circ.Loc → Prop} [DecidablePred fail] {θ c : ℝ} {φ : ℝ → ℝ}
    (h : Z.Quality Sp fail θ c φ) (hq : ∀ w, wq w ∈ (Z.out.circ.frag.op (own w)).support)
    {k : ℕ} (hk0 : 0 < k) (hk : ∀ l, #{w | own w = l} < k) :
    (Z.pad W own wq key).Quality Sp (fun Φ' => fail (Φ'.image (Sum.elim id own))) (θ / k)
      (c * k)
      (fun p => φ (k * p)) := by
  have hfib : ∀ l, #{b | Sum.elim id own b = l} ≤ k := fun l =>
    (Frag.card_fibre_absorb _ own l).trans_le (hk l)
  have hkp : ∀ {p : ℝ}, 0 ≤ p → p ≤ θ / k → 0 ≤ k * p ∧ k * p ≤ θ := pad_rate hk0
  refine ⟨fun Φ' F' hF' hf s hs => ?_, fun o p hp hpθ => ?_, fun hμ hp hpθ hΦ => ?_⟩
  · have hs' : Z.out.circ.frag.recLaw (s ∘ Sum.inl) ≠ 0 := by
      have e := Z.out.circ.frag.recLaw_padAfter W own wq key s
      split_ifs at e
      · exact e ▸ hs
      · exact absurd e hs
    have := h.sound _ _ (Z.out.circ.frag.adm_absorb W own wq hq hF') hf _ hs'
    rwa [← UnencodeGadget.region_pull] at this
  · refine (BadFamily.enumerator_pull_le _ _ hfib hp).trans ?_
    refine (h.enumerator_bad_le o (hkp hp hpθ).1 (hkp hp hpθ).2).trans_eq ?_
    ring
  · exact h.fail_le hμ (hkp hp hpθ).1 (hkp hp hpθ).2
      (IsLocalStochasticSet.image hμ hΦ hp _ hfib)

variable (W own) in
/-- **The outputs of a padded tower** given by a family of outputs `out` of the tower: with
faults `F'` at the record `s'`, the output of `out` with the faults absorbed into the owners at
the record of the original locations if every wait records `0`, and `0` otherwise. -/
noncomputable def padOut
    (out : (Z.out.circ.Loc → Symp Z.out.circ.Q F2) → (Z.out.circ.Loc → F2) →
      Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ)
    (F' : Z.out.circ.Loc ⊕ W → Symp Z.out.circ.Q F2) (s' : Z.out.circ.Loc ⊕ W → F2) :
    Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ :=
  if ∀ w, s' (.inr w) = 0 then out (Z.out.circ.frag.absorb W own F') (s' ∘ Sum.inl) else 0

variable {out : (Z.out.circ.Loc → Symp Z.out.circ.Q F2) → (Z.out.circ.Loc → F2) →
    Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ} {ρ : Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ}

omit [Fintype P] [DecidableEq P] in
/-- Faults acting on the qubits of their locations in the padded fragment absorb to faults
acting on the qubits of their locations, when every wait acts on a qubit of its owner. -/
theorem support_absorb_subset (hq : ∀ w, wq w ∈ (Z.out.circ.frag.op (own w)).support)
    {F' : Z.out.circ.Loc ⊕ W → Symp Z.out.circ.Q F2}
    (hF' : ∀ b, Symp.support (F' b) ⊆ ((Z.pad W own wq key).out.circ.frag.op b).support) (l) :
    Symp.support (Z.out.circ.frag.absorb W own F' l) ⊆ (Z.out.circ.frag.op l).support :=
  (Z.out.circ.frag.adm_absorb W own wq hq (Φ' := univ)
    ⟨fun b hb => absurd (mem_univ b) hb, hF'⟩).2 l

/-- **A padded tower delivers what the tower delivers** (Gottesman `arXiv:1310.2984v3`, l.95: a
wait is a location). If the family `out` delivers `ρ` with the residual of the tower, every wait
acts on a qubit of its owner and no owner is a measurement, the padded family `padOut W own out`
delivers `ρ` with the residual of the padded tower: a record where a wait records `1` has
probability `0`, the waits do not change the flip of the original records, and the faults of the
padded tower act as the absorbed faults. -/
theorem Delivers.pad (h : Z.Delivers out ρ)
    (hq : ∀ w, wq w ∈ (Z.out.circ.frag.op (own w)).support)
    (hm : ∀ w, ¬ (Z.out.circ.frag.op (own w)).kind.IsMeas) :
    (Z.pad W own wq key).Delivers (padOut W own out) ρ := by
  intro F' hF' s' x z
  have e1 : (Z.pad W own wq key).out.circ.frag.flip F' =
      Sum.elim (Z.out.circ.frag.flip (Z.out.circ.frag.absorb W own F')) 0 :=
    Z.out.circ.frag.flip_padAfter W own wq key hm F'
  have e2 : ∀ w, (s' + Sum.elim (Z.out.circ.frag.flip (Z.out.circ.frag.absorb W own F')) 0 :
      Z.out.circ.Loc ⊕ W → F2) (.inr w) = s' (.inr w) := fun w => by simp
  rw [e1, Frag.recLaw_padAfter]
  simp only [e2, padOut]
  split_ifs
  · exact h _ (support_absorb_subset hq hF') _ x z
  · simp [CSSInput.ppCoef]

/-- **A padded family of outputs is a family of outputs**: its outputs are those of `out` or
`0`, and for faults acting on the qubits of their locations the traces summed over the records of
the padded tower are the traces of `out` summed over the records of the tower, the records where
a wait records `1` contributing `0`. -/
theorem IsOutput.pad (h : Z.IsOutput out)
    (hq : ∀ w, wq w ∈ (Z.out.circ.frag.op (own w)).support) :
    (Z.pad W own wq key).IsOutput (padOut W own out) where
  psd F' s' := by
    unfold padOut
    split_ifs
    · exact h.psd _ _
    · exact Matrix.PosSemidef.zero
  sum_trace F' hF' := by
    rw [← (Equiv.sumArrowEquivProdArrow Z.out.circ.Loc W F2).symm.sum_comp,
      Fintype.sum_prod_type]
    refine Eq.trans (sum_congr rfl fun s _ => ?_) (h.sum_trace _ (support_absorb_subset hq hF'))
    rw [sum_eq_single 0 (fun t _ ht => ?_) (fun h0 => absurd (mem_univ _) h0)]
    · have e : ∀ w, (Equiv.sumArrowEquivProdArrow Z.out.circ.Loc W F2).symm (s, 0) (.inr w) = 0 :=
        fun _ => rfl
      rw [padOut]
      split_ifs
      rfl
    · obtain ⟨w, hw⟩ := Function.ne_iff.1 ht
      rw [padOut]
      split_ifs with hc
      · exact absurd (hc w) hw
      · exact Matrix.trace_zero ..

omit [Fintype P] [DecidableEq P] in
/-- **Padded families agree up to the same probability, read at `k p`** (Gottesman
`arXiv:1310.2984v3`, l.95: a wait is a location). If two families of outputs of the tower agree
up to `ψ` below the threshold `θ`, every wait acts on a qubit of its owner and every location owns
fewer than `k > 0` waits, the padded families agree up to `ψ (k p)` below `θ / k`: faults
admissible on a fault path of the padded tower absorb to faults admissible on its image, which is
local stochastic of rate `k p`. -/
theorem AgreeUpTo.pad {out' : (Z.out.circ.Loc → Symp Z.out.circ.Q F2) → (Z.out.circ.Loc → F2) →
      Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ} {θ : ℝ} {ψ : ℝ → ℝ} (h : Z.AgreeUpTo out out' θ ψ)
    (hq : ∀ w, wq w ∈ (Z.out.circ.frag.op (own w)).support) {k : ℕ} (hk0 : 0 < k)
    (hk : ∀ l, #{w | own w = l} < k) :
    (Z.pad W own wq key).AgreeUpTo (padOut W own out) (padOut W own out') (θ / k)
      (fun p => ψ (k * p)) where
  fail_le {Ω} _ {μ Φ p} hμ hp hpθ hΦ := by
    classical
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hμ ω)
      (h.fail_le hμ (pad_rate hk0 hp hpθ).1 (pad_rate hk0 hp hpθ).2
        (IsLocalStochasticSet.image hμ hΦ hp (Sum.elim id own)
          fun l => (Frag.card_fibre_absorb _ own l).trans_le (hk l)))
    intro ω hω
    rw [mem_filter] at hω ⊢
    refine ⟨mem_univ _, fun hall => hω.2 fun F' hF' s' => ?_⟩
    rw [padOut, padOut, hall _ (Z.out.circ.frag.adm_absorb W own wq hq hF')]

variable {out₀ : (Z.out.circ.Loc → Symp Z.out.circ.Q F2) → (Z.out.circ.Loc → F2) →
    Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ}

omit [Fintype P] [DecidableEq P] in
/-- **A refinement of families pads to a refinement** (Gottesman `arXiv:1310.2984v3`, l.95: a
wait is a location): the coarse record of a padded record is the coarse record of its original
locations with the records of the waits kept, and the weight is the weight of the absorbed faults
at the record of the original locations. -/
def Refines.pad (r : Z.Refines out out₀) :
    (Z.pad W own wq key).Refines (padOut W own out) (padOut W own out₀) where
  coarse s' := Sum.elim (r.coarse (s' ∘ Sum.inl)) (s' ∘ Sum.inr)
  coarse_coarse s' := congrArg₂ Sum.elim (r.coarse_coarse (s' ∘ Sum.inl)) rfl
  q F' s' := r.q (Z.out.circ.frag.absorb W own F') (s' ∘ Sum.inl)
  q_nonneg _ _ := r.q_nonneg _ _
  sum_q F' s hs := by
    have hs' : r.coarse (s ∘ Sum.inl) = s ∘ Sum.inl := by
      conv_rhs => rw [← hs]
      rfl
    rw [sum_filter, ← (Equiv.sumArrowEquivProdArrow Z.out.circ.Loc W F2).symm.sum_comp,
      Fintype.sum_prod_type, ← r.sum_q (Z.out.circ.frag.absorb W own F') _ hs', sum_filter]
    refine sum_congr rfl fun a _ => ?_
    have key : ∀ x : W → F2, Sum.elim (r.coarse a) x = s ↔
        r.coarse a = s ∘ Sum.inl ∧ x = s ∘ Sum.inr := fun x => by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨h1, rfl⟩
        rw [h1]
        exact Sum.elim_comp_inl_inr s
    refine (sum_congr rfl fun x _ => ?_).trans (?_ : ∑ x : W → F2,
      (if r.coarse a = s ∘ Sum.inl ∧ x = s ∘ Sum.inr then
        r.q (Z.out.circ.frag.absorb W own F') a else 0) = _)
    · exact if_congr (key x) rfl rfl
    · by_cases hc : r.coarse a = s ∘ Sum.inl <;> simp [hc]
  out_eq F' s' := by
    unfold padOut
    split_ifs with h1 h2 h2
    · exact r.out_eq _ _
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rw [smul_zero]
  out₀_eq_zero F' s hs := by
    have hne : r.coarse (s ∘ Sum.inl) ≠ s ∘ Sum.inl := fun h => hs (by
      rw [h]
      exact Sum.elim_comp_inl_inr s)
    unfold padOut
    split_ifs
    · exact r.out₀_eq_zero _ _ hne
    · rfl
  fr_coarse s' := r.fr_coarse (s' ∘ Sum.inl)

end PairTower

end FTQCLean.Tower

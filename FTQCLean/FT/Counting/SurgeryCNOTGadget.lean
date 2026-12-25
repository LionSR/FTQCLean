/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.SurgeryFrameSoundness

/-!
# The full surgery CNOT: seams, ancilla preparation and readout, merged-patch memory

`SurfaceComputation.IsSurgeryCNOT` (`FTQCLean.FT.Counting.SmoothSeamGadget`) consists of the four
seam gadgets of the lattice-surgery CNOT (Horsman et al., arXiv:1111.4022, §4) and fails only
through a wrong seam parity. This file adds the other failure mechanisms of the protocol as
gadgets of the same framework (Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §5.2–5.3
and §8):

* the **preparation** of the ancilla patch and its **destructive readout** are planar memory
  gadgets (`IsPlanarMemory`, DKLP §8.1–8.2: measuring every qubit of a patch gives a perfect final
  round, preparing every qubit in a product eigenstate a perfect reference round; the logical
  error is the crossing parity of the decoder's residual);
* the **logical errors of the two merged patches** during their rounds are gadgets witnessed with
  the uniform bound (`IsFullSurgeryCNOT`, fields `memZZ`, `memXX`).

* `IsFullSurgeryCNOT`: the eight components and the covering of the failure event.
* `IsFullSurgeryCNOT.witnessed`: weight `8 · uniformBound c Δ p d` (`Δ ≥ 2`, `c ≥ 12`).
* `surface_threshold_surgery_full`: the threshold theorem of
  `SurgeryFrame.surface_threshold_surgery_circuit` (soundness derived) with the full surgery CNOT
  admitted as a gadget (`n ≥ 8`).

**Scope restriction (merged-patch memory):** the logical errors of a merged patch during its
rounds enter as a gadget witnessed with `uniformBound c Δ p d` (a hypothesis): the merged patch is
a `d × 2d` rectangle whose spacetime graph has about `6 d³` links, more than a `DecodingGadget`
admits (`3 d³`), and its logical observable is not the seam parity of the seam readout models, so
neither existing witness applies; the elimination is a distance statement for the inherited
logical string on the seam decoding graph. The preparation is a planar memory whose final round
is taken perfect (the convention of the seam models: a boundary round belongs to the neighbouring
gadget). See `docs/paper-gaps/dklp02_surgery_seams.tex`. The merged-patch memory hypothesis is
discharged in `FTQCLean.FT.Counting.MergedPatchMemory` (`IsMergedPatchMemory.witnessed`,
`surface_threshold_surgery_merged`), for a merged patch given as a rectangular planar code.
-/

open Finset

namespace SurfaceComputation

variable {Loc Ω : Type*} {path : Ω → Finset Loc}

/-- **The full lattice-surgery CNOT of distance `d`** (Horsman et al. §4; DKLP §5.2–5.3, §8):
its four seam gadgets (`IsSurgeryCNOT`), the preparation and the readout of the ancilla (planar
memories, DKLP §8.1–8.2), and the logical errors of the merged `Z̄_C Z̄_A` and `X̄_A X̄_T` patches
(witnessed with `uniformBound c Δ p d`), all in regions inside `R`; the CNOT fails only if one of
them fails. -/
def IsFullSurgeryCNOT (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) (c : ℝ)
    (Δ : ℕ) (p : ℝ) : Prop :=
  ∃ (Rs Rp Rr Rz Rx : Finset Loc) (Es Ep Er Ez Ex : Ω → Prop),
    IsSurgeryCNOT path Rs Es d ∧ IsPlanarMemory path Rp Ep d ∧ IsPlanarMemory path Rr Er d ∧
      Witnessed path (fun _ => p) Rz Ez (uniformBound c Δ p d) ∧
      Witnessed path (fun _ => p) Rx Ex (uniformBound c Δ p d) ∧
      Rs ⊆ R ∧ Rp ⊆ R ∧ Rr ⊆ R ∧ Rz ⊆ R ∧ Rx ⊆ R ∧
      ∀ ω, E ω → Es ω ∨ Ep ω ∨ Er ω ∨ Ez ω ∨ Ex ω

/-- **The full surgery CNOT is witnessed with `8 · uniformBound c Δ p d`** (DKLP §5.2–5.3 for
each seam gadget and each planar memory; Horsman et al. §4), for `d ≥ 1`, `Δ ≥ 2`, `c ≥ 12`,
`2 e Δ √p < 1`: four seam gadgets, two planar memories and two merged-patch memories. -/
theorem IsFullSurgeryCNOT.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (hm : IsFullSurgeryCNOT path R E d c Δ p) (hd : 1 ≤ d) (hΔ : 2 ≤ Δ) (hc : 12 ≤ c)
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (8 * uniformBound c Δ p d) := by
  classical
  obtain ⟨Rs, Rp, Rr, Rz, Rx, Es, Ep, Er, Ez, Ex, hs, hpr, hrd, hz, hx, ss, sp, sr, sz, sx,
    hE⟩ := hm
  have h0 := uniformBound_nonneg (by linarith : (0 : ℝ) ≤ c) (Δ := Δ) (p := p) d hr
  have ws := hs.witnessed hΔ hc hp hr
  have h6 : (6 : ℝ) ≤ c := by linarith
  have wp := hpr.witnessed (c := c) hd hΔ h6 hp hr
  have wr := hrd.witnessed (c := c) hd hΔ h6 hp hr
  have w := ws.or (fun _ => hp) (wp.or (fun _ => hp) (wr.or (fun _ => hp)
    (hz.or (fun _ => hp) hx)))
  refine w.mono (union_subset ss (union_subset sp (union_subset sr (union_subset sz sx))))
    (fun ω h => ?_) (by linarith)
  rcases hE ω h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

open scoped Classical in
/-- **Threshold theorem for lattice-surgery circuits with the full surgery CNOT** (Gottesman
§17.3.5 with DKLP §5.2–5.3, §6.3, §8; Horsman et al. §3–§4). For `Δ ≥ 10`, `n ≥ 8`, `c ≥ 12`
and `2 e Δ √p < 1` there are constants `a, b` such that for every `N ≥ 1` and `0 < ε ≤ 1` there is
a distance `d ≥ 1`, `d ≤ a log (N / ε) + b`, such that every circuit of the Pauli-frame class
(`SurgeryFrame.Circuit`) with at most `cG N` gadgets, each of which (with its discrepancy event)
is a composite of at most `n` basic gadgets, a seam gadget, a surgery CNOT, a full surgery CNOT
(merged-patch memories witnessed with `uniformBound c Δ p d`) or witnessed with
`uniformBound (n c) Δ p d`, is wrong with probability at most `ε`. Soundness is derived. -/
theorem surface_threshold_surgery_full {Δ n : ℕ} (hΔ : 10 ≤ Δ) (hn : 8 ≤ n) {c cG p : ℝ}
    (hc : 12 ≤ c) (hcG : 0 ≤ cG) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω] (path : Ω → Finset Loc)
          (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ {q : ℕ} (C : SurgeryFrame.Circuit q Loc Ω), (C.K : ℝ) ≤ cG * N →
          (∀ k, IsGadgetComposite n path (C.region k) (C.fails k) d ∨
            IsSurgeryGadget path (C.region k) (C.fails k) d ∨
            IsSurgeryCNOT path (C.region k) (C.fails k) d ∨
            IsFullSurgeryCNOT path (C.region k) (C.fails k) d c Δ p ∨
            Witnessed path (fun _ => p) (C.region k) (C.fails k) (uniformBound (n * c) Δ p d)) →
          ∑ ω with C.wrong ω, μ ω ≤ ε := by
  obtain ⟨a, b, H⟩ := SurgeryFrame.surface_threshold_surgery_circuit hΔ (by omega : 4 ≤ n) hc
    hcG hp hr
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, hd, hdl, hfail⟩ := H N ε hN hε hε1
  refine ⟨d, hd, hdl, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise q C hG hgad
  refine hfail path μ hμ noise C hG fun k => ?_
  rcases hgad k with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr ((h.witnessed hd (by omega) hc hp.le hr).mono subset_rfl
      (fun _ h => h) ?_)))
    have h0 := uniformBound_nonneg (by linarith : (0 : ℝ) ≤ c) (Δ := Δ) (p := p) d hr
    have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
    rw [uniformBound_mul]
    nlinarith
  · exact Or.inr (Or.inr (Or.inr h))

end SurfaceComputation

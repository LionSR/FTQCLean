/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Univ

/-!
# Level reduction for universal circuits on the grid and on two lines

One level of the simulation of a universal circuit (`AGP.Grid.gl`) is a `LevelReduction`: for the
Pauli faults of the level `k + 1` there are Pauli faults of the level `k` at the bad locations with
the same outcome distribution, by the Born rule, on the same input state
(`AGP.Grid.exists_simL`). The rates of the locations are those of the circuits without arriving
states; the rate `w` of an arriving state becomes `w` and the rate of its encoder
(`AGP.Grid.exists_reduceU`): the encoder is not fault tolerant, so the rates of the arriving states
add up along the levels.

## Main definitions

* `AGP.Grid.kindU`: the kind of a location, with the kind `3` for an arriving state.
* `AGP.Grid.levelReductionU`: **one level of the simulation of a universal circuit.**

## Main statements

* `AGP.Grid.exists_simL`: Lemma 14.5 for universal circuits, Born rule.
* `AGP.Grid.exists_reduceU`: Theorem 14.6 for universal circuits, with a rate per kind of location.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Lemma 14.5, Theorem 14.6, Sections 13.2, 13.4 and 15.2.2; K. M. Svore,
D. P. DiVincenzo and B. M. Terhal, arXiv:quant-ph/0604090, Sections 3 and 4; A. M. Stephens,
A. G. Fowler and L. C. L. Hollenberg, arXiv:quant-ph/0702201.
-/

open Finset Matrix

namespace AGP

namespace Grid

open CSSTower (Sch QSt Walk)

variable {Out : Type} {tw : Bool} {x : (C : CSSTower.Circuit Out) × (C.L → Sch)}
  {bas : (x.1.L → Bool) → x.1.L → Bool} {rk : x.1.L → ℕ} {fr : x.1.L → Bool}
  {hc : CSSInput.CausalB (arrC x.1 x.2) bas rk} {ρ : Matrix (x.1.Q → F2) (x.1.Q → F2) ℂ}
  {hρ : MTower.IsDensity ρ}

/-! ### Lemma 14.5 -/

/-- **Lemma 14.5 for universal circuits on the grid and on two lines** (Gottesman, Lemma 14.5, with
the Born rule and arriving states): for the faults `F` of the level `k + 1` confined to `Φ` there
are faults `G` of the level `k` confined to the bad locations such that every logical record has the
same probability on both levels. -/
theorem exists_simL (hp : PlacedA tw x.1 x.2) (hf : Free x.1.prog x.1.basis (tags x.2) fr)
    (hb : ∀ κ l, fr l = false → bas κ l = x.1.basis l) (k : ℕ)
    {Φ : Finset (lev tw x (k + 1)).1.L} {F : (lev tw x (k + 1)).1.L → CSSTower.Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : (lev tw x k).1.L → CSSTower.Fault,
      (∀ l, l ∉ badF (lev tw x k).1.nodup (frL tw x fr k) Φ → G l = 0) ∧ ∀ κ,
        CSSInput.bornLawI ((gl tw fr hc hρ k).slice κ) (gl tw fr hc hρ k).inp G κ =
          CSSInput.bornLawI ((gl tw fr hc hρ (k + 1)).slice κ) (gl tw fr hc hρ (k + 1)).inp F
            κ := by
  obtain ⟨G, hG, h⟩ := exists_simF (lev tw x k).1.nodup (frL tw x fr k) (lev tw x k).1.complete
    (hf.lev k) (hp.lev k).1 (hp.lev k).not_isLink hF
  refine ⟨G, hG, fun κ => ?_⟩
  refine (bornLawI_gl hp hf hb k κ G).trans
    (Eq.trans ?_ (bornLawI_gl hp hf hb (k + 1) κ F).symm)
  refine congrArg Complex.re (sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_)
  congr 2
  have key : ∀ (p : Pic) (u : x.1.Q → Bool) (ω : (lev tw x (k + 1)).1.L → Bool) (l : x.1.L),
      p.basis (bas κ l) = false → recL tw x fr p (k + 1) F (bt x u) ω l =
        recL tw x fr p k G (bt x u) (tapeF (frL tw x fr k) F ω) l := fun p u ω l hl => by
    refine trL_congr hf (sorted_prog hc) (basis_bpc hf hb p hl) k fun s hs _ _ => ?_
    refine Eq.trans ?_ (h p (bitL tw x (bt x u) k) (onArr_bitL (bt_onArr u) k) ω s hs)
    have hbas : Grid.bas (lev tw x k).1.prog (bpc (lev tw x k).1.basis (frL tw x fr k) p)
        (tags (lev tw x k).2) tw p ∘ recast (lev tw x k).1.basis
          (bpc (lev tw x k).1.basis (frL tw x fr k) p) =
        fun s => p.basis (bpc (lev tw x (k + 1)).1.basis (frL tw x fr (k + 1)) p s) :=
      funext fun s => bas_recast hf p k s
    rw [hbas]
    rfl
  have h1 : (fun ω => mixR bas κ (recL tw x fr .X (k + 1) F (bt x u) ω)
      (recL tw x fr .Z (k + 1) F (bt x v) ω)) = fun ω =>
        (fun ω' => mixR bas κ (recL tw x fr .X k G (bt x u) ω') (recL tw x fr .Z k G (bt x v) ω'))
          (tapeF (frL tw x fr k) F ω) := by
    funext ω l
    change (if bas κ l then _ else _) = if bas κ l then _ else _
    split_ifs with hl
    · exact key .Z v ω l (by simp [Pic.basis, hl])
    · exact key .X u ω l (by simpa [Pic.basis] using hl)
  rw [h1]
  exact (congrFun (CSSTower.lawOf_comp_of_shift
    (tapeF (frL tw x fr k) F) flipGad
    (fun ω l => tapeF_flip (lev tw x k).1.nodup (frL tw x fr k) (lev tw x k).1.complete F ω l)
    (fun ω' => mixR bas κ (recL tw x fr .X k G (bt x u) ω') (recL tw x fr .Z k G (bt x v) ω')))
    κ).symm

/-! ### One level -/

variable [Fintype Out] [DecidableEq Out]

/-- **One level of the simulation of a universal circuit** on the grid or on two lines (Gottesman,
Lemma 14.5 and Theorem 14.6, for the physical outcome distribution with bases chosen on the decoded
record). -/
noncomputable def levelReductionU (hp : PlacedA tw x.1 x.2)
    (hf : Free x.1.prog x.1.basis (tags x.2) fr)
    (hb : ∀ κ l, fr l = false → bas κ l = x.1.basis l) (k : ℕ) :
    LevelReduction
      (BS5Tower.pnoisy (gl tw fr hc hρ (k + 1)) (ugood_gl hf hb (k + 1)))
      (BS5Tower.pnoisy (gl tw fr hc hρ k) (ugood_gl hf hb k)) where
  bad := badF (lev tw x k).1.nodup (frL tw x fr k)
  malignant := famF (lev tw x k).1.nodup (frL tw x fr k)
  sim {Φ} F := by
    obtain ⟨G, hG, h⟩ := exists_simL (hc := hc) (hρ := hρ) hp hf hb k F.property
    refine ⟨⟨G, hG⟩, ?_⟩
    change (gl tw fr hc hρ k).physLaw G = (gl tw fr hc hρ (k + 1)).physLaw F.val
    refine (BS5Tower.ULevel.lawG_const (ugood_gl hf hb k) G).symm.trans
      (Eq.trans ?_ (BS5Tower.ULevel.lawG_const (ugood_gl hf hb (k + 1)) F.val))
    funext o
    exact sum_congr rfl fun κ _ => congrArg (fun a : ℝ => if x.1.readout κ = o then a else 0) (h κ)
  exists_disjoint_witness := exists_disjoint_witnessF (lev tw x k).1.nodup (frL tw x fr k)

/-! ### The rates -/

/-- **The kind of a location** of a scheduled circuit with arriving states: `0` for a rest, `1` for
a preparation in place, a measurement and a move, `2` for a `CNOT`, `3` for an arriving state. -/
def kindU (C : CSSTower.Circuit Out) (σ : C.L → Sch) (l : C.L) : ℕ :=
  match C.prog.lookup l with
  | some op => if arrives (σ l).1 op then 3 else opKind (σ l).1 op
  | none => 0

omit [Fintype Out] [DecidableEq Out] in
theorem kindU_eq {C : CSSTower.Circuit Out} {σ : C.L → Sch} {l : C.L} {op : CSSTower.Op C.Q}
    (hx : (l, op) ∈ C.prog) :
    kindU C σ l = if arrives (σ l).1 op then 3 else opKind (σ l).1 op := by
  simp only [kindU, Compile.lookup_eq_of_mem C.nodup hx]

omit [Fintype Out] [DecidableEq Out] in
theorem kindU_ft {C : CSSTower.Circuit Out} {σ : C.L → Sch} (h : PlacedA tw C σ)
    (s : (ft C (tags σ) tw).L) (R : ℕ → ℝ) :
    R (kindU (ft C (tags σ) tw) (liftC tw C σ) s) =
      encRate R (R 3) (siteEnt C.prog C.basis (tags σ) tw s) := by
  have h1 := kindOf_ft h s
  obtain ⟨⟨s, op⟩, hx, rfl⟩ := List.mem_map.mp ((ft C (tags σ) tw).complete s)
  simp only at h1 ⊢
  rw [kindOf_eq hx] at h1
  rw [kindU_eq hx, h1, (arrives_ft hx).1, encRate]
  split_ifs <;> rfl

/-- **One level of the simulation of a universal circuit, with a rate per kind of location**
(Gottesman, Theorem 14.6; arXiv:quant-ph/0604090, Section 4): the rates of the locations that are
not arriving states are reduced as without arriving states; an arriving state gets the rate of the
raw state, of the `14` `CNOT`s, `7` rests and `6` preparations of its encoder, and of a
preparation in place. -/
theorem exists_reduceU (hp : PlacedA tw x.1 x.2) (hf : Free x.1.prog x.1.basis (tags x.2) fr)
    (hb : ∀ κ l, fr l = false → bas κ l = x.1.basis l) (k : ℕ) {R R' : ℕ → ℝ} (h0 : 0 ≤ R 0)
    (h01 : R 0 ≤ R 1) (h2 : 0 ≤ R 2) (h3 : 0 ≤ R 3) (hR : ∀ j < 3, flow tw j R ≤ R' j)
    (hR3 : flow tw 1 R + (R 3 + 7 * R 0 + 6 * R 1 + 14 * R 2) ≤ R' 3) (I : Type*) [Fintype I] :
    ProfileReduces I (BS5Tower.pnoisy (gl tw fr hc hρ (k + 1)) (ugood_gl hf hb (k + 1)))
      (BS5Tower.pnoisy (gl tw fr hc hρ k) (ugood_gl hf hb k))
      (kindU (lev tw x (k + 1)).1 (lev tw x (k + 1)).2) (kindU (lev tw x k).1 (lev tw x k).2)
      R R' := by
  refine (levelReductionU hp hf hb k).profileReduces fun l => ?_
  obtain ⟨⟨l, op⟩, hx, rfl⟩ := List.mem_map.mp ((lev tw x k).1.complete l)
  have hkind : ∀ s, R (kindU (lev tw x (k + 1)).1 (lev tw x (k + 1)).2 s) =
      encRate R (R 3) (siteEnt (lev tw x k).1.prog (lev tw x k).1.basis (tags (lev tw x k).2) tw
        s) := fun s => kindU_ft (hp.lev k) s R
  have h4 := sum_famF_le (lev tw x k).1.nodup (frL tw x fr k) (g := tags (lev tw x k).2)
    (β := (lev tw x k).1.basis) hx (R := R) (w := R 3) h0 h01 h2
    (r := fun s => R (kindU (lev tw x (k + 1)).1 (lev tw x (k + 1)).2 s))
    (fun s => by
      refine le_of_le_of_eq ?_ (hkind s).symm
      rw [encRate]
      have h5 := lkind_lt (siteEnt (lev tw x k).1.prog (lev tw x k).1.basis
        (tags (lev tw x k).2) tw s)
      split_ifs
      · exact h3
      · generalize lkind _ = j at h5
        interval_cases j
        · exact h0
        · exact h0.trans h01
        · exact h2) fun s => (hkind s).le
  refine h4.trans ?_
  rw [kindU_eq hx]
  change flow tw (opKind ((lev tw x k).2 l).1 op) R +
    (if arrives ((lev tw x k).2 l).1 op then _ else 0) ≤ _
  split_ifs with ha
  · cases op with
    | prep q => exact hR3
    | _ => simp [arrives] at ha
  · rw [add_zero]
    exact hR _ (opKind_lt _ op)

end Grid

end AGP

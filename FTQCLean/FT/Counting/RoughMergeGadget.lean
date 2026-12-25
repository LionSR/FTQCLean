/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.SeamReadoutGraph

/-!
# The `X̄ X̄` merge as a decoding-graph gadget

The rough merge of the library (`LatticeSurgery.RoughSeam.model`, Gottesman §17.3.3) measures
`X̄_top X̄_bottom` of two `surfaceCode m` patches by `m + 1` new vertex checks along the seam,
repeated over `T + 1` noisy rounds and read by the minimum-cost decoder
`LatticeSurgery.SeamReadout.decode`. This file gives the model its graph presentation
(`LatticeSurgery.RoughSeam.graph`): the merged patch is the hypergraph product
`roughHX m = hgpHX (openRepCheck (2 m + 1)) (openRepCheck m)`, a rectangle of `2 m + 1` rows of
vertex checks whose `Z` errors flip the one or two checks at their ends (DKLP §3.2, Fig. 4).
The generic statement `LatticeSurgery.SeamReadout.Graph.witnessed` then bounds the decoder's
failure by the path count of Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §5.2–5.3.

* `rowEquiv`: the rows of `roughHX m` are the inherited checks of the two patches and the seam
  checks (`inherited_top`, `inherited_bottom`, `seamSyn`); `word_rowEquiv`.
* `roughHX_apply`: a `Z` error on a horizontal-row site `(r, c)` flips the vertex checks of rows
  `r - 1` and `r` (one of them at the rough top and bottom edges); on a vertical-row site `(i, j)`
  the checks `(i, j)` and `(i, j + 1)`.
* `graph`: the graph presentation; `card_lab_le`: with `T = m` the spacetime graph has at most
  `6 (m + 1)³` links.
* `IsMergeXX`, `IsMergeXX.witnessed`: **the `X̄ X̄` merge gadget of distance `d`** (two
  distance-`d` patches merged over `d` noisy rounds) is witnessed with `uniformBound c Δ p d` for
  `Δ ≥ 2`, `c ≥ 12`.
* `surface_threshold_surgery`: the threshold theorem of `surface_threshold_gadgets` with the
  `X̄ X̄` merge added to the structurally discharged gadgets.
-/

open Finset LabelledCycles Matrix
open scoped symmDiff

namespace LatticeSurgery.RoughSeam

open SeamReadout

variable (m : ℕ)

/-- The inherited checks of the two patches. -/
abbrev Old (m : ℕ) : Type := (Fin m × Fin (m + 1)) ⊕ (Fin m × Fin (m + 1))

/-- The rows of vertex checks of the merged patch: rows `0, …, m - 1` are the checks of the top
patch, row `m` the seam, rows `m + 1, …, 2 m` the checks of the bottom patch. -/
def rowEquiv : Fin (2 * m + 1) × Fin (m + 1) ≃ Old m ⊕ Fin (m + 1) where
  toFun x :=
    if h : x.1.val < m then .inl (.inl (⟨x.1.val, h⟩, x.2))
    else if h' : x.1.val = m then .inr x.2
    else .inl (.inr (⟨x.1.val - (m + 1), by have := x.1.isLt; omega⟩, x.2))
  invFun
    | .inl (.inl (i, c)) => (⟨i.val, by have := i.isLt; omega⟩, c)
    | .inl (.inr (i, c)) => (⟨i.val + (m + 1), by have := i.isLt; omega⟩, c)
    | .inr c => (⟨m, by omega⟩, c)
  left_inv x := by
    obtain ⟨r, c⟩ := x
    by_cases h : r.val < m
    · simp [h]
    · by_cases h' : r.val = m
      · simp only [h', dite_true]
        ext <;> simp [h']
      · simp only [h, h', dite_false, Prod.mk.injEq, and_true, Fin.ext_iff]
        omega
  right_inv y := by
    rcases y with (⟨i, c⟩ | ⟨i, c⟩) | c
    · simp [i.isLt]
    · have h1 : ¬ i.val + (m + 1) < m := by omega
      have h2 : i.val + (m + 1) ≠ m := by omega
      simp [h1, h2]
    · simp

/-- The check word of the merged model is the syndrome of `roughHX m`, read through the rows. -/
theorem word_rowEquiv (w : RoughQubit m → F2) (x : Fin (2 * m + 1) × Fin (m + 1)) :
    (model m).word w (rowEquiv m x) = (roughHX m *ᵥ w) x := by
  obtain ⟨r, c⟩ := x
  by_cases h : r.val < m
  · simp only [rowEquiv, Equiv.coe_fn_mk, h, dite_true]
    exact (inherited_top m w ⟨r.val, h⟩ c).symm
  · by_cases h' : r.val = m
    · rw [show rowEquiv m (r, c) = .inr c by simp [rowEquiv, h']]
      have : r = seamRow m := Fin.ext h'
      subst this
      rfl
    · have hlt : r.val - (m + 1) < m := by have := r.isLt; omega
      rw [show rowEquiv m (r, c) = .inl (.inr (⟨r.val - (m + 1), hlt⟩, c)) by
        simp [rowEquiv, h, h']]
      refine (inherited_bottom m w ⟨r.val - (m + 1), hlt⟩ c).symm.trans ?_
      exact congrArg (roughHX m *ᵥ w) (Prod.ext (Fin.ext (by simp; omega)) rfl)

/-- The first end (row) of a site: the check below a horizontal-row site, absent at the bottom
edge; the left check of a vertical-row site. -/
def e₁ : RoughQubit m → Option (Fin (2 * m + 1) × Fin (m + 1))
  | .inl (r, c) => if h : r.val < 2 * m + 1 then some (⟨r.val, h⟩, c) else none
  | .inr (i, j) => some (i, j.castSucc)

/-- The second end (row) of a site: the check above a horizontal-row site, absent at the top
edge; the right check of a vertical-row site. -/
def e₂ : RoughQubit m → Option (Fin (2 * m + 1) × Fin (m + 1))
  | .inl (r, c) => if h : 1 ≤ r.val then some (⟨r.val - 1, by have := r.isLt; omega⟩, c) else none
  | .inr (i, j) => some (i, j.succ)

/-- **The vertex checks of the merged patch are graph-like** (DKLP §3.2). -/
theorem roughHX_apply (x : Fin (2 * m + 1) × Fin (m + 1)) (q : RoughQubit m) :
    roughHX m x q = (if e₁ m q = some x then 1 else 0) + (if e₂ m q = some x then 1 else 0) := by
  obtain ⟨i, c'⟩ := x
  rcases q with ⟨r, c⟩ | ⟨i', j⟩
  · simp only [roughHX, hgpHX_apply_inl, openRepCheck, of_apply, e₁, e₂]
    by_cases hc : c' = c
    · subst hc
      by_cases h1 : r.val < 2 * m + 1 <;> by_cases h2 : 1 ≤ r.val <;>
        simp only [h1, h2, dite_true, dite_false, ite_true, Option.some.injEq, Prod.mk.injEq,
          and_true, Fin.ext_iff, reduceCtorEq, ite_false] <;>
        split_ifs <;> first | rfl | omega
    · have : ¬ c = c' := fun h => hc h.symm
      by_cases h1 : r.val < 2 * m + 1 <;> by_cases h2 : 1 ≤ r.val <;>
        simp [h1, h2, hc, this]
  · simp only [roughHX, hgpHX_apply_inr, openRepCheck, of_apply, e₁, e₂, Option.some.injEq,
      Prod.mk.injEq]
    by_cases hi : i = i'
    · subst hi
      simp only [ite_true, true_and, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | omega
    · have : ¬ i' = i := fun h => hi h.symm
      simp [hi, this]

/-- A vertex of the decoding graph from an end: a check, or the site's boundary half-edge. -/
def vtx (e : Option (Fin (2 * m + 1) × Fin (m + 1))) (q : RoughQubit m) :
    (Old m ⊕ Fin (m + 1)) ⊕ RoughQubit m :=
  e.elim (.inr q) fun x => .inl (rowEquiv m x)

theorem vtx_eq_inl_iff (e : Option (Fin (2 * m + 1) × Fin (m + 1))) (q : RoughQubit m)
    (x : Fin (2 * m + 1) × Fin (m + 1)) :
    vtx m e q = .inl (rowEquiv m x) ↔ e = some x := by
  cases e with
  | none => simp [vtx]
  | some y => simp [vtx]

theorem vtx_inj {e e' : Option (Fin (2 * m + 1) × Fin (m + 1))} {q q' : RoughQubit m}
    (h : vtx m e q = vtx m e' q') (hinj : ∀ x, e = some x → e' = some x → q = q') : q = q' := by
  cases e with
  | none =>
    cases e' with
    | none => simpa [vtx] using h
    | some y => simp [vtx] at h
  | some y =>
    cases e' with
    | none => simp [vtx] at h
    | some y' =>
      simp only [vtx, Option.elim_some, Sum.inl.injEq, EmbeddingLike.apply_eq_iff_eq] at h
      subst h
      exact hinj y rfl rfl

/-- The type of a site: horizontal row or vertical row. -/
def ty : RoughQubit m → Fin 2
  | .inl _ => 0
  | .inr _ => 1

/-- **The graph presentation of the rough merge** (DKLP §3.2): the vertex checks of the merged
patch, read through `rowEquiv`. -/
def graph : Graph (model m) where
  v₁ q := vtx m (e₁ m q) q
  v₂ q := vtx m (e₂ m q) q
  ne q := by
    intro h
    rcases q with ⟨r, c⟩ | ⟨i, j⟩
    · by_cases h1 : r.val < 2 * m + 1 <;> by_cases h2 : 1 ≤ r.val <;>
        simp only [e₁, e₂, vtx, h1, h2, dite_true, dite_false, Option.elim_some,
          Option.elim_none, Sum.inl.injEq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
          Fin.ext_iff, reduceCtorEq] at h
      · omega
      · omega
    · simp only [e₁, e₂, vtx, Option.elim_some, Sum.inl.injEq, EmbeddingLike.apply_eq_iff_eq,
        Prod.mk.injEq, true_and] at h
      exact absurd (congrArg Fin.val h) (by simp)
  ty := ty m
  inj₁ q q' hty h := by
    refine vtx_inj m h fun x hx hx' => ?_
    rcases q with ⟨r, c⟩ | ⟨i, j⟩ <;> rcases q' with ⟨r', c'⟩ | ⟨i', j'⟩
    · simp only [e₁] at hx hx'
      split_ifs at hx hx'
      simp only [Option.some.injEq] at hx hx'
      rw [← hx'] at hx
      simp only [Prod.mk.injEq, Fin.ext_iff] at hx
      rw [Fin.ext hx.1, Fin.ext hx.2]
    · simp [ty] at hty
    · simp [ty] at hty
    · simp only [e₁, Option.some.injEq] at hx hx'
      rw [← hx'] at hx
      simp only [Prod.mk.injEq, Fin.castSucc_inj] at hx
      rw [hx.1, hx.2]
  inj₂ q q' hty h := by
    refine vtx_inj m h fun x hx hx' => ?_
    rcases q with ⟨r, c⟩ | ⟨i, j⟩ <;> rcases q' with ⟨r', c'⟩ | ⟨i', j'⟩
    · simp only [e₂] at hx hx'
      split_ifs at hx hx' with h1 h2
      simp only [Option.some.injEq] at hx hx'
      rw [← hx'] at hx
      simp only [Prod.mk.injEq, Fin.ext_iff] at hx
      rw [Fin.ext (by omega : r.val = r'.val), Fin.ext hx.2]
    · simp [ty] at hty
    · simp [ty] at hty
    · simp only [e₂, Option.some.injEq] at hx hx'
      rw [← hx'] at hx
      simp only [Prod.mk.injEq, Fin.succ_inj] at hx
      rw [hx.1, hx.2]
  word_single q c := by
    obtain ⟨x, rfl⟩ := (rowEquiv m).surjective c
    rw [word_rowEquiv, mulVec_single_one, col_apply, roughHX_apply]
    simp only [vtx_eq_inl_iff]

/-- With `T = m` the spacetime graph of the merge has at most `6 (m + 1)³` links. -/
theorem card_lab_le :
    Fintype.card (Lab (RoughQubit m) (Fin (m + 1)) (Old m) m) ≤ 6 * (m + 1) ^ 3 := by
  rw [card_lab]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have : (2 * m + 2) * (m + 1) + (2 * m + 1) * m + (m * (m + 1) + m * (m + 1) + (m + 1)) ≤
      6 * (m + 1) ^ 2 := by nlinarith
  calc (m + 1) * ((2 * m + 2) * (m + 1) + (2 * m + 1) * m + (m * (m + 1) + m * (m + 1) +
        (m + 1))) ≤ (m + 1) * (6 * (m + 1) ^ 2) := Nat.mul_le_mul_left _ this
    _ = 6 * (m + 1) ^ 3 := by ring

end LatticeSurgery.RoughSeam

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.SeamReadout LatticeSurgery.RoughSeam

variable {Loc Ω : Type*} {path : Ω → Finset Loc}

/-- **The `X̄ X̄` (rough) merge gadget of distance `d`** of the library (`RoughSeam.model`,
Gottesman §17.3.3): two distance-`d` patches (`m = d - 1`) merged over `d` noisy rounds, the links
of the spacetime decoding graph embedded at distinct locations of `R`, each faulty link of the
run's history (`links (h ω)`) a faulty location, and the event `E` forcing the minimum-cost
decoder `decode` to announce the wrong eigenvalue of `X̄_top X̄_bottom`. Structural data only. -/
def IsMergeXX (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) : Prop :=
  1 ≤ d ∧ ∃ (emb : Lab (RoughQubit (d - 1)) (Fin (d - 1 + 1)) (Old (d - 1)) (d - 1) ↪ Loc)
    (h : Ω → History (RoughQubit (d - 1)) (Fin (d - 1 + 1)) (Old (d - 1)) (d - 1))
    (s : Ω → Fin (d - 1 + 1) → F2),
    univ.map emb ⊆ R ∧ (∀ ω, (links (h ω)).map emb ⊆ path ω) ∧
      ∀ ω, E ω → decode (model (d - 1)) (tape (model (d - 1)) (h ω) (s ω)) ≠ bit (s ω)

/-- **The `X̄ X̄` merge is witnessed with the uniform gadget bound** for `Δ ≥ 2` and `c ≥ 12`
(DKLP §5.2–5.3 on the decoding graph of the merge, `RoughSeam.graph`; distance
`min (m + 1) (T + 1) = d` from `RoughSeam.protects`). -/
theorem IsMergeXX.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (hm : IsMergeXX path R E d) (hΔ : 2 ≤ Δ) (hc : 12 ≤ c) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound c Δ p d) := by
  obtain ⟨hd, emb, h, s, hR, hloc, hE⟩ := hm
  have h5 := five_le_exp_mul hΔ
  have hr5 : 5 * (2 * Real.sqrt p) < 1 := by
    have := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt p)
    push_cast at this
    linarith
  have w := (RoughSeam.graph (d - 1)).witnessed (protects (d - 1)) (by omega) emb h s hloc hp hr5
  have hmin : min (d - 1 + 1) (d - 1 + 1) = d := by omega
  rw [hmin] at w
  refine w.mono hR hE ?_
  refine walkBound_le_uniformBound (by positivity) ?_ (by norm_num) h5 (by omega) hd hr
  have h6 : (Fintype.card (Lab (RoughQubit (d - 1)) (Fin (d - 1 + 1)) (Old (d - 1)) (d - 1)) : ℝ)
      ≤ 6 * (d : ℝ) ^ 3 := by
    have e : ((d - 1 + 1 : ℕ) : ℝ) = d := by rw [Nat.sub_add_cancel hd]
    calc _ ≤ ((6 * (d - 1 + 1) ^ 3 : ℕ) : ℝ) := by exact_mod_cast card_lab_le (d - 1)
      _ = 6 * (d : ℝ) ^ 3 := by rw [Nat.cast_mul, Nat.cast_pow, e]; norm_num
  calc 2 * (Fintype.card (Lab (RoughQubit (d - 1)) (Fin (d - 1 + 1)) (Old (d - 1)) (d - 1)) : ℝ)
      ≤ 12 * (d : ℝ) ^ 3 := by linarith
    _ ≤ c * (d : ℝ) ^ 3 := by gcongr

open scoped Classical in
/-- **Threshold theorem for surface-code computations with the lattice-surgery merges
discharged** (Gottesman §17.3.5 with DKLP §5.2–5.3 and §6.3). The statement of
`surface_threshold_gadgets` (`Δ ≥ 10`, `c ≥ 12`, `n ≥ 1`, `2 e Δ √p < 1`, `4 A ε₀² < 1`), with
each gadget a union of at most `n` basic gadgets (`IsGadgetComposite`), **or** the library's
`X̄ X̄` merge of distance `d` (`IsMergeXX`, structural data only), **or** witnessed with weight
`uniformBound (n c) Δ p d`. The remaining hypotheses are the factory slots (`IsFactorySlot`) and
the soundness field of the computation. -/
theorem surface_threshold_surgery {Δ n : ℕ} (hΔ : 10 ≤ Δ) (hn : 1 ≤ n) {c cG cR ε₀ p : ℝ}
    (hc : 12 ≤ c) (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (hε₀ : 0 < ε₀) (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω] (path : Ω → Finset Loc)
          (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ P : Computation Loc Ω, (P.G : ℝ) ≤ cG * N → P.nT ≤ N →
          (∀ g, IsGadgetComposite n path (P.region g) (P.fails g) d ∨
            IsMergeXX path (P.region g) (P.fails g) d ∨
            Witnessed path (fun _ => p) (P.region g) (P.fails g) (uniformBound (n * c) Δ p d)) →
          (∀ j, IsFactorySlot path (fun _ => p) QRM15 3 ε₀ (cR * uniformBound (n * c) Δ p d) r
            (P.slotRegion j) (P.slot j)) →
          ∑ ω with P.wrong ω, μ ω ≤ ε := by
  obtain ⟨a, b, H⟩ := surface_threshold_gadgets (n := n) hΔ hc hcG hcR hp hr hε₀ hq
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hdl, hrl, hfail⟩ := H N ε hN hε hε1
  refine ⟨d, r, hd, hdl, hrl, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise P hG hT hgad hslot
  refine hfail path μ hμ noise P hG hT (fun g => ?_) hslot
  rcases hgad g with hm | hm | hw
  · exact Or.inl hm
  · refine Or.inr ((hm.witnessed (by omega) hc hp.le hr).mono subset_rfl (fun _ h => h) ?_)
    rw [uniformBound_mul]
    have h0 := uniformBound_nonneg (by linarith : (0 : ℝ) ≤ c) d hr
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  · exact Or.inr hw

end SurfaceComputation

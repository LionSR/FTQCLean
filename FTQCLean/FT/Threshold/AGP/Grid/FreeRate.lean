/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Free

/-!
# The rates of the bad locations with arriving states

The gadget of a state that arrives is an encoder which is not fault tolerant: one fault in it can
make the encoded state wrong. So a bad location at which a state arrives has as witness one
location of its gadget, or a malignant pair or three locations of its EC gadget
(`AGP.Grid.famF`). Its rate is that of the raw state, plus those of the `14` `CNOT`s, `7` rests and
`6` preparations of the encoder, plus the rate of a preparation in place
(`AGP.Grid.sum_famF_le`). The rates of all other locations are as without arriving states.

## Main statements

* `AGP.Grid.exists_disjoint_witnessF`: the bad locations have disjoint witnesses.
* `AGP.Grid.sum_famF_le`: the rate of the family of a location.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 14.6, Section 13.4; K. M. Svore, D. P. DiVincenzo and B. M. Terhal,
arXiv:quant-ph/0604090, Sections 3 and 4.
-/

open Finset
open CSSTower (wir)

namespace AGP

namespace Grid

/-! ### The rate of the encoder -/

/-- The rate of a location of the encoder: `w` for the arrival of the raw state. -/
def encRate (R : ℕ → ℝ) (w : ℝ) (e : Ent) : ℝ := if arrE e then w else R (lkind e)

/-- The number of locations of a kind in a list, without the arrivals. -/
def cntK (l : List Ent) (k : ℕ) : ℕ := l.countP fun e => !arrE e && lkind e == k

theorem sum_encRate (R : ℕ → ℝ) (w : ℝ) (l : List Ent) :
    (l.map (encRate R w)).sum = l.countP arrE * w + cntK l 0 * R 0 + cntK l 1 * R 1 +
      cntK l 2 * R 2 := by
  induction l with
  | nil => simp [cntK]
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    unfold cntK encRate
    simp only [List.countP_cons]
    have h := lkind_lt e
    cases arrE e
    · generalize lkind e = k at h
      interval_cases k <;> simp <;> ring
    · simp
      ring

theorem cnt_check : ∀ tw b : Bool, ∀ d : Option (Fin 4), d ≠ none →
    (prepG tw b d).countP arrE = 1 ∧ cntK (prepG tw b d) 0 = 7 ∧ cntK (prepG tw b d) 1 = 6 ∧
      cntK (prepG tw b d) 2 = 14 := by
  decide +kernel

section Prog

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)} {β : L → Bool}
  {g : L → Option (Fin 4) × Bool} {tw : Bool}

theorem plc_recast (β' : L → Bool) (l : L) (op : CSSTower.Op Q) (s : Site P β g tw) :
    plc β' g tw l op (recast β β' s) = plc β g tw l op s := by
  have h := congrArg (fun e : Ent => e.2.1) (flat_siteEnt β β' s)
  rcases s with ⟨k, e⟩ | ⟨j, i⟩
  · rfl
  · exact congrArg (baseS (isCnot op) 2 + ·) h

theorem reg_recast (β' : L → Bool) {l : L} {op : CSSTower.Op Q} {s : Site P β g tw}
    (h : Reg l op s) : Reg l op (recast β β' s) := fun ha => by
  rcases s with ⟨k, e⟩ | ⟨j, i⟩
  · rfl
  · exact absurd (h ha) (by simp)

variable [Fintype Q] [Fintype L] (hP : (P.map Prod.fst).Nodup) (fr : L → Bool)

open Classical in
/-- **The family of a location**: the malignant sets of at most two locations of its exRec and all
sets of three of its locations; for a state that arrives, those outside of its gadget, and the
single locations of its gadget. -/
noncomputable def famF (l : L) : Finset (Finset (Site P β g tw)) :=
  ((wir hP).exRec l fun _ => false).powerset.filter fun S =>
    ((∃ op, (l, op) ∈ P ∧ arrives (g l).1 op = true) ∧
        ∃ i, S = {(DagExRec.Site.gad l i : Site P β g tw)}) ∨
      (∀ op, (l, op) ∈ P → ∀ s ∈ S, Reg l op s) ∧
        ((#S ≤ 2 ∧ MalF fr l (fun _ => false) S) ∨ #S = 3)

/-- The bad locations have pairwise disjoint witnesses in their families. -/
theorem exists_disjoint_witnessF (Φ : Finset (Site P β g tw)) :
    ∃ w : L → Finset (Site P β g tw), (∀ l ∈ badF hP fr Φ, w l ∈ famF hP fr l ∧ w l ⊆ Φ) ∧
      ∀ l ∈ badF hP fr Φ, ∀ l' ∈ badF hP fr Φ, l ≠ l' → Disjoint (w l) (w l') := by
  classical
  obtain ⟨w, hw, hd⟩ := (wir hP).exists_disjoint_witnessBy (Bad := BadF hP fr)
    (fam := famF (β := β) (g := g) (tw := tw) hP fr) (fun l cut S hS => by
      obtain ⟨hE, hS⟩ := hS
      by_cases hr : ∀ op, (l, op) ∈ P → ∀ s ∈ S, Reg l op s
      · rcases Nat.lt_or_ge 2 #S with hc | hc
        · obtain ⟨U, hU, hc⟩ := exists_subset_card_eq (s := S) (n := 3) hc
          exact ⟨U, mem_filter.mpr ⟨mem_powerset.mpr (hU.trans hE),
            Or.inr ⟨fun op h s hs => hr op h s (hU hs), Or.inr hc⟩⟩, hU⟩
        · exact ⟨S, mem_filter.mpr ⟨mem_powerset.mpr hE,
            Or.inr ⟨hr, Or.inl ⟨hc, hS.mono (by simp)⟩⟩⟩, Subset.rfl⟩
      · push Not at hr
        obtain ⟨op, hx, s, hs, hr⟩ := hr
        simp only [Reg, Classical.not_imp] at hr
        rcases s with ⟨k, e⟩ | ⟨j, i⟩
        · exact absurd rfl hr.2
        · obtain rfl : j = l := of_decide_eq_true ((wir hP).mem_exRec.mp (hE hs))
          exact ⟨{Sum.inr ⟨j, i⟩}, mem_filter.mpr ⟨mem_powerset.mpr
            (singleton_subset_iff.mpr (hE hs)), Or.inl ⟨⟨op, hx, hr.1⟩, i, rfl⟩⟩,
            singleton_subset_iff.mpr hs⟩) Φ
  exact ⟨w, fun l hl => ⟨(hw l hl).1, (hw l hl).2.trans ((wir hP).faultsIn_subset _ _ _)⟩, hd⟩

/-- **The rate of the family of a location** (arXiv:quant-ph/0604090, Section 4): that of the
kind of the location, and for a state that arrives also that of its encoder. -/
theorem sum_famF_le {l : L} {op : CSSTower.Op Q} (hx : (l, op) ∈ P) {R : ℕ → ℝ} {w : ℝ}
    (h0 : 0 ≤ R 0) (h01 : R 0 ≤ R 1) (h2 : 0 ≤ R 2) {r : Site P β g tw → ℝ} (hr0 : ∀ s, 0 ≤ r s)
    (hr : ∀ s, r s ≤ encRate R w (siteEnt P β g tw s)) :
    ∑ S ∈ famF hP fr l, ∏ s ∈ S, r s ≤ flow tw (opKind (g l).1 op) R +
      if arrives (g l).1 op then w + 7 * R 0 + 6 * R 1 + 14 * R 2 else 0 := by
  classical
  have hE : ∀ S ∈ famF (β := β) (g := g) (tw := tw) hP fr l,
      S ⊆ (wir hP).exRec l fun _ => false := fun S hS => mem_powerset.mp (mem_filter.mp hS).1
  rw [← sum_filter_add_sum_filter_not _ fun S => ∀ s ∈ S, Reg l op s]
  refine add_le_add ?_ ?_
  · refine sum_fam_le hP hx h0 h01 h2 hr0 (fun s hs hsE => (hr s).trans ?_) fun S hS => ?_
    · have h1 : arrE (siteEnt P β g tw s) = false := by
        rcases s with ⟨k, e⟩ | ⟨j, i⟩
        · rw [arrE_eq, show inPlace (siteEnt P β g tw (Sum.inl (k, e))) = true from
            List.all_eq_true.mp (inPlace_check.1 tw) _ (List.get_mem (ecL tw) e)]
          rfl
        · obtain rfl : j = l := of_decide_eq_true ((wir hP).mem_exRec.mp hsE)
          have ha := Reg.gad (i := i) hs
          have hm : (gadAt P β g tw j).get i ∈ gadE tw (β j) (g j) op := by
            rw [← gadAt_eq hP hx]
            exact List.get_mem _ i
          rw [arrE_eq, show inPlace (siteEnt P β g tw (Sum.inr ⟨j, i⟩)) = true from
            List.all_eq_true.mp (all_inPlace tw (β j) ha) _ hm]
          rfl
      rw [encRate, h1]
      exact le_rfl
    · obtain ⟨hS, hreg⟩ := mem_filter.mp hS
      have hSE := hE S hS
      refine ⟨hSE, hreg, ?_⟩
      rcases (mem_filter.mp hS).2 with ⟨⟨op', hx', ha⟩, i, rfl⟩ | ⟨-, h⟩
      · obtain rfl : op' = op := by
          have h1 := Compile.lookup_eq_of_mem hP hx
          rw [Compile.lookup_eq_of_mem hP hx'] at h1
          exact Option.some.inj h1
        exact absurd (hreg _ (mem_singleton_self _) ha) (by simp [DagExRec.Site.gad])
      · rcases h with ⟨hc, p, hm⟩ | hc
        · have hin : ∀ s ∈ S.map (recast β (bpc β fr p)).toEmbedding,
              Reg l op s ∧ (wir hP).inExRec l (fun _ => false) s = true := fun s hs => by
            obtain ⟨s', hs', rfl⟩ := mem_map.mp hs
            exact ⟨reg_recast _ (hreg s' hs'), (inExRec_recast β (bpc β fr p) _ l _ s').trans
              ((wir hP).mem_exRec.mp (hSE hs'))⟩
          refine Or.inr ⟨?_, ?_⟩
          · by_contra hne
            exact not_mal_of_card_le_one hP hx (fun s hs => (hin s hs).1)
              (by rw [card_map]; omega) (fun s hs => (hin s hs).2) hm
          · rintro a b hab rfl
            rw [map_insert, map_singleton] at hm hin
            have h1 := hin _ (mem_insert_self _ _)
            have h2 := hin _ (mem_insert_of_mem (mem_singleton_self _))
            have h3 := malRel_of_mal hP hx h1.1 h2.1
              (fun h => hab ((recast β (bpc β fr p)).injective h)) h1.2 h2.2 hm
            simp only [Equiv.coe_toEmbedding, plc_recast] at h3
            exact h3
        · exact Or.inl hc
  · have hsub : ∀ S ∈ (famF (β := β) (g := g) (tw := tw) hP fr l).filter
        fun S => ¬ ∀ s ∈ S, Reg l op s, arrives (g l).1 op = true ∧
          S ∈ univ.image fun i => ({DagExRec.Site.gad l i} : Finset (Site P β g tw)) := by
      intro S hS
      obtain ⟨hS, hn⟩ := mem_filter.mp hS
      rcases (mem_filter.mp hS).2 with ⟨⟨op', hx', ha⟩, i, rfl⟩ | ⟨h, -⟩
      · obtain rfl : op' = op := by
          have h1 := Compile.lookup_eq_of_mem hP hx
          rw [Compile.lookup_eq_of_mem hP hx'] at h1
          exact Option.some.inj h1
        exact ⟨ha, mem_image_of_mem _ (mem_univ i)⟩
      · exact absurd (h op hx) hn
    by_cases ha : arrives (g l).1 op = true
    · rw [ite_eq_left ha]
      refine (sum_le_sum_of_subset_of_nonneg (fun S hS => (hsub S hS).2)
        fun S _ _ => prod_nonneg fun s _ => hr0 s).trans ?_
      rw [sum_image fun i _ i' _ h => DagExRec.Site.gad_injective l (singleton_injective h)]
      simp only [prod_singleton]
      refine (sum_le_sum fun i _ => hr (DagExRec.Site.gad l i)).trans_eq ?_
      have h1 : ∑ i, encRate R w (siteEnt P β g tw (DagExRec.Site.gad l i)) =
          ((gadAt P β g tw l).map (encRate R w)).sum := by
        rw [← Fin.sum_univ_fun_getElem]
        rfl
      cases op with
      | prep q =>
        have hd : (g l).1 ≠ none := by simpa [arrives, Option.isSome_iff_ne_none] using ha
        obtain ⟨c1, c2, c3, c4⟩ := cnt_check tw (β l) _ hd
        rw [h1, gadAt_eq hP hx, gadE, sum_encRate, c1, c2, c3, c4]
        push_cast
        ring
      | _ => simp [arrives] at ha
    · rw [ite_eq_right ha]
      refine (sum_eq_zero fun S hS => absurd (hsub S hS).1 ha).le

end Prog

end Grid

end AGP

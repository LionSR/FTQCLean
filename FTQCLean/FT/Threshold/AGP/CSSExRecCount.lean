/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSExRecPSFT
import FTQCLean.FT.Threshold.AGP.AlignedRates

/-!
# The counts of the simulation `FT(C)` with attempts

The level reduction of the simulation `FT(C)` with `N` attempts per ancilla
(`PSDag.PSFT.levelReduction` of `AGP.Compile.psft`) has, at a location `j` of `C`, the enumerator
`(∑ q^|M|) ∏ (∑_{i < N} (50 q)^i) + m (50 q)^N` over the malignant sets `M` of `j` and its `m`
ancillas (Gottesman, eq. (14.33)). This file counts the pieces:

* every attempt of an ancilla has at most `50` locations (`AGP.Compile.card_att_le`);
* the exRec of `j` on the wiring of `C` has at most `AGP.Compile.mInst op` ancillas
  (`AGP.Compile.card_instFull_le`): two in the EC gadget of every link into or out of `j`, and the
  ancilla of a preparation. A link from a measurement to a preparation carries an EC gadget whose
  ancillas count for both locations, so a measurement has at most `4` ancillas and a preparation
  at most `5`;
* the rates with these counts are at most `50 720 q²` for `q ≤ 1 / 50720` and `N ≥ 3`
  (`AGP.Compile.rate_mInst_le`), so the enumerator of every location is
  (`AGP.Compile.enumerator_psft_le`).

## Main definitions

* `AGP.Compile.mInst`: the number of ancillas counted for the exRec of a location.

## Main statements

* `AGP.Compile.card_att_le`, `AGP.Compile.card_instFull_le`, `AGP.Compile.rate_mInst_le`.
* `AGP.Compile.enumerator_psft_le`: the enumerator of every location of `C` is at most
  `50 720 q²`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 14.5.2 (eq. (14.33)), Theorem 14.6; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §8.3.
-/

open Finset

namespace AGP

namespace Compile

open CSSTower OneBlock

/-! ### The rates -/

/-- **The number of ancillas counted for the exRec of a location** on the wiring of `C`: two in
the EC gadget of every link into or out of it, and the ancilla of a preparation. -/
def mInst {Q : Type} : CSSTower.Op Q → ℕ
  | .prep _ => 5
  | .cnot _ _ _ => 8
  | .meas _ => 4
  | .wait _ => 4

open scoped Classical in
/-- The rate of the measurement exRec with switch locations, with `4` ancillas. -/
theorem rate_measS_four (x : Bool) {N : ℕ} (hN : 3 ≤ N) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / 50720) :
    ((((range 163 ×ˢ range 163).filter fun y =>
      y.1 < y.2 ∧ (measSSpec x).IsMalignant {y.1, y.2}).card : ℝ) * q ^ 2 +
      (Nat.choose 163 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ 4 + 4 * (50 * q) ^ N ≤
      50720 * q ^ 2 := by
  cases x
  · rw [card_measSZ, SwitchRates.choose_163_three]
    have h := SwitchRates.rate_le_of (m := 4) (K := 409) (Cn := 708561) (B := 50720) hN hq0 hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h ⊢
    exact h
  · rw [card_measSX, SwitchRates.choose_163_three]
    have h := SwitchRates.rate_le_of (m := 4) (K := 577) (Cn := 708561) (B := 50720) hN hq0 hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h ⊢
    exact h

open scoped Classical in
/-- The rate of the preparation exRec with switch locations, with `5` ancillas. -/
theorem rate_prepS_five (x : Bool) {N : ℕ} (hN : 3 ≤ N) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / 50720) :
    ((((range 220 ×ˢ range 220).filter fun y =>
      y.1 < y.2 ∧ (prepSSpec x).IsMalignant {y.1, y.2}).card : ℝ) * q ^ 2 +
      (Nat.choose 220 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ 5 + 5 * (50 * q) ^ N ≤
      50720 * q ^ 2 := by
  cases x
  · rw [card_prepS0, SwitchRates.choose_220_three]
    have h := SwitchRates.rate_le_of (m := 5) (K := 4152) (Cn := 1750540) (B := 50720) hN hq0 hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h ⊢
    exact h
  · rw [card_prepSP, SwitchRates.choose_220_three]
    have h := SwitchRates.rate_le_of (m := 5) (K := 3648) (Cn := 1750540) (B := 50720) hN hq0 hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h ⊢
    exact h

open scoped Classical in
/-- **The rates of the exRecs of `FT(C)` with the ancillas counted on the wiring of `C`** are at
most `50 720 q²` for `N ≥ 3` and `q ≤ 1 / 50720`. -/
theorem rate_mInst_le {Q : Type} (b : Bool) (op : CSSTower.Op Q) {N : ℕ} (hN : 3 ≤ N) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 50720) :
    ((((range (exSpec b op).n ×ˢ range (exSpec b op).n).filter fun x =>
      x.1 < x.2 ∧ (exSpec b op).IsMalignant {x.1, x.2}).card : ℝ) * q ^ 2 +
      (Nat.choose (exSpec b op).n 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ mInst op +
      mInst op * (50 * q) ^ N ≤ 50720 * q ^ 2 := by
  cases op with
  | prep _ =>
    have h := rate_prepS_five b hN hq0 hq
    simp only [exSpec, n_prepSSpec, mInst, Nat.cast_ofNat]
    linarith
  | cnot a c hac => exact SwitchRates.rate_exSpec_le b (.cnot a c hac) hN hq0 hq
  | meas _ =>
    have h := rate_measS_four b hN hq0 hq
    simp only [exSpec, n_measSSpec, mInst, Nat.cast_ofNat]
    linarith
  | wait q' => exact SwitchRates.rate_exSpec_le b (.wait q') hN hq0 hq

/-! ### The attempts -/

variable {Out : Type} {C : CSSTower.Circuit Out}

/-- The local location of a site with attempts. -/
def locIdx {N : ℕ} : PSWiring.SN (Lnk C.prog) ecAnc (gadAnc C.prog) N → ℕ
  | Sum.inl (_, a) => a.val.1.val
  | Sum.inr ⟨_, a⟩ => a.val.1.val

/-- **Two sites of the same attempt of an ancilla are equal** when their local locations are. -/
theorem eq_of_attOf {N : ℕ} {p : Σ _ : AInst C.prog, ℕ}
    {s s' : PSWiring.SN (Lnk C.prog) ecAnc (gadAnc C.prog) N}
    (hs : PSWiring.attOf ecAnc (gadAnc C.prog) s = some p)
    (hs' : PSWiring.attOf ecAnc (gadAnc C.prog) s' = some p) (h : locIdx s = locIdx s') :
    s = s' := by
  rcases s with ⟨k, ⟨⟨e1, a1⟩, h1⟩⟩ | ⟨j, ⟨⟨g1, a1⟩, h1⟩⟩ <;>
    rcases s' with ⟨k', ⟨⟨e2, a2⟩, h2⟩⟩ | ⟨j', ⟨⟨g2, a2⟩, h2⟩⟩ <;>
    simp only [PSWiring.attOf, Option.map_eq_some_iff] at hs hs' <;>
    obtain ⟨b1, -, rfl⟩ := hs <;> obtain ⟨b2, -, he⟩ := hs' <;>
    simp only [Sigma.mk.inj_iff, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, heq_eq_eq,
      reduceCtorEq, false_and] at he
  · obtain ⟨⟨rfl, -⟩, ha⟩ := he
    have he' : e1 = e2 := Fin.ext h
    have ha' : a1 = a2 := Fin.ext ha.symm
    subst he' ha'
    rfl
  · obtain ⟨⟨rfl, -⟩, ha⟩ := he
    have hg : g1 = g2 := Fin.ext h
    have ha' : a1 = a2 := Fin.ext ha.symm
    subst hg ha'
    rfl

/-- **Every attempt of an ancilla of `FT(C)` has at most `50` locations**: an ancilla of an EC
gadget has `50` of its `156` locations, the ancilla of a preparation `50` of its `64`. -/
theorem card_att_le (N : ℕ) (p : Σ _ : AInst C.prog, ℕ) :
    #(PSWiring.att ecAnc (gadAnc C.prog) N p) ≤ 50 := by
  have hinj : Set.InjOn (locIdx (C := C))
      (↑(PSWiring.att ecAnc (gadAnc C.prog) N p) :
        Set (PSWiring.SN (Lnk C.prog) ecAnc (gadAnc C.prog) N)) :=
    fun s hs s' hs' h => eq_of_attOf ((PSWiring.mem_att ecAnc (gadAnc C.prog)).mp (mem_coe.mp hs))
      ((PSWiring.mem_att ecAnc (gadAnc C.prog)).mp (mem_coe.mp hs')) h
  obtain ⟨x, i⟩ := p
  rcases x with ⟨k, b⟩ | ⟨j, u⟩
  · refine (card_le_card_of_injOn locIdx (t := (range 156).filter fun e => ecAncN e = some b)
      (fun s hs => ?_) hinj).trans (by cases b <;> decide)
    have hs' := (PSWiring.mem_att ecAnc (gadAnc C.prog)).mp (mem_coe.mp hs)
    rcases s with ⟨k', ⟨⟨e, a⟩, h⟩⟩ | ⟨j', ⟨⟨g, a⟩, h⟩⟩ <;>
      simp only [PSWiring.attOf, Option.map_eq_some_iff] at hs'
    · obtain ⟨b', hb', he⟩ := hs'
      simp only [Sigma.mk.inj_iff, Sum.inl.injEq, Prod.mk.injEq, heq_eq_eq] at he
      obtain ⟨⟨-, rfl⟩, -⟩ := he
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr e.isLt, hb'⟩)
    · obtain ⟨b', -, he⟩ := hs'
      simp at he
  · refine (card_le_card_of_injOn locIdx (t := range 50) (fun s hs => ?_) hinj).trans
      (card_range 50).le
    have hs' := (PSWiring.mem_att ecAnc (gadAnc C.prog)).mp (mem_coe.mp hs)
    rcases s with ⟨k', ⟨⟨e, a⟩, h⟩⟩ | ⟨j', ⟨⟨g, a⟩, h⟩⟩ <;>
      simp only [PSWiring.attOf, Option.map_eq_some_iff] at hs'
    · obtain ⟨b', -, he⟩ := hs'
      simp at he
    · obtain ⟨u', hu', -⟩ := hs'
      have hg : g.val < 50 := by
        unfold gadAnc at hu'
        split_ifs at hu' with hc
        exact hc.2
      exact mem_coe.mpr (mem_range.mpr hg)

/-! ### The ancillas of an exRec -/

section Inst

variable {j : C.L} {op : CSSTower.Op C.Q} (hj : (j, op) ∈ C.prog)
include hj

/-- The links into `j` act on qubits of `j`. -/
theorem mem_supp_of_cons {k : C.Link} (hk : k.cons = j) : k.val.2 ∈ op.supp := by
  obtain ⟨i, hi, hji⟩ := List.mem_iff_getElem.mp hj
  have h := BitTower.mem_outs_of_nextUse C.nodup_skel k.nextUse_eq
  have ho := outs_getElem C.nodup hi
  rw [hji] at ho
  rw [hk, ho] at h
  exact h

/-- The links out of `j` act on qubits of `j`. -/
theorem mem_supp_of_prod {k : C.Link} (hk : k.val.1 = j) : k.val.2 ∈ op.supp := by
  obtain ⟨i, hi, hji⟩ := List.mem_iff_getElem.mp hj
  have h := k.property.1
  have ho := outs_getElem C.nodup hi
  rw [hji] at ho
  rw [hk, ho] at h
  exact h

/-- **The links into or out of `j`** are at most twice as many as its qubits. -/
theorem card_links_le :
    #(univ.filter fun k : C.Link => k.cons = j ∨ k.val.1 = j) ≤ 2 * op.supp.length := by
  rw [filter_or]
  refine (card_union_le _ _).trans ?_
  have h1 : #(univ.filter fun k : C.Link => k.cons = j) ≤ op.supp.length := by
    refine (card_le_card_of_injOn (fun k : C.Link => k.val.2) (t := op.supp.toFinset)
      (fun k hk => ?_) (fun k hk k' hk' h => ?_)).trans (List.toFinset_card_le _)
    · exact mem_coe.mpr (List.mem_toFinset.mpr
        (mem_supp_of_cons hj (mem_filter.mp (mem_coe.mp hk)).2))
    · exact BitTower.link_eq_of_cons_eq C.nodup_skel h
        ((mem_filter.mp (mem_coe.mp hk)).2.trans (mem_filter.mp (mem_coe.mp hk')).2.symm)
  have h2 : #(univ.filter fun k : C.Link => k.val.1 = j) ≤ op.supp.length := by
    refine (card_le_card_of_injOn (fun k : C.Link => k.val.2) (t := op.supp.toFinset)
      (fun k hk => ?_) (fun k hk k' hk' h => ?_)).trans (List.toFinset_card_le _)
    · exact mem_coe.mpr (List.mem_toFinset.mpr
        (mem_supp_of_prod hj (mem_filter.mp (mem_coe.mp hk)).2))
    · exact lnk_eq_of_fst_eq
        ((mem_filter.mp (mem_coe.mp hk)).2.trans (mem_filter.mp (mem_coe.mp hk')).2.symm) h
  omega

/-- **The ancillas of the exRec of `j` on the wiring of `C`** are at most `mInst op`. -/
theorem card_instFull_le : #(PSWiring.instFull C.wiring j : Finset (AInst C.prog)) ≤ mInst op := by
  have hsub : (PSWiring.instFull C.wiring j : Finset (AInst C.prog)) ⊆
      ((univ.filter fun k : C.Link => k.cons = j ∨ k.val.1 = j) ×ˢ (univ : Finset Bool)).image
        Sum.inl ∪ (univ : Finset (PrepAt C.prog j)).image fun u => Sum.inr ⟨j, u⟩ := by
    intro x hx
    rw [PSWiring.mem_instFull] at hx
    rcases x with ⟨k, b⟩ | ⟨j', u⟩
    · refine mem_union_left _ (mem_image.mpr ⟨(k, b), mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_univ _, ?_⟩, mem_univ _⟩, rfl⟩)
      simp only [PSWiring.instIn, Bool.not_false, Bool.and_true, Bool.or_eq_true] at hx
      rcases hx with h | h
      · exact Or.inl (of_decide_eq_true h)
      · exact Or.inr (of_decide_eq_true h)
    · have hj' : j' = j := by simpa [PSWiring.instIn] using hx
      subst hj'
      exact mem_union_right _ (mem_image.mpr ⟨u, mem_univ _, rfl⟩)
  have hP : Fintype.card (PrepAt C.prog j) ≤ if op.isPrep then 1 else 0 := by
    have hl := lookup_eq_of_mem C.nodup hj
    cases op with
    | prep q => exact (Fintype.card_subtype_le _).trans (by simp [CSSTower.Op.isPrep])
    | _ =>
      refine le_of_eq (Fintype.card_eq_zero_iff.mpr ⟨fun u => ?_⟩)
      have h := u.property
      simp [isPrepAt, hl] at h
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine (add_le_add card_image_le card_image_le).trans ?_
  rw [card_product, card_univ, card_univ, Fintype.card_bool]
  have hl := card_links_le hj
  cases op <;> simp only [mInst, CSSTower.Op.supp, CSSTower.Op.isPrep, List.length_cons,
    List.length_nil, Bool.false_eq_true, ↓reduceIte] at hl hP ⊢ <;> omega

end Inst

/-! ### The enumerators -/

variable (hMD : C.IsMeasDestructive) (W : C.L → Bool)
  (hPI : ∀ j, W j = false → C.PrepInitAt j) (hMF : ∀ j, W j = false → C.MeasFinalAt j)
  (hW : ∀ j, W j = true → C.isMeasAt j = false ∧ ∀ k : C.Link, k.val.1 ≠ j)

/-- **The enumerator of every location of `C`** in the level reduction of the simulation `FT(C)`
with `M + 1 ≥ 3` attempts per ancilla is at most `50 720 q²` for `q ≤ 1 / 50720` (Gottesman,
eq. (14.33)), with idle locations `W`: an idle location has no malignant set, and only the term of
its ancillas that fail every attempt. -/
theorem enumerator_psftOn_le {M : ℕ} (hM : 2 ≤ M) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 50720)
    (j : C.L) :
    ((psftOn hMD W hPI hMF hW).levelReduction (M + 1)).enumerator j q ≤ 50720 * q ^ 2 := by
  classical
  obtain ⟨op, hx⟩ : ∃ op, (j, op) ∈ C.prog := by
    obtain ⟨⟨j', op⟩, hx, e⟩ := List.mem_map.mp (C.complete j)
    simp only at e
    subst e
    exact ⟨op, hx⟩
  have h1 := PSWiring.sum_liftFam_le ecAnc (gadAnc C.prog) C.wiring (malOn W hPI hMF) j hq0
    (N := M + 1) (fun p => card_att_le (M + 1) p)
  change ∑ S ∈ PSWiring.liftFam (N := M + 1) ecAnc (gadAnc C.prog) C.wiring (malOn W hPI hMF) j,
    q ^ #S ≤ _
  refine h1.trans ?_
  have hm := card_instFull_le hx
  have hR := rate_mInst_le (C.basis j) op (N := M + 1) (by omega) hq0 hq
  have hQ : 0 ≤ ((50 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq0
  have hCq : ((50 : ℕ) : ℝ) * q < 1 := by push_cast; linarith
  have hpos : 0 < 1 - ((50 : ℕ) : ℝ) * q := by linarith
  have hge1 : 1 ≤ 1 / (1 - ((50 : ℕ) : ℝ) * q) := by
    rw [le_div_iff₀ hpos]
    linarith
  have hB : (#(PSWiring.instFull C.wiring j : Finset (AInst C.prog)) : ℝ) *
      (((50 : ℕ) : ℝ) * q) ^ (M + 1) ≤ mInst op * (50 * q) ^ (M + 1) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (pow_nonneg (by linarith) _)
  cases hWj : W j
  swap
  · simp only [malOn, hWj, ↓reduceDIte, sum_empty, zero_mul, zero_add]
    refine hB.trans (le_trans ?_ hR)
    refine le_add_of_nonneg_left (div_nonneg (by positivity) (pow_nonneg ?_ _))
    linarith
  have hPIj := hPI j hWj
  have hMFj := hMF j hWj
  rw [malOn_of_eq_false W hPI hMF hWj, mal_eq hPIj hMFj hx]
  have hP := sum_malOf_le hPIj hMFj hx hq0
  have hprod : ∏ _x ∈ (PSWiring.instFull C.wiring j : Finset (AInst C.prog)),
      ∑ i ∈ range (M + 1), (((50 : ℕ) : ℝ) * q) ^ i ≤
        (1 / (1 - ((50 : ℕ) : ℝ) * q)) ^ mInst op := by
    refine (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => pow_nonneg hQ _)
      fun _ _ => PostSelect.geom_sum_le_inv hQ hCq (M + 1)).trans ?_
    rw [prod_const]
    exact pow_le_pow_right₀ hge1 hm
  have hS0 : 0 ≤ ∑ M ∈ malOf hPIj hMFj hx, q ^ #M := sum_nonneg fun _ _ => pow_nonneg hq0 _
  have hA : (∑ M ∈ malOf hPIj hMFj hx, q ^ #M) * ∏ _x ∈ (PSWiring.instFull C.wiring j :
      Finset (AInst C.prog)), ∑ i ∈ range (M + 1), (((50 : ℕ) : ℝ) * q) ^ i ≤
      ((#((range (exSpec (C.basis j) op).n ×ˢ range (exSpec (C.basis j) op).n).filter fun x =>
        x.1 < x.2 ∧ (exSpec (C.basis j) op).IsMalignant {x.1, x.2}) : ℝ) * q ^ 2 +
        ((exSpec (C.basis j) op).n.choose 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ mInst op := by
    calc _ ≤ (∑ M ∈ malOf hPIj hMFj hx, q ^ #M) * (1 / (1 - ((50 : ℕ) : ℝ) * q)) ^ mInst op :=
          mul_le_mul_of_nonneg_left hprod hS0
      _ ≤ _ * (1 / (1 - ((50 : ℕ) : ℝ) * q)) ^ mInst op :=
          mul_le_mul_of_nonneg_right hP (pow_nonneg (by positivity) _)
      _ = _ := by
          push_cast
          rw [one_div_pow, ← div_eq_mul_one_div]
  calc _ ≤ _ + _ := add_le_add hA hB
    _ ≤ 50720 * q ^ 2 := hR

/-- **The enumerator of every location of `C`** in the level reduction of the simulation `FT(C)`
with `M + 1 ≥ 3` attempts per ancilla is at most `50 720 q²` for `q ≤ 1 / 50720` (Gottesman,
eq. (14.33)). -/
theorem enumerator_psft_le (hPI : C.IsPrepInit) (hMF : C.IsMeasFinal) {M : ℕ} (hM : 2 ≤ M)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 50720) (j : C.L) :
    ((psft hMD hPI hMF).levelReduction (M + 1)).enumerator j q ≤ 50720 * q ^ 2 :=
  enumerator_psftOn_le hMD _ _ _ _ hM hq0 hq j

end Compile

end AGP

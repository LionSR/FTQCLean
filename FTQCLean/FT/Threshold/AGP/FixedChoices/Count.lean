/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.FixedChoices.Mal

/-!
# The counts of the simulation of a circuit with selected attempts

The level reduction of the simulation of a circuit with selected attempts `D` of the shape of the
tower, on the wiring of its switches (`CSSTower.SelectCircuit.wiringS`) with the malignant sets
`AGP.Compile.malU`, has at every location `j` of `D` the enumerator
`(∑ q^|M|) ∏ (∑_{i < N} (50 q)^i) + m (50 q)^N` over the malignant sets `M` of `j` and its `m`
ancillas (Gottesman, eq. (14.33)). This file bounds it by `38 925 q²` for `q ≤ 1 / 38925` and
`N ≥ 3` attempts per ancilla (`AGP.Compile.enumerator_malU_le`):

* a placeholder has no malignant set and at most `2` ancillas, those of the EC gadget of the link
  into it;
* a location into which no attempt is routed has the malignant sets and the ancillas of its exRec
  in `FT(C)` (`AGP.Compile.mInst`);
* a switch fed by a choice with `3` attempts has the malignant sets of the rest exRec for each of
  the `3` attempts (`11 219` pairs and `C(291, 3)` triples each), and at most `10` ancillas: two in
  the EC gadget of each of the `4` links into it in the wiring of the switches (the slot and the
  three attempts) and of the link out of it.

A switch is a rest of `D`, in AGP's gadgets the rest of a verified ancilla after its verification.
Its rate stays below the bound set by the aligned `CNOT` exRec (`AGP.SwitchRates.rate_exSpec_le`),
so the choice among the attempts does not lower the threshold.

## Main definitions

* `AGP.Compile.specRate`: the malignant pairs and triples of a certificate at rate `q`.

## Main statements

* `AGP.Compile.card_instFull_wiringS_le`: the ancillas of an exRec on the wiring of the switches.
* `AGP.Compile.enumerator_malU_le`: the enumerator of every location of `D` is at most
  `38 925 q²`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 14.5.2 (eq. (14.33)), Theorem 14.6; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §8.3.
-/

open Finset

namespace AGP

namespace Compile

open CSSTower OneBlock

/-! ### Rates -/

open scoped Classical in
/-- **The malignant pairs and triples of the certificate `S` at rate `q`**: the number of its
malignant pairs times `q²` plus the number of its sets of three locations times `q³`. -/
noncomputable def specRate (S : Spec) (q : ℝ) : ℝ :=
  (#((range S.n ×ˢ range S.n).filter fun x => x.1 < x.2 ∧ S.IsMalignant {x.1, x.2}) : ℝ) *
    q ^ 2 + (S.n.choose 3 : ℝ) * q ^ 3

theorem specRate_nonneg (S : Spec) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ specRate S q := by
  unfold specRate
  positivity

/-- **The rate of a switch with `3` attempts** in the simulation of a circuit with selected
attempts: three rest exRecs and `10` ancillas. -/
theorem rate_switchAtt_le {N : ℕ} (hN : 3 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 38925) :
    3 * specRate restSpec q / (1 - 50 * q) ^ 10 + ((10 : ℕ) : ℝ) * (50 * q) ^ N ≤
      38925 * q ^ 2 := by
  unfold specRate
  rw [n_restSpec, card_rest, choose_291_three]
  have h := SwitchRates.rate_le_of (m := 10) (K := 33657) (Cn := 12194355) (B := 38925) hN hq0
    hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : 3 * (((11219 : ℕ) : ℝ) * q ^ 2 + ((4064785 : ℕ) : ℝ) * q ^ 3) =
      33657 * q ^ 2 + 12194355 * q ^ 3 := by
    push_cast
    ring
  rw [e]
  exact h

/-- **The rate of a placeholder**: no malignant set and `2` ancillas. -/
theorem rate_idle_le {N : ℕ} (hN : 3 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 38925) :
    0 / (1 - 50 * q) ^ 2 + ((2 : ℕ) : ℝ) * (50 * q) ^ N ≤ 38925 * q ^ 2 := by
  have h1 : (50 * q) ^ N ≤ (50 * q) ^ 3 :=
    pow_le_pow_of_le_one (by positivity) (by linarith) hN
  have h2 : (50 * q) ^ 3 ≤ 4 * q ^ 2 := by
    have : q ^ 2 * (125000 * q) ≤ q ^ 2 * 4 :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg q)
    nlinarith
  rw [zero_div, zero_add]
  push_cast
  nlinarith [sq_nonneg q]

/-- **The enumerator of a location from its malignant sets and its ancillas**: with malignant
sets of weight at most `R` and at most `m` ancillas of `N` attempts, each of at most `50`
locations. -/
theorem enumerator_le_of {α : Type*} (A : Finset α) {S R q : ℝ} {m N : ℕ} (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / 38925) (hS0 : 0 ≤ S) (hSR : S ≤ R) (hm : #A ≤ m) :
    S * ∏ _x ∈ A, ∑ i ∈ range N, (((50 : ℕ) : ℝ) * q) ^ i + #A * (((50 : ℕ) : ℝ) * q) ^ N ≤
      R / (1 - 50 * q) ^ m + (m : ℝ) * (50 * q) ^ N := by
  have hQ : 0 ≤ ((50 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq0
  have hCq : ((50 : ℕ) : ℝ) * q < 1 := by push_cast; linarith
  have hpos : 0 < 1 - ((50 : ℕ) : ℝ) * q := by linarith
  have hge1 : 1 ≤ 1 / (1 - ((50 : ℕ) : ℝ) * q) := by
    rw [le_div_iff₀ hpos]
    linarith
  have hprod : ∏ _x ∈ A, ∑ i ∈ range N, (((50 : ℕ) : ℝ) * q) ^ i ≤
      (1 / (1 - ((50 : ℕ) : ℝ) * q)) ^ m := by
    refine (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => pow_nonneg hQ _)
      fun _ _ => by
        simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hQ hCq).trans ?_
    rw [prod_const]
    simpa only [Nat.cast_ofNat, one_div] using pow_le_pow_right₀ hge1 hm
  have hA : S * ∏ _x ∈ A, ∑ i ∈ range N, (((50 : ℕ) : ℝ) * q) ^ i ≤ R / (1 - 50 * q) ^ m := by
    calc _ ≤ S * (1 / (1 - ((50 : ℕ) : ℝ) * q)) ^ m := mul_le_mul_of_nonneg_left hprod hS0
      _ ≤ R * (1 / (1 - ((50 : ℕ) : ℝ) * q)) ^ m :=
          mul_le_mul_of_nonneg_right hSR (pow_nonneg (by positivity) _)
      _ = _ := by
          push_cast
          rw [one_div_pow, ← div_eq_mul_one_div]
  have hB : (#A : ℝ) * (((50 : ℕ) : ℝ) * q) ^ N ≤ m * (50 * q) ^ N := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (pow_nonneg (by linarith) _)
  exact add_le_add hA hB

/-! ### The ancillas of an exRec on the wiring of the switches -/

section Inst

variable {Out : Type} {D : SelectCircuit Out}

/-- **The links into a location that is not a placeholder** in the wiring of the switches are at
most its qubits in the skeleton of the switches. -/
theorem card_consS_le (hS : D.IsSwitched) {j : D.L} (hj : D.isPlaceholder j = false)
    {op : CSSTower.Op D.Q} (hx : (j, op) ∈ D.prog) :
    #(univ.filter fun k : D.Link => D.consS k = j) ≤ (D.suppS (j, op)).toFinset.card := by
  refine card_le_card_of_injOn (fun k : D.Link => k.val.2) (fun k hk => ?_)
    (fun k hk k' hk' h => ?_)
  · exact mem_coe.mpr (List.mem_toFinset.mpr
      (SelectCircuit.mem_suppS_of_consS hj (mem_filter.mp (mem_coe.mp hk)).2 hx))
  · exact SelectCircuit.link_eq_of_consS hS hj h (mem_filter.mp (mem_coe.mp hk)).2
      (mem_filter.mp (mem_coe.mp hk')).2

/-- **A placeholder is entered by at most one link** in the wiring of the switches: it acts on no
qubit in the skeleton of the switches, so only the link into it in `D` may enter it. -/
theorem card_consS_le_of_isPlaceholder (hS : D.IsSwitched) {j : D.L}
    (hj : D.isPlaceholder j = true) : #(univ.filter fun k : D.Link => D.consS k = j) ≤ 1 := by
  obtain ⟨a, ha, -⟩ := SelectCircuit.exists_wait_of_isPlaceholder hS hj
  have key : ∀ k : D.Link, D.consS k = j → k.cons = j ∧ k.val.2 = a := by
    intro k hk
    unfold SelectCircuit.consS at hk
    cases h : BitTower.nextUse D.skelS k.val.1 k.val.2 with
    | some j' =>
      rw [h, Option.getD_some] at hk
      subst hk
      have h1 := BitTower.mem_outs_of_nextUse D.nodup_skelS h
      rw [SelectCircuit.outs_skelS (x := (j', Op.wait a)) ha] at h1
      simp only [SelectCircuit.suppS, hj, ↓reduceIte, List.not_mem_nil] at h1
    | none =>
      rw [h, Option.getD_none] at hk
      refine ⟨hk, ?_⟩
      have h1 := BitTower.mem_outs_of_nextUse D.toCircuit.nodup_skel k.nextUse_eq
      rw [hk, BitTower.outs_eq_of_mem D.toCircuit.nodup_skel
        (Circuit.mem_skel (C := D.toCircuit) ha), Op.supp_toBit] at h1
      exact List.mem_singleton.mp h1
  refine card_le_one.mpr fun k hk k' hk' => ?_
  obtain ⟨h1, h2⟩ := key k (mem_filter.mp hk).2
  obtain ⟨h1', h2'⟩ := key k' (mem_filter.mp hk').2
  exact BitTower.link_eq_of_cons_eq D.toCircuit.nodup_skel (h2.trans h2'.symm)
    (h1.trans h1'.symm)

/-- The links out of a location are at most its qubits. -/
theorem card_prod_le {j : D.L} {op : CSSTower.Op D.Q} (hx : (j, op) ∈ D.prog) :
    #(univ.filter fun k : D.Link => k.val.1 = j) ≤ op.supp.length := by
  refine (card_le_card_of_injOn (fun k : D.Link => k.val.2) (t := op.supp.toFinset)
    (fun k hk => ?_) (fun k hk k' hk' h => ?_)).trans (List.toFinset_card_le _)
  · exact mem_coe.mpr (List.mem_toFinset.mpr
      (mem_supp_of_prod (C := D.toCircuit) hx (mem_filter.mp (mem_coe.mp hk)).2))
  · exact lnk_eq_of_fst_eq (C := D.toCircuit)
      ((mem_filter.mp (mem_coe.mp hk)).2.trans (mem_filter.mp (mem_coe.mp hk')).2.symm) h

/-- **The ancillas of the exRec of `j` on the wiring of the switches**: two in the EC gadget of
every link into or out of `j`, and the ancilla of a preparation. -/
theorem card_instFull_wiringS_le {j : D.L} {op : CSSTower.Op D.Q} (hx : (j, op) ∈ D.prog) :
    #(PSWiring.instFull D.wiringS j : Finset (AInst D.prog)) ≤
      2 * (#(univ.filter fun k : D.Link => D.consS k = j) +
        #(univ.filter fun k : D.Link => k.val.1 = j)) + (if op.isPrep then 1 else 0) := by
  classical
  have hsub : (PSWiring.instFull D.wiringS j : Finset (AInst D.prog)) ⊆
      (((univ.filter fun k : D.Link => D.consS k = j) ∪
        (univ.filter fun k : D.Link => k.val.1 = j)) ×ˢ (univ : Finset Bool)).image Sum.inl ∪
        (univ : Finset (PrepAt D.prog j)).image fun u => Sum.inr ⟨j, u⟩ := by
    intro x hx'
    rw [PSWiring.mem_instFull] at hx'
    rcases x with ⟨k, b⟩ | ⟨j', u⟩
    · refine mem_union_left _ (mem_image.mpr ⟨(k, b), mem_product.mpr ⟨?_, mem_univ _⟩, rfl⟩)
      simp only [PSWiring.instIn, SelectCircuit.wiringS_cons, SelectCircuit.wiringS_prod,
        Bool.not_false, Bool.and_true, Bool.or_eq_true] at hx'
      rcases hx' with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, of_decide_eq_true h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, of_decide_eq_true h⟩)
    · have hj' : j' = j := by
        simpa only [PSWiring.instIn, decide_eq_true_eq] using hx'
      subst hj'
      exact mem_union_right _ (mem_image.mpr ⟨u, mem_univ _, rfl⟩)
  have hP : Fintype.card (PrepAt D.prog j) ≤ if op.isPrep then 1 else 0 := by
    have hl := lookup_eq_of_mem D.toCircuit.nodup hx
    cases op with
    | prep q => exact (Fintype.card_subtype_le _).trans (by simp [CSSTower.Op.isPrep])
    | _ =>
      refine le_of_eq (Fintype.card_eq_zero_iff.mpr ⟨fun u => ?_⟩)
      have h := u.property
      simp [isPrepAt, hl] at h
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine (add_le_add card_image_le card_image_le).trans ?_
  rw [card_product, card_univ, card_univ, Fintype.card_bool]
  have hu := card_union_le (univ.filter fun k : D.Link => D.consS k = j)
    (univ.filter fun k : D.Link => k.val.1 = j)
  split_ifs at hP ⊢ <;> omega

end Inst

/-! ### The enumerators -/

section Count

variable {Out : Type} {D : SelectCircuit Out} (hS : D.IsSwitched) (hG : D.ChoiceGap)
  (hU : D.AttemptsUsed) (hPO : D.PrepInitOrSlot) (hMP : D.MeasFinalOrPlaceholder)
  (hML : D.MeasLast)

/-- **The weight of the malignant sets at fixed choices** of a location that is not a
placeholder is at most the rate of the certificate of its exRec. -/
theorem sum_pullFam_le (c : Choice D.Q D.L) {j : D.L} (hj : D.isPlaceholder j = false)
    {op : CSSTower.Op D.Q} (hx : (j, op) ∈ D.prog) {q : ℝ} (hq : 0 ≤ q) :
    ∑ M ∈ pullFam c hS hG hU hPO hMP hML j, q ^ #M ≤ specRate (exSpec (D.basis j) op) q := by
  classical
  rw [pullFam, psftFix_mal_eq c hS hG hU hPO hMP hML hj hx]
  refine (sum_image_le_of_nonneg fun _ _ => pow_nonneg hq _).trans ?_
  simp only [card_map]
  exact (sum_malOf_le _ _ (mem_fix_prog c hx) hq).trans_eq
    (congrArg (fun S => specRate S q) (exSpec_map _ _ _ op))

/-- **The enumerator of every location of `D`** in the level reduction of its simulation with
`M + 1 ≥ 3` attempts per ancilla, on the wiring of its switches with the malignant sets
`AGP.Compile.malU`, is at most `38 925 q²` for `q ≤ 1 / 38925` (Gottesman, eq. (14.33)), when
every choice of `D` has `3` attempts. -/
theorem enumerator_malU_le (hCN : D.ChoicesN 2) {M : ℕ} (hM : 2 ≤ M) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / 38925) (j : D.L) :
    ∑ U ∈ PSWiring.liftFam (N := M + 1) ecAnc (gadAnc D.prog) D.wiringS
      (malU hS hG hU hPO hMP hML) j, q ^ #U ≤ 38925 * q ^ 2 := by
  classical
  obtain ⟨op, hx⟩ : ∃ op, (j, op) ∈ D.prog := by
    obtain ⟨⟨j', op⟩, hx, e⟩ := List.mem_map.mp (D.complete j)
    simp only at e
    subst e
    exact ⟨op, hx⟩
  refine (PSWiring.sum_liftFam_le ecAnc (gadAnc D.prog) D.wiringS (malU hS hG hU hPO hMP hML) j
    hq0 (N := M + 1) (fun p => card_att_le (C := D.toCircuit) (M + 1) p)).trans ?_
  have hS0 : 0 ≤ ∑ M ∈ malU hS hG hU hPO hMP hML j, q ^ #M :=
    sum_nonneg fun _ _ => pow_nonneg hq0 _
  have hI := card_instFull_wiringS_le hx
  have hO := card_prod_le hx
  let c₀ : Choice D.Q D.L := fun _ => 0
  cases hj : D.isPlaceholder j
  · by_cases hf : ∃ x ∈ D.prog, ∃ g ∈ D.sel x.1, ∃ s ∈ g.slot,
        BitTower.nextUse (skel D.prog) x.1 s = some j
    · -- a switch: one family of malignant sets for each attempt of the choice feeding it
      obtain ⟨x, hx', g, hg, s, hs, hsj⟩ := hf
      obtain ⟨pre, rest, hsplit⟩ := List.append_of_mem hx'
      have hw : (j, Op.wait s) ∈ D.prog := by
        obtain ⟨j', h1, h2⟩ := (hS x hx' g hg).2.2.2 s hs
        rw [hsj, Option.some_inj] at h1
        rwa [h1]
      obtain rfl : op = Op.wait s := D.toCircuit.op_eq_of_mem hx hw
      have hN : g.N = 2 := hCN x hx' g hg
      have hsub : malU hS hG hU hPO hMP hML j ⊆ (univ : Finset (Fin (g.N + 1))).biUnion
          fun i => pullFam (Function.update c₀ g i) hS hG hU hPO hMP hML j := by
        intro M hM
        obtain ⟨c, hc⟩ := (mem_filter.mp hM).2
        rw [pullFam_eq_update c hS hG hU hPO hMP hML c₀ hsplit hg hs hsj] at hc
        exact mem_biUnion.mpr ⟨c g, mem_univ _, hc⟩
      have hsum : ∑ M ∈ malU hS hG hU hPO hMP hML j, q ^ #M ≤ 3 * specRate restSpec q := by
        refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq0 _).trans
          ((Finset.sum_biUnion_le_sum_of_nonneg _ _ _ fun _ => pow_nonneg hq0 _).trans ?_)
        refine (sum_le_sum fun i _ => sum_pullFam_le hS hG hU hPO hMP hML _ hj hw hq0).trans
          (le_of_eq ?_)
        rw [sum_const, card_univ, Fintype.card_fin, hN, nsmul_eq_mul]
        change ((2 + 1 : ℕ) : ℝ) * specRate restSpec q = 3 * specRate restSpec q
        norm_num
      have hC := card_consS_le hS hj hw
      have hR : (D.suppS (j, Op.wait s)).toFinset.card ≤ 4 := by
        have h1 : D.suppS (j, Op.wait s) = s :: D.routedIn j := by
          simp only [SelectCircuit.suppS, hj, Bool.false_eq_true, ↓reduceIte, Op.supp,
            List.singleton_append]
        have h2 := SelectCircuit.card_routedIn_le hS hG hsplit hg hs hsj
        rw [h1, List.toFinset_cons]
        exact (card_insert_le _ _).trans (by omega)
      have hm : #(PSWiring.instFull D.wiringS j : Finset (AInst D.prog)) ≤ 10 := by
        simp only [Op.supp, List.length_singleton, CSSTower.Op.isPrep, Bool.false_eq_true,
          ↓reduceIte] at hI hO
        omega
      exact (enumerator_le_of _ hq0 hq hS0 hsum hm).trans
        (rate_switchAtt_le (N := M + 1) (by omega) hq0 hq)
    · -- a location fed by no choice: the malignant sets of its exRec in `FT(C)`
      have hsub : malU hS hG hU hPO hMP hML j ⊆ pullFam c₀ hS hG hU hPO hMP hML j := by
        intro M hM
        obtain ⟨c, hc⟩ := (mem_filter.mp hM).2
        rwa [pullFam_eq_of_not_feed c hS hG hU hPO hMP hML c₀ hf] at hc
      have hsum : ∑ M ∈ malU hS hG hU hPO hMP hML j, q ^ #M ≤
          specRate (exSpec (D.basis j) op) q :=
        (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq0 _).trans
          (sum_pullFam_le hS hG hU hPO hMP hML c₀ hj hx hq0)
      have hC := card_consS_le hS hj hx
      have hR : (D.suppS (j, op)).toFinset.card ≤ op.supp.length := by
        have h1 : D.suppS (j, op) = op.supp := by
          simp only [SelectCircuit.suppS, hj, Bool.false_eq_true, ↓reduceIte,
            SelectCircuit.routedIn_eq_nil hf, List.append_nil]
        rw [h1]
        exact List.toFinset_card_le _
      have hm : #(PSWiring.instFull D.wiringS j : Finset (AInst D.prog)) ≤ mInst op := by
        cases op <;> simp only [mInst, Op.supp, CSSTower.Op.isPrep, List.length_cons,
          List.length_nil, Bool.false_eq_true, ↓reduceIte] at hI hO hR ⊢ <;> omega
      exact (enumerator_le_of _ hq0 hq hS0 hsum hm).trans
        (rate_mInst_le (D.basis j) op (N := M + 1) (by omega) hq0 hq)
  · -- a placeholder: no malignant set and the ancillas of the link into it
    have hempty : malU hS hG hU hPO hMP hML j = ∅ := by
      refine eq_empty_of_forall_notMem fun M hM => ?_
      obtain ⟨c, hc⟩ := (mem_filter.mp hM).2
      rw [pullFam_of_isPlaceholder c hS hG hU hPO hMP hML hj] at hc
      exact notMem_empty _ hc
    have hC := card_consS_le_of_isPlaceholder hS hj
    have hO' : #(univ.filter fun k : D.Link => k.val.1 = j) = 0 := by
      refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun k hk => ?_)
      exact SelectCircuit.prod_ne_of_isPlaceholder hS hj k (mem_filter.mp hk).2
    obtain ⟨a, ha, -⟩ := SelectCircuit.exists_wait_of_isPlaceholder hS hj
    obtain rfl : op = Op.wait a := D.toCircuit.op_eq_of_mem hx ha
    have hm : #(PSWiring.instFull D.wiringS j : Finset (AInst D.prog)) ≤ 2 := by
      simp only [CSSTower.Op.isPrep, Bool.false_eq_true, ↓reduceIte] at hI
      omega
    have hSR : ∑ M ∈ malU hS hG hU hPO hMP hML j, q ^ #M ≤ 0 := by
      rw [hempty, sum_empty]
    exact (enumerator_le_of _ hq0 hq hS0 hSR hm).trans (rate_idle_le (by omega) hq0 hq)

end Count

end Compile

end AGP

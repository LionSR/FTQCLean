/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.ExRec.Decode
import FTQCLean.FT.Threshold.AGP.ExRec.Dag
import FTQCLean.FT.Threshold.AGP.Attempts.Acc
import FTQCLean.FT.Threshold.AGP.ExRec.AlignedRates

/-!
# The truncated exRec of a location of `C` and its malignant sets

Procedure 14.1 of Gottesman cuts the exRec of a good location `j` before the trailing EC gadgets
of the links into bad locations (the links of `cut`): the faults there belong to the exRec of the
bad location. This file reduces the truncated exRec to the full one. The faults of the truncated
exRec (`AGP.Compile.cutFaults`) are the faults with those of the cut EC gadgets removed; the
decoded values of the links into `j` and of the uncut links out of `j` do not see them
(`AGP.Compile.decAp_cutFaults_in`, `AGP.Compile.decAp_cutFaults_out`), and the ancillas of the
full exRec are accepted under them when those of the truncated exRec are accepted under the faults
(`AGP.Compile.acc_cutFaults_inl`, `AGP.Compile.acc_cutFaults_inr`).

The malignant sets of the exRec of `j` (`AGP.Compile.mal`) are the images of the malignant pairs
of its certificate and of all sets of three of its locations; since no set of at most one location
is malignant (`AGP.Compile.not_isMalignant_exSpec`), faults of the truncated exRec that contain no
malignant set lie on a set of locations of the full exRec that is not malignant
(`AGP.Compile.not_isMalignant_cutFaults`). Their enumerator is the count of malignant pairs times
`q²` plus the number of triples times `q³` (`AGP.Compile.sum_malOf_le`).

## Main definitions

* `AGP.Compile.cutFaults`: the faults of the truncated exRec.
* `AGP.Compile.malOf`, `AGP.Compile.mal`: the malignant sets of the exRec of a location.

## Main statements

* `AGP.Compile.not_isMalignant_cutFaults`: no malignant set in the truncated exRec makes the
  faults of the full exRec lie on a set that is not malignant.
* `AGP.Compile.sum_malOf_le`: the enumerator of the malignant sets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Definition 14.7, Procedure 14.1, Lemma 14.5, Section 14.5.2; P. Aliferis, D. Gottesman and
J. Preskill, arXiv:quant-ph/0504218, §§5, 8.3.
-/

open Finset

namespace AGP

namespace Compile

open CSSTower OneBlock

/-- **No set of at most one location of an exRec of `FT(C)` is malignant**, by the certificates
of the exRecs. -/
theorem not_isMalignant_exSpec {Q : Type} (b : Bool) (op : CSSTower.Op Q) {S : Finset ℕ}
    (hS : S ⊆ range (exSpec b op).n) (hc : #S ≤ 1) : ¬ (exSpec b op).IsMalignant S := by
  have key : ∀ {D : Spec} {KX KZ : List ℕ} {K : ℕ}, D.Struct → D.check KX KZ K = true →
      S ⊆ range D.n → ¬ D.IsMalignant S := by
    intro D KX KZ K hs hck hS'
    obtain ⟨a, ha⟩ := card_le_one_iff_subset_singleton.mp hc
    rcases subset_singleton_iff.mp ha with rfl | rfl
    · exact Spec.not_isMalignant_empty hs hck
    · exact Spec.not_isMalignant_singleton hs hck (mem_range.mp (hS' (mem_singleton_self a)))
  cases op with
  | prep q =>
    cases b
    · exact key (struct_prep false) check_prep0 hS
    · exact key (struct_prep true) check_prepP hS
  | cnot a c h => exact key struct_cnotA check_cnotA hS
  | meas q =>
    cases b
    · exact key (struct_meas false) check_measZ hS
    · exact key (struct_meas true) check_measX hS
  | wait q => exact key struct_rest check_rest hS

variable {Out : Type} {C : CSSTower.Circuit Out}

/-! ### The faults of the truncated exRec -/

/-- **The sites of the EC gadgets of the links out of `j` that `cut` cuts.** -/
def cutSite (j : C.L) (cut : C.Link → Bool) : Site C.prog → Bool
  | Sum.inl (k, _) => decide (k.val.1 = j) && cut k
  | Sum.inr _ => false

/-- **The faults of the exRec of `j` truncated by `cut`**: the faults `ψ` without those of the EC
gadgets of the cut links out of `j`. -/
def cutFaults (j : C.L) (cut : C.Link → Bool) (ψ : Site C.prog → Fault) (s : Site C.prog) :
    Fault :=
  if cutSite j cut s = true then 0 else ψ s

theorem cutFaults_of_cutSite {j : C.L} {cut : C.Link → Bool} {ψ : Site C.prog → Fault}
    {s : Site C.prog} (h : cutSite j cut s = false) : cutFaults j cut ψ s = ψ s := by
  simp [cutFaults, h]

/-- A site of a cut EC gadget is a site of the EC gadget of a cut link out of `j`. -/
theorem exists_of_cutSite (zf : C.Link → Bool) {j : C.L} {cut : C.Link → Bool} {s : Site C.prog}
    (h : cutSite j cut s = true) : ∃ k : C.Link, k.val.1 = j ∧ cut k = true ∧
      s ∈ (ecProg C.prog C.basis zf k).map Prod.fst := by
  rcases s with ⟨k, e⟩ | ⟨l, g⟩
  · simp only [cutSite, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨k, h.1, h.2, mem_ecProg_fst C.basis zf k e⟩
  · simp [cutSite] at h

/-- The ancilla instance of a site of an EC gadget is an ancilla of that EC gadget. -/
theorem eq_inl_of_instOf {k : C.Link} {e : Fin 142} {x : AInst C.prog}
    (h : instOf C.prog (Sum.inl (k, e)) = some x) : ∃ b, x = Sum.inl (k, b) := by
  simp only [instOf, PSWiring.inst1, Option.map_eq_some_iff] at h
  obtain ⟨b, -, rfl⟩ := h
  exact ⟨b, rfl⟩

/-- A site of a gadget has no ancilla instance of an EC gadget. -/
theorem instOf_inr_ne {l : C.L} {g : Fin (gadLen (C.prog.lookup l))} {k : C.Link} {b : Bool} :
    instOf C.prog (Sum.inr ⟨l, g⟩) ≠ some (Sum.inl (k, b)) := by
  simp [instOf, PSWiring.inst1]

variable (cut : C.Link → Bool) (ψ : Site C.prog → Fault)

/-- **The ancillas of the EC gadgets of the full exRec are accepted under the faults of the
truncated exRec** when those of the truncated exRec are accepted under the faults: a cut ancilla
carries no fault any more. -/
theorem acc_cutFaults_inl {j : C.L}
    (hacc : ∀ x, PSWiring.instIn C.wiring j cut x = true →
      (accS C.prog C.basis (fun _ => true)).acc x ψ)
    {k : C.Link} (hk : k.cons = j ∨ k.val.1 = j) (h : Bool) :
    (accS C.prog C.basis (fun _ => true)).acc (Sum.inl (k, h)) (cutFaults j cut ψ) := by
  by_cases hcut : k.val.1 = j ∧ cut k = true
  · refine ((accS C.prog C.basis (fun _ => true)).acc_congr _ _ 0 fun s hs => ?_).mpr
      ((accS C.prog C.basis (fun _ => true)).acc_zero _)
    rcases s with ⟨k', e⟩ | ⟨l, g⟩
    · obtain ⟨b, hb⟩ := eq_inl_of_instOf hs
      have hkk : k' = k := (Prod.mk.inj (Sum.inl.inj hb)).1.symm
      simp [cutFaults, cutSite, hkk, hcut.1, hcut.2]
    · exact absurd hs instOf_inr_ne
  · have hc : k.val.1 = j → cut k = false := fun h1 => by
      cases h : cut k
      · rfl
      · exact absurd ⟨h1, h⟩ hcut
    refine ((accS C.prog C.basis (fun _ => true)).acc_congr _ _ _ fun s hs => ?_).mp
      (hacc _ ?_)
    · rcases s with ⟨k', e⟩ | ⟨l, g⟩
      · obtain ⟨b, hb⟩ := eq_inl_of_instOf hs
        have hkk : k' = k := (Prod.mk.inj (Sum.inl.inj hb)).1.symm
        refine (cutFaults_of_cutSite ?_).symm
        rw [hkk]
        by_cases h1 : k.val.1 = j
        · simp [cutSite, h1, hc h1]
        · simp [cutSite, h1]
      · exact absurd hs instOf_inr_ne
    · rcases hk with hk | hk
      · simp [PSWiring.instIn, hk]
      · simp [PSWiring.instIn, hk, hc hk]

/-- **The ancilla of the gadget of `j` is accepted under the faults of the truncated exRec** when
it is accepted under the faults. -/
theorem acc_cutFaults_inr {j : C.L}
    (hacc : ∀ x, PSWiring.instIn C.wiring j cut x = true →
      (accS C.prog C.basis (fun _ => true)).acc x ψ)
    (u : PrepAt C.prog j) :
    (accS C.prog C.basis (fun _ => true)).acc (Sum.inr ⟨j, u⟩) (cutFaults j cut ψ) := by
  refine ((accS C.prog C.basis (fun _ => true)).acc_congr _ _ _ fun s hs => ?_).mp
    (hacc _ (by simp [PSWiring.instIn]))
  rcases s with ⟨k', e⟩ | ⟨l, g⟩
  · obtain ⟨b, hb⟩ := eq_inl_of_instOf hs
    exact absurd hb (by simp)
  · exact (cutFaults_of_cutSite rfl).symm

variable {j : C.L} (hPI : C.PrepInitAt j) (hMF : C.MeasFinalAt j) {op : CSSTower.Op C.Q}
  (hj : (j, op) ∈ C.prog)

section Decode

variable {i : ℕ} (hi : i < C.prog.length) (hji : C.prog[i] = (j, op)) (ω : Site C.prog → Bool)
  (p : Pic)
include hi hji

/-- **The decoded value of a link into `j` does not see the cut EC gadgets.** -/
theorem decAp_cutFaults_in {e : ℕ} (he : e < nIn op) :
    decAp C (fun _ => true) (cutFaults j cut ψ) ω p (exLink hPI hMF hj e) =
      decAp C (fun _ => true) ψ ω p (exLink hPI hMF hj e) := by
  refine decAp_congr (fun _ => true) ω p _ fun s hs => cutFaults_of_cutSite ?_
  by_contra hc
  rw [Bool.not_eq_false] at hc
  obtain ⟨k, hk, -, hks⟩ := exists_of_cutSite (fun _ => true) hc
  have hlt := (lpos_exLink_in hPI hMF hj hi hji he).1
  refine notMem_ecProg_of_prefixProg (fun _ => true) hi k (by rw [hji]; exact hk.symm) ?_ hks
  rw [List.map_append]
  exact List.mem_append_left _ (mem_prefixProg_mono (fun _ => true) (by omega) hs)

/-- **The decoded value of an uncut link out of `j` does not see the cut EC gadgets.** -/
theorem decAp_cutFaults_out {k : C.Link} (hk : k.val.1 = j) (hc : cut k = false) :
    decAp C (fun _ => true) (cutFaults j cut ψ) ω p k = decAp C (fun _ => true) ψ ω p k := by
  have hij : C.prog[i].1 = j := by rw [hji]
  refine decAp_congr_of_ecProg (fun _ => true) ω hi (fun k' => decide (k'.val.1 = j) && cut k')
    (fun k' hk' => ?_) (fun s hs => ?_) p k (hij.trans hk.symm) (by simp [hc])
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hk'
    exact hij.trans hk'.1.symm
  · refine cutFaults_of_cutSite ?_
    by_contra hcs
    rw [Bool.not_eq_false] at hcs
    obtain ⟨k', hk', hc', hks⟩ := exists_of_cutSite (fun _ => true) hcs
    exact hs k' (by simp [hk', hc']) hks

end Decode

/-! ### The malignant sets -/

/-- **A site of the exRec of `j` that is not in a cut EC gadget is in the truncated exRec.** -/
theorem inExRec_exLab {a : ℕ} (ha : a < (exSpec (C.basis j) op).n)
    (hc : cutSite j cut (exLab hPI hMF hj a) = false) :
    C.wiring.inExRec j cut (exLab hPI hMF hj a) = true := by
  rw [n_exSpec, ← gadLen_lookup hj] at ha
  unfold exLab at hc ⊢
  split_ifs at hc ⊢ with h1 h2
  · simp only [DagExRec.Wiring.inExRec_ec, BitTower.wiring_cons]
    exact Or.inl (exLink_of_lt hPI hMF hj (Nat.div_lt_of_lt_mul h1)).1
  · simp
  · have ht : nIn op + (a - 142 * nIn op - gadLen (C.prog.lookup j)) / 142 <
        nIn op + nOut op := by
      have : (a - 142 * nIn op - gadLen (C.prog.lookup j)) / 142 < nOut op :=
        Nat.div_lt_of_lt_mul (by omega)
      omega
    set k := exLink hPI hMF hj (nIn op + (a - 142 * nIn op - gadLen (C.prog.lookup j)) / 142)
    have h1 : k.val.1 = j := by rw [exLink_of_le hPI hMF hj (Nat.le_add_right _ _) ht]
    have hck : cut k = false := by simpa [cutSite, DagExRec.Site.ec, h1] using hc
    simp only [DagExRec.Wiring.inExRec_ec, BitTower.wiring_prod]
    exact Or.inr ⟨h1, hck⟩

open scoped Classical in
/-- **The malignant sets of the exRec of `j`** in `FT(C)` (Definition 14.7): the images of the
malignant pairs of its certificate, and of all sets of three of its locations. -/
noncomputable def malOf : Finset (Finset (Site C.prog)) :=
  ((((range (exSpec (C.basis j) op).n ×ˢ range (exSpec (C.basis j) op).n).filter fun x =>
      x.1 < x.2 ∧ (exSpec (C.basis j) op).IsMalignant {x.1, x.2}).image fun x =>
      ({exLab hPI hMF hj x.1, exLab hPI hMF hj x.2} : Finset (Site C.prog))) ∪
    ((range (exSpec (C.basis j) op).n).powersetCard 3).image fun T => T.image (exLab hPI hMF hj))

open scoped Classical in
/-- **Faults of the truncated exRec of `j` that contain no malignant set** lie, with the cut EC
gadgets removed, on a set of locations of the full exRec that is not malignant. -/
theorem not_isMalignant_cutFaults
    (hmal : ∀ M ∈ malOf hPI hMF hj, ¬ ∀ l ∈ M, ψ l ≠ 0 ∧ C.wiring.inExRec j cut l = true) :
    ¬ (exSpec (C.basis j) op).IsMalignant ((range (exSpec (C.basis j) op).n).filter fun a =>
      cutFaults j cut ψ (exLab hPI hMF hj a) ≠ 0) := by
  set S := (range (exSpec (C.basis j) op).n).filter fun a =>
    cutFaults j cut ψ (exLab hPI hMF hj a) ≠ 0 with hSdef
  have hall : ∀ a ∈ S, ψ (exLab hPI hMF hj a) ≠ 0 ∧
      C.wiring.inExRec j cut (exLab hPI hMF hj a) = true := by
    intro a ha
    rw [hSdef, mem_filter, mem_range] at ha
    have hc : cutSite j cut (exLab hPI hMF hj a) = false := by
      by_contra h
      rw [Bool.not_eq_false] at h
      exact ha.2 (by simp [cutFaults, h])
    refine ⟨?_, inExRec_exLab cut hPI hMF hj ha.1 hc⟩
    have h2 := ha.2
    rwa [cutFaults_of_cutSite hc] at h2
  have hSn : S ⊆ range (exSpec (C.basis j) op).n := filter_subset _ _
  intro hm
  rcases Nat.lt_or_ge #S 3 with h3 | h3
  · rcases Nat.lt_or_ge #S 2 with h2 | h2
    · exact not_isMalignant_exSpec (C.basis j) op hSn (by omega) hm
    · obtain ⟨a, b, hab, hS⟩ := card_eq_two.mp (show #S = 2 by omega)
      have hma : a ∈ S := hS ▸ mem_insert_self a {b}
      have hmb : b ∈ S := hS ▸ mem_insert_of_mem (mem_singleton_self b)
      have hm' : (exSpec (C.basis j) op).IsMalignant {a, b} := hS ▸ hm
      refine hmal {exLab hPI hMF hj a, exLab hPI hMF hj b} ?_ fun l hl => ?_
      · refine mem_union_left _ (mem_image.mpr ?_)
        rcases Nat.lt_or_gt_of_ne hab with h | h
        · exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨hSn hma, hSn hmb⟩, h, hm'⟩, rfl⟩
        · refine ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨hSn hmb, hSn hma⟩, h, ?_⟩,
            pair_comm _ _⟩
          rw [pair_comm]
          exact hm'
      · rcases mem_insert.mp hl with rfl | hl
        · exact hall a hma
        · rw [mem_singleton.mp hl]
          exact hall b hmb
  · obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq h3
    refine hmal (T.image (exLab hPI hMF hj)) ?_ fun l hl => ?_
    · exact mem_union_right _ (mem_image.mpr ⟨T, mem_powersetCard.mpr ⟨hTS.trans hSn, hT⟩, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hl
      exact hall a (hTS ha)

/-- A malignant set is not empty. -/
theorem empty_notMem_malOf : ∅ ∉ malOf hPI hMF hj := by
  intro h
  rcases mem_union.mp h with h | h
  · obtain ⟨x, -, hx⟩ := mem_image.mp h
    exact (insert_nonempty _ _).ne_empty hx
  · obtain ⟨T, hT, hx⟩ := mem_image.mp h
    rw [image_eq_empty] at hx
    subst hx
    simp at hT

open scoped Classical in
/-- **The enumerator of the malignant sets of the exRec of `j`**: the number of malignant pairs of
its certificate times `q²` plus the number of triples of its locations times `q³`. -/
theorem sum_malOf_le {q : ℝ} (hq : 0 ≤ q) :
    ∑ M ∈ malOf hPI hMF hj, q ^ #M ≤
      (#((range (exSpec (C.basis j) op).n ×ˢ range (exSpec (C.basis j) op).n).filter fun x =>
        x.1 < x.2 ∧ (exSpec (C.basis j) op).IsMalignant {x.1, x.2}) : ℝ) * q ^ 2 +
        ((exSpec (C.basis j) op).n.choose 3 : ℝ) * q ^ 3 := by
  have hinj := injOn_exLab hPI hMF hj
  refine (FTQCLean.Tower.Post.sum_union_le_of_nonneg _ _ fun _ => pow_nonneg hq _).trans (add_le_add
      ?_ ?_)
  · refine (sum_image_le_of_nonneg fun _ _ => pow_nonneg hq _).trans (le_of_eq ?_)
    rw [sum_congr rfl fun x hx => ?_, sum_const, nsmul_eq_mul]
    obtain ⟨hx1, hx2⟩ := mem_product.mp (mem_filter.mp hx).1
    have hne : exLab hPI hMF hj x.1 ≠ exLab hPI hMF hj x.2 := fun h =>
      (Nat.ne_of_lt (mem_filter.mp hx).2.1) (hinj (mem_range.mp hx1) (mem_range.mp hx2) h)
    rw [card_pair hne]
  · refine (sum_image_le_of_nonneg fun _ _ => pow_nonneg hq _).trans (le_of_eq ?_)
    rw [sum_congr rfl fun T hT => ?_, sum_const, card_powersetCard, card_range, nsmul_eq_mul]
    obtain ⟨hTn, hT3⟩ := mem_powersetCard.mp hT
    rw [card_image_of_injOn (hinj.mono fun a ha => mem_range.mp (hTn ha)), hT3]

/-- Two locations of `C` with the same label are the same location. -/
theorem malOf_congr {op op' : CSSTower.Op C.Q} (hj : (j, op) ∈ C.prog)
    (hj' : (j, op') ∈ C.prog) : malOf hPI hMF hj = malOf hPI hMF hj' := by
  have h : op = op' := Option.some.inj
    ((lookup_eq_of_mem C.nodup hj).symm.trans (lookup_eq_of_mem C.nodup hj'))
  subst h
  rfl

variable (j) in
open scoped Classical in
/-- **The malignant sets of the location `j` of `C`**: those of its exRec in `FT(C)`. -/
noncomputable def mal : Finset (Finset (Site C.prog)) :=
  if h : ∃ op, (j, op) ∈ C.prog then malOf hPI hMF h.choose_spec else ∅

theorem mal_eq : mal j hPI hMF = malOf hPI hMF hj := by
  have h : ∃ op, (j, op) ∈ C.prog := ⟨op, hj⟩
  simp only [mal, h, ↓reduceDIte]
  exact malOf_congr hPI hMF _ hj

variable (j) in
/-- A malignant set of a location is not empty. -/
theorem empty_notMem_mal : ∅ ∉ mal j hPI hMF := by
  unfold mal
  split_ifs with h
  · exact empty_notMem_malOf hPI hMF h.choose_spec
  · exact notMem_empty _

end Compile

end AGP

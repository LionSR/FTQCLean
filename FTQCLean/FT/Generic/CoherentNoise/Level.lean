/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.Segment
import FTQCLean.FT.Generic.Kit.Level
import FTQCLean.FT.Generic.Kit.Cut
import FTQCLean.FT.Generic.Compiled.CompileLead

/-!
# Lemma 15.7 for a general protocol: the steps of one level

Gottesman, Section 15.8.3, Lemma 15.7. The circuit `C` is compiled with a kit of gadgets that is
fault tolerant for a code correcting `t` errors (Definition 10.5), or has some gadgets that are
only correct without faults (fragile gadgets) and a fault path that puts no fault on them unless
their location is bad. This file proves the two steps of the induction along the compiled circuit;
`Lemma157OneLevel` puts them together.

The proof follows the state gadget by gadget (`Kit.Inv`). Between two segments, the blocks whose
next location is bad carry an arbitrary operator, which is made a part of the bad location, and
the blocks whose next location is good pass the filter for the number of faults of their last EC
gadget. Within the segment of a location, the blocks whose EC gadget has not run yet pass the
filter for the number of faults up to the gadget, if the location is good.

## Main statements

* `Kit.covers_bd`: the bad locations of a fault path cover it.
* `Kit.tot_add_le`, `Kit.card_eF_le_lead`: the faults of the gadgets around a good location.
* `Kit.gad_step`: the step of the gadget of a location.
* `Kit.ec_step`: the step of an EC gadget.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7, eqs. (15.62), (15.63); Definitions 10.5, 10.6; Procedure 14.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

/-! ### Counting faults -/

theorem nFaults_map {m n' : ℕ} (F' : Finset (Fin (n' + 2))) {g : Fin m → Fin (n' + 2)}
    (hg : Function.Injective g) :
    nFaults F' ((List.finRange m).map g) = #(univ.filter fun i => g i ∈ F') := by
  rw [nFaults, ← card_map ⟨g, hg⟩]
  congr 1
  ext x
  simp only [mem_filter, List.mem_map, List.mem_finRange, true_and, mem_map, mem_univ,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hx, i, rfl⟩
    exact ⟨i, hx, rfl⟩
  · rintro ⟨i, hx, rfl⟩
    exact ⟨hx, i, rfl⟩

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A' A W Sc Rb)
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A' n B M Out)
  [DecidableEq Out] (t : ℕ) (F' : Finset (Fin (K.nc C + 2)))

/-- The faulty locations, named by the gadgets. -/
def Fc (x : K.CLoc C) : Prop := (K.locE C).symm x ∈ F'

/-- **The bad locations of the fault path** (Procedure 14.1). -/
noncomputable def Bd : Finset (Fin (n + 2)) := (K.level C).bad t F'

/-- The number of faults of the EC gadget entering `u` on the block `b`. -/
noncomputable def lead (u : Fin (n + 2)) (b : B) : ℕ := (K.level C).leadRho F' u b

noncomputable instance (x : K.CLoc C) : Decidable (Fc K C F' x) :=
  inferInstanceAs (Decidable ((K.locE C).symm x ∈ F'))

/-- The faulty locations of the gadget of `j`. -/
noncomputable def gF (j : Fin (n + 2)) : Finset (Fin (K.ng (C.prog.sh j) + 2)) :=
  univ.filter fun i => Fc K C F' (.inl ⟨j, i⟩)

/-- The faulty locations of the EC gadget of the link `k`. -/
noncomputable def eF (k : Layout.ULink C.blk) : Finset (Fin (K.ne + 2)) :=
  univ.filter fun i => Fc K C F' (.inr (k, i))

/-- The number of faults up to the gadget of `j`. -/
noncomputable def tot (j : Fin (n + 2)) : ℕ :=
  ∑ c, lead K C F' j (C.prog.pos j c) + #(gF K C F' j)

omit [DecidableEq Out] in
theorem card_gF (j : Fin (n + 2)) : nFaults F' (gadList (K.ce C) j) = #(gF K C F' j) := by
  rw [K.gadList_eq C j, nFaults_map F' (K.gadLoc_strictMono C j).injective]
  rfl

omit [DecidableEq Out] in
theorem card_eF (k : Layout.ULink C.blk) : nFaults F' (ecList (K.ce C) k) = #(eF K C F' k) := by
  rw [K.ecList_eq C k, nFaults_map F' (K.ecLoc_strictMono C k).injective]
  rfl

/-- **The faults of a good location.** -/
theorem tot_add_le {j : Fin (n + 2)} (hj : j ∉ Bd K C t F') :
    tot K C F' j + nFaults F' (keptList (K.ce C) C.layout (Bd K C t F') j) ≤ t := by
  have h := (K.level C).nFaults_exRec_le (F' := F') (t := t) hj
  have h1 : ∑ b ∈ C.layout.blk j, (K.level C).leadRho F' j b =
      ∑ c, lead K C F' j (C.prog.pos j c) := sum_map univ (C.prog.pos j) _
  have h2 : nFaults F' (gadList (K.level C).e j) = #(gF K C F' j) := K.card_gF C F' j
  rw [h1, h2] at h
  exact h

/-- **A set of locations that covers the fault path**: the extended rectangles of the other
locations, truncated at the set, have at most `t` faults. The bad locations of the fault path are
such a set. -/
def Covers (D : Finset (Fin (n + 2))) : Prop :=
  ∀ j ∉ D, tot K C F' j + nFaults F' (keptList (K.ce C) C.layout D j) ≤ t

theorem covers_bd : Covers K C t F' (Bd K C t F') := fun _ hj => tot_add_le K C t F' hj

variable {K C t F'} in
theorem tot_le {D : Finset (Fin (n + 2))} (hD : Covers K C t F' D) {j : Fin (n + 2)}
    (hj : j ∉ D) : tot K C F' j ≤ t :=
  (Nat.le_add_right _ _).trans (hD j hj)

/-- The faults of an EC gadget in front of a good location. -/
theorem card_eF_le_lead (k : Layout.ULink C.blk) :
    #(eF K C F' k) ≤ lead K C F' (C.layout.W.cons k) k.val.2 := by
  rw [← card_eF]
  exact single_le_sum (f := fun k => nFaults F' (ecList (K.level C).e k)) (fun _ _ => Nat.zero_le _)
    (mem_filter.2 ⟨mem_univ k, rfl, rfl⟩)

variable {K C t F'} in
theorem lead_le {D : Finset (Fin (n + 2))} (hD : Covers K C t F' D) {u : Fin (n + 2)}
    (hu : u ∉ D) {b : B} (hb : b ∈ C.blk u) :
    lead K C F' u b ≤ t := by
  obtain ⟨c, -, rfl⟩ := mem_map.1 hb
  refine le_trans ?_ (tot_le hD hu)
  exact (single_le_sum (f := fun c => lead K C F' u (C.prog.pos u c)) (fun _ _ => Nat.zero_le _)
    (mem_univ c)).trans (Nat.le_add_right _ _)

variable {K C t F'} in
/-- The faults of an EC gadget between two good locations. -/
theorem tot_add_card_eF_le {D : Finset (Fin (n + 2))} (hD : Covers K C t F' D)
    (k : Layout.ULink C.blk) (h1 : k.val.1 ∉ D)
    (h2 : C.layout.W.cons k ∉ D) : tot K C F' k.val.1 + #(eF K C F' k) ≤ t := by
  refine le_trans (Nat.add_le_add_left ?_ _) (hD _ h1)
  rw [← card_eF]
  refine card_le_card fun x hx => ?_
  obtain ⟨hx, hxk⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨hx, (mem_keptList _ _).2 ⟨k, (mem_ecList _).1 hxk, rfl, h2⟩⟩

/-! ### The next location of a block -/

variable {C} in
/-- The first location from the time `k` on acting on the block `b` is `u`. -/
def FU (C : ACircuit A' n B M Out) (k : ℕ) (b : B) (u : Fin (n + 2)) : Prop :=
  k ≤ u.val ∧ b ∈ C.blk u ∧ ∀ u' : Fin (n + 2), k ≤ u'.val → u' < u → b ∉ C.blk u'

omit [DecidableEq Out] in
theorem FU.unique {C : ACircuit A' n B M Out} {k : ℕ} {b : B} {u u' : Fin (n + 2)}
    (h : FU C k b u) (h' : FU C k b u') : u = u' := by
  rcases lt_trichotomy u u' with hl | he | hl
  · exact absurd h.2.1 (h'.2.2 u h.1 hl)
  · exact he
  · exact absurd h'.2.1 (h.2.2 u' h'.1 hl)

omit [DecidableEq Out] in
theorem FU.of_succ {C : ACircuit A' n B M Out} {j : Fin (n + 2)} {b : B} {u : Fin (n + 2)}
    (h : FU C (j.val + 1) b u) (hb : b ∉ C.blk j) : FU C j.val b u :=
  ⟨(Nat.le_succ _).trans h.1, h.2.1, fun u' h1 h2 => by
    rcases h1.eq_or_lt with h3 | h3
    · rwa [← Fin.ext h3]
    · exact h.2.2 u' h3 h2⟩

omit [DecidableEq Out] in
theorem FU.succ {C : ACircuit A' n B M Out} {j : Fin (n + 2)} {b : B} {u : Fin (n + 2)}
    (h : FU C j.val b u) (hb : b ∉ C.blk j) : FU C (j.val + 1) b u := by
  refine ⟨?_, h.2.1, fun u' h1 h2 => h.2.2 u' ((Nat.le_succ _).trans h1) h2⟩
  rcases h.1.eq_or_lt with h3 | h3
  · exact absurd h.2.1 (by rwa [← Fin.ext h3])
  · exact h3

omit [DecidableEq Out] in
theorem FU.hasNext {C : ACircuit A' n B M Out} {j : Fin (n + 2)} {b : B} {u : Fin (n + 2)}
    (h : FU C (j.val + 1) b u) : Layout.HasNext C.blk j.val b := ⟨u, h.1, h.2.1⟩

omit [DecidableEq Out] in
theorem fu_cons {C : ACircuit A' n B M Out} (k : Layout.ULink C.blk) :
    FU C (k.val.1.val + 1) k.val.2 (C.layout.W.cons k) := by
  obtain ⟨h1, _, h2⟩ := Layout.nextUse_spec C.blk k.val.1.val k.val.2 k.property.2
  exact ⟨h1, h2, fun u' h3 h4 =>
    Layout.notMem_of_lt_nextUse C.blk k.val.1.val k.val.2 k.property.2 h3 h4 u'.isLt⟩

/-! ### The blocks and the filters between the gadgets -/

variable (D : Finset (Fin (n + 2)))

/-- The blocks whose next location, from the time `k` on, is bad. -/
def Pk (k : ℕ) (b : B) : Prop := ∃ u, FU C k b u ∧ u ∈ D

/-- The filters passed at the time `k`: on the blocks whose next location is good, that for the
number of faults of the last EC gadget. -/
def Rk (k : ℕ) (b : B) (r : ℕ) : Prop := ∃ u, FU C k b u ∧ u ∉ D ∧ r = lead K C F' u b

variable {C} in
/-- The EC gadget of the block `b` after `j` has not run before that of the index `c`. -/
def Pend (C : ACircuit A' n B M Out) (j : Fin (n + 2)) (c : ℕ) (b : B) : Prop :=
  ∃ c' : Fin (A'.ar (C.prog.sh j)), c ≤ c'.val ∧ C.prog.pos j c' = b

/-- The blocks carrying an operator before the EC gadget of the index `c` after `j`. -/
def Pj (j : Fin (n + 2)) (c : ℕ) (b : B) : Prop := ¬ Pend C j c b ∧ Pk C D (j.val + 1) b

/-- The filters passed before the EC gadget of the index `c` after `j`. -/
def Rj (j : Fin (n + 2)) (c : ℕ) (b : B) (r : ℕ) : Prop :=
  (¬ Pend C j c b ∧ Rk K C F' D (j.val + 1) b r) ∨
    (Pend C j c b ∧ j ∉ D ∧ r = tot K C F' j)

omit [DecidableEq Out] in
theorem pend_zero_iff {C : ACircuit A' n B M Out} {j : Fin (n + 2)} {b : B} :
    Pend C j 0 b ↔ b ∈ univ.map (C.prog.pos j) := by
  simp [Pend]

omit [DecidableEq Out] in
theorem pend_succ_iff {C : ACircuit A' n B M Out} {j : Fin (n + 2)}
    {c : Fin (A'.ar (C.prog.sh j))} {b : B} :
    Pend C j (c.val + 1) b ↔ b ≠ C.prog.pos j c ∧ Pend C j c.val b := by
  constructor
  · rintro ⟨c', hc, rfl⟩
    exact ⟨fun h => absurd ((C.prog.pos j).injective h) (Fin.ne_of_gt hc),
      c', (Nat.le_succ _).trans hc, rfl⟩
  · rintro ⟨hb, c', hc, rfl⟩
    refine ⟨c', lt_of_le_of_ne hc fun h => hb ?_, rfl⟩
    rw [Fin.ext h]

omit [DecidableEq Out] in
theorem not_pend_top {C : ACircuit A' n B M Out} {j : Fin (n + 2)} {b : B} :
    ¬ Pend C j (A'.ar (C.prog.sh j)) b := fun ⟨c', hc, _⟩ => absurd c'.isLt hc.not_gt

/-! ### The steps -/

theorem ops_congr {V Mm I : Type} [Fintype V] [DecidableEq V] (D : LocData A V Mm I)
    {F G : I → Prop} (h : ∀ i, F i ↔ G i) (v : ∀ i, A.Ov (D.sh i)) (l : List I) (m : Mm) :
    D.ops F v l m = D.ops G v l m := by
  rw [show F = G from funext fun i => propext (h i)]

variable [Inhabited Lb] {K C t F' D} (hD : Covers K C t F' D) (hec : K.ECFT t)
  (hK : ∀ j p, j ∉ D → K.GadFTAt t (C.prog.sh j) p ∨
    #(gF K C F' j) = 0 ∧ K.GadFT0 t (C.prog.sh j) p)
  (v : ∀ x, A.Ov ((K.cdata C).sh x))
  {V V' : Submodule ℂ ((B → Lb') → ℂ)}

include hD hK in
/-- **The step of the gadget of `j`** (GPP and GCP). -/
theorem gad_step (j : Fin (n + 2)) (m : M × (B → Sc))
    (hV : ∀ N ∈ locSp (C.prog.sh j) (j ∈ D) (C.prog.sel j m.1) (K.dvis C v j),
      ∀ w ∈ V, lift (C.prog.pos j) N *ᵥ w ∈ V')
    {N : Matrix (B × W → Lb) (B × W → Lb) ℂ}
    (hN : N ∈ (K.cdata C).ops (Fc K C F') v (K.gadL C j) m)
    {x : (B → Lb') × (B → Rb) → ℂ}
    (hx : x ∈ Inv K.code V (Pk C D j.val) (Rk K C F' D j.val)) :
    bdec K.code N *ᵥ x ∈ Inv K.code V' (Pj C D j 0) (Rj K C F' D j 0) := by
  rw [ops_gadL] at hN
  obtain ⟨N₀, hN₀, rfl⟩ := hN
  change bdec K.code (lift _ N₀) *ᵥ x ∈ _
  rw [bdec_lift]
  have hPj : ∀ b, b ∉ univ.map (C.prog.pos j) → Pk C D j.val b → Pj C D j 0 b :=
    fun b hb ⟨u, hu, hu'⟩ => ⟨fun h => hb (pend_zero_iff.1 h), u, hu.succ hb, hu'⟩
  have hRj : ∀ b r, b ∉ univ.map (C.prog.pos j) → Rk K C F' D (j.val + 1) b r →
      Rk K C F' D j.val b r := fun b r hb ⟨u, hu, hu'⟩ => ⟨u, hu.of_succ hb, hu'⟩
  have hfu : ∀ c, FU C j.val (C.prog.pos j c) j := fun c =>
    ⟨le_rfl, mem_map_of_mem _ (mem_univ c), fun u' h1 h2 => absurd h2 (Fin.not_lt.2 h1)⟩
  by_cases hj : j ∈ D
  · have hM := mem_prodSub_single (Fo := (1 : Matrix (Fin (A'.ar (C.prog.sh j)) → Rb) _ ℂ))
      (M := bdec K.code N₀) (by rw [one_kronecker_one, Matrix.one_mul])
    refine inv_step (C.prog.pos j) (Fi := 1) (by rwa [one_kronecker_one, Matrix.mul_one])
      (fun u _ => by rw [lift_one, one_mulVec]) (fun o _ f₀ _ w hw => hV _ ?_ w hw) hPj ?_ hx
    · rw [locSp_of_fault hj]
      trivial
    · rintro b r (⟨h1, h2⟩ | ⟨-, h2, -⟩)
      · have hb : b ∉ univ.map (C.prog.pos j) := fun h => h1 (pend_zero_iff.2 h)
        exact Or.inl ⟨hb, hRj b r hb h2⟩
      · exact absurd hj h2
  · have hM := K.mem_prodSub_of_or (hK j (C.prog.sel j m.1) hj)
      (fun i => v (.inl ⟨j, i⟩)) (fun c => m.2 (C.prog.pos j c))
      (fun c => lead K C F' j (C.prog.pos j c)) (tot_le hD hj)
      ((ops_congr _ (fun i => by simp [gF]) _ _ _).le hN₀)
    rw [fin_memL_eq_dvis] at hM
    refine inv_step (C.prog.pos j) hM (fun u hu => lift_gFilt_mulVec _ _ fun c =>
      hu _ _ ⟨j, hfu c, hj, rfl⟩) (fun o ho f₀ hf₀ w hw => ?_) hPj ?_ hx
    · have h1 : f₀ = fun _ => 1 := funext fun c => hf₀ c fun ⟨u, hu, hu'⟩ =>
        hj ((hfu c).unique hu ▸ hu')
      rw [h1, piKron_one, Matrix.mul_one]
      exact hV _ (Submodule.subset_span (Or.inr ⟨o, ho, rfl⟩)) w hw
    · rintro b r (⟨h1, h2⟩ | ⟨h1, -, rfl⟩)
      · have hb : b ∉ univ.map (C.prog.pos j) := fun h => h1 (pend_zero_iff.2 h)
        exact Or.inl ⟨hb, hRj b r hb h2⟩
      · obtain ⟨c, -, hc⟩ := h1
        exact Or.inr ⟨c, hc, place1_mul_gFilt (fun _ => tot K C F' j) c⟩

include hD hec in
/-- **The step of the EC gadget after `j` on its block with index `c`** (ECRP and ECCP). -/
theorem ec_step (j : Fin (n + 2)) (c : Fin (A'.ar (C.prog.sh j))) (m : M × (B → Sc))
    (hV : j ∈ D → ∀ (N : Matrix (Fin (A'.ar (C.prog.sh j)) → Lb') _ ℂ), ∀ w ∈ V,
      lift (C.prog.pos j) N *ᵥ w ∈ V)
    {N : Matrix (B × W → Lb) (B × W → Lb) ℂ}
    (hN : N ∈ (K.cdata C).ops (Fc K C F') v (K.ecAtL C j c) m)
    {x : (B → Lb') × (B → Rb) → ℂ}
    (hx : x ∈ Inv K.code V (Pj C D j c.val) (Rj K C F' D j c.val)) :
    bdec K.code N *ᵥ x ∈ Inv K.code V (Pj C D j (c.val + 1)) (Rj K C F' D j (c.val + 1)) := by
  set b := C.prog.pos j c with hb
  have hpb : Pend C j c.val b := ⟨c, le_rfl, rfl⟩
  have hPmono : ∀ b', Pj C D j c.val b' → Pj C D j (c.val + 1) b' :=
    fun b' h => ⟨fun h' => h.1 (pend_succ_iff.1 h').2, h.2⟩
  have hRne : ∀ b' r, b' ≠ b → Rj K C F' D j (c.val + 1) b' r → Rj K C F' D j c.val b' r := by
    rintro b' r hne (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨fun h => h1 (pend_succ_iff.2 ⟨hne, h⟩), h2⟩
    · exact Or.inr ⟨(pend_succ_iff.1 h1).2, h2⟩
  have hRb : ∀ r, Rj K C F' D j (c.val + 1) b r → Rk K C F' D (j.val + 1) b r := by
    rintro r (⟨-, h2⟩ | ⟨h1, -⟩)
    · exact h2
    · exact absurd rfl (pend_succ_iff.1 h1).1
  unfold ecAtL at hN
  split_ifs at hN with hn
  swap
  · obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hN
    have h1 : bdec K.code (algebraMap ℂ (Matrix (B × W → Lb) (B × W → Lb) ℂ) a) = a • 1 := by
      rw [Algebra.algebraMap_eq_smul_one, bdec, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, gd_unitary]
    rw [h1, smul_mulVec, one_mulVec]
    refine Submodule.smul_mem _ _ (inv_mono le_rfl hPmono (fun b' r h => ?_) hx)
    by_cases hbb : b' = b
    · subst hbb
      obtain ⟨u, hu, -⟩ := hRb r h
      exact absurd hu.hasNext hn
    · exact hRne b' r hbb h
  set k := lk C j c hn with hk
  rw [ops_ecL] at hN
  obtain ⟨N₀, hN₀, rfl⟩ := hN
  let pos : Unit ↪ B := ⟨fun _ => b, fun _ _ _ => rfl⟩
  have hpos : ∀ b', b' ∈ univ.map pos ↔ b' = b := fun b' => by
    simp only [mem_map, mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨(), h.symm⟩⟩
  change bdec K.code (lift (blkEmb W b) N₀) *ᵥ x ∈ _
  have h1 : lift (blkEmb W b) N₀ =
      lift (pos.prodMap (Function.Embedding.refl W)) (lift (unitEmb W) N₀) := by
    rw [← lift_trans]
    rfl
  rw [h1, bdec_lift, bdec_unit]
  have hfu : FU C (j.val + 1) b (C.layout.W.cons k) := fu_cons k
  by_cases hu : C.layout.W.cons k ∈ D
  · refine inv_step_ec_bad pos _ ⟨fun h => (pend_succ_iff.1 h).1 rfl, _, hfu, hu⟩ hPmono
      (fun b' r h => ?_) hx
    have hbb : b' ≠ b := fun hbb => by
      subst hbb
      obtain ⟨u, hu1, hu2, -⟩ := hRb r h
      exact hu2 (hfu.unique hu1 ▸ hu)
    exact ⟨hbb, hRne b' r hbb h⟩
  have hEC := ECFT.isECb_of_mem_ops K hec (F := eF K C F' k) (fun i => v (.inr (k, i)))
    (m.2 k.val.2) ((ops_congr _ (fun i => by simp [eF]) _ _ _).le hN₀)
  have hs : #(eF K C F' k) ≤ lead K C F' (C.layout.W.cons k) b := card_eF_le_lead K C F' k
  have hst : #(eF K C F' k) ≤ t := hs.trans (lead_le hD hu hfu.2.1)
  have hR : ∀ b' r, Rj K C F' D j (c.val + 1) b' r →
      (b' ∉ univ.map pos ∧ Rj K C F' D j c.val b' r) ∨ ∃ a, pos a = b' ∧
        BlockCode.place1 a (K.code.filt r) *
          K.code.gFilt (univ : Finset Unit) (fun _ => #(eF K C F' k)) =
        K.code.gFilt (univ : Finset Unit) (fun _ => #(eF K C F' k)) := fun b' r h => by
    by_cases hbb : b' = b
    · subst hbb
      obtain ⟨u, hu1, -, rfl⟩ := hRb r h
      obtain rfl := hfu.unique hu1
      refine Or.inr ⟨(), rfl, ?_⟩
      have h2 : BlockCode.place1 () (K.code.filt (lead K C F' (C.layout.W.cons k) b)) =
          K.code.gFilt (univ : Finset Unit) fun _ => lead K C F' (C.layout.W.cons k) b := by
        rw [BlockCode.place1, BlockCode.gFilt]
        exact congrArg piKron (funext fun _ => by simp)
      rw [h2]
      exact K.code.gFilt_mono fun _ _ => hs
    · exact Or.inl ⟨fun h' => hbb ((hpos b').1 h'), hRne b' r hbb h⟩
  set X := K.code.D * N₀ * K.code.Dᴴ with hX
  have hcrp := hEC.ecrp hst
  by_cases hj : j ∈ D
  · have hM := mem_prodSub_single
      (Fo := K.code.gFilt (univ : Finset Unit) fun _ => #(eF K C F' k))
      (M := X.submatrix (uE Lb' Rb) (uE Lb' Rb)) (by
        rw [one_kronecker_gFilt_unit, submatrix_mul_equiv, hcrp])
    refine inv_step pos (Fi := 1) (by rwa [one_kronecker_one, Matrix.mul_one])
      (fun u _ => by rw [lift_one, one_mulVec]) (fun o _ f₀ _ w hw => ?_)
      (fun b' _ h => hPmono b' h) hR hx
    let κ : Unit ↪ Fin (A'.ar (C.prog.sh j)) := ⟨fun _ => c, fun _ _ _ => rfl⟩
    have h2 : pos = κ.trans (C.prog.pos j) := rfl
    rw [h2, lift_trans]
    exact hV hj _ w hw
  · obtain ⟨Y, hY⟩ := hEC.eccp (tot K C F' j) (tot_add_card_eF_le hD k hj hu)
    have : Nonempty Lb' := K.code.nonempty_logical
    have hY2 : K.code.filt #(eF K C F' k) * Y = Y := by
      refine HilbertStrip.eq_of_kronecker_eq_left (one_ne_zero (α := Matrix Lb' Lb' ℂ)) ?_
      rw [← hY, ← hcrp, Matrix.mul_assoc _ X, hY, ← mul_kronecker_mul, Matrix.one_mul]
    have hM : X.submatrix (uE Lb' Rb) (uE Lb' Rb) *
        ((1 : Matrix (Unit → Lb') (Unit → Lb') ℂ) ⊗ₖ
          K.code.gFilt (univ : Finset Unit) fun _ => tot K C F' j) ∈
        prodSub (fun _ : Unit => (1 : Matrix (Unit → Lb') (Unit → Lb') ℂ)) Set.univ
          (K.code.gFilt (univ : Finset Unit) fun _ => #(eF K C F' k)) := by
      rw [one_kronecker_gFilt_unit, submatrix_mul_equiv, hY]
      have h3 : ((1 : Matrix Lb' Lb' ℂ) ⊗ₖ Y).submatrix (uE Lb' Rb) (uE Lb' Rb) =
          (1 : Matrix (Unit → Lb') (Unit → Lb') ℂ) ⊗ₖ
            Y.submatrix (Equiv.funUnique Unit Rb) (Equiv.funUnique Unit Rb) := by
        rw [← submatrix_one_equiv (Equiv.funUnique Unit Lb')]
        rfl
      rw [h3]
      refine kronecker_mem_prodSub (g := fun _ : Unit => (1 : Matrix (Unit → Lb') _ ℂ)) (o := ())
        (Set.mem_univ _) ?_
      rw [gFilt_unit, submatrix_mul_equiv, hY2]
    refine inv_step pos hM (fun u hu => lift_gFilt_mulVec _ _ fun _ =>
      hu _ _ (Or.inr ⟨hpb, hj, rfl⟩)) (fun _ _ f₀ hf₀ w hw => ?_) (fun b' _ h => hPmono b' h)
        hR hx
    have h2 : f₀ = fun _ => 1 := funext fun a => hf₀ a fun h => h.1 hpb
    rw [h2, piKron_one, Matrix.mul_one, lift_one, one_mulVec]
    exact hw

end Kit

end HilbertMB

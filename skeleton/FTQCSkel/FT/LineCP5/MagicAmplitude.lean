/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.MagicPaths
import FTQCLean.FT.LineCP5.UnivPaths
import FTQCLean.FT.Hamiltonian.MagicRates
/-!
# Fault-path amplitudes of the line tower with magic states prepared on the line

Gottesman, Section 15.8.3 (Lemma 15.7, eqs. (15.67) and (15.97)-(15.102)) for the tower of
`FTQCSkel.FT.LineCP5.MagicPaths`. A location of the logical circuit is bad if its extended
rectangles are bad at every level, or if it is the first wait of a register qubit one of whose
encoders has a fault. The encoders are not protected, so the first waits of the register keep an
amplitude of the order of the physical one, while every other location has the amplitude of the
universal line tower, which vanishes with the level.

## Main definitions

* `BS5Inj.regRate`: the amplitude `ω` on a set of locations and `c` elsewhere.

## Main statements

* `BS5Inj.exists_isLocallyBounded_badJ` (**Lemma 15.7 for one line level with noisy
  encoders**).
* `BS5Inj.exists_isLocallyBounded_sum_cbadJ` (**the same concatenated**): the level-`0`
  operators are locally bounded with `cohRate q m` off the first waits of the register and
  `K q` on them, `K` an absolute constant.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7, pp. 310-316), Section 13.4.
-/

open Finset Matrix BS5Tower BS5Line CSSLine
open CSSTower (Circuit Op Fault)
open AmplitudeRep

set_option synthInstance.maxSize 1024

namespace BS5Inj

/-- **The amplitudes of a circuit with a register**: `ω` on the locations of `S` (the first
waits of the register), `c` on every other location. -/
def regRate {L : Type} [DecidableEq L] (S : Finset L) (c ω : ℝ) (l : L) : ℝ :=
  if l ∈ S then ω else c

theorem regRate_nonneg {L : Type} [DecidableEq L] (S : Finset L) {c ω : ℝ} (hc : 0 ≤ c)
    (hω : 0 ≤ ω) (l : L) : 0 ≤ regRate S c ω l := by
  unfold regRate
  split_ifs <;> assumption

theorem regRate_le {L : Type} [DecidableEq L] (S : Finset L) {c ω : ℝ} (h : c ≤ ω) (l : L) :
    regRate S c ω l ≤ ω := by
  unfold regRate
  split_ifs
  · exact le_rfl
  · exact h

theorem regRate_self {L : Type} [DecidableEq L] (S : Finset L) (c : ℝ) :
    regRate S c c = fun _ => c := by
  funext l
  simp [regRate]

/-! ### A uniform bound against an event of the rest -/

/-- A sum over the elements whose image satisfies `P`, grouped by the image. -/
theorem sum_filter_comp_mem {A B M : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    [AddCommMonoid M] (f : A → B) (P : B → Prop) [DecidablePred P] (V : A → M) :
    ∑ a with P (f a), V a = ∑ b with P b, ∑ a with f a = b, V a := by
  rw [sum_fiberwise_eq_sum_filter]
  exact sum_congr (filter_congr fun a _ => by simp) fun _ _ => rfl

/-- **A uniform bound on part of the locations, against an event of the others** (Lemma 15.6
with a weight). Let the fault-path operators `W` be locally bounded with amplitudes `ρ`, equal
to `c` on the locations satisfying `G`, and let `g` have a representation of cost `κ` supported
off `G`. If an event `B` depends only on the faults in `G`, and every weight locally bounded
with the amplitude `c` sums to norm at most `P` over `B`, then the sum weighted by `g` and by
`B` has norm at most `κ P`. -/
theorem norm_sum_smul_ite_le {Loc E : Type*} [Fintype Loc] [DecidableEq Loc]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {G : Loc → Prop} [DecidablePred G]
    {ρ : Loc → ℝ} (hρ : ∀ l, 0 ≤ ρ l) {c : ℝ} (hc : 0 ≤ c) (hρc : ∀ l, G l → ρ l = c)
    {W : Finset Loc → E} (hW : IsLocallyBounded W ρ) {D : Finset Loc} (hD : ∀ l ∈ D, ¬G l)
    {g : Finset Loc → ℝ} {κ : ℝ} (hg : HasRepW ρ D g κ) (B : Finset Loc → Prop)
    [DecidablePred B] (hB : ∀ Φ, B (Φ.filter G) ↔ B Φ) {P : ℝ} (hP : 0 ≤ P)
    (hU : ∀ V : Finset Loc → E, IsLocallyBounded V (fun _ => c) → ‖∑ Ψ with B Ψ, V Ψ‖ ≤ P) :
    ‖∑ Φ, (g Φ * if B Φ then 1 else 0) • W Φ‖ ≤ κ * P := by
  set V : Finset Loc → E := fun Ψ => ∑ Φ with Φ.filter G = Ψ, g Φ • W Φ with hVdef
  have hsum : ∀ (Q : Finset Loc → Prop) [DecidablePred Q], ∑ Ψ with Q Ψ, V Ψ =
      ∑ Φ, (g Φ * if Q (Φ.filter G) then 1 else 0) • W Φ := by
    intro Q _
    rw [hVdef, ← sum_filter_comp_mem (fun Φ => Φ.filter G) Q (fun Φ => g Φ • W Φ), sum_filter]
    refine sum_congr rfl fun Φ _ => ?_
    split_ifs <;> simp
  have hκ : 0 ≤ κ := hg.cost_nonneg hρ
  have hV : ∀ S, ‖∑ Ψ with S ⊆ Ψ, V Ψ‖ ≤ κ * c ^ #S := by
    intro S
    rw [hsum (fun Ψ => S ⊆ Ψ)]
    by_cases hS : ∀ l ∈ S, G l
    · have hind : ∀ Φ : Finset Loc, (∏ l ∈ S, if l ∈ Φ then (1 : ℝ) else 0) =
          if S ⊆ Φ.filter G then 1 else 0 := fun Φ => by
        rw [prod_boole]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (fun l hl => mem_filter.mpr ⟨h1 l hl, hS l hl⟩) h2
        · exact absurd (fun l hl => (mem_filter.mp (h2 hl)).1) h1
        · rfl
      have hdisj : Disjoint D (S.biUnion fun l => {l}) := disjoint_left.mpr fun l hlD hlS => by
        obtain ⟨l', hl', hll⟩ := mem_biUnion.mp hlS
        rw [mem_singleton.mp hll] at hlD
        exact hD l' hlD (hS l' hl')
      have hrep := (hg.mul (HasRepW.prod S (fun l _ => hasRepW_mem ρ l)
        (fun l _ l' _ hne => disjoint_singleton.mpr hne) hρ) hdisj hρ).congr
          fun Φ => by rw [hind Φ]
      have hcS : ∏ l ∈ S, ρ l = c ^ #S := by
        rw [prod_congr rfl fun l hl => hρc l (hS l hl), prod_const]
      rw [← hcS]
      exact norm_sum_smul_le_of_hasRepW hW hrep
    · obtain ⟨l, hl, hlG⟩ : ∃ l ∈ S, ¬G l := by
        by_contra h
        exact hS fun l hl => by_contra fun hG => h ⟨l, hl, hG⟩
      rw [sum_eq_zero fun Φ _ => ?_, norm_zero]
      · exact mul_nonneg hκ (pow_nonneg hc _)
      · rw [ite_eq_right fun h => hlG (mem_filter.mp (h hl)).2, mul_zero, zero_smul]
  have hX : ∑ Φ, (g Φ * if B Φ then 1 else 0) • W Φ = ∑ Ψ with B Ψ, V Ψ := by
    rw [hsum B]
    exact sum_congr rfl fun Φ _ => by rw [if_congr (hB Φ) rfl rfl]
  rw [hX]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hκ' : 0 < κ + ε / (P + 1) := by positivity
  have hV' : IsLocallyBounded (fun Ψ => (κ + ε / (P + 1))⁻¹ • V Ψ) fun _ => c := by
    intro S
    rw [← smul_sum, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hκ', prod_const,
      inv_mul_le_iff₀ hκ']
    exact (hV S).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (pow_nonneg hc _))
  have h := hU _ hV'
  rw [← smul_sum, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hκ', inv_mul_le_iff₀ hκ'] at h
  have h1 : P / (P + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  calc ‖∑ Ψ with B Ψ, V Ψ‖ ≤ (κ + ε / (P + 1)) * P := h
    _ = κ * P + ε * (P / (P + 1)) := by ring
    _ ≤ κ * P + ε := by nlinarith

/-! ### The gadget part of one line level -/

section Line

variable {Out : Type} (C : Circuit Out) (R : Finset C.Q) {N : ℕ} (e : C.Q ≃ Fin N)

/-- A site of `FT(C)` as a location of the injected circuit. -/
def inrL (s : Site C.prog) : (injCc C R).L := Sum.inr s

/-- **The parents in `FT(C)` of a location of the line circuit with injection**: the sites of
`FT(C)` among the parents of its faults. -/
noncomputable def parS (y : (lineRJ C R e).L) : Finset (Site C.prog) :=
  (parents (injCc C R).prog (okJ C R) y.val).preimage Sum.inr Sum.inr_injective.injOn

/-- A site `s` of `FT(C)` is a parent of a location of the line circuit only if that location
lies in the block of a site of the cell of `s`. -/
theorem exists_mem_cellOf_of_mem_parS {y : (lineRJ C R e).L} {s : Site C.prog}
    (h : s ∈ parS C R e y) : ∃ s', y.val.1 = Sum.inr s' ∧ s' ∈ cellOf s := by
  rcases mem_parents (mem_preimage.mp h) with h1 | ⟨h1, -⟩
  · exact ⟨s, h1.symm, self_mem_cellOf s⟩
  · rcases hy : y.val.1 with a | s'
    · rw [hy] at h1
      simp only [okJ, Sum.elim_inl, Sum.elim_inr] at h1
    · rw [hy] at h1
      exact ⟨s', rfl, mem_cellOf h1⟩

/-- An encoder location of the line circuit has no parent in `FT(C)`. -/
theorem parS_eq_empty {y : (lineRJ C R e).L} {a : RQ C R × EL} (hy : y.val.1 = Sum.inl a) :
    parS C R e y = ∅ :=
  eq_empty_of_forall_notMem fun s hs => by
    obtain ⟨s', h, -⟩ := exists_mem_cellOf_of_mem_parS C R e hs
    rw [hy] at h
    exact Sum.inl_ne_inr h

/-- A location of the line circuit has at most two parents in `FT(C)`. -/
theorem card_parS_le (y : (lineRJ C R e).L) : #(parS C R e y) ≤ 2 :=
  (card_le_card_of_injOn Sum.inr (fun _ hs => mem_preimage.mp hs)
    Sum.inr_injective.injOn).trans (card_parents_le _ _ _)

/-- **The blocks of the encoder locations on the line are short**: a `CNOT` of an encoder acts
inside one block of `26` sites, so its walk has at most `24` sites. -/
theorem length_blockOf_enc (r : C.Q) (o : Op Pos) :
    (blockOf (LineBitTower.linePath (e26 e))
      (cmap (σB C.prog) (o.map (blk C r) (blk_inj C r)))).length ≤ 151 := by
  cases o with
  | cnot a b h =>
    simp only [Op.map, cmap]
    split_ifs with hab
    · simp [blockOf]
    · have h1 := LineBitTower.length_linePath (e26 e) hab
      have h2 := length_routed_le (σB C.prog (blk C r a))
        (LineBitTower.linePath (e26 e) (σB C.prog (blk C r a)) (σB C.prog (blk C r b)))
        (σB C.prog (blk C r b))
      have h3 : (e26 e (σB C.prog (blk C r a)) : ℕ) = (idx a : ℕ) + 1 + 26 * e r := by
        rw [val_e26]
        rfl
      have h4 : (e26 e (σB C.prog (blk C r b)) : ℕ) = (idx b : ℕ) + 1 + 26 * e r := by
        rw [val_e26]
        rfl
      have := (idx a).isLt
      have := (idx b).isLt
      simp only [blockOf]
      omega
  | _ => simp [Op.map, cmap, blockOf]

/-- **The blocks of the line circuit with injection** have at most `151` locations. -/
theorem length_blockOf_injCc (hNN : LineNN e C.prog) :
    ∀ x ∈ (injCc C R).prog, (blockOf (LineBitTower.linePath (e26 e)) x.2).length ≤ 151 := by
  intro x hx
  obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
  rcases List.mem_append.mp hx₀ with h | h
  · obtain ⟨x₁, h1, rfl⟩ := List.mem_map.mp h
    obtain ⟨r, -, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨x₂, -, rfl⟩ := List.mem_map.mp h2
    exact length_blockOf_enc C e r.val x₂.2
  · obtain ⟨x₁, h1, rfl⟩ := List.mem_map.mp h
    exact length_blockOf_le e hNN (List.mem_map_of_mem (f := gC C.prog) h1)

/-- The block of a location of the injected circuit has at most `151` locations on the line. -/
theorem card_filter_val_le (hNN : LineNN e C.prog) (l : (injCc C R).L) :
    #(univ.filter fun y : (lineRJ C R e).L => y.val.1 = l) ≤ 151 :=
  card_filter_lab_le (injCc C R) (LineBitTower.linePath (e26 e))
    (length_blockOf_injCc C R e hNN) l

/-- **A site of `FT(C)` is a parent of at most `1440 · 151` locations of the line circuit with
injection**: those of the blocks of the sites of its cell. -/
theorem card_fiber_parS_le (hNN : LineNN e C.prog) (s : Site C.prog) :
    #(univ.filter fun y => s ∈ parS C R e y) ≤ 1440 * 151 := by
  have hsub : (univ.filter fun y => s ∈ parS C R e y) ⊆ (cellOf s).biUnion fun s' =>
      univ.filter fun y : (lineRJ C R e).L => y.val.1 = inrL C R s' := by
    intro y hy
    obtain ⟨s', h1, h2⟩ := exists_mem_cellOf_of_mem_parS C R e (mem_filter.mp hy).2
    exact mem_biUnion.mpr ⟨s', h2, mem_filter.mpr ⟨mem_univ _, h1⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul (cellOf s) _ 151 fun s' _ =>
    card_filter_val_le C R e hNN _).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_cellOf_le s)

/-- **Lemma 15.7 for the gadgets of one line level with injection**: for fault-path operators of
the line circuit locally bounded with the amplitude `c ≤ 10⁻⁶⁰`, the sum of those whose bad
set (for the parents in `FT(C)` of the faults) contains `T` has norm at most
`cohStep c ^ |T|`. -/
theorem norm_sum_badS_le (hNN : LineNN e C.prog) {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {V : Finset (lineRJ C R e).L → E} {c : ℝ} (hc : 0 ≤ c)
    (hc' : c ≤ 1 / 10 ^ 60) (hV : IsLocallyBounded V fun _ => c) (T : Finset C.L) :
    ‖∑ Φ with T ⊆ badS C.nodup (Φ.biUnion (parS C R e)), V Φ‖ ≤ cohStep c ^ #T := by
  have h1 := LineCP.isLocallyBounded_parents (parS C R e) (card_fiber_parS_le C R e hNN)
    (card_parS_le C R e) hc (by linarith [show (1 : ℝ) / 10 ^ 60 ≤ 1 / 2 by norm_num]) hV
  have h2 := DagExRec.Wiring.isLocallyBounded_bad (W := CSSTower.wir C.nodup)
    (Le := ELab) (Lg := fun _ => Pos) (t := 2) (LineCP.spreadRate_nonneg _ hc) h1
    (fun j => card_exRec_le C j _) (small_line hc hc') T
  rw [NonMarkovianLevel.sum_superset_levelWeight, prod_const] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [AddMonoidHom.id_apply, sum_filter_comp_mem (fun Φ => Φ.biUnion (parS C R e))
    (fun Ψ => T ⊆ badS C.nodup Ψ) V]
  rfl

/-! ### The encoders of one line level -/

/-- An encoder location as a location of the injected circuit. -/
def inlL (r : RQ C R) (a : EL) : (injCc C R).L := Sum.inl (r, a)

/-- **The encoder of a register qubit on the line**: the locations of the line circuit in the
blocks of the locations of its encoder. -/
noncomputable def encF (r : RQ C R) : Finset (lineRJ C R e).L :=
  univ.biUnion fun a : EL => univ.filter fun y : (lineRJ C R e).L => y.val.1 = inlL C R r a

theorem mem_encF {r : RQ C R} {y : (lineRJ C R e).L} :
    y ∈ encF C R e r ↔ ∃ a, y.val.1 = Sum.inl (r, a) := by
  unfold encF
  rw [mem_biUnion]
  exact ⟨fun ⟨a, _, h⟩ => ⟨a, (mem_filter.mp h).2⟩,
    fun ⟨a, h⟩ => ⟨a, mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩

/-- The encoders of distinct register qubits are disjoint. -/
theorem disjoint_encF {r r' : RQ C R} (h : r ≠ r') : Disjoint (encF C R e r) (encF C R e r') :=
  disjoint_left.mpr fun y h1 h2 => by
    obtain ⟨a, ha⟩ := (mem_encF C R e).mp h1
    obtain ⟨a', ha'⟩ := (mem_encF C R e).mp h2
    rw [ha] at ha'
    exact h (congrArg Prod.fst (Sum.inl_injective ha'))

/-- An encoder location is the block of no site of `FT(C)`. -/
theorem ne_inr_of_mem_encF {r : RQ C R} {y : (lineRJ C R e).L} (hy : y ∈ encF C R e r)
    (s : Site C.prog) : y.val.1 ≠ Sum.inr s := by
  obtain ⟨a, ha⟩ := (mem_encF C R e).mp hy
  rw [ha]
  exact Sum.inl_ne_inr

/-- **The encoder of a register qubit has at most `50 · 151` locations on the line.** -/
theorem card_encF_le (hNN : LineNN e C.prog) (r : RQ C R) : #(encF C R e r) ≤ 7550 := by
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 151 fun a _ =>
    card_filter_val_le C R e hNN _).trans ?_)
  rw [smul_eq_mul, card_univ, Fintype.card_sum, card_Pos]

open Classical in
/-- **The bad locations of one line level with injection**: those of the parents in `FT(C)` of
the faults, and the first wait of every register qubit whose encoder has a fault. -/
theorem badJ_eq {wl : C.Q → C.L} (hok : InjOK C R wl) (Φ : Finset (lineRJ C R e).L) :
    badJ C R wl e Φ = badS C.nodup (Φ.biUnion (parS C R e)) ∪
      (univ.filter fun r : RQ C R => ∃ y ∈ Φ, y ∈ encF C R e r).image fun r => wl r.val := by
  have hpre : (lparJ C R e Φ).preimage Sum.inr Sum.inr_injective.injOn =
      Φ.biUnion (parS C R e) := by
    ext s
    rw [mem_preimage, mem_biUnion, mem_biUnion]
    exact exists_congr fun y => and_congr_right fun _ => mem_preimage.symm
  have hhit : ∀ r : RQ C R, (∃ a, (Sum.inl (r, a) : IL C R) ∈ lparJ C R e Φ) ↔
      ∃ y ∈ Φ, y ∈ encF C R e r := by
    intro r
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨y, hy, hp⟩ := mem_biUnion.mp ha
      refine ⟨y, hy, (mem_encF C R e).mpr ?_⟩
      rcases mem_parents hp with h1 | ⟨h1, -⟩
      · exact ⟨a, h1.symm⟩
      · rcases hy1 : y.val.1 with b | s
        · rw [hy1] at h1
          simp only [okJ, Sum.elim_inl] at h1
          exact ⟨b.2, by rw [← h1]⟩
        · rw [hy1] at h1
          simp only [okJ, Sum.elim_inr, Sum.elim_inl] at h1
    · rintro ⟨y, hy, hye⟩
      obtain ⟨a, ha⟩ := (mem_encF C R e).mp hye
      exact ⟨a, mem_biUnion.mpr ⟨y, hy, ha ▸ self_mem_parents _ _ _⟩⟩
  unfold badJ phiS
  rw [hpre]
  refine QHam.bad_union_gad (CSSTower.wir C.nodup) (fun x hx => ?_) (fun k hk => ?_)
    (fun j hj => ?_)
  · obtain ⟨r, hr, hx⟩ := mem_biUnion.mp hx
    obtain ⟨a, -, rfl⟩ := mem_image.mp hx
    exact ⟨wl r.val, mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,
      (hhit r).mp (mem_filter.mp hr).2⟩), a, rfl⟩
  · obtain ⟨r, -, hr⟩ := mem_image.mp hk
    obtain ⟨pre, post, he, h1⟩ := hok.wait r.val r.property
    have hn : BitTower.nextUse (CSSTower.skel C.prog) k.val.1 k.val.2 = some (wl r.val) :=
      k.nextUse_eq.trans (congrArg some hr.symm)
    have ho : k.val.2 ∈ BitTower.outs (CSSTower.skel C.prog) k.val.1 := k.property.1
    generalize k.val = p at hn ho
    have hnd := C.nodup
    rw [he] at hn ho hnd
    exact QHam.nextUse_ne_of_firstOn hnd h1 ho hn
  · obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
    refine ⟨univ.image (gs C.prog (wl r.val)), fun x hx => mem_biUnion.mpr ⟨r, ?_, hx⟩, ?_,
      fun x hx => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hr ⊢
      exact (hhit r).mpr hr
    · rw [card_image_of_injective _ (gs_injective (P := C.prog) _), card_univ, card_Pos]
      norm_num
    · obtain ⟨a, -, rfl⟩ := mem_image.mp hx
      exact ⟨a, rfl⟩

/-! ### The amplitudes of the encoders -/

/-- **The input wait of the encoder of a register qubit**, on the line. -/
noncomputable def mE (r : RQ C R) : (lineRJ C R e).L :=
  main (injCc C R) (LineBitTower.linePath (e26 e)) (inlL C R r (Sum.inl (0, 0)))

/-- The first locations of the register of the line level are the input waits of the
encoders. -/
theorem exists_eq_mE {wl : C.Q → C.L} {y : (lineRJ C R e).L}
    (hy : y ∈ (regJ C R).image (wlJ C R e wl)) : ∃ r : RQ C R, y = mE C R e r := by
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  rw [regJ] at hb
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hb
  exact ⟨⟨r, hr⟩, wlJ_inS C R e wl hr⟩

/-- The locations of the line circuit in the blocks of the sites of `FT(C)` have the amplitude
`c`. -/
theorem regRate_eq_of_inr {wl : C.Q → C.L} (c ω : ℝ) {y : (lineRJ C R e).L} {s : Site C.prog}
    (hy : y.val.1 = Sum.inr s) : regRate ((regJ C R).image (wlJ C R e wl)) c ω y = c := by
  unfold regRate
  refine ite_eq_right fun h => ?_
  obtain ⟨r, rfl⟩ := exists_eq_mE C R e h
  exact Sum.inl_ne_inr hy

/-- On the encoder of `r`, the amplitude is at most `ω` at its input wait and `c` elsewhere. -/
theorem regRate_le_of_mem_encF {wl : C.Q → C.L} {c ω : ℝ} (hcω : c ≤ ω) {r : RQ C R}
    {y : (lineRJ C R e).L} (hy : y ∈ encF C R e r) :
    regRate ((regJ C R).image (wlJ C R e wl)) c ω y ≤ if y = mE C R e r then ω else c := by
  unfold regRate
  split_ifs with h1 h2 h2
  · exact le_rfl
  · obtain ⟨r', rfl⟩ := exists_eq_mE C R e h1
    obtain ⟨a, ha⟩ := (mem_encF C R e).mp hy
    have h : r' = r := congrArg Prod.fst (Sum.inl_injective ha)
    exact absurd (congrArg (mE C R e) h) h2
  · exact hcω
  · exact le_rfl

/-- **The encoder of a register qubit carries the amplitude at most
`(1 + ω) (1 + c) ^ 7550 - 1`**: `∏ (1 + ρ) ≤ (1 + ω) (1 + c) ^ 7550` over its locations. -/
theorem prod_one_add_regRate_le (hNN : LineNN e C.prog) {wl : C.Q → C.L} {c ω : ℝ} (hc : 0 ≤ c)
    (hcω : c ≤ ω) (r : RQ C R) :
    ∏ y ∈ encF C R e r, (1 + regRate ((regJ C R).image (wlJ C R e wl)) c ω y) ≤
      (1 + ω) * (1 + c) ^ 7550 := by
  have hω : 0 ≤ ω := hc.trans hcω
  calc ∏ y ∈ encF C R e r, (1 + regRate ((regJ C R).image (wlJ C R e wl)) c ω y)
      ≤ ∏ y ∈ encF C R e r, ((1 + c) * if y = mE C R e r then 1 + ω else 1) := by
        refine prod_le_prod₀ (fun y _ => by
          linarith [regRate_nonneg ((regJ C R).image (wlJ C R e wl)) hc hω y]) fun y hy => ?_
        have h := regRate_le_of_mem_encF C R e (wl := wl) hcω hy
        split_ifs at h ⊢
        · nlinarith
        · linarith
    _ = (1 + c) ^ #(encF C R e r) * if mE C R e r ∈ encF C R e r then 1 + ω else 1 := by
        rw [prod_mul_distrib, prod_const, prod_ite_eq']
    _ ≤ (1 + ω) * (1 + c) ^ 7550 := by
        rw [mul_comm]
        refine mul_le_mul ?_ (pow_le_pow_right₀ (by linarith) (card_encF_le C R e hNN r))
          (by positivity) (by linarith)
        split_ifs <;> linarith

set_option maxRecDepth 4000 in -- membership in an encoder unfolds the labels of the line circuit
/-- **The events of the encoder of a register qubit**: if `∏ (1 + ρ) ≤ a` over its locations,
"some location of the encoder of `r` is faulty" has a representation of cost `a - 1`, and its
complement one of cost `a`, both supported in the encoder. -/
theorem hasRepW_encF {ρ : (lineRJ C R e).L → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y) {a : ℝ} (r : RQ C R)
    (hprod : ∏ y ∈ encF C R e r, (1 + ρ y) ≤ a) :
    HasRepW ρ (encF C R e r) (fun Φ => if ∃ y ∈ Φ, y ∈ encF C R e r then 1 else 0) (a - 1) ∧
      HasRepW ρ (encF C R e r) (fun Φ => 1 - if ∃ y ∈ Φ, y ∈ encF C R e r then 1 else 0) a := by
  have hsing : ((encF C R e r : Finset (lineRJ C R e).L) : Set (lineRJ C R e).L).PairwiseDisjoint
      fun y => ({y} : Finset (lineRJ C R e).L) := fun y _ y' _ hne => disjoint_singleton.mpr hne
  have hind : ∀ Φ : Finset (lineRJ C R e).L,
      ∏ y ∈ encF C R e r, (1 - if y ∈ Φ then (1 : ℝ) else 0) =
        1 - if ∃ y ∈ Φ, y ∈ encF C R e r then 1 else 0 := by
    intro Φ
    by_cases h : ∃ y ∈ Φ, y ∈ encF C R e r
    · obtain ⟨y, hyΦ, hy⟩ := id h
      have h0 : (1 - if y ∈ Φ then (1 : ℝ) else 0) = 0 := by simp only [hyΦ, ite_true, sub_self]
      rw [prod_eq_zero hy h0]
      simp only [h, ite_true, sub_self]
    · have h1 : ∀ y ∈ encF C R e r, (1 - if y ∈ Φ then (1 : ℝ) else 0) = 1 := fun y hy => by
        have hyΦ : y ∉ Φ := fun hyΦ => h ⟨y, hyΦ, hy⟩
        simp only [hyΦ, ite_false, sub_zero]
      rw [prod_eq_one h1]
      simp only [h, ite_false, sub_zero]
  have hsub : (encF C R e r).biUnion (fun y => ({y} : Finset (lineRJ C R e).L)) ⊆
      encF C R e r :=
    biUnion_subset.mpr fun y hy => singleton_subset_iff.mpr hy
  constructor
  · have h := hasRepW_one_sub_prod (ρ := ρ) (encF C R e r) (Cs := fun y => {y})
      (Gs := fun y Φ => if y ∈ Φ then 1 else 0) (κs := ρ) (fun y _ => hasRepW_mem ρ y) hsing hρ0
    exact (h.congr fun Φ => by rw [hind Φ, sub_sub_cancel]).mono hsub (by linarith)
  · have h := HasRepW.prod (ρ := ρ) (encF C R e r) (Cs := fun y => ∅ ∪ {y})
      (Gs := fun y Φ => 1 - if y ∈ Φ then 1 else 0) (κs := fun y => 1 + ρ y)
      (fun y _ => hasRepW_one.sub (hasRepW_mem ρ y) hρ0)
      (by simpa only [empty_union] using hsing) hρ0
    exact (h.congr fun Φ => hind Φ).mono (by simpa only [empty_union] using hsub) hprod

set_option maxRecDepth 4000 in -- membership in an encoder unfolds the labels of the line circuit
/-- The encoders contain no location of the blocks of the sites of `FT(C)`. -/
theorem ne_inr_of_mem_biUnion_encF {s : Finset (RQ C R)} {y : (lineRJ C R e).L}
    (hy : y ∈ s.biUnion (encF C R e)) (x : Site C.prog) : y.val.1 ≠ Sum.inr x := by
  obtain ⟨r, -, hr⟩ := mem_biUnion.mp hy
  exact ne_inr_of_mem_encF C R e hr x

/-- **The first wait of a register qubit determines it** under `InjOK`. -/
theorem wl_injective {wl : C.Q → C.L} (hok : InjOK C R wl) :
    Function.Injective fun r : RQ C R => wl r.val := fun r r' h =>
  card_le_one.mp (card_wl_le_one C R hok (wl r.val)) r (mem_filter.mpr ⟨mem_univ _, rfl⟩) r'
    (mem_filter.mpr ⟨mem_univ _, h.symm⟩)

/-- **The faults off the gadgets do not move the bad set of the gadgets**: only the locations
in the blocks of the sites of `FT(C)` have parents. -/
theorem biUnion_filter_parS (G : (lineRJ C R e).L → Prop) [DecidablePred G]
    (hG : ∀ y s, y.val.1 = Sum.inr s → G y) (Φ : Finset (lineRJ C R e).L) :
    (Φ.filter G).biUnion (parS C R e) = Φ.biUnion (parS C R e) := by
  ext s
  simp only [mem_biUnion, mem_filter]
  constructor
  · rintro ⟨y, ⟨hy, -⟩, hs⟩
    exact ⟨y, hy, hs⟩
  · rintro ⟨y, hy, hs⟩
    obtain ⟨s', hs', -⟩ := exists_mem_cellOf_of_mem_parS C R e hs
    exact ⟨y, ⟨hy, hG y s' hs'⟩, hs⟩

/-- `(1 + c) ^ 7550 ≤ 1 + 15100 c` below `10⁻⁶⁰`. -/
theorem one_add_pow_7550_le {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 10 ^ 60) :
    (1 + c) ^ 7550 ≤ 1 + 15100 * c := by
  have h0 : (7550 : ℝ) * c ≤ 1 := by nlinarith [show (1 : ℝ) / 10 ^ 60 ≤ 1 / 7550 by norm_num]
  have hx : (0 : ℝ) ≤ 7550 * c := by positivity
  have h1 : (1 + c) ^ 7550 ≤ Real.exp (7550 * c) := by
    have he : Real.exp (7550 * c) = Real.exp c ^ 7550 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [he]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp c]) _
  have h2 := Real.abs_exp_sub_one_le ((abs_of_nonneg hx).le.trans h0)
  rw [abs_of_nonneg hx] at h2
  have h3 := le_abs_self (Real.exp (7550 * c) - 1)
  generalize (1 + c) ^ 7550 = b at h1 ⊢
  linarith

/-- **Lemma 15.7 for one line level with noisy encoders, for one set** (eq. (15.67)): the sum
of the fault-path operators whose bad set contains `T` has norm at most the product over `T` of
`cohStep c` off the first waits of the register and `ω (1 + 16000 c) + 16000 c` on them. A
register qubit of `T` is bad when its encoder has a fault, or when the gadgets make its first
wait bad; the expansion over the second alternative separates the two. -/
theorem norm_sum_superset_badJ_le {wl : C.Q → C.L} (hok : InjOK C R wl) (hNN : LineNN e C.prog)
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Finset (lineRJ C R e).L → E} {c ω : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 10 ^ 60)
    (hcω : c ≤ ω) (hW : IsLocallyBounded W (regRate ((regJ C R).image (wlJ C R e wl)) c ω))
    (T : Finset C.L) :
    ‖∑ Φ with T ⊆ badJ C R wl e Φ, W Φ‖ ≤
      ∏ l ∈ T, regRate (R.image wl) (cohStep c) (ω * (1 + 16000 * c) + 16000 * c) l := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = regRate ((regJ C R).image (wlJ C R e wl)) c ω := ⟨_, rfl⟩
  rw [← hρ] at hW
  have hω : 0 ≤ ω := hc.trans hcω
  have hρ0 : ∀ y, 0 ≤ ρ y := fun y => by
    rw [hρ]
    exact regRate_nonneg _ hc hω y
  have hρc : ∀ y : (lineRJ C R e).L, (∃ s, y.val.1 = Sum.inr s) → ρ y = c := fun y ⟨s, hs⟩ => by
    rw [hρ]
    exact regRate_eq_of_inr C R e c ω hs
  have hwl := wl_injective C R hok
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (1 + ω) * (1 + c) ^ 7550 := ⟨_, rfl⟩
  have hprod : ∀ r, ∏ y ∈ encF C R e r, (1 + ρ y) ≤ a := fun r => by
    rw [hρ, ha]
    exact prod_one_add_regRate_le C R e hNN hc hcω r
  have ha1 : 1 ≤ a := (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hω)
    (one_le_pow₀ (le_add_of_nonneg_right hc))).trans_eq ha.symm
  have ha2 : a ≤ (1 + ω) * (1 + 15100 * c) :=
    ha.trans_le (mul_le_mul_of_nonneg_left (one_add_pow_7550_le hc hc') (add_nonneg zero_le_one hω))
  clear ha
  let eFun : RQ C R → Finset (lineRJ C R e).L → ℝ := fun r Φ =>
    if ∃ y ∈ Φ, y ∈ encF C R e r then 1 else 0
  have repE : ∀ r, HasRepW ρ (encF C R e r) (eFun r) (a - 1) := fun r =>
    (hasRepW_encF C R e hρ0 r (hprod r)).1
  have repN : ∀ r, HasRepW ρ (encF C R e r) (fun Φ => 1 - eFun r Φ) a := fun r =>
    (hasRepW_encF C R e hρ0 r (hprod r)).2
  have hEncD : ∀ s : Finset (RQ C R), (s : Set (RQ C R)).PairwiseDisjoint (encF C R e) :=
    fun s r _ r' _ hne => disjoint_encF C R e hne
  let T₀ : Finset C.L := T.filter fun l => ¬∃ r : RQ C R, wl r.val = l
  let RT : Finset (RQ C R) := univ.filter fun r => wl r.val ∈ T
  have hcard : ∀ U : Finset (RQ C R), #(T₀ ∪ U.image fun r => wl r.val) = #T₀ + #U := fun U => by
    rw [card_union_of_disjoint, card_image_of_injective _ hwl]
    refine disjoint_left.mpr fun l h1 h2 => ?_
    obtain ⟨r, -, rfl⟩ := mem_image.mp h2
    exact (mem_filter.mp h1).2 ⟨r, rfl⟩
  let g : Finset (RQ C R) → Finset (lineRJ C R e).L → ℝ := fun U Φ =>
    (∏ r ∈ RT \ U, eFun r Φ) * ∏ r ∈ U, (1 - eFun r Φ)
  have repG : ∀ U, HasRepW ρ ((RT \ U).biUnion (encF C R e) ∪ U.biUnion (encF C R e)) (g U)
      ((a - 1) ^ #(RT \ U) * a ^ #U) := fun U => by
    have P1 := HasRepW.prod (RT \ U) (fun r _ => repE r) (hEncD _) hρ0
    have P2 := HasRepW.prod U (Gs := fun r Φ => 1 - eFun r Φ) (fun r _ => repN r) (hEncD _) hρ0
    have d12 : Disjoint ((RT \ U).biUnion (encF C R e)) (U.biUnion (encF C R e)) :=
      (disjoint_biUnion_left _ _ _).mpr fun r hr => (disjoint_biUnion_right _ _ _).mpr
        fun r' hr' => disjoint_encF C R e fun h => (mem_sdiff.mp hr).2 (h ▸ hr')
    exact (P1.mul P2 d12 hρ0).mono subset_rfl (le_of_eq (by rw [prod_const, prod_const]))
  -- the expansion over the register qubits of `T` without a faulty encoder
  have hid : ∀ Φ, (if T ⊆ badJ C R wl e Φ then (1 : ℝ) else 0) =
      ∑ U ∈ RT.powerset, g U Φ * if T₀ ∪ U.image (fun r => wl r.val) ⊆
        badS C.nodup (Φ.biUnion (parS C R e)) then 1 else 0 := fun Φ => by
    let U0 := RT.filter fun r => ¬∃ y ∈ Φ, y ∈ encF C R e r
    rw [sum_eq_single_of_mem U0 (mem_powerset.mpr (filter_subset _ _))]
    · have e1 : ∏ r ∈ RT \ U0, eFun r Φ = 1 := prod_eq_one fun r hr => by
        have hk : ∃ y ∈ Φ, y ∈ encF C R e r := by_contra fun h =>
          (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1, h⟩)
        exact ite_eq_left hk
      have e2 : ∏ r ∈ U0, (1 - eFun r Φ) = 1 := prod_eq_one fun r hr => by
        simp only [eFun]
        rw [ite_eq_right (mem_filter.mp hr).2, sub_zero]
      have hiff : T ⊆ badJ C R wl e Φ ↔ T₀ ∪ U0.image (fun r => wl r.val) ⊆
          badS C.nodup (Φ.biUnion (parS C R e)) := by
        rw [badJ_eq C R e hok Φ]
        constructor
        · intro h x hx
          rcases mem_union.mp hx with hx | hx
          · rcases mem_union.mp (h (mem_filter.mp hx).1) with h1 | h1
            · exact h1
            · obtain ⟨r, -, rfl⟩ := mem_image.mp h1
              exact absurd ⟨r, rfl⟩ (mem_filter.mp hx).2
          · obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
            rcases mem_union.mp (h (mem_filter.mp (mem_filter.mp hr).1).2) with h1 | h1
            · exact h1
            · obtain ⟨r', hr', he⟩ := mem_image.mp h1
              obtain rfl := hwl he
              exact absurd (mem_filter.mp hr').2 (mem_filter.mp hr).2
        · intro h x hx
          by_cases hw : ∃ r : RQ C R, wl r.val = x
          · obtain ⟨r, rfl⟩ := hw
            by_cases hk : ∃ y ∈ Φ, y ∈ encF C R e r
            · exact mem_union_right _ (mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hk⟩, rfl⟩)
            · exact mem_union_left _ (h (mem_union_right _ (mem_image.mpr
                ⟨r, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, hk⟩, rfl⟩)))
          · exact mem_union_left _ (h (mem_union_left _ (mem_filter.mpr ⟨hx, hw⟩)))
      simp only [g, e1, e2, one_mul]
      by_cases h : T ⊆ badJ C R wl e Φ
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.mpr h')]
    · intro U hU hne
      obtain ⟨r, hr⟩ : ∃ r, (r ∈ U ∧ ∃ y ∈ Φ, y ∈ encF C R e r) ∨
          (r ∈ RT \ U ∧ ¬∃ y ∈ Φ, y ∈ encF C R e r) := by
        by_contra hc
        refine hne (ext fun r => ⟨fun hrU => mem_filter.mpr ⟨mem_powerset.mp hU hrU,
          fun hk => hc ⟨r, Or.inl ⟨hrU, hk⟩⟩⟩, fun hr0 => by_contra fun hrU => ?_⟩)
        exact hc ⟨r, Or.inr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hr0).1, hrU⟩,
          (mem_filter.mp hr0).2⟩⟩
      rcases hr with ⟨hrU, hk⟩ | ⟨hrd, hk⟩
      · have h0 : ∏ r ∈ U, (1 - eFun r Φ) = 0 := prod_eq_zero hrU (by
          simp only [eFun]
          rw [ite_eq_left hk, sub_self])
        simp only [g, h0, mul_zero, zero_mul]
      · have h0 : ∏ r ∈ RT \ U, eFun r Φ = 0 := prod_eq_zero hrd (ite_eq_right hk)
        simp only [g, h0, zero_mul]
  have hsplit : ∑ Φ with T ⊆ badJ C R wl e Φ, W Φ = ∑ U ∈ RT.powerset, ∑ Φ,
      (g U Φ * if T₀ ∪ U.image (fun r => wl r.val) ⊆
        badS C.nodup (Φ.biUnion (parS C R e)) then 1 else 0) • W Φ := by
    refine Eq.trans ?_ sum_comm
    rw [← QHam.sum_ite_one_smul]
    exact sum_congr rfl fun Φ _ => by rw [hid Φ, sum_smul]
  -- the gadgets, at the amplitude `c`, against the encoders
  have hp0 := cohStep_nonneg hc
  have hterm : ∀ U ∈ RT.powerset, ‖∑ Φ, (g U Φ * if T₀ ∪ U.image (fun r => wl r.val) ⊆
      badS C.nodup (Φ.biUnion (parS C R e)) then 1 else 0) • W Φ‖ ≤
        (a - 1) ^ #(RT \ U) * a ^ #U * cohStep c ^ (#T₀ + #U) := fun U _ => by
    have hD : ∀ y ∈ (RT \ U).biUnion (encF C R e) ∪ U.biUnion (encF C R e),
        ¬∃ s, y.val.1 = Sum.inr s := fun y hy ⟨s, hs⟩ => by
      rcases mem_union.mp hy with h | h <;> exact ne_inr_of_mem_biUnion_encF C R e h s hs
    rw [← hcard U]
    have : DecidablePred fun y : (lineRJ C R e).L => ∃ s, y.val.1 = Sum.inr s :=
      Classical.decPred _
    exact norm_sum_smul_ite_le hρ0 hc hρc hW hD
      (repG U) _ (fun Φ => by rw [biUnion_filter_parS C R e _ fun y s hs => ⟨s, hs⟩])
      (pow_nonneg hp0 _) fun V hV => norm_sum_badS_le C R e hNN hc hc' hV _
  rw [hsplit]
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  -- the amplitudes
  have hp := cohStep_le_half hc hc'
  generalize cohStep c = p at hp hp0 ⊢
  have hq : 15100.5 * c + 7550 * c ^ 2 ≤ 16000 * c := by
    nlinarith [show (1 : ℝ) / 10 ^ 60 ≤ 1 / 10 by norm_num]
  have hle : a * p + (a - 1) ≤ ω * (1 + 16000 * c) + 16000 * c := by
    calc a * p + (a - 1) ≤ a * (1 + c / 2) - 1 := by
          nlinarith [mul_le_mul_of_nonneg_left hp (by linarith : (0 : ℝ) ≤ a)]
      _ ≤ (1 + ω) * (1 + 15100 * c) * (1 + c / 2) - 1 :=
        sub_le_sub_right (mul_le_mul_of_nonneg_right ha2 (by linarith)) 1
      _ ≤ ω * (1 + 16000 * c) + 16000 * c := by
        nlinarith [mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ 1 + ω)]
  have h0 : 0 ≤ a * p + (a - 1) :=
    add_nonneg (mul_nonneg (by linarith) hp0) (by linarith)
  have hT : T = T₀ ∪ RT.image fun r => wl r.val := by
    ext x
    simp only [T₀, RT, mem_union, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · intro hx
      by_cases hw : ∃ r : RQ C R, wl r.val = x
      · obtain ⟨r, rfl⟩ := hw
        exact Or.inr ⟨r, hx, rfl⟩
      · exact Or.inl ⟨hx, hw⟩
    · rintro (⟨hx, -⟩ | ⟨r, hr, rfl⟩)
      exacts [hx, hr]
  have hdisj : Disjoint T₀ (RT.image fun r => wl r.val) := disjoint_left.mpr fun l h1 h2 => by
    obtain ⟨r, -, rfl⟩ := mem_image.mp h2
    exact (mem_filter.mp h1).2 ⟨r, rfl⟩
  calc ∑ U ∈ RT.powerset, (a - 1) ^ #(RT \ U) * a ^ #U * p ^ (#T₀ + #U)
      = ∑ U ∈ RT.powerset, p ^ #T₀ * ((a * p) ^ #U * (a - 1) ^ (#RT - #U)) :=
        sum_congr rfl fun U hU => by
          rw [card_sdiff_of_subset (mem_powerset.mp hU)]
          ring
    _ = p ^ #T₀ * (a * p + (a - 1)) ^ #RT := by
        rw [← mul_sum, sum_pow_mul_eq_add_pow]
    _ ≤ p ^ #T₀ * (ω * (1 + 16000 * c) + 16000 * c) ^ #RT :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle _) (pow_nonneg hp0 _)
    _ = ∏ l ∈ T, regRate (R.image wl) (p) (ω * (1 + 16000 * c) + 16000 * c) l := by
        have e1 : ∀ l ∈ T₀, regRate (R.image wl) (p)
            (ω * (1 + 16000 * c) + 16000 * c) l = p := fun l hl =>
          ite_eq_right fun h => by
            obtain ⟨q, hq, rfl⟩ := mem_image.mp h
            exact (mem_filter.mp hl).2 ⟨⟨q, hq⟩, rfl⟩
        have e2 : ∀ r ∈ RT, regRate (R.image wl) (p)
            (ω * (1 + 16000 * c) + 16000 * c) (wl r.val) = ω * (1 + 16000 * c) + 16000 * c :=
          fun r _ => ite_eq_left (mem_image_of_mem _ r.property)
        rw [hT, prod_union hdisj, prod_image hwl.injOn, prod_congr rfl e1,
          prod_congr rfl e2, prod_const, prod_const]

end Line

/-- **Lemma 15.7 for one line level with noisy encoders, with an explicit constant**: the
statement of `BS5Inj.exists_isLocallyBounded_badJ` with `K = 16000`. -/
theorem isLocallyBounded_badJ {Out : Type} (C : Circuit Out) (R : Finset C.Q) {wl : C.Q → C.L}
    (hok : InjOK C R wl) {N : ℕ} (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Finset (lineRJ C R e).L → E) {c ω : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 10 ^ 60)
    (hcω : c ≤ ω) (hW : IsLocallyBounded W (regRate ((regJ C R).image (wlJ C R e wl)) c ω)) :
    IsLocallyBounded (fun Ω => ∑ Φ with badJ C R wl e Φ = Ω, W Φ)
      (regRate (R.image wl) (cohStep c) (ω * (1 + 16000 * c) + 16000 * c)) :=
  fun S => by
    have h := norm_sum_superset_badJ_le C R e hok hNN hc hc' hcω hW S
    rwa [sum_filter_comp_mem (badJ C R wl e) (fun Ω => S ⊆ Ω) W] at h

-- SKEL unit=g15.lm5_amp size=L route=Möbius on exRec bad ∪ encoder hit; isLocallyBounded_lineLevel
/-- **Lemma 15.7 for one line level with noisy encoders** (eq. (15.67)). There is an absolute
constant `K` such that, for every circuit `C` on neighbours of a line with a register `R`: if
the fault-path operators of the line level with injection are locally bounded with the
amplitude `c ≤ 10⁻⁶⁰` off the input waits of the encoders and `ω ≤ 1` on them, the operators of
`C` (with the bad locations of `BS5Line.badJ`) are locally bounded with the amplitude
`cohStep c` off the first waits of the register and `ω (1 + K c) + K c` on them. A fault of an
encoder is charged to the first wait of its register qubit and to no other location, so the
amplitude of the register stays linear in the physical one. -/
theorem exists_isLocallyBounded_badJ : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Out : Type} (C : Circuit Out) (R : Finset C.Q) {wl : C.Q → C.L} (_ : InjOK C R wl)
      {N : ℕ} (e : C.Q ≃ Fin N) (_ : LineNN e C.prog)
      {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      (W : Finset (lineRJ C R e).L → E) {c ω : ℝ}, 0 ≤ c → c ≤ 1 / 10 ^ 60 → c ≤ ω → ω ≤ 1 →
      IsLocallyBounded W (regRate ((regJ C R).image (wlJ C R e wl)) c ω) →
        IsLocallyBounded (fun Ω => ∑ Φ with badJ C R wl e Φ = Ω, W Φ)
          (regRate (R.image wl) (cohStep c) (ω * (1 + K * c) + K * c)) :=
  ⟨16000, by norm_num, fun C R _ hok _ e hNN _ _ _ W _ _ hc hc' hcω _ hW =>
    isLocallyBounded_badJ C R hok e hNN W hc hc' hcω hW⟩

/-- **The line tower with noisy encoders, by induction on the number of levels**: if the
fault-path operators of the level `m` are locally bounded with the amplitude `c ≤ 10⁻⁶⁰` off the
first waits of the register and `ω` on them, the level-`0` operators are locally bounded with
`cohRate c m` off the first waits of the register and `(1 + ω) ∏_{j < m} (1 + K cohRate c j) - 1`
on them, `K = 16000`, as long as that product stays at most `2`. -/
theorem isLocallyBounded_sum_cbadJ_aux {Out : Type} {A : UCirc Out} (M : MagicU A) {N₀ : ℕ}
    (e₀ : A.C.Q ≃ Fin N₀) (h0 : LineNN e₀ A.C.prog) {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (m : ℕ) (Wt : Finset (jltower M e₀ m).X.lv.B.L → E) {c ω : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1 / 10 ^ 60) (hcω : c ≤ ω)
    (h2 : (1 + ω) * ∏ j ∈ range m, (1 + 16000 * cohRate c j) ≤ 2)
    (hW : IsLocallyBounded Wt
      (regRate ((jltower M e₀ m).X.R.image (jltower M e₀ m).X.wl) c ω)) :
    IsLocallyBounded (fun Ω => ∑ Φ with cbadJ M e₀ m Φ = Ω, Wt Φ)
      (regRate (M.R.image M.wl) (cohRate c m)
        ((1 + ω) * ∏ j ∈ range m, (1 + 16000 * cohRate c j) - 1)) := by
  induction m generalizing c ω with
  | zero =>
    have h : (fun Ω => ∑ Φ with cbadJ M e₀ 0 Φ = Ω, Wt Φ) = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset A.C.L => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h, cohRate_zero, range_zero, prod_empty, mul_one, add_sub_cancel_left]
    exact hW
  | succ m ih =>
    have hp : 1 ≤ ∏ j ∈ range (m + 1), (1 + 16000 * cohRate c j) :=
      one_le_prod₀ fun j _ => le_add_of_nonneg_right (by positivity [cohRate_nonneg hc j])
    have hω0 : 0 ≤ ω := hc.trans hcω
    have hstep := isLocallyBounded_badJ ((jltower M e₀ m).X.lv.slice 0) (jltower M e₀ m).X.R
      ((jgood_jltower M e₀ h0 m).ok_slice 0) (jltower M e₀ m).e (lineNN_jltower M e₀ h0 m) Wt hc
      hc' hcω hW
    have h1 := cohStep_le_half hc hc'
    have hs0 := cohStep_nonneg hc
    have hsc : cohStep c ≤ c := h1.trans (half_le_self hc)
    have hprod : ∀ n, ∏ j ∈ range n, (1 + 16000 * cohRate (cohStep c) j) =
        ∏ j ∈ range n, (1 + 16000 * cohRate c (j + 1)) := fun n =>
      prod_congr rfl fun j _ => by rw [cohRate_succ]
    have hsplit : (1 + (ω * (1 + 16000 * c) + 16000 * c)) *
        ∏ j ∈ range m, (1 + 16000 * cohRate (cohStep c) j) =
        (1 + ω) * ∏ j ∈ range (m + 1), (1 + 16000 * cohRate c j) := by
      rw [hprod, prod_range_succ', cohRate_zero]
      ring
    have h := ih _ (cohStep_nonneg hc) (hsc.trans hc')
      (hsc.trans (hcω.trans (by nlinarith))) (by rw [hsplit]; exact h2) hstep
    rw [hsplit, ← cohRate_succ] at h
    refine fun S => le_trans (le_of_eq ?_) (h S)
    refine congrArg _ (sum_congr rfl fun Ω _ => ?_)
    exact QCoh.sum_filter_comp_eq _ (cbadJ M e₀ m) Wt Ω

-- SKEL unit=g15.lm5_amp size=M route=induction on m as isLocallyBounded_sum_cbadU; ∑ cohRate ≤ 2q
/-- **Lemma 15.7 for the line tower with magic states prepared on the line, concatenated**.
There is an absolute constant `K` such that: if the fault-path operators of the level `m` are
locally bounded with the amplitude `q ≤ 10⁻⁶⁰`, the level-`0` operators (eq. (15.67) iterated,
with the level-`0` fault paths of `BS5Inj.cbadJ`) are locally bounded with the amplitude
`cohRate q m` off the first waits of the register and `K q` on them. -/
theorem exists_isLocallyBounded_sum_cbadJ : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Out : Type} {A : UCirc Out} (M : MagicU A) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀)
      (_ : LineNN e₀ A.C.prog) (m : ℕ) {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      (Wt : Finset (jltower M e₀ m).X.lv.B.L → E) {q : ℝ}, 0 ≤ q → q ≤ 1 / 10 ^ 60 →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (fun Ω => ∑ Φ with cbadJ M e₀ m Φ = Ω, Wt Φ)
          (regRate (M.R.image M.wl) (cohRate q m) (K * q)) := by
  refine ⟨2 * (2 * 16000 + 1), by norm_num, fun M _ e₀ h0 m E _ _ Wt q hq hq' hW => ?_⟩
  have hsum : ∑ j ∈ range m, cohRate q j ≤ 2 * q := by
    calc ∑ j ∈ range m, cohRate q j ≤ ∑ j ∈ range m, q * (1 / 2) ^ j :=
          sum_le_sum fun j _ =>
            (cohRate_le hq hq' j).trans_eq (by rw [_root_.one_div_pow, mul_one_div])
      _ = q * ∑ j ∈ range m, (1 / 2 : ℝ) ^ j := (mul_sum _ _ _).symm
      _ ≤ q * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le m) hq
      _ = 2 * q := mul_comm _ _
  have hexp : (1 + q) * ∏ j ∈ range m, (1 + 16000 * cohRate q j) ≤
      Real.exp ((2 * 16000 + 1) * q) := by
    calc (1 + q) * ∏ j ∈ range m, (1 + 16000 * cohRate q j) ≤
          Real.exp q * ∏ j ∈ range m, Real.exp (16000 * cohRate q j) :=
          mul_le_mul (by linarith [Real.add_one_le_exp q])
            (prod_le_prod₀ (fun j _ => by positivity [cohRate_nonneg hq j])
              fun j _ => by linarith [Real.add_one_le_exp (16000 * cohRate q j)])
            (prod_nonneg fun j _ => by positivity [cohRate_nonneg hq j]) (Real.exp_nonneg _)
      _ = Real.exp (q + 16000 * ∑ j ∈ range m, cohRate q j) := by
          rw [← Real.exp_sum, ← Real.exp_add, mul_sum]
      _ ≤ Real.exp ((2 * 16000 + 1) * q) := Real.exp_le_exp.mpr (by nlinarith)
  have hy : (2 * 16000 + 1) * q ≤ 1 := by
    nlinarith [show (1 : ℝ) / 10 ^ 60 ≤ 1 / 100000 by norm_num]
  have hy0 : 0 ≤ (2 * 16000 + 1) * q := by positivity
  have hexp1 : Real.exp ((2 * 16000 + 1) * q) - 1 ≤ 2 * ((2 * 16000 + 1) * q) := by
    have h := Real.abs_exp_sub_one_le (x := (2 * 16000 + 1) * q) (by rwa [abs_of_nonneg hy0])
    rw [abs_of_nonneg hy0] at h
    exact (le_abs_self _).trans h
  have h := isLocallyBounded_sum_cbadJ_aux M e₀ h0 m Wt hq hq' le_rfl (hexp.trans (by linarith))
    (by rw [regRate_self]; exact hW)
  have hp : 0 ≤ (1 + q) * ∏ j ∈ range m, (1 + 16000 * cohRate q j) - 1 := by
    have h1 : 1 ≤ ∏ j ∈ range m, (1 + 16000 * cohRate q j) := one_le_prod₀ fun j _ =>
      le_add_of_nonneg_right (by positivity [cohRate_nonneg hq j])
    nlinarith
  refine fun S => (h S).trans (prod_le_prod₀ (fun l _ => regRate_nonneg _
    (cohRate_nonneg hq m) hp l) fun l _ => ?_)
  unfold regRate
  split_ifs
  · linarith
  · exact le_rfl

end BS5Inj

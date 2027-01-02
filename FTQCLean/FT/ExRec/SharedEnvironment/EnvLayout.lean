/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SharedEnvironment.Ext
/-!
# A level with environment blocks: locations and layout

For a level compiled from gadgets (`HilbertMB.SegLevel`) and environment blocks `X` reached by
the locations of a set `T` of the simulated circuit (`FTQCLean.FT.ExRec.SharedEnvironment.Ext`), the
compiled circuit gets the physical systems `X × W` of the environment blocks, reached by the
locations of the gadgets of the locations of `T`; the EC gadgets reach none of them. This file
gives the locations of the extended level and proves the layout fields of `SegLevel` for it.

## Main definitions

* `Compile.gadT`: the locations of the gadgets of the locations of `T`.
* `HilbertMB.envSite`, `SegLevel.envE`: the locations of the compiled circuit as locations of
  `FT(C)` for the layout with environment links.
* `SegLevel.envEb`: the physical systems `B' ⊕ X × W` as the systems `W` of the blocks `B ⊕ X`.
* `SegLevel.envFb`: the blocks on whose systems a location acts.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 14.1, 14.2, 14.3.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

/-- **The locations of the gadgets of the locations of `T`**: the locations of the compiled
circuit that may reach the environment blocks. -/
def Compile.gadT {n n' : ℕ} {Lk Le Lg : Type} [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
    [Fintype Lg] [DecidableEq Lg] (e : Fin (n' + 2) → Site n Lk Le Lg)
    (T : Finset (Fin (n + 2))) : Finset (Fin (n' + 2)) :=
  univ.filter fun x => ∃ j ∈ T, IsGad e x j

/-- **The locations of `FT(C)` in the layout with environment links**: the links of the layout
are links of the layout with environment blocks. -/
def envSite {n : ℕ} {Lk Le Lg : Type} (T : Finset (Fin (n + 2))) (X : Type) :
    Site n Lk Le Lg ↪ Site n (Lk ⊕ EnvLink T X) Le Lg :=
  ⟨Sum.map (Prod.map Sum.inl id) id, by
    rintro (⟨k, a⟩ | y) (⟨k', a'⟩ | y') h
    · simpa using h
    · simp at h
    · simp at h
    · simpa using h⟩

section Site

variable {n : ℕ} {B Lk Le Lg : Type} {T : Finset (Fin (n + 2))} {X : Type}

@[simp]
theorem envSite_ec (k : Lk) (a : Le) :
    envSite T X (DagExRec.Site.ec (Lg := fun _ : Fin (n + 2) => Lg) k a) =
      DagExRec.Site.ec (Sum.inl k) a := rfl

@[simp]
theorem envSite_gad (j : Fin (n + 2)) (a : Lg) :
    envSite (Lk := Lk) (Le := Le) T X (DagExRec.Site.gad (Lg := fun _ => Lg) j a) =
      DagExRec.Site.gad (Lg := fun _ => Lg) j a := rfl

variable [DecidableEq B] [Fintype X] [DecidableEq X]

/-- **Membership in an exRec of the layout with environment links** of a location of `FT(C)`
for the layout is its membership in the exRec of the layout, truncated at the same links. -/
theorem inExRec_envSite (Λ : Layout n B Lk) (j : Fin (n + 2)) (cut : Lk ⊕ EnvLink T X → Bool)
    (s : Site n Lk Le Lg) :
    (Λ.addEnv X T).W.inExRec j cut (envSite T X s) = Λ.W.inExRec j (cut ∘ Sum.inl) s := by
  rcases s with ⟨k, a⟩ | ⟨j', a⟩ <;> rfl

end Site

namespace SegLevel

variable {Out : Type} [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] {Fr : Type} [Fintype Fr] [DecidableEq Fr]
  [Inhabited Fr] (H : SegLevel C Λ C' blk' W Le Lg Rb Fr)
  (X : Type) (T : Finset (Fin (n + 2)))

/-- The locations of the compiled circuit as locations of `FT(C)` for the layout with
environment links. -/
def envE : Fin (n' + 2) ↪ Site n (Lk ⊕ EnvLink T X) Le Lg :=
  H.e.trans (envSite T X)

/-- The physical systems of the level with environment blocks: those of `C'` and the systems
`W` of every environment block. -/
def envEb : B' ⊕ X × W ≃ (B ⊕ X) × W :=
  (Equiv.sumCongr H.eb (Equiv.refl (X × W))).trans (Equiv.sumProdDistrib B X W).symm

/-- The blocks on whose physical systems a location of the compiled circuit acts, the
locations of the gadgets of the locations of `T` reaching the environment blocks. -/
def envFb [Fintype X] [DecidableEq X] : Fin (n' + 2) → Finset (B ⊕ X) :=
  envBlk X H.fb (gadT H.e T)

variable {X T}

@[simp]
theorem envEb_inl (p : B') : H.envEb X (Sum.inl p) = (Sum.inl (H.eb p).1, (H.eb p).2) := rfl

@[simp]
theorem envEb_inr (p : X × W) : H.envEb X (Sum.inr p) = (Sum.inr p.1, p.2) := rfl

/-! ### The gadgets of the level with environment blocks -/

/-- The EC gadget of a link of `Λ` has the same locations in the layout with environment
links. -/
theorem isEC_envE_inl {x : Fin (n' + 2)} {k : Lk} :
    IsEC (H.envE X T) x (Sum.inl k) ↔ IsEC H.e x k := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (envSite T X).injective (ha.trans (envSite_ec k a).symm)⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (congrArg (envSite T X) ha).trans (envSite_ec k a)⟩

/-- **No EC gadget stands on a link of an environment block.** -/
theorem not_isEC_envE_inr {x : Fin (n' + 2)} {p : EnvLink T X} :
    ¬ IsEC (H.envE X T) x (Sum.inr p) := by
  rintro ⟨a, ha⟩
  have h : envSite T X (H.e x) = DagExRec.Site.ec (Sum.inr p) a := ha
  generalize H.e x = s at h
  rcases s with ⟨k, b⟩ | y
  · change Sum.inl (Sum.inl k, b) = Sum.inl (Sum.inr p, a) at h
    simp at h
  · change Sum.inr y = Sum.inl (Sum.inr p, a) at h
    simp at h

/-- The gadget of a location has the same locations in the layout with environment links. -/
theorem isGad_envE {x : Fin (n' + 2)} {j : Fin (n + 2)} :
    IsGad (H.envE X T) x j ↔ IsGad H.e x j := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (envSite T X).injective (ha.trans (envSite_gad j a).symm)⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (congrArg (envSite T X) ha).trans (envSite_gad j a)⟩

variable [DecidableEq X]

/-- The EC gadget of a link of `Λ` is the same list of locations. -/
theorem ecList_envE (k : Lk) : ecList (H.envE X T) (Sum.inl k) = ecList H.e k := by
  unfold ecList
  exact List.filter_congr fun x _ => by simp only [H.isEC_envE_inl]

/-- The gadget of a location is the same list of locations. -/
theorem gadList_envE (j : Fin (n + 2)) : gadList (H.envE X T) j = gadList H.e j := by
  unfold gadList
  exact List.filter_congr fun x _ => by simp only [H.isGad_envE]

variable [Fintype X]

/-- The segment of a location is the same in the layout with environment links. -/
theorem segOf_envE (x : Fin (n' + 2)) :
    segOf (H.envE X T) (Λ.addEnv X T) x = segOf H.e Λ x := by
  unfold segOf
  rw [show H.envE X T x = envSite T X (H.e x) from rfl]
  generalize H.e x = s
  rcases s with ⟨k, a⟩ | ⟨j, a⟩ <;> rfl

/-- The EC gadgets moved into the rectangle of a location are the same list of locations. -/
theorem movedList_envE (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) :
    movedList (H.envE X T) (Λ.addEnv X T) Bd j = movedList H.e Λ Bd j := by
  unfold movedList
  refine List.filter_congr fun x _ => decide_eq_decide.mpr (and_congr_right fun _ => ?_)
  simp only [Sum.exists, H.isEC_envE_inl, Layout.addEnv_cons_inl, H.not_isEC_envE_inr,
    false_and, exists_false, or_false]

/-- The EC gadgets kept in the rectangle of a location are the same list of locations. -/
theorem keptList_envE (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) :
    keptList (H.envE X T) (Λ.addEnv X T) Bd j = keptList H.e Λ Bd j := by
  unfold keptList
  refine List.filter_congr fun x _ => decide_eq_decide.mpr ?_
  simp only [Sum.exists, H.isEC_envE_inl, Layout.addEnv_cons_inl, Layout.addEnv_prod_inl,
    H.not_isEC_envE_inr, false_and, exists_false, or_false]

/-- The rectangle of a location for a truncation is the same list of locations. -/
theorem rectList_envE (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) :
    rectList (H.envE X T) (Λ.addEnv X T) Bd j = rectList H.e Λ Bd j := by
  rw [rectList, rectList, movedList_envE, keptList_envE, gadList_envE]

/-! ### The layout fields of the level with environment blocks -/

/-- The segments of the level with environment blocks are in time order. -/
theorem envE_seg_mono (x y : Fin (n' + 2)) (h : x ≤ y) :
    segOf (H.envE X T) (Λ.addEnv X T) x ≤ segOf (H.envE X T) (Λ.addEnv X T) y := by
  rw [segOf_envE, segOf_envE]
  exact H.seg_mono x y h

/-- A location acts on systems of the blocks of `envFb`. -/
theorem envFb_blk_sub (x : Fin (n' + 2)) :
    ∀ p ∈ envBlk (X × W) blk' (gadT H.e T) x, (H.envEb X p).1 ∈ H.envFb X T x := by
  rintro (p | p) hp
  · exact inl_mem_envBlk.mpr (H.blk_sub x p (inl_mem_envBlk.mp hp))
  · exact inr_mem_envBlk.mpr (inr_mem_envBlk.mp hp)

/-- A location of an EC gadget acts on the block of its link. -/
theorem envFb_ec (x : Fin (n' + 2)) (k : Lk ⊕ EnvLink T X) (h : IsEC (H.envE X T) x k) :
    H.envFb X T x = {(Λ.addEnv X T).lblk k} := by
  rcases k with k | p
  · have hx := H.isEC_envE_inl.mp h
    have hg : x ∉ gadT H.e T := fun hg => by
      obtain ⟨j, -, a, ha⟩ := (mem_filter.mp hg).2
      obtain ⟨b, hb⟩ := hx
      exact DagExRec.Site.ec_ne_gad _ _ _ _ (hb.symm.trans ha)
    unfold envFb envBlk
    simp only [hg, ↓reduceIte, union_empty]
    rw [H.fb_ec x k hx, map_singleton]
    rfl
  · exact absurd h H.not_isEC_envE_inr

/-- A location of the gadget of `j` acts on blocks of `j`. -/
theorem envFb_gad (x : Fin (n' + 2)) (j : Fin (n + 2)) (h : IsGad (H.envE X T) x j) :
    H.envFb X T x ⊆ (Λ.addEnv X T).blk j := by
  obtain ⟨a, ha⟩ := H.isGad_envE.mp h
  rintro (b | y) hb
  · exact inl_mem_envBlk.mpr (H.fb_gad x j ⟨a, ha⟩ (inl_mem_envBlk.mp hb))
  · obtain ⟨j', hj', a', ha'⟩ := (mem_filter.mp (inr_mem_envBlk.mp hb)).2
    have hjj : j' = j := by
      have h1 := ha'.symm.trans ha
      simp only [DagExRec.Site.gad, Sum.inr.injEq, Sigma.mk.injEq] at h1
      exact h1.1
    exact inr_mem_envBlk.mpr (hjj ▸ hj')

/-- After the first location of the EC gadget of a link, the rest of the segment outside this
EC gadget acts on other blocks. -/
theorem envFb_ec_last (x y : Fin (n' + 2)) (k : Lk ⊕ EnvLink T X)
    (hx : IsEC (H.envE X T) x k) (hxy : x < y)
    (hy : segOf (H.envE X T) (Λ.addEnv X T) y = (Λ.addEnv X T).W.prod k)
    (hyk : ¬ IsEC (H.envE X T) y k) : (Λ.addEnv X T).lblk k ∉ H.envFb X T y := by
  rcases k with k | p
  · rw [segOf_envE] at hy
    exact fun h => H.ec_last x y k (H.isEC_envE_inl.mp hx) hxy hy
      (fun h' => hyk (H.isEC_envE_inl.mpr h')) (inl_mem_envBlk.mp h)
  · exact absurd hx H.not_isEC_envE_inr

/-- The EC gadgets of two links of one location do not interleave. -/
theorem envE_ec_sep (x y z : Fin (n' + 2)) (k k' : Lk ⊕ EnvLink T X)
    (hx : IsEC (H.envE X T) x k) (hy : IsEC (H.envE X T) y k') (hz : IsEC (H.envE X T) z k)
    (hp : (Λ.addEnv X T).W.prod k = (Λ.addEnv X T).W.prod k') (hxy : x < y) (hyz : y < z) :
    k = k' := by
  rcases k with k | p
  · rcases k' with k' | p'
    · exact congrArg Sum.inl (H.ec_sep x y z k k' (H.isEC_envE_inl.mp hx)
        (H.isEC_envE_inl.mp hy) (H.isEC_envE_inl.mp hz) hp hxy hyz)
    · exact absurd hy H.not_isEC_envE_inr
  · exact absurd hx H.not_isEC_envE_inr

/-- **The locations of the compiled circuit in an exRec of the layout with environment links
are those of the exRec of the layout**: the environment links carry no EC location. -/
theorem card_filter_envE_exRec_le (j : Fin (n + 2)) :
    #(univ.filter fun x =>
        (Λ.addEnv X T).W.inExRec j (fun _ => false) (H.envE X T x) = true) ≤
      #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) := by
  refine card_le_card_of_injOn H.e (fun x hx => ?_) H.e.injective.injOn
  rw [coe_filter] at hx
  rw [mem_coe, DagExRec.Wiring.mem_exRec]
  exact (inExRec_envSite Λ j (fun _ => false) (H.e x)).symm.trans hx.2

end SegLevel

end HilbertMB

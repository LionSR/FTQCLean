/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitBase
/-!
# The layout of the circuit compiled from a kit

The locations of the circuit compiled from a kit of gadgets, in the order of `Kit.locE`, are
laid out as `HilbertMB.SegLevel` asks: the gadget of each location and the EC gadgets of the
links it produces are consecutive, in the time order of the circuit, and act on the blocks of
their location.

## Main statements

* `Kit.seg_mono`, `Kit.blk_sub`, `Kit.fb_ec`, `Kit.fb_gad`, `Kit.ec_last`, `Kit.ec_sep`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 14.2, 14.3, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A' A W Sc Rb)
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A' n B M Out)

/-! ### The locations of `FT(C)` of the compiled circuit -/

/-- A location of the compiled circuit belongs to the EC gadget of `k` exactly when its
enumerated location is one of this EC gadget. -/
private theorem isEC_iff_locE (x : Fin (K.nc C + 2)) (k : Layout.ULink C.blk) :
    IsEC (K.ce C) x k ↔ ∃ a, K.locE C x = .inr (k, a) := by
  constructor
  · rintro ⟨a, h⟩
    change K.csite C (K.locE C x) = _ at h
    rcases hl : K.locE C x with ⟨j, i⟩ | ⟨k', i⟩ <;> rw [hl] at h
    · exact absurd h.symm (DagExRec.Site.ec_ne_gad _ _ _ _)
    · obtain ⟨rfl, rfl⟩ := DagExRec.Site.ec_injective2 h
      exact ⟨i, rfl⟩
  · rintro ⟨a, h⟩
    exact ⟨a, by change K.csite C (K.locE C x) = _; rw [h]; rfl⟩

/-- A location of the compiled circuit belongs to the gadget of `j` exactly when its
enumerated location is one of this gadget. -/
private theorem isGad_iff_locE (x : Fin (K.nc C + 2)) (j : Fin (n + 2)) :
    IsGad (K.ce C) x j ↔ ∃ i, K.locE C x = .inl ⟨j, i⟩ := by
  constructor
  · rintro ⟨a, h⟩
    change K.csite C (K.locE C x) = _ at h
    rcases hl : K.locE C x with ⟨j', i⟩ | ⟨k, i⟩ <;> rw [hl] at h
    · obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (Sum.inr_injective h)
      exact ⟨i, rfl⟩
    · exact absurd h (DagExRec.Site.ec_ne_gad _ _ _ _)
  · rintro ⟨i, h⟩
    exact ⟨_, by change K.csite C (K.locE C x) = _; rw [h]; rfl⟩

/-- The segment of a location of the compiled circuit is the first component of its time. -/
private theorem val_segOf_ce (x : Fin (K.nc C + 2)) :
    (segOf (K.ce C) C.layout x).val = (ofLex (K.ckey C (K.locE C x))).1 := by
  change (segOf (fun x => K.csite C (K.locE C x)) C.layout x).val = _
  unfold segOf
  dsimp only
  generalize K.locE C x = l
  rcases l with ⟨j, i⟩ | ⟨k, i⟩ <;> rfl

/-- The position of the block `pos j c` among the blocks of the location `j` is `c`. -/
private theorem bidx_pos_eq (j : Fin (n + 2)) (c : Fin (A'.ar (C.prog.sh j))) :
    bidx C j (C.prog.pos j c) = c.val := by
  simp [bidx, (C.prog.pos j).injective.eq_iff, Finset.sum_filter]

/-- Two blocks of a location at the same position are equal. -/
private theorem eq_of_bidx_eq {j : Fin (n + 2)} {b b' : B} (hb : b ∈ C.blk j)
    (hb' : b' ∈ C.blk j) (h : bidx C j b = bidx C j b') : b = b' := by
  obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hb
  obtain ⟨c', -, rfl⟩ := Finset.mem_map.1 hb'
  rw [bidx_pos_eq, bidx_pos_eq] at h
  rw [Fin.ext h]

/-- The segments of the compiled circuit are in time order. -/
theorem seg_mono (x y : Fin (K.nc C + 2)) (h : x ≤ y) :
    segOf (K.ce C) C.layout x ≤ segOf (K.ce C) C.layout y := by
  rw [Fin.le_iff_val_le_val, val_segOf_ce, val_segOf_ce]
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  exact Prod.Lex.monotone_fst _ _ ((K.ckey_locE_lt C x y).2 h).le

/-- A location of the compiled circuit acts on systems of its blocks. -/
theorem blk_sub (x : Fin (K.nc C + 2)) :
    ∀ p ∈ (K.compile C).blk x, p.1 ∈ K.cfb C (K.locE C x) := by
  intro p hp
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hp
  clear hp
  revert a
  change ∀ a : Fin (A.ar (K.csh C (K.locE C x))), (K.cpos C (K.locE C x) a).1 ∈
    K.cfb C (K.locE C x)
  generalize K.locE C x = l
  rcases l with ⟨j, i⟩ | ⟨k, i⟩ <;> intro a
  · exact Finset.mem_image.2 ⟨K.gpos _ i a, Finset.mem_map_of_mem _ (Finset.mem_univ _), rfl⟩
  · exact Finset.mem_singleton.2 rfl

/-- An EC location acts on the block of its link. -/
theorem fb_ec (x : Fin (K.nc C + 2)) (k : Layout.ULink C.blk) (h : IsEC (K.ce C) x k) :
    K.cfb C (K.locE C x) = {C.layout.lblk k} := by
  obtain ⟨a, ha⟩ := (isEC_iff_locE K C x k).1 h
  rw [ha]
  rfl

/-- A gadget location acts on blocks of its location. -/
theorem fb_gad (x : Fin (K.nc C + 2)) (j : Fin (n + 2)) (h : IsGad (K.ce C) x j) :
    K.cfb C (K.locE C x) ⊆ C.layout.blk j := by
  obtain ⟨i, hi⟩ := (isGad_iff_locE K C x j).1 h
  rw [hi]
  intro b hb
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hb
  exact Finset.mem_map_of_mem _ (Finset.mem_univ _)

/-- After the first location of the EC gadget of a link, the rest of the segment outside this
EC gadget acts on other blocks. -/
theorem ec_last (x y : Fin (K.nc C + 2)) (k : Layout.ULink C.blk) (hx : IsEC (K.ce C) x k)
    (hxy : x < y) (hy : segOf (K.ce C) C.layout y = C.layout.W.prod k)
    (hyk : ¬ IsEC (K.ce C) y k) : C.layout.lblk k ∉ K.cfb C (K.locE C y) := by
  obtain ⟨a, ha⟩ := (isEC_iff_locE K C x k).1 hx
  have hs := congrArg Fin.val hy
  have hk := (K.ckey_locE_lt C x y).2 hxy
  rw [val_segOf_ce] at hs
  rw [isEC_iff_locE] at hyk
  rw [ha] at hk
  revert hs hk hyk
  generalize K.locE C y = l
  rcases l with ⟨j, i⟩ | ⟨k', i⟩ <;> intro hyk hs hk
  · simp only [ckey, Prod.Lex.toLex_lt_toLex] at hk hs
    change j.val = k.val.1.val at hs
    omega
  · change k.val.2 ∉ ({k'.val.2} : Finset B)
    rw [Finset.mem_singleton]
    intro h2
    refine hyk ⟨i, ?_⟩
    rw [Subtype.ext (Prod.ext (Fin.ext hs) h2.symm)]

/-- The EC gadgets of two links leaving one location do not interleave. -/
theorem ec_sep (x y z : Fin (K.nc C + 2)) (k k' : Layout.ULink C.blk) (hx : IsEC (K.ce C) x k)
    (hy : IsEC (K.ce C) y k') (hz : IsEC (K.ce C) z k)
    (hp : C.layout.W.prod k = C.layout.W.prod k') (hxy : x < y) (hyz : y < z) : k = k' := by
  obtain ⟨a, ha⟩ := (isEC_iff_locE K C x k).1 hx
  obtain ⟨b, hb⟩ := (isEC_iff_locE K C y k').1 hy
  obtain ⟨c, hc⟩ := (isEC_iff_locE K C z k).1 hz
  have h1 := (K.ckey_locE_lt C x y).2 hxy
  have h2 := (K.ckey_locE_lt C y z).2 hyz
  rw [ha, hb] at h1
  rw [hb, hc] at h2
  change k.val.1 = k'.val.1 at hp
  simp only [ckey, Prod.Lex.toLex_lt_toLex, ← hp] at h1 h2
  have he : bidx C k.val.1 k.val.2 = bidx C k.val.1 k'.val.2 := by omega
  refine Subtype.ext (Prod.ext hp (eq_of_bidx_eq C k.property.1 ?_ he))
  rw [hp]
  exact k'.property.1

end Kit

end HilbertMB

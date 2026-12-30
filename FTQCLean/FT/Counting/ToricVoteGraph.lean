/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricErasure
import FTQCLean.FT.Counting.CutMatching

/-!
# A matching graph for votes on blocks of toric syndrome records

A data error can affect the votes at its two endpoints differently. Give
each endpoint independently a delay of zero or one coarse round. A single
physical data error is then still a single matching edge. The delay choices
will be proved valid for the actual record in `ToricVoteRecord`.

This graph has at most 18 labelled edges at each vertex and at most
`8 L M` possible roots on the two winding cuts, for `M` blocks. Its projection
is in the physical edge coordinates of `Toric.boundary`.
-/

open Finset MatchingDecoder LabelledCycles
open scoped symmDiff

namespace Toric.Spacetime.Vote

variable {L M : ℕ}

/-- Four possible endpoint timings per spatial edge, and one vertical link
per check. Parallel links with different block labels are kept distinct. -/
abbrev Link (L M : ℕ) := (Fin M × Edge L × Bool × Bool) ⊕ (Fin M × Site L)

abbrev Vertex (L M : ℕ) := Fin (M + 1) × Site L

def atTime (j : Fin M) (late : Bool) : Fin (M + 1) := if late then j.succ else j.castSucc

def ends : Link L M → Vertex L M × Vertex L M
  | .inl (j,e,a,b) => ((atTime j a, (toricEnds e).1), (atTime j b, (toricEnds e).2))
  | .inr (j,v) => ((j.castSucc, v), (j.succ, v))

theorem toricEnds_ne (hL : 2 ≤ L) (e : Edge L) : (toricEnds e).1 ≠ (toricEnds e).2 := by
  rcases e with ⟨i,j⟩ | ⟨i,j⟩
  · intro h
    have hi : i = (finRotate L).symm i := (Prod.mk.inj h).1
    exact rotate_ne hL i ((finRotate L).eq_symm_apply.mp hi)
  · exact fun h => rotate_ne hL _ (Prod.mk.inj h).2.symm

theorem ends_ne (hL : 2 ≤ L) (x : Link L M) : (ends x).1 ≠ (ends x).2 := by
  rcases x with ⟨j,e,a,b⟩ | ⟨j,v⟩
  · exact fun h => toricEnds_ne hL e (Prod.mk.inj h).2
  · intro h
    have e : j.castSucc = j.succ := (Prod.mk.inj h).1
    have := congrArg Fin.val e
    simp at this

/-- Projection to the final data error in the original physical coordinates. -/
def edge : Link L M → Edge L → F2
  | .inl (_,e,_,_) => Pi.single e 1
  | .inr _ => 0

def data (S : Finset (Link L M)) : Edge L → F2 := ∑ x ∈ S, edge x

theorem boundary_single (e : Edge L) :
    boundary (Pi.single e 1) = EndpointPairing.mark (toricEnds e).1 (toricEnds e).2 := by
  rw [← relBd_toricEnds]
  funext v
  simp [Peeling.relBd_apply, Pi.single_apply, ite_mul]

private theorem sum_mark (a b : Vertex L M) :
    ∑ t, (fun v => EndpointPairing.mark a b (t, v)) = EndpointPairing.mark a.2 b.2 := by
  funext v
  simp only [Finset.sum_apply, EndpointPairing.mark, Pi.add_apply, Pi.single_apply,
    Prod.ext_iff, sum_add_distrib]
  simp only [ite_and, Finset.sum_ite_eq', mem_univ, ite_true]

theorem data_boundary (S : Finset (Link L M)) :
    boundary (data S) = ∑ t, (fun v => marks ends S (t, v)) := by
  unfold data marks
  rw [map_sum]
  funext v
  simp only [Finset.sum_apply]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun x _ => ?_
  have h := congrFun (sum_mark (ends x).1 (ends x).2) v
  rw [Finset.sum_apply] at h
  unfold edgeMark
  rw [h]
  rcases x with ⟨j,e,a,b⟩ | ⟨j,u⟩
  · exact congrFun (boundary_single e) v
  · simp only [edge, map_zero, ends, EndpointPairing.mark, F2.vec_add_self]

open Classical in
theorem data_symmDiff (S C : Finset (Link L M)) : data (S ∆ C) = data S + data C := by
  have eq (A : Finset (Link L M)) :
      data A = ∑ x, F2.indicator A x • edge x := by
    simp [F2.indicator_apply, ite_smul, data]
  rw [eq, eq, eq, F2.indicator_symmDiff]
  simp only [Pi.add_apply, add_smul, sum_add_distrib]

theorem length_of_logical (hL : 2 ≤ L) (cut : Site L) (C : Finset (Link L M))
    (hc : marks ends C = 0) (h : ∑ i ∈ C, winding cut (edge i) ≠ 0) : L ≤ C.card := by
  have he : boundary (data C) = 0 := by
    rw [data_boundary, hc]
    exact sum_eq_zero fun _ _ => rfl
  have ne : winding cut (data C) ≠ 0 := by rwa [data, map_sum]
  have hd : (toricCode L hL).ZDistGE L :=
    CSSCode.le_zDistance_iff.mp (by rw [zDistance_toricCode])
  by_contra! small
  have wt : hammingNorm (data C) ≤ C.card := by
    refine (hammingNorm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ C, 1 := sum_le_sum fun i _ => by
        rcases i with ⟨j,e,a,b⟩ | ⟨j,v⟩
        · exact hammingNorm_single_le _ _
        · simp [edge]
      _ = _ := by simp
  have hz := hd _ ((mem_dual_xStabilizers_iff hL _).mpr he) (wt.trans_lt small)
  exact ne ((bounds_iff_winding_eq_zero hL cut he).mp ((mem_zStabilizers_iff hL _).mp hz))

/-! ## Degree and number of roots -/

private def touchingEdges (v : Site L) : Finset (Edge L) :=
  [Sum.inl v, .inl (finRotate L v.1, v.2), .inr v, .inr (v.1, (finRotate L).symm v.2)].toFinset

private theorem touching_of_end (v : Site L) (e : Edge L)
    (h : (toricEnds e).1 = v ∨ (toricEnds e).2 = v) : e ∈ touchingEdges v := by
  rcases h with rfl | rfl <;> rcases e with ⟨i,j⟩ | ⟨i,j⟩ <;>
    simp [touchingEdges, toricEnds, -finRotate_apply, -finRotate_symm_apply]

private theorem atTime_injective (a : Bool) : Function.Injective (fun j : Fin M => atTime j a) := by
  intro i j h
  cases a <;> simpa [atTime] using h

/-- At each incident spatial edge, fixing both delay bits fixes the original
time block. There are also at most two temporal links. -/
theorem degree_le (hL : 2 ≤ L) (x : Vertex L M) :
    degreeIn (ends (L := L) (M := M)) univ x ≤ 18 := by
  let S := univ.filter fun i : Link L M => Incident ends i x
  have left (i : Fin M × Edge L × Bool × Bool) (hi : i ∈ S.toLeft) :
      ((atTime i.1 i.2.2.1, (toricEnds i.2.1).1) = x ∨
       (atTime i.1 i.2.2.2, (toricEnds i.2.1).2) = x) :=
    (mem_filter.mp (mem_toLeft.mp hi)).2
  have hs : S.toLeft.card ≤ 16 := by
    refine (card_le_card_of_injOn Prod.snd
      (t := touchingEdges x.2 ×ˢ (univ : Finset (Bool × Bool))) ?_ ?_).trans ?_
    · intro i hi
      exact mem_product.mpr ⟨touching_of_end _ _ ((left i hi).imp
        (congrArg Prod.snd) (congrArg Prod.snd)), mem_univ _⟩
    · rintro ⟨i,e,a,b⟩ hi ⟨j,e',a',b'⟩ hj eq
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      have hit := left _ hi
      have hit' := left _ hj
      rcases hit with hi | hi <;> rcases hit' with hj | hj <;>
        have h := Prod.mk.inj (hi.trans hj.symm)
      · exact Prod.ext (atTime_injective a h.1) rfl
      · exact (toricEnds_ne hL e h.2).elim
      · exact (toricEnds_ne hL e h.2.symm).elim
      · exact Prod.ext (atTime_injective b h.1) rfl
    · have ht : (touchingEdges x.2).card ≤ 4 := List.toFinset_card_le _
      simp only [card_product, card_univ, Fintype.card_prod, Fintype.card_bool]
      omega
  have hv : S.toRight.card ≤ 2 := by
    let idx (i : Fin M × Site L) := i.1.val
    refine (card_le_card_of_injOn idx (t := Icc (x.1.val - 1) x.1.val) ?_ ?_).trans ?_
    · rintro ⟨j,v⟩ hi
      have h := (mem_filter.mp (mem_toRight.mp hi)).2
      rw [mem_coe, mem_Icc]
      rcases h with h | h <;> rw [← h] <;>
        simp only [idx, ends, Fin.val_castSucc, Fin.val_succ] <;> omega
    · intro i hi j hj h
      have loc (k) (hk : k ∈ S.toRight) : k.2 = x.2 :=
        ((mem_filter.mp (mem_toRight.mp hk)).2.elim (congrArg Prod.snd) (congrArg Prod.snd))
      exact Prod.ext (Fin.ext h) ((loc i hi).trans (loc j hj).symm)
    · rw [Nat.card_Icc]; omega
  change S.card ≤ 18
  have := S.card_toLeft_add_card_toRight
  omega

private def root (cut : Site L) (x : Fin M × Bool × Fin L × Bool × Bool) : Link L M :=
  .inl (x.1, if x.2.1 then .inl (cut.1, x.2.2.1) else .inr (x.2.2.1, cut.2), x.2.2.2)

open Classical in
private theorem mem_roots (cut : Site L) (i : Link L M)
    (h : winding cut (edge i) ≠ 0) : i ∈ univ.image (root cut) := by
  rcases i with ⟨t, ⟨x,y⟩ | ⟨x,y⟩, a, b⟩ | ⟨t,v⟩
  · have hx : x = cut.1 := by
      by_contra h'
      apply h
      simp [edge, winding, Ne.symm h']
    subst x
    exact mem_image.mpr ⟨(t,true,y,a,b), mem_univ _, rfl⟩
  · have hy : y = cut.2 := by
      by_contra h'
      apply h
      simp [edge, winding, Ne.symm h']
    subst y
    exact mem_image.mpr ⟨(t,false,x,a,b), mem_univ _, rfl⟩
  · exact (h (map_zero _)).elim

open Classical in
/-- A record-only correction on the voting graph. -/
noncomputable def repair (d : Vertex L M → F2) : Edge L → F2 :=
  data (closedDecode ends d)

open Classical in
/-- **Finite-size matching bound for the votes.** The cut prefactor
is `8 M L / 17`, for a graph with `9 M L²` labelled links. -/
theorem prob_repair_le {w : Finset (Link L M) → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (noise : IsLocalStochastic w (fun _ => p)) (hL : 2 ≤ L) (hr : 1156 * p < 1) :
    ∑ F with data F + repair (marks ends F) ∉ (toricCode L hL).C_Z, w F ≤
      cutBound (8 * M * L) 17 L p := by
  classical
  let cut : Site L := ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩
  have h := prob_closedDecode_le ends (ends_ne hL) (D := 17) (d := L) (by decide) (by omega)
    (degree_le hL) (fun i => winding cut (edge i)) _ (mem_roots cut)
    (length_of_logical hL cut) hp noise (by norm_num; exact hr)
  refine le_trans ?_ (h.trans ?_)
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun F _ _ => noise.nonneg F
    intro F hF
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    let C := closedDecode ends (marks ends F)
    have hc : marks ends C = marks ends F := (closedDecode_spec ends F).1
    have eq : boundary (data F) = boundary (data C) := by rw [data_boundary, data_boundary, hc]
    intro hw
    have hz : winding cut (data (F ∆ C)) = 0 := by rw [data, map_sum]; exact hw
    rw [data_symmDiff, map_add, CharTwo.add_eq_zero] at hz
    exact (mem_filter.mp hF).2 ((correction_iff hL cut (data F) (data C)).mpr ⟨eq,hz⟩)
  · have count : (univ.image (root (M := M) cut)).card ≤ 8 * M * L := by
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      exact le_of_eq (by ring)
    unfold cutBound
    norm_num
    have : 0 < 1 - 1156 * p := by linarith
    gcongr
    exact_mod_cast count

end Toric.Spacetime.Vote

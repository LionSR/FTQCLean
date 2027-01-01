/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Repetition.Basis

/-!
# A distance-five product with competing X and Z masks

The classical code is the length-five repetition code. Changing its
check basis changes the product geometry. The ambiguity shown here has
a unique partner in each orientation, and that partner is shared.
-/

open Finset Matrix CSSCode Edmonds

namespace HGP.Five

abbrev Q := (Fin 5 × Fin 5) ⊕ (Fin 4 × Fin 4)
abbrev Word := Fin 5 → F2

def H : Matrix (Fin 4) (Fin 5) F2 :=
  !![1, 1, 0, 0, 0;
     1, 1, 1, 1, 0;
     1, 1, 1, 0, 1;
     1, 0, 1, 0, 0]

abbrev code := (hgp H H).toStabCode

theorem kernel : RepBasis H := by
  unfold RepBasis
  ext x
  rw [LinearCode.mem_ofCheck, LinearCode.mem_ofCheck]
  exact (show ∀ y : Word, H *ᵥ y = 0 ↔ openRepCheck 4 *ᵥ y = 0 by decide +kernel) x

theorem distance : code.distance = 5 := kernel.distance kernel

theorem no_dual {e : ((Fin 4 × Fin 4) ⊕ (Fin 5 × Fin 5)) ≃ Q} {W : Finset Q} :
    ¬ BendIn Hᵀ Hᵀ 5 e W := by
  rintro ⟨D, _⟩
  exact kernel.no_dual_bend (K := H) ⟨D⟩

def u : Word := ![1, 0, 1, 0, 0]
def v : Word := ![0, 1, 0, 1, 1]

def witness : Bend H H 5 where
  a := 0
  b := 1
  r := 0
  s := 0
  x := u
  y := v
  ne := by decide
  active := ⟨1, by decide +kernel, by decide⟩
  edge := by decide +kernel
  leftCheck := by decide +kernel
  rightCheck := by decide +kernel
  apart := by decide +kernel
  weight := by decide +kernel

private theorem row : ∀ r, hammingNorm (H.row r) = 2 → H r 1 ≠ 0 → r = 0 := by
  decide +kernel

private theorem left : ∀ x : Word, ∀ i, H *ᵥ x = Pi.single i 1 →
    x 2 ≠ 0 → x 3 = 0 → x 4 = 0 → i = 0 ∧ x = u := by
  decide +kernel

private theorem right : ∀ x : Word, H *ᵥ x = Pi.single (0 : Fin 4) 1 → x 2 = 0 → x = v := by
  decide +kernel

def A : Finset Q := {.inl (0, 2), .inl (1, 3), .inl (1, 4)}

def B : Finset Q := {.inl (0, 0), .inl (1, 1), .inr (0, 0)}

variable {e : Q ≃ Q} {f : ((Fin 4 × Fin 4) ⊕ (Fin 5 × Fin 5)) ≃ Q}

private theorem masks (e : Q ≃ Q) :
    witness.path e = A.map e.toEmbedding ∪ B.map e.toEmbedding := by
  rw [Bend.path, ← Finset.map_union]
  congr 1
  decide +kernel

private theorem edge (he : GridMap e) :
    s(A.map e.toEmbedding, B.map e.toEmbedding) ∈ sectorGraph H H e f 5 3 := by
  have hb : Split (B.map e.toEmbedding) :=
    ⟨e (.inl (0, 0)), mem_map_of_mem e.toEmbedding (by decide),
      e (.inr (0, 0)), mem_map_of_mem e.toEmbedding (by decide), he.different _ _⟩
  refine mem_sectorGraph.mpr ⟨⟨by rw [card_map]; decide, by rw [card_map]; decide, ?_,
    hb.offLine, ?_⟩, Or.inl ⟨witness, witness.path_subset_iff.mp (masks e).subset⟩⟩
  · exact ⟨e (.inl (0, 2)), mem_map_of_mem e.toEmbedding (by decide),
      e (.inl (1, 3)), mem_map_of_mem e.toEmbedding (by decide),
      (he.separate _ _).mpr (by decide)⟩
  · have ha : ¬ Split (A.map e.toEmbedding) := by
      rintro ⟨p, hp, q, hq, hn⟩
      obtain ⟨p, hp, rfl⟩ := mem_map.mp hp
      obtain ⟨q, hq, rfl⟩ := mem_map.mp hq
      cases p <;> cases q <;> first | exact hn (he.same _ _) | simp [A] at hp hq
    exact iff_of_false ha (not_not.mpr hb)

private theorem identify {s : Fin 4} {x y : Word}
    (hx : H *ᵥ x = Pi.single s 1) (hy : H *ᵥ y = Pi.single s 1)
    (ha : ∀ j, x j ≠ 0 → y j = 0) (h₂ : x 2 ≠ 0) (h₃ : y 3 ≠ 0) (h₄ : y 4 ≠ 0) :
    s = 0 ∧ x = u ∧ y = v := by
  obtain ⟨rfl, hu⟩ := left x s hx h₂ (of_not_not fun h => h₃ (ha 3 h))
    (of_not_not fun h => h₄ (ha 4 h))
  exact ⟨rfl, hu, right y hy (ha 2 h₂)⟩

private theorem forced_path {D : Bend H H 5} (h : A.map e.toEmbedding ⊆ D.path e) :
    D.path e = witness.path e := by
  have hp (i j : Fin 5) (hij : Sum.inl (i, j) ∈ A) :
      (D.a = i ∧ D.x j ≠ 0) ∨ (D.b = i ∧ D.y j ≠ 0) := by
    have hm : e (.inl (i, j)) ∈ D.path e := h (mem_map_of_mem e.toEmbedding hij)
    simpa [D.mem_path, Bend.corner, Bend.OnSegment] using hm
  have h₃ := hp 1 3 (by decide)
  have h₄ := hp 1 4 (by decide)
  have hr := row D.r D.two ((D.edge 1).mpr (h₃.imp (fun h => h.1.symm) (fun h => h.1.symm)))
  rcases hp 0 2 (by decide) with ⟨ha, hx⟩ | ⟨hb, hy⟩
  · simp only [ha, zero_ne_one, false_and, false_or] at h₃ h₄
    obtain ⟨hs, hu, hv⟩ := identify D.leftCheck D.rightCheck D.apart hx h₃.2 h₄.2
    ext q
    rw [D.mem_path, witness.mem_path]
    simp [Bend.corner, Bend.OnSegment, witness, ha, h₃.1, hr, hs, hu, hv]
  · simp only [hb, zero_ne_one, false_and, or_false] at h₃ h₄
    obtain ⟨hs, hu, hv⟩ := identify D.rightCheck D.leftCheck
      (fun j h => of_not_not fun h' => h (D.apart j h')) hy h₃.2 h₄.2
    ext q
    rw [D.mem_path, witness.mem_path]
    simp [Bend.corner, Bend.OnSegment, witness, hb, h₃.1, hr, hs, hu, hv, or_comm]

private theorem unique (Y : Finset Q)
    (h : s(A.map e.toEmbedding, Y) ∈ sectorGraph H H e f 5 3) :
    Y = B.map e.toEmbedding := by
  obtain ⟨ha, hb⟩ := mem_sectorGraph.mp h
  obtain ⟨D, hD⟩ := hb.resolve_right no_dual
  obtain ⟨_, _, _, _, he⟩ := D.partition (t := 3) le_rfl ha.1.le ha.2.1.le
    (D.path_subset_iff.mpr hD)
  have hpath := forced_path (D := D) (e := e) (he.symm ▸ subset_union_left)
  rw [hpath, masks] at he
  have hd : Disjoint (A.map e.toEmbedding) (B.map e.toEmbedding) := by
    rw [disjoint_map]
    decide
  refine Eq.symm (eq_of_subset_of_card_le ?_ ?_)
  · intro q hq
    have hm : q ∈ A.map e.toEmbedding ∪ Y := he ▸ mem_union_right _ hq
    exact (mem_union.mp hm).resolve_left (fun h => disjoint_left.mp hd h hq)
  · rw [ha.2.1, card_map]
    decide

/-- A product of distance five for which the independent-sector count
strictly overestimates the worst-case unknown-mask coefficient. -/
theorem strict : code.leadingRisk 3 < independentCount H H 5 3 := by
  have hd : code.DistGE 5 := StabCode.le_distance_iff.mp distance.ge
  have h₁ : s(A.map (Equiv.refl Q).toEmbedding, B.map (Equiv.refl Q).toEmbedding) ∈
      bitFlipGraph H H 5 3 := edge grid_refl
  let σ := hgpSwapEquiv (Fin 4) (Fin 5) (Fin 4) (Fin 5)
  have h₂ : s(A.map σ.toEmbedding, B.map σ.toEmbedding) ∈ phaseFlipGraph H H 5 3 :=
    edge grid_swap
  have he : B.map σ.toEmbedding = B.map (Equiv.refl Q).toEmbedding := by decide +kernel
  rw [he] at h₂
  have hm := matchingNumber_union_lt h₁ unique h₂ (fun Y h => (unique Y h).trans he)
  rw [HGP.leadingRisk_eq hd le_rfl (by decide), HGP.bendGraph_union hd le_rfl,
    independentCount_eq hd le_rfl (by decide), Nat.cast_add]
  exact add_lt_add_right (Nat.cast_lt.mpr hm) _

end HGP.Five

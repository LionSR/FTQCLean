/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Surface.Pivots

/-!
# Complementary masks on an open patch

The pivot identifies a simple matching within a fixed orientation.
The pure mask remembers both rows and the pivot. Its complement
records the row pair and pivot at the corner, and any one remaining
column determines the direction of the turn.
-/

open Finset Matrix CSSCode

namespace HGP.OpenPatch

variable {m n a b d t : ℕ}
  {e : Qubit m n ≃ Qubit a b} {X Y W : Finset (Qubit a b)}

namespace Turn

variable {T U : Turn m n} {C D : Finset (Fin (n + 1))}

theorem card_sites (T : Turn m n) (e : Qubit m n ≃ Qubit a b) (C : Finset (Fin (n + 1))) :
    (T.sites e C).card = C.card := by
  apply card_image_of_injective
  intro i j h
  exact congrArg Prod.snd (Sum.inl.inj (e.injective h))

theorem corner_notMem : T.corner e ∉ U.sites e C := by
  simp [corner, sites, site]

theorem no_split (he : GridMap e) : ¬ Split (T.sites e C) := by
  rintro ⟨p, hp, q, hq, hn⟩
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  obtain ⟨j, _, rfl⟩ := mem_image.mp hq
  exact hn (he.same (T.row i, i) (T.row j, j))

private theorem sites_mono (h : T.sites e C ⊆ U.sites e D) :
    C ⊆ D ∧ ∀ j ∈ C, T.row j = U.row j := by
  have hf (j) (hj : j ∈ C) : j ∈ D ∧ T.row j = U.row j := by
    obtain ⟨k, hk, he⟩ := mem_image.mp (h (mem_image_of_mem (T.site e) hj))
    obtain ⟨hr, rfl⟩ := Prod.mk.inj (Sum.inl.inj (e.injective he))
    exact ⟨hk, hr.symm⟩
  exact ⟨fun j hj => (hf j hj).1, fun j hj => (hf j hj).2⟩

theorem sites_eq (h : T.sites e C = U.sites e D) :
    C = D ∧ ∀ j ∈ C, T.row j = U.row j :=
  ⟨Subset.antisymm (sites_mono h.le).1 (sites_mono h.ge).1, (sites_mono h.le).2⟩

theorem insert_eq (h : insert (T.corner e) (T.sites e C) =
    insert (U.corner e) (U.sites e D)) :
    T.r = U.r ∧ T.s = U.s ∧ T.sites e C = U.sites e D := by
  have hq := mem_insert_self (T.corner e) (T.sites e C)
  rw [h, mem_insert] at hq
  have hc := hq.resolve_right corner_notMem
  obtain ⟨hr, hs⟩ := Prod.mk.inj (Sum.inr.inj (e.injective hc))
  rw [hc] at h
  exact ⟨hr, hs, by simpa [corner_notMem] using congrArg (fun X => X.erase (U.corner e)) h⟩

end Turn

namespace Pick

def plain (P : Pick m n t) (e : Qubit m n ≃ Qubit a b) :=
  P.turn.sites e P.cols

def mixed (P : Pick m n t) (e : Qubit m n ≃ Qubit a b) :=
  insert (P.turn.corner e) (P.turn.sites e P.colsᶜ)

theorem count_compl (P : Pick m n t) : P.colsᶜ.card = n + 1 - t := by
  rw [card_compl, Fintype.card_fin, P.count]

theorem plain_off (P : Pick m n t) (he : GridMap e) : OffLine (P.plain e) := by
  obtain ⟨hp, j, hj, hlt⟩ := P.pivot
  refine ⟨_, mem_image_of_mem (P.turn.site e) hp, _, mem_image_of_mem _ hj,
    (he.separate _ _).mpr ⟨?_, hlt.ne⟩⟩
  simpa [Turn.row, hlt.not_ge] using flip_ne P.turn.r P.turn.up

theorem plain_nonsplit (P : Pick m n t) (he : GridMap e) : ¬ Split (P.plain e) :=
  Turn.no_split he

theorem mixed_split (P : Pick m n t) (he : GridMap e) (hl : t < n + 1) :
    Split (P.mixed e) := by
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < P.colsᶜ.card by rw [count_compl]; omega)
  exact ⟨_, mem_insert_of_mem (mem_image_of_mem (P.turn.site e) hj), _, mem_insert_self _ _,
    he.different _ _⟩

theorem across (P : Pick m n t) (he : GridMap e) (ht : 2 ≤ t) (hn : n + 1 = 2 * t - 1) :
    Across (P.plain e) (P.mixed e) t := by
  have hs := P.mixed_split he (by omega)
  refine ⟨(Turn.card_sites _ _ _).trans P.count, ?_, P.plain_off he, hs.offLine, ?_⟩
  · rw [mixed, card_insert_of_notMem Turn.corner_notMem, Turn.card_sites, count_compl]
    omega
  · simp only [hs, P.plain_nonsplit he, not_true]

theorem union_masks (P : Pick m n t) (e : Qubit m n ≃ Qubit a b) :
    P.plain e ∪ P.mixed e = P.turn.path e := by
  rw [plain, mixed, union_insert, Turn.path, Turn.sites, Turn.sites, Turn.sites,
    ← image_union, union_compl]

private theorem endpoints {r r' : Fin m} {u v : Bool} (h : Fin.succIf r u = Fin.succIf r' v)
    (h' : Fin.succIf r (!u) = Fin.succIf r' (!v)) : r = r' ∧ u = v := by
  cases u <;> cases v <;> simp [Fin.succIf, Fin.ext_iff] at h h' ⊢ <;> omega

private theorem eq_of_le {P Q : Pick m n t} (h : P.plain e = Q.plain e)
    (hp : P.turn.s.castSucc ≤ Q.turn.s.castSucc) : P = Q := by
  obtain ⟨hc, hr⟩ := Turn.sites_eq h
  obtain ⟨hq, j, hj, hj'⟩ := Q.pivot
  have h₁ := hr _ P.pivot.1
  have h₂ := hr _ (hc.symm ▸ hj)
  rw [Turn.row, Turn.row, ite_eq_left le_rfl, ite_eq_left hp] at h₁
  rw [Turn.row, Turn.row, ite_eq_right (hp.trans_lt hj').not_ge, ite_eq_right hj'.not_ge] at h₂
  obtain ⟨hr', hu⟩ := endpoints h₁ h₂
  have he : P.turn.s.castSucc = Q.turn.s.castSucc := by
    refine hp.eq_of_not_lt fun hlt => ?_
    have h₃ := hr _ (hc.symm ▸ hq)
    rw [Turn.row, Turn.row, ite_eq_right hlt.not_ge, ite_eq_left le_rfl, hr', hu] at h₃
    exact flip_ne _ _ h₃.symm
  exact ext hc (Turn.ext hr' hu (Fin.castSucc_injective _ he))

theorem plain_injective (e : Qubit m n ≃ Qubit a b) :
    Function.Injective (fun P : Pick m n t => P.plain e) := by
  intro P Q h
  rcases le_total P.turn.s.castSucc Q.turn.s.castSucc with hle | hle
  · exact eq_of_le h hle
  · exact (eq_of_le h.symm hle).symm

theorem mixed_injective (e : Qubit m n ≃ Qubit a b) (hl : t < n + 1) :
    Function.Injective (fun P : Pick m n t => P.mixed e) := by
  intro P Q h
  obtain ⟨hr, hs, hdata⟩ := Turn.insert_eq h
  obtain ⟨hc, hj⟩ := Turn.sites_eq hdata
  obtain ⟨j, hj'⟩ := card_pos.mp (show 0 < P.colsᶜ.card by rw [count_compl]; omega)
  have he := hj j hj'
  rw [Turn.row, Turn.row, hr, hs] at he
  have hu : P.turn.up = Q.turn.up := by
    by_contra hn
    cases h₁ : P.turn.up <;> cases h₂ : Q.turn.up <;>
      simp [h₁, h₂, Fin.succIf, Fin.ext_iff] at hn he <;> split at he <;> simp at he
  exact ext (compl_injective hc) (Turn.ext hr hu hs)

end Pick

end HGP.OpenPatch

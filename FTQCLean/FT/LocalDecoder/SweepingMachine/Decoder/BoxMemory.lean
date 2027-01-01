/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.BoxHierarchy
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.HilbertMemory

/-!
# The physical memory restores the state if there is no bad box

* `placeOf`: the point of space-time of a location of the physical circuit.
* `near_of_touch`, `near_dual`: the errors that a fault causes, of both types, are near its point.
* `restores_of_no_bad`: **if no box of level `K` is bad, two copies of the sweeping machine restore
  every encoded state**, for all Pauli errors at the faulty locations.
-/

open Finset Peeling UnionFind SignedNoise

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Wire Slot)
open Toric.Extraction.CircuitDual (physical)

variable {L T : ℕ}

/-- The point of a round and a site. -/
def pointAt (s : ℕ) (x : Site 2 L) : Pt₂ L := (s, x 0, x 1)

theorem nr₂_pointAt {s s' ρ : ℕ} {x y : Site 2 L} (h1 : s ≤ s' + ρ) (h2 : s' ≤ s + ρ)
    {a b : ℤ} (ha : |a| ≤ ρ) (hb : |b| ≤ ρ) (hx : y 0 = x 0 + a) (hy : y 1 = x 1 + b) :
    Nr₂ ρ (pointAt s x) (pointAt s' y) :=
  ⟨h1, h2, ⟨a, ha, hx⟩, b, hb, hy⟩

/-- An equivalent fault is near the location that touches it. -/
theorem near_of_touch {l : Loc L T} {f : Fault 2 L T} (h : f ∈ touch l) :
    Nr₂ 1 (point₂ f) (pointAt l.1 l.2.1) := by
  obtain ⟨o, ho⟩ := site_of_touch h
  have hr := round_of_touch h
  have hoff : ∀ i : Fin 3, |(i : ℤ) - 1| ≤ (1 : ℕ) := by decide
  have h0 : l.2.1 0 = siteOf f 0 + (((o.1 : ℕ) : ℤ) - 1 : ℤ) := by
    rw [ho]; simp [offset]
  have h1 : l.2.1 1 = siteOf f 1 + (((o.2 : ℕ) : ℤ) - 1 : ℤ) := by
    rw [ho]; simp [offset]
  rcases f with ⟨q, s⟩ | ⟨x, s⟩
  · have h2 : (l.1 : ℕ) = s - 1 := hr
    exact nr₂_pointAt (by omega) (by omega) (hoff o.1) (hoff o.2) h0 h1
  · have h2 : (l.1 : ℕ) = s := hr
    exact nr₂_pointAt (by omega) (by omega) (hoff o.1) (hoff o.2) h0 h1

variable [NeZero L]

/-- The site of a wire. -/
def siteAt : Wire L → Site 2 L
  | .inl (.inl v) => starAt.symm v
  | .inl (.inr u) => faceAt.symm u
  | .inr e => (edgeAt.symm e).1

theorem site_locOf (l : Fin T × Slot L) : (locOf l).2.1 = siteAt l.2.anchor := by
  obtain ⟨t, s⟩ := l
  rcases s with ((v | v) | e) | ⟨d, v | v⟩ | (v | v) | e | e <;> rfl

theorem round_locOf (l : Fin T × Slot L) : (locOf l).1 = l.1 := by
  obtain ⟨t, s⟩ := l
  rcases s with ((v | v) | e) | ⟨d, v | v⟩ | (v | v) | e | e <;> rfl

/-- **The point of a physical location.** -/
def placeOf (l : Fin T × Slot L) : Pt₂ L := pointAt l.1 (siteAt l.2.anchor)

omit [NeZero L] in
theorem anchor_dual (s : Slot L) : (dualSlot s).anchor = (physical L).wire s.anchor := by
  cases s <;> rfl

/-- The dual of a wire is near it. -/
theorem siteAt_dual (w : Wire L) : ∃ a b : ℤ, |a| ≤ (1 : ℕ) ∧ |b| ≤ (1 : ℕ) ∧
    siteAt w 0 = siteAt ((physical L).wire w) 0 + a ∧
    siteAt w 1 = siteAt ((physical L).wire w) 1 + b := by
  rcases w with (v | v) | (v | v)
  · obtain ⟨x, rfl⟩ := starAt.surjective v
    have h : (physical L).wire (.inl (.inl (starAt x))) = .inl (.inr (faceAt x)) := by
      change Sum.inl (Sum.inr (finRotate L (cyc L (x 1)), (finRotate L).symm (cyc L (-x 0)))) = _
      rw [← cyc_add_one, ← cyc_sub_one]; rfl
    refine ⟨0, 0, by simp, by simp, ?_⟩
    rw [h]
    simp [siteAt]
  · obtain ⟨y, rfl⟩ := faceAt.surjective v
    have h : (physical L).wire (.inl (.inr (faceAt y))) =
        .inl (.inl (starAt (y + e₀ L + e₁ L))) := by
      change Sum.inl (Sum.inl (cyc L (y 1 + 1), cyc L (-y 0 - 1))) = Sum.inl (Sum.inl
        (cyc L ((y + e₀ L + e₁ L) 1), cyc L (-(y + e₀ L + e₁ L) 0)))
      simp [sub_eq_add_neg, add_comm]
    refine ⟨-1, -1, by simp, by simp, ?_⟩
    rw [h]
    simp [siteAt]
  · obtain ⟨⟨x, i⟩, hx⟩ := edgeAt.surjective (.inl v)
    fin_cases i
    · exact absurd hx (by simp [edgeAt])
    · have h : (physical L).wire (.inr (edgeAt (x, 1))) = .inr (edgeAt (x + e₁ L, 0)) := by
        change Sum.inr (Sum.inr (cyc L (x 1 + 1), (finRotate L).symm (cyc L (-x 0)))) =
          Sum.inr (Sum.inr (cyc L ((x + e₁ L) 1), cyc L (-(x + e₁ L) 0 - 1)))
        rw [← cyc_sub_one]; simp
      refine ⟨0, -1, by simp, by simp, ?_⟩
      rw [← hx]
      change (edgeAt.symm (edgeAt (x, 1))).1 0 = siteAt ((physical L).wire _) 0 + _ ∧
        (edgeAt.symm (edgeAt (x, 1))).1 1 = siteAt ((physical L).wire _) 1 + _
      rw [show (⟨1, by norm_num⟩ : Fin 2) = 1 from rfl] at *
      rw [h]
      simp [siteAt]
  · obtain ⟨⟨x, i⟩, hx⟩ := edgeAt.surjective (.inr v)
    fin_cases i
    · have h : (physical L).wire (.inr (edgeAt (x, 0))) = .inr (edgeAt (x + e₀ L, 1)) := by
        change Sum.inr (Sum.inl (finRotate L (cyc L (x 1)), cyc L (-x 0 - 1))) =
          Sum.inr (Sum.inl (cyc L ((x + e₀ L) 1 + 1), cyc L (-(x + e₀ L) 0)))
        rw [← cyc_add_one]; simp [sub_eq_add_neg, add_comm]
      refine ⟨-1, 0, by simp, by simp, ?_⟩
      rw [← hx]
      change (edgeAt.symm (edgeAt (x, 0))).1 0 = siteAt ((physical L).wire _) 0 + _ ∧
        (edgeAt.symm (edgeAt (x, 0))).1 1 = siteAt ((physical L).wire _) 1 + _
      rw [show (⟨0, by norm_num⟩ : Fin 2) = 0 from rfl] at *
      rw [h]
      simp [siteAt]
    · exact absurd hx (by simp [edgeAt])

theorem near_dual (l : Fin T × Slot L) :
    Nr₂ 1 (placeOf (Prod.map id dualSlot l)) (placeOf l) := by
  obtain ⟨a, b, ha, hb, h1, h2⟩ := siteAt_dual l.2.anchor
  rw [← anchor_dual] at h1 h2
  exact nr₂_pointAt (Nat.le_succ _) (Nat.le_succ _) ha hb h1 h2

/-- **The frame circuit does not fail** if there is no bad box and the faults are near the
locations. -/
theorem not_circuitFails_of_no_bad {Loc' : Type*} {Φ : Finset Loc'} {pos : Loc' → Pt₂ L}
    {K m : ℕ} (hm : m + 1 = 20 * K) (hL : 5000 * 128 ^ m ≤ L) (hK : boxRatio ^ K ≤ L)
    (h : ∀ b, ¬ IsBad (fun l => boxOf (pos l)) boxUp K b Φ)
    {hs : List (List (Toric.Extraction.Fault L))} {Φ' : Finset (Fin T × Slot L)}
    (hat : At Φ' hs) (hnear : ∀ l ∈ Φ', ∃ l' ∈ Φ, Nr₂ 1 (placeOf l) (pos l')) :
    ¬ CircuitFails (planeSweeper m) (2000 * 128 ^ m + 30) T (errorsOf hs) := by
  classical
  rw [circuitFails_iff]
  set Ψ : Finset (Fault 2 L T) := univ.filter fun f => phen (errorsOf hs) T f = 1 with hΨ
  have e : F2.indicator Ψ = phen (errorsOf hs) T := by
    funext f
    unfold F2.indicator
    rcases F2.eq_zero_or_eq_one (phen (errorsOf hs) T f) with h0 | h0
    · rw [ite_eq_right (by simp [hΨ, h0]), h0]
    · rw [ite_eq_left (by simp [hΨ, h0]), h0]
  have hE : ∀ p ∈ Ψ.image point₂, ∃ l ∈ Φ, Nr₂ 128 p (pos l) := by
    intro p hp
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hp
    obtain ⟨l, hl, hfl⟩ := cause (compat_errorsOf hat) (mem_filter.1 hf).2
    obtain ⟨l₀, hl₀, rfl⟩ := mem_image.1 hl
    obtain ⟨l', hl', h2⟩ := hnear l₀ hl₀
    have h1 := near_of_touch hfl
    rw [site_locOf, round_locOf] at h1
    exact ⟨l', hl', (h1.trans h2).mono (by norm_num)⟩
  rw [← e]
  refine planeSweeper_corrects hL (hierarchy_of_no_bad hE hK hm h) (fun q hq => ?_)
    fun q hq => ?_
  · exact on_faults₂ hq
  · obtain ⟨f, -, rfl⟩ := mem_image.1 (show q ∈ Ψ.image point₂ from hq)
    exact point_le₂ f

/-- **Without bad boxes the physical memory restores every encoded state.** -/
theorem restores_of_no_bad (h2 : 2 ≤ L) {K m : ℕ} (hm : m + 1 = 20 * K)
    (hL : 5000 * 128 ^ m ≤ L) (hK : boxRatio ^ K ≤ L) {Φ : Finset (Fin T × Slot L)}
    (h : ∀ b, ¬ IsBad (fun l => boxOf (placeOf l)) boxUp K b Φ) :
    ¬ PhysicalFails h2 (planeSweeper m) (2000 * 128 ^ m + 30) Φ := by
  classical
  rintro ⟨hs, hat, hf⟩
  refine hf (restores_of_not_fails h2 hat.length_eq
    (not_circuitFails_of_no_bad hm hL hK h hat fun l hl => ⟨l, hl, nr₂_refl _ _⟩)
    (not_circuitFails_of_no_bad hm hL hK h hat.dual fun l hl => ?_))
  obtain ⟨l', hl', rfl⟩ := mem_image.1 hl
  exact ⟨l', hl', near_dual l'⟩

end LocalDecoder.Sweep.Circuit

import FTQCLean.FT.Surface.Register.Thresholds.Extraction
/-!
Check the occurrence count without evaluating the noncanonical edge
coloring. A joint gate uses two wires, but contributes one location.
The counts below include all idle data and ancillas and exclude padding.
-/

open Finset LatticeSurgery.Seam.Parallel.Memory.Extraction

namespace SurfaceSyndromeLedgerTest

variable {P Z X C : Type} [Fintype P] [Fintype Z] [Fintype X] [Fintype C]
    [DecidableEq P] [DecidableEq Z] [DecidableEq X] [DecidableEq C]

example (S : Scan P C) (x : Bool) (a : Pulse) :
    ((S.layer x a).krausFamily QuantumCircuit.KrausGate.ev).IsTP :=
  S.layer_tp x a

-- Both ports are charged to the same native CNOT in either basis.
example (S : Scan P C) (x : Bool) {t : Color} {b : S.Edge} (h : b ∈ S.gates t) :
    (S.layer x (link t)).locationAt (.inr b.val.2) =
      (S.layer x (link t)).locationAt (.inl b.val.1) := by
  apply (S.nativeLocations x (link t)).symm.injective
  apply (S.locate (link t)).injective
  rw [S.native_address, S.native_address, (S.paired h).2, (S.paired h).1]

-- A free wire is charged to its own native location.
example (S : Scan P C) (t : Color) (w : (S.stage t).Free) :
    (S.stage t).locationAt w.val = .inr w :=
  (S.stage t).locationAt_eq (.inr w) w.val (mem_singleton_self _)

private theorem matching (S : Scan P C) (t : Color) :
    Fintype.card (S.Events t) + (S.gates t).card = Fintype.card C + Fintype.card P := by
  have h := card_biUnion (s := S.gates t) (t := S.footprint)
    (fun _ ha _ hb => S.disjoint_gates ha hb)
  have two (b : S.Edge) : #(S.footprint b) = 2 := by simp [Scan.footprint]
  simp only [two, sum_const, smul_eq_mul] at h
  have b := card_le_univ ((S.gates t).biUnion S.footprint)
  rw [Fintype.card_sum] at b
  change Fintype.card (↥(S.gates t) ⊕ {w // w ∉ (S.gates t).biUnion S.footprint}) + _ = _
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_subtype_compl,
    Fintype.card_sum, Fintype.card_coe]
  omega

noncomputable local instance (S : Scan P C) :
    (a : Pulse) → Fintype (S.Occurrence a)
  | .inl _ => inferInstanceAs (Fintype (C ⊕ P))
  | .inr (.inl t) => inferInstanceAs (Fintype (S.Events t))
  | .inr (.inr _) => inferInstanceAs (Fintype (C ⊕ P))

private theorem scan_count (S : Scan P C) :
    (∑ a, Fintype.card (S.Occurrence a)) + Fintype.card S.Edge =
      10 * (Fintype.card C + Fintype.card P) := by
  have e : ∑ t, #(S.gates t) = Fintype.card S.Edge := by
    simpa [Scan.gates] using sum_card_fiberwise_eq_card_filter univ univ S.color
  have h := sum_congr (s₁ := univ) rfl (fun t _ => matching S t)
  rw [sum_add_distrib, e, sum_const, card_univ, smul_eq_mul,
    show Fintype.card Color = 8 by decide] at h
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  change (Fintype.card (C ⊕ P) +
    ((∑ t, Fintype.card (S.Events t)) + Fintype.card (C ⊕ P))) + _ = _
  rw [Fintype.card_sum]
  omega

noncomputable local instance (R : Round P Z X) : (b : Beat) → Fintype (R.Live b)
  | .inl _ => inferInstanceAs (Fintype P)
  | .inr (.inl a) => inferInstanceAs (Fintype (R.sz.Occurrence a))
  | .inr (.inr a) => inferInstanceAs (Fintype (R.sx.Occurrence a))

private theorem split_sum {A B U : Type} [Fintype A] [Fintype B] [Fintype U]
    (f : U ≃ A ⊕ B) : Fintype.card U = Fintype.card A + Fintype.card B := by
  rw [Fintype.card_congr f, Fintype.card_sum]

private theorem region (R : Round P Z X) (T : ℕ) :
    Fintype.card (R.Events T) = (T + 1) * (Fintype.card P +
      ((∑ a, Fintype.card (R.sz.Occurrence a)) + ∑ a, Fintype.card (R.sx.Occurrence a))) +
      Fintype.card P := by
  let e : R.Events T ≃ ((Σ p : Fin (T + 1) × Beat, R.Live p.2) ⊕ P) := Equiv.refl _
  rw [split_sum e, Fintype.card_sigma, Fintype.sum_prod_type]
  change (∑ _ : Fin (T + 1), ∑ b, Fintype.card (R.Live b)) + _ = _
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  rfl

private theorem exact_cost (R : Round P Z X) (T : ℕ) :
    Fintype.card (R.Events T) = (T + 1) * (Fintype.card P +
      ((10 * (Fintype.card Z + Fintype.card P) - Fintype.card R.sz.Edge) +
       (10 * (Fintype.card X + Fintype.card P) - Fintype.card R.sx.Edge))) +
      Fintype.card P := by
  rw [region, ← scan_count R.sz, ← scan_count R.sx, Nat.add_sub_cancel, Nat.add_sub_cancel]

-- The two distance-two patches carry ten data wires and four checks
-- per basis. Each ten-step scan has twelve CNOTs and 116 single-wire
-- operations. Two complete scan pairs plus the data wait cost 542.
example : Fintype.card ((pairRound 1).Events 1) = 542 := by
  rw [exact_cost]
  decide

-- At distance three the pair has 26 data wires and 12 checks per
-- basis. Three repetitions and the wait use 2144 real occurrences.
example : Fintype.card ((pairRound 2).Events 2) = 2144 := by
  rw [exact_cost]
  decide

open LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Syndrome

-- The first factory growth stage has two distinct ledgers, one for
-- the intermediate rectangle and one for the larger square.
example : Fintype.card (LayoutTable.growth 0).Event = 440 + 719 := by
  let e : (LayoutTable.growth 0).Event ≃
      (rectRound 2 1).Events 1 ⊕ (rectRound 2 2).Events 1 := Equiv.refl _
  rw [split_sum e]
  exact congrArg₂ Nat.add (by rw [exact_cost]; decide) (by rw [exact_cost]; decide)

section Feedthrough

open Matrix LatticeSurgery LatticeSurgery.Seam SurfaceComputation

-- One Y (up to phase) before the closing data Hadamard in the X scan.
-- Moving it to the input changes *both* effective report masks, including
-- the mask of the earlier Z scan. No physical report is selected afterwards.
private def closing (v : P → F2) : Pattern P Z X
  | .inl q, .inr (.inr (.inr (.inr _))) => ((v q, v q), 0)
  | _, _ => 0

omit [DecidableEq P] [DecidableEq Z] [DecidableEq X] in
private theorem masks (R : Round P Z X) (v : P → F2) :
    R.dataX (closing v) = v ∧ R.dataZ (closing v) = v ∧
      R.zFlip (closing v) = R.sz.check *ᵥ v ∧ R.xFlip (closing v) = R.sx.check *ᵥ v := by
  let f := xDraw (closing (Z := Z) (X := X) v)
  have z : zDraw (closing (Z := Z) (X := X) v) = 0 := by
    funext w a
    cases w <;> rfl
  have h (a : Pulse) (ha : a ≠ last) : R.sx.hit f a = 0 := by
    have g (w : X ⊕ P) : f w a = 0 := by
      rcases a with _|t|u
      · cases w <;> rfl
      · cases w <;> rfl
      · exact (ha rfl).elim
    have k (w : X ⊕ P) : R.sx.mark f a w = 0 := by simp [Scan.mark, g]
    simp [Scan.hit, k]
    rfl
  have b (ts : List Color) : R.sx.track f ts = 0 := by
    induction ts with
    | nil => rw [Scan.track, h _ (by decide), Frame.update_zero]
    | cons t ts ih =>
      rw [Scan.track, h _ (by simp [link, last]), Frame.update_zero, ih]
  have l : R.sx.hit f last = ⟨v, v, 0, 0⟩ := by
    have e (w : X ⊕ P) := (R.sx.endpoint_marks f w).2
    simp only [Scan.hit, e]
    rfl
  have d : R.sx.frame f = ⟨v, v, R.sx.check *ᵥ v, 0⟩ := by
    rw [Scan.frame, b, l]
    change (⟨0 + v, 0 + v + R.sx.checkᵀ *ᵥ 0, 0 + 0 + R.sx.check *ᵥ v,
      0 + (0 : P → F2) ⬝ᵥ v + (0 : X → F2) ⬝ᵥ (0 + 0 + R.sx.check *ᵥ v)⟩ : Frame P X) = _
    simp
  have a : beforeX (closing (Z := Z) (X := X) v) = 0 := rfl
  have c : beforeZ (closing (Z := Z) (X := X) v) = 0 := rfl
  unfold f at d
  simp only [Round.dataX, Round.dataZ, Round.scanX, Round.scanZ, Round.zFlip, Round.xFlip,
    a, c, z, Scan.frame_zero, d]
  exact ⟨(add_zero _).trans (add_zero _), (add_zero _).trans (add_zero _), zero_add _, trivial⟩

example (m : ℕ) (w : Vertex (Patches m) (OldZ m) (SurfaceMergeXCheck m)) (t : Beat) :
    closing (Pi.single (MemoryDraw.corner m) 1) w t ≠ 0 ↔
      w = .inl (MemoryDraw.corner m) ∧ t = xBeat last := by
  rcases w with q|c|c <;> rcases t with _|a|(_|b|_) <;>
    simp [closing, xBeat, last, Pi.single_apply]

example (m : ℕ) :
    let R := pairRound (m + 1)
    let f : Pattern (Patches (m + 1)) (OldZ (m + 1)) (SurfaceMergeXCheck (m + 1)) :=
      closing (Pi.single (MemoryDraw.corner (m + 1)) 1)
    R.zFlip f (MemoryDraw.checkCorner m) = 1 ∧ R.xFlip f (.inl (0, 0)) = 1 := by
  intro R f
  obtain ⟨_, _, u, v⟩ := masks R (Pi.single (MemoryDraw.corner (m + 1)) 1)
  unfold f
  rw [u, v]
  simp [R, pairRound, mulVec, dotProduct_single, MemoryDraw.corner, MemoryDraw.checkCorner,
    mergePatchHX, surfaceMergeHX, capH, hgpHX, openRepCheck]

end Feedthrough

end SurfaceSyndromeLedgerTest

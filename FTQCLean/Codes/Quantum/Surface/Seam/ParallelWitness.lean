/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.ParallelTape

/-!
# A connected failure witness charged to physical surgery locations

For the detector decoder of #58, a wrong nonzero incoming parity branch
forces a connected set C of effective data/report slots of size at least
min(m+1,T+1). Each physical operation reaches at most four such slots, so
at least |C|/8 distinct, physically located faults meet C. Its inverse
neighborhood also has size O(|C|), uniformly in both space and time.
-/

open Finset Matrix
open LatticeSurgery.Seam.Noise (DataBits)
open LatticeSurgery.Seam.CircuitNoise (SplitFaults)

namespace LatticeSurgery.Seam.Parallel

variable {m T : ℕ}

abbrev Bit (m : ℕ) := Data m ⊕ Check m
abbrev Place (m T : ℕ) := Fin (T + 1) × Slot m
abbrev EffectiveSlot (m T : ℕ) := Time.Detector.Slot m T

def bitsAt : Site m → Finset (Bit m)
  | .inl j => {.inr j}
  | .inr q => insert (.inl q) ((F2.support ((surfaceMergeHZ m).col q)).image Sum.inr)

def spread (l : Slot m) := (touch l).biUnion bitsAt

private theorem data_card (q : Data m) : #(bitsAt (.inr q)) ≤ 3 :=
  (card_insert_le ..).trans
    (Nat.add_le_add_right (card_image_le.trans (surfaceMerge_colWeightLe_Z m q)) 1)

theorem spread_card (l : Slot m) : #(spread l) ≤ 4 := by
  have one (w : Site m) : #(bitsAt w) ≤ 4 := by
    cases w with
    | inl => simp [bitsAt]
    | inr q => exact (data_card q).trans (by decide)
  rcases l with w|(⟨d,b|w⟩|w|j)
  all_goals try simpa [spread,touch] using one _
  simp only [spread,touch,footprint,biUnion_insert,singleton_biUnion]
  apply (card_union_le _ _).trans
  simpa only [bitsAt,card_singleton] using Nat.add_le_add_left (data_card (wire b.val)) 1

def stamp (i : Fin (T + 1)) : Bit m → EffectiveSlot m T :=
  Sum.elim (fun q => .inl (.inl (i,q))) (fun j => .inl (.inr (i,j)))

open scoped Classical in
noncomputable def reaches (p : Place m T) : Finset (EffectiveSlot m T) :=
  (spread p.2).image (stamp (m := m) p.1)

theorem reaches_card (p : Place m T) : #(reaches p) ≤ 4 := by
  classical
  exact card_image_le.trans (spread_card _)

noncomputable def pulse (f : Mark m) : Bit m → F2 :=
  Sum.elim (dataX f.1 f.2) (current f.1 f.2 + later f.1 f.2)

private theorem pulse_off (f : Mark m) (u : Bit m) (away : u ∉ spread f.1) : pulse f u = 0 := by
  have quiet (w : Site m) (h : u ∈ bitsAt w) : w ∉ touch f.1 :=
    fun hit => away (mem_biUnion.mpr ⟨w,hit,h⟩)
  cases u with
  | inl q => exact x_off _ _ _ (quiet (.inr q) (mem_insert_self ..))
  | inr j =>
    have anc := quiet (.inl j) (mem_singleton_self _)
    have dx (q : Data m) (h : surfaceMergeHZ m j q = 1) : dataX f.1 f.2 q = 0 := by
      apply x_off _ _ _ (quiet (.inr q) _)
      apply mem_insert_of_mem
      have nz : surfaceMergeHZ m j q ≠ 0 := by rw [h]; decide
      exact mem_image.mpr ⟨j,F2.mem_support.mpr nz,rfl⟩
    have fut := delta_local ticks _ j dx
    rw [delta_all] at fut
    change current f.1 f.2 j + later f.1 f.2 j = 0
    simp [current,later,delta_local _ _ j dx,report_off _ _ _ anc,x_off _ _ _ anc,fut]

private theorem sum_pulse (fs : List (Mark m)) :
    (fs.map pulse).sum = Sum.elim (dataSum fs) (curSum fs + surfaceMergeHZ m *ᵥ dataSum fs) := by
  induction fs with
  | nil => funext w; cases w <;> simp [curSum,dataSum]
  | cons f fs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    funext u
    cases u with
    | inl q => rfl
    | inr j =>
      change (current f.1 f.2 j + later f.1 f.2 j) + (curSum fs j + (surfaceMergeHZ m *ᵥ _) j) =
        (current f.1 f.2 j + curSum fs j) + (surfaceMergeHZ m *ᵥ (dataX f.1 f.2 + dataSum fs)) j
      rw [mulVec_add,Pi.add_apply]
      unfold later
      abel

private def nearBit : Bit m → Finset (Site m)
  | .inl q => {.inr q}
  | .inr j => neighborhood j

private theorem near_of_bit (w : Site m) (u : Bit m) (hit : u ∈ bitsAt w) : w ∈ nearBit u := by
  rcases w with j|q <;> rcases u with x|k
  · simp [bitsAt] at hit
  · obtain rfl := Sum.inr.inj (mem_singleton.mp hit)
    exact mem_insert_self ..
  · have eq : x = q := by simpa [bitsAt] using hit
    subst x
    exact mem_singleton_self _
  · obtain ⟨r,h,eq⟩ := mem_image.mp (mem_insert.mp hit |>.resolve_left (by simp))
    obtain rfl := Sum.inr.inj eq
    apply mem_insert_of_mem
    have nz := F2.mem_support.mp h
    change surfaceMergeHZ m r q ≠ 0 at nz
    exact mem_image.mpr ⟨q,F2.mem_support.mpr nz,rfl⟩

open scoped Classical in
noncomputable def pool : EffectiveSlot m T → Finset (Place m T)
  | .inl (.inl (i,q)) => (incident (nearBit (.inl q))).image (i,·)
  | .inl (.inr (i,j)) => (candidates j).image (i,·)
  | .inr _ => ∅

theorem pool_card (v : EffectiveSlot m T) : #(pool v) ≤ 75 := by
  classical
  rcases v with (⟨i,q⟩|⟨i,j⟩)|q
  · simp only [pool,nearBit]
    have b := incident_card ({.inr q} : Finset (Site m))
    rw [card_singleton,Nat.mul_one] at b
    exact card_image_le.trans (b.trans (by decide))
  · simp only [pool]
    exact card_image_le.trans (candidates_card j)
  · simp [pool]

theorem mem_pool (p : Place m T) (v : EffectiveSlot m T) (hit : v ∈ reaches p) : p ∈ pool v := by
  classical
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hit
  obtain ⟨w,hw,z⟩ := mem_biUnion.mp hu
  have h := incident_of_touch _ p.2 w (near_of_bit w u z) hw
  cases u <;> exact mem_image.mpr ⟨p.2,h,rfl⟩

open scoped Classical in
/-- A connected effective cluster of size n has at most 75n candidate
physical sources, independently of the number of simultaneous faults. -/
theorem pool_union_card (C : Finset (EffectiveSlot m T)) : #(C.biUnion pool) ≤ 75 * C.card := by
  classical
  rw [Nat.mul_comm]
  exact card_biUnion_le_card_mul _ _ 75 (fun v _ => pool_card v)

/-- Only marks with a nonzero effective data or report increment are
counted. Multiple marks on the same physical location count at most once. -/
noncomputable def sources (fs : History m T) : Finset (Place m T) := by
  classical
  exact univ.biUnion fun i =>
    (((fs i).filter (fun f => decide (pulse f ≠ 0))).map (fun f => (i,f.1))).toFinset

/-- Every nonzero effective increment comes from a physical source in that round. -/
theorem exists_source_of_mem_support (fs : History m T) (v : EffectiveSlot m T)
    (hit : v ∈ F2.support (Time.Detector.pack (effective fs))) :
    ∃ p ∈ sources fs, v ∈ reaches p := by
  classical
  have atBit (i : Fin (T + 1)) (u : Bit m) (nz : ((fs i).map pulse).sum u ≠ 0) :
      ∃ p ∈ sources fs, stamp i u ∈ reaches p := by
    have one : ∃ f ∈ fs i, pulse f u ≠ 0 := by
      by_contra! none
      apply nz
      generalize h : fs i = xs at none ⊢
      clear h
      induction xs with
      | nil => rfl
      | cons f xs ih =>
        change pulse f u + (xs.map pulse).sum u = 0
        rw [none f (by simp),zero_add]
        exact ih (fun a ha => none a (by simp [ha]))
    obtain ⟨f,hf,hv⟩ := one
    refine ⟨(i,f.1),mem_biUnion.mpr ⟨i,mem_univ _,?_⟩,mem_image.mpr ⟨u,?_,rfl⟩⟩
    · apply List.mem_toFinset.mpr
      apply List.mem_map.mpr
      have nz : pulse f ≠ 0 := fun z => hv (congrFun z u)
      exact ⟨f,List.mem_filter.mpr ⟨hf,by simpa using nz⟩,rfl⟩
    · by_contra miss
      exact hv (pulse_off f u miss)
  rw [F2.mem_support] at hit
  rcases v with (⟨i,q⟩|⟨i,j⟩)|q
  · apply atBit i (.inl q)
    rw [sum_pulse]
    exact hit
  · apply atBit i (.inr j)
    rw [sum_pulse]
    exact hit
  · exact (hit rfl).elim

open scoped Classical in
def touching (C : Finset (EffectiveSlot m T)) (p : Place m T) : Prop :=
  ∃ v ∈ C, v ∈ reaches p

open scoped Classical in
/-- Deterministic witness for the raw input sector of the actual circuit
with simultaneous located faults, including arbitrary noisy terminal split.
C is connected in the effective detector graph. The last inequality counts
distinct physical faults. -/
theorem physical_witness (fs : History m T) (o : Time.Tape m T) (h : SplitFaults m)
    (t : Fin m → F2) (b : F2) {ψ : Early.Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace)
    (branch : protocol fs o h t *ᵥ (Split.parityProj m b *ᵥ ψ) ≠ 0)
    (wrong : Time.Detector.localDecode o ≠ b) :
    ∃ C : Finset (EffectiveSlot m T), Time.Detector.Witness (Time.Detector.pack (effective fs))
      (Time.Detector.pack (Time.Detector.correction o)) C ∧
      C.card ≤ 8 * ((sources fs).filter (touching C)).card := by
  classical
  obtain ⟨s,rfl,rfl⟩ := physical_tape fs o h t b enc branch
  obtain ⟨C,wit⟩ := Time.Detector.local_witness _ s wrong
  refine ⟨C,wit,?_⟩
  let actual := (sources fs).filter (touching C)
  have sub : C ∩ F2.support (Time.Detector.pack (effective fs)) ⊆ actual.biUnion reaches := by
    intro v hv
    obtain ⟨p,hp,hit⟩ := exists_source_of_mem_support fs v (mem_inter.mp hv).2
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,v,(mem_inter.mp hv).1,hit⟩,hit⟩
  have size := (card_le_card sub).trans (card_biUnion_le_card_mul actual reaches 4
    (fun p _ => reaches_card p))
  have half := wit.half
  change C.card ≤ 8 * actual.card
  omega

/-- A conservative finite-radius consequence for the existing detector
decoder. Even with arbitrary final split faults, a wrong decoded incoming
sector has zero unnormalized amplitude on every encoded reference column. -/
theorem strict_radius {R : Type} (Ψ : Matrix (Early.Word m) R ℂ)
    (enc : ∀ j, Ψ.col j ∈ (incoming m).codeSpace) (fs : History m T) (o : Time.Tape m T)
    (h : SplitFaults m) (t : Fin m → F2) (b : F2)
    (small : 8 * (sources fs).card < Time.distance m T) (wrong : Time.Detector.localDecode o ≠ b) :
    protocol fs o h t * (Split.parityProj m b * Ψ) = 0 := by
  classical
  ext y j
  have zero : protocol fs o h t *ᵥ (Split.parityProj m b *ᵥ Ψ.col j) = 0 := by
    by_contra nz
    obtain ⟨C,w,paid⟩ := physical_witness fs o h t b (enc j) nz wrong
    have le := card_filter_le (sources fs) (touching C)
    have dist := w.size
    omega
  rw [← Matrix.mul_assoc]
  rw [Matrix.mulVec_mulVec] at zero
  exact congrFun zero y

end LatticeSurgery.Seam.Parallel

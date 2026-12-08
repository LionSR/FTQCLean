/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceSeamSerialExposure

/-!
# Physical matching layers for the combined open-seam Z scan

One target per measured row stays live from a common preparation to a common
read. The original four seam layers run first. In each of the two inherited
checkerboard batches, equal geometric ports of the actual patch rows run together.
Short rows wait at the missing ports. No inherited row acts on a bridge.
-/

open Finset Matrix ManyBody QuantumCircuit
open LatticeSurgery.Seam.CircuitNoise (oldMask rowColor batch_disjoint)

namespace LatticeSurgery.Seam.Parallel

variable {m : ℕ}

abbrev Check (m : ℕ) := SurfaceMergeZCheck m
abbrev Site (m : ℕ) := Check m ⊕ Data m
instance (m : ℕ) : DecidableEq (Site m) := inferInstanceAs (DecidableEq (Check m ⊕ Data m))

abbrev OldBond (m : ℕ) := (j : OldZ m) × {q : Data m // oldMask j q = 1}
abbrev Bond (m : ℕ) := Link m ⊕ OldBond m
abbrev Tick := Fin 4 ⊕ (Fin 2 × Fin 4)

def row : Bond m → Check m
  | .inl b => .inr (target b)
  | .inr b => .inl b.1

def wire : Bond m → Data m
  | .inl b => control b
  | .inr b => b.2.val

private def phaseNum : Phase → Fin 4
  | .left => 0 | .right => 1 | .upper => 2 | .lower => 3

private theorem phaseNum_inj : Function.Injective phaseNum := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

private def patchPort (j : Fin (m + 1) × Fin m) : SurfaceQubit m → Fin 4
  | .inl (_,c) => if c.val = j.2.val then 0 else 1
  | .inr (r,_) => if r.val = j.1.val then 2 else 3

private theorem patch_unique (j : Fin (m + 1) × Fin m) (x y : SurfaceQubit m)
    (hx : hgpHZ (openRepCheck m) (openRepCheck m) j x = 1)
    (hy : hgpHZ (openRepCheck m) (openRepCheck m) j y = 1)
    (same : patchPort j x = patchPort j y) : x = y := by
  rcases j with ⟨a,b⟩
  rcases x with ⟨r,c⟩|⟨r,c⟩ <;> rcases y with ⟨i,k⟩|⟨i,k⟩ <;>
    simp only [hgpHZ_apply_inl,hgpHZ_apply_inr,openRepCheck,Matrix.of_apply] at hx hy <;>
    split_ifs at hx hy <;> try contradiction
  all_goals simp only [patchPort] at same
  all_goals split_ifs at same <;> try contradiction
  all_goals simp_all [Prod.ext_iff,Fin.ext_iff]
  all_goals omega

def position (b : OldBond m) : Fin 4 :=
  match b.2.val with
  | .inl p => patchPort (b.1.elim id id) (p.elim id id)
  | .inr _ => 0

private theorem port_unique (j : OldZ m) (x y : {q : Data m // oldMask j q = 1})
    (same : position ⟨j, x⟩ = position ⟨j, y⟩) : x = y := by
  apply Subtype.ext
  rcases x with ⟨(x|x)|x,hx⟩ <;> rcases y with ⟨(y|y)|y,hy⟩ <;> rcases j with j|j <;>
    simp only [oldMask,Persistent.zMask,Matrix.row_apply,surfaceMergeHZ,Matrix.of_apply] at hx hy
  all_goals try first | exact (zero_ne_one hx).elim | exact (zero_ne_one hy).elim
  all_goals simp only [position,Sum.elim_inl,Sum.elim_inr] at same
  all_goals simp [patch_unique j x y hx hy same]

def tick : Bond m → Tick
  | .inl b => .inl (phaseNum (phase b))
  | .inr b => .inr (rowColor b.1,position b)

private theorem bond_unique {a b : Bond m} (time : tick a = tick b)
    (hit : row a = row b ∨ wire a = wire b) : a = b := by
  rcases a with a|⟨j,x⟩ <;> rcases b with b|⟨k,y⟩ <;>
    simp only [tick,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,Prod.mk.injEq] at time
  · exact congrArg Sum.inl (slots (phaseNum_inj time) (by simpa [row,wire] using hit))
  · have eq : j = k := by
      rcases hit with h|h
      · exact Sum.inl.inj h
      · by_contra ne
        have d := disjoint_left.mp (batch_disjoint j k ne time.1)
        have hx : x.val ∈ F2.support (oldMask j) :=
          F2.mem_support.mpr (by rw [x.property]; decide)
        apply d hx
        rw [show x.val = y.val from h,F2.mem_support,y.property]
        decide
    subst k
    cases port_unique j x y time.2
    rfl

def footprint (b : Bond m) : Finset (Site m) := {Sum.inl (row b),Sum.inr (wire b)}

def grid (m : ℕ) : Geometry (Site m) where
  Cell := Bond m
  cell := footprint
  cost _ := 1

def gates (d : Tick) : Finset (Bond m) := univ.filter (tick · = d)

private theorem occupied {d : Tick} {b : Bond m} (h : b ∈ gates d) : tick b = d :=
  (mem_filter.mp h).2

theorem disjoint_gates {d : Tick} {a b : Bond m} (ha : a ∈ gates d) (hb : b ∈ gates d)
    (ne : a ≠ b) : Disjoint (footprint a) (footprint b) := by
  rw [disjoint_left]
  rintro (j|q) h k
  · simp only [footprint,mem_insert,mem_singleton,Sum.inl.injEq,reduceCtorEq,or_false] at h k
    exact ne (bond_unique ((occupied ha).trans (occupied hb).symm) (.inl (h.symm.trans k)))
  · simp only [footprint,mem_insert,mem_singleton,Sum.inr.injEq,reduceCtorEq,false_or] at h k
    exact ne (bond_unique ((occupied ha).trans (occupied hb).symm) (.inr (h.symm.trans k)))

abbrev Register (m : ℕ) : Site m → Type := fun _ => F2

private def cnot (b : Bond m) : KrausGate (footprint b) (Register m) (Register m) :=
  .single fun y x =>
    let j := ⟨Sum.inl (row b),by simp [footprint]⟩
    let q := ⟨Sum.inr (wire b),by simp [footprint]⟩
    if y j = x j + x q ∧ y q = x q then 1 else 0

def stage (m : ℕ) (d : Tick) :
    Layer (grid m) KrausGate (Register m) (Register m) where
  cells := gates d
  pairwiseDisjoint _ ha _ hb ne := disjoint_gates ha hb ne
  gate b := cnot b.val
  onsite _ := .single 1

def increment (d : Tick) (x : Data m → F2) : Check m → F2 :=
  ∑ b ∈ gates d, Pi.single (row b) (x (wire b))

def step (d : Tick) (x : Site m → F2) : Site m → F2 :=
  Sum.elim (fun j => x (.inl j) + increment d (x ∘ Sum.inr) j) (x ∘ Sum.inr)

private theorem increment_at (d : Tick) (x : Data m → F2) (b : Bond m) (hb : b ∈ gates d) :
    increment d x (row b) = x (wire b) := by
  rw [increment,Finset.sum_apply,sum_eq_single b,Pi.single_eq_same]
  · intro a ha ne
    exact Pi.single_eq_of_ne (fun eq => ne (bond_unique ((occupied ha).trans
      (occupied hb).symm) (.inl eq.symm))) _
  · exact fun h => (h hb).elim

private theorem step_free (d : Tick) (x : Site m → F2) (w : (stage m d).Free) :
    step d x w = x w := by
  rcases w with ⟨r|q,h⟩
  · change _ + increment d _ r = _
    rw [increment,Finset.sum_apply,sum_eq_zero,add_zero]
    intro b hb
    apply Pi.single_eq_of_ne
    intro eq
    exact h (mem_biUnion.mpr ⟨b,hb,by simp [grid,footprint,eq]⟩)
  · rfl

private abbrev gateOK (x y : Site m → F2) (b : Bond m) :=
  y (.inl (row b)) = x (.inl (row b)) + x (.inr (wire b)) ∧
    y (.inr (wire b)) = x (.inr (wire b))

private theorem step_iff (d : Tick) (x y : Site m → F2) :
    y = step d x ↔ (∀ b : gates d, gateOK x y b.val) ∧ (∀ w : (stage m d).Free, y w = x w) := by
  constructor
  · rintro rfl
    exact ⟨fun b => ⟨congrArg (_ + ·) (increment_at d _ _ b.2),rfl⟩,step_free d x⟩
  · rintro ⟨g,f⟩
    funext w
    by_cases h : w ∈ (stage m d).cells.biUnion (grid m).cell
    · obtain ⟨b,hb,hw⟩ := mem_biUnion.mp h
      change w ∈ footprint b at hw
      rcases mem_insert.mp hw with rfl | hw
      · exact (g ⟨b,hb⟩).1.trans (congrArg (x (.inl (row b)) + ·)
          (increment_at d (x ∘ Sum.inr) b hb)).symm
      · obtain rfl := mem_singleton.mp hw
        exact (g ⟨b,hb⟩).2
    · exact (f ⟨w,h⟩).trans (step_free d x ⟨w,h⟩).symm

theorem stage_kraus (d : Tick) (i : (stage m d).Index) (y x : Site m → F2) :
    (stage m d).kraus KrausGate.ev i y x = if y = step d x then 1 else 0 := by
  rw [Layer.kraus_apply]
  change (∏ b : (gates d : Finset (Bond m)), if gateOK x y b.val then (1 : ℂ) else 0) *
    (∏ w : (stage m d).Free, (1 : Matrix F2 F2 ℂ) (y w) (x w)) = _
  simp only [Matrix.one_apply,Fintype.prod_boole]
  by_cases h : y = step d x
  · obtain ⟨g,f⟩ := (step_iff d x y).mp h
    simp only [ite_eq_left g,ite_eq_left f,ite_eq_left h,one_mul]
  · have bad := mt (step_iff d x y).mpr h
    rw [ite_eq_right h]
    by_cases g : ∀ b : (gates d : Finset (Bond m)), gateOK x y b.val
    · rw [ite_eq_left g,ite_eq_right (fun f => bad ⟨g,f⟩),one_mul]
    · rw [ite_eq_right g,zero_mul]

/-- Four seam interactions, then four interactions of each checkerboard color. -/
def ticks : List Tick := (List.finRange 4).map Sum.inl ++
  (List.finRange 2).flatMap fun c => (List.finRange 4).map (fun k => Sum.inr (c,k))

theorem ticks_perm : ticks.Perm (Finset.univ : Finset Tick).toList := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · decide
  · exact nodup_toList _
  · ext t
    rcases t with i|⟨c,k⟩ <;> simp [ticks]

theorem bond_entry (b : Bond m) : surfaceMergeHZ m (row b) (wire b) = 1 := by
  rcases b with (r|r|i|i)|⟨j,q⟩
  all_goals first | exact ‹{v // oldMask _ v = 1}›.property |
    simp [row,wire,target,control,surfaceMergeHZ,openRepCheck]

private theorem old_entry (j : OldZ m) (q : Data m) :
    (∑ b : OldBond m, if b.2.val = q then (if b.1 = j then (1 : F2) else 0) else 0) =
      oldMask j q := by
  rcases F2.eq_zero_or_eq_one (oldMask j q) with z|one
  · rw [z]
    apply sum_eq_zero
    rintro ⟨k,v⟩ _
    split_ifs with hv hj
    · change k = j at hj
      subst k
      exact False.elim (zero_ne_one (z.symm.trans (hv ▸ v.property)))
    all_goals rfl
  · rw [one,sum_eq_single (⟨j,⟨q,one⟩⟩ : OldBond m)]
    · simp
    · rintro ⟨k,v⟩ _ ne
      split_ifs with hv hj
      · change k = j at hj
        subst k
        exact (ne (Sigma.ext rfl (heq_of_eq (Subtype.ext hv)))).elim
      all_goals rfl
    · simp

private theorem summed_entry (j : Check m) (q : Data m) :
    (∑ b : Bond m, if wire b = q then (if row b = j then (1 : F2) else 0) else 0) =
      surfaceMergeHZ m j q := by
  rw [Fintype.sum_sum_type]
  rcases j with j|r
  · simpa [wire,row,oldMask,Persistent.zMask,Matrix.row_apply] using old_entry j q
  · simpa [wire,row] using incidence r q

def delta (ds : List Tick) (x : Data m → F2) : Check m → F2 :=
  (ds.map (fun d => increment d x)).sum

theorem delta_all (x : Data m → F2) : delta ticks x = surfaceMergeHZ m *ᵥ x := by
  rw [delta,(ticks_perm.map _).sum_eq,Finset.sum_map_toList]
  simp only [increment,gates,sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  funext j
  simp only [Finset.sum_apply,mulVec,dotProduct,← summed_entry,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp [ite_mul,Pi.single_apply,eq_comm]

theorem delta_add (ds : List Tick) (x y : Data m → F2) :
    delta ds (x + y) = delta ds x + delta ds y := by
  induction ds with
  | nil => simp [delta]
  | cons d ds ih =>
    have lin : increment d (x+y) = increment d x + increment d y := by
      simp [increment,Pi.single_add,sum_add_distrib]
    change increment d (x+y) + delta ds (x+y) = _ + _
    rw [lin,ih]
    change _ = (increment d x + delta ds x) + (increment d y + delta ds y)
    abel

/-- No suffix of the physical scan can move X from a nonincident data
wire to the specified ancilla. -/
theorem delta_local (ds : List Tick) (x : Data m → F2) (j : Check m)
    (off : ∀ q, surfaceMergeHZ m j q = 1 → x q = 0) : delta ds x j = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change increment d x j + delta ds x j = 0
    rw [ih,add_zero,increment,Finset.sum_apply]
    apply sum_eq_zero
    intro b _
    by_cases h : row b = j
    · rw [off _ (h ▸ bond_entry b),Pi.single_zero,Pi.zero_apply]
    · exact Pi.single_eq_of_ne (Ne.symm h) _

end LatticeSurgery.Seam.Parallel

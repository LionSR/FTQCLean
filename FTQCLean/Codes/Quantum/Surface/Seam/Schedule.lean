/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery
import QICLean.Circuit.Core.Parallel

/-!
# Four local CNOT matchings for the side-by-side unrotated ZZ seam

Each seam row has a fresh check target. Its controls are the two facing
patch boundary qubits and its incident bridge qubits. The open ends omit
the missing bridge. This realizes the seam rows of `surfaceMergeHZ`.
-/

open Finset ManyBody Matrix QuantumCircuit

namespace LatticeSurgery.Seam

abbrev Row (m : ℕ) := Fin (m + 1)
abbrev Data (m : ℕ) := SurfaceMergeQubit m
abbrev Wire (m : ℕ) := Row m ⊕ Data m
abbrev Link (m : ℕ) := Row m ⊕ (Row m ⊕ (Fin m ⊕ Fin m))

inductive Phase | left | right | upper | lower
  deriving DecidableEq, Repr

variable {m : ℕ}

def phase : Link m → Phase
  | .inl _ => .left
  | .inr (.inl _) => .right
  | .inr (.inr (.inl _)) => .upper
  | .inr (.inr (.inr _)) => .lower

def target : Link m → Row m
  | .inl r | .inr (.inl r) => r
  | .inr (.inr (.inl i)) => i.castSucc
  | .inr (.inr (.inr i)) => i.succ

def control : Link m → Data m
  | .inl r => .inl (.inl (.inl (r, Fin.last m)))
  | .inr (.inl r) => .inl (.inr (.inl (r, 0)))
  | .inr (.inr (.inl i)) | .inr (.inr (.inr i)) => .inr i

instance (m : ℕ) : DecidableEq (Data m) := inferInstanceAs (DecidableEq ((_ ⊕ _) ⊕ Fin m))
instance (m : ℕ) : DecidableEq (Wire m) := inferInstanceAs (DecidableEq (Row m ⊕ Data m))

def cell (b : Link m) : Finset (Wire m) := {Sum.inl (target b), Sum.inr (control b)}

def geometry (m : ℕ) : Geometry (Wire m) where
  Cell := Link m
  cell := cell
  cost _ := 1

theorem slots {a b : Link m} (hp : phase a = phase b)
    (hit : target a = target b ∨ control a = control b) : a = b := by
  rcases a with a | (a | (a | a)) <;> rcases b with b | (b | (b | b)) <;>
    simp_all [phase,target,control]

theorem cell_disjoint {a b : Link m} (hp : phase a = phase b) (ne : a ≠ b) :
    Disjoint (cell a) (cell b) := by
  rw [disjoint_left]
  rintro (r|q) ha hb
  · simp only [cell,mem_insert,mem_singleton,Sum.inl.injEq,reduceCtorEq,or_false] at ha hb
    exact ne (slots hp (.inl (ha.symm.trans hb)))
  · simp only [cell,mem_insert,mem_singleton,Sum.inr.injEq,reduceCtorEq,false_or] at ha hb
    exact ne (slots hp (.inr (ha.symm.trans hb)))

abbrev System (m : ℕ) : Wire m → Type := fun _ => F2

private def cnot (b : Link m) : KrausGate (cell b) (System m) (System m) :=
  .single fun y x =>
    let a := ⟨Sum.inl (target b), by simp [cell]⟩
    let q := ⟨Sum.inr (control b), by simp [cell]⟩
    if y a = x a + x q ∧ y q = x q then 1 else 0

def active (d : Phase) : Finset (Link m) := univ.filter fun b => phase b = d

private theorem mem_phase {d : Phase} {b : Link m} (h : b ∈ active d) : phase b = d :=
  (Finset.mem_filter.mp h).2

def layer (m : ℕ) (d : Phase) : Layer (geometry m) KrausGate (System m) (System m) where
  cells := active d
  pairwiseDisjoint a ha b hb ne := by
    exact cell_disjoint ((mem_phase ha).trans (mem_phase hb).symm) ne
  gate b := cnot b.val
  onsite _ := .single 1

def increment (d : Phase) (x : Data m → F2) : Row m → F2 :=
  ∑ b ∈ active d, Pi.single (target b) (x (control b))

def step (d : Phase) (x : Wire m → F2) : Wire m → F2 :=
  Sum.elim (fun r => x (.inl r) + increment d (x ∘ Sum.inr) r) (x ∘ Sum.inr)

private theorem increment_at (d : Phase) (x : Data m → F2) (b : Link m) (h : b ∈ active d) :
    increment d x (target b) = x (control b) := by
  rw [increment,Finset.sum_apply,sum_eq_single b,Pi.single_eq_same]
  · intro a ha ne
    exact Pi.single_eq_of_ne (fun eq => ne (slots ((mem_filter.mp ha).2.trans
      (mem_filter.mp h).2.symm) (.inl eq.symm))) _
  · exact fun hn => False.elim (hn h)

private theorem step_free (d : Phase) (x : Wire m → F2) (w : (layer m d).Free) :
    step d x w = x w := by
  rcases w with ⟨r|q,h⟩
  · change _ + increment d _ r = _
    rw [increment,Finset.sum_apply,sum_eq_zero,add_zero]
    intro b hb
    apply Pi.single_eq_of_ne
    intro eq
    exact h (mem_biUnion.mpr ⟨b,hb, by simp [geometry,cell,eq]⟩)
  · rfl

private abbrev gateOK (x y : Wire m → F2) (b : Link m) :=
  y (.inl (target b)) = x (.inl (target b)) + x (.inr (control b)) ∧
    y (.inr (control b)) = x (.inr (control b))

private theorem step_iff (d : Phase) (x y : Wire m → F2) :
    y = step d x ↔
      (∀ b : (active d : Finset (Link m)), gateOK x y b) ∧
      (∀ w : (layer m d).Free, y w = x w) := by
  constructor
  · rintro rfl
    exact ⟨fun b => ⟨congrArg (_ + ·) (increment_at d _ _ b.property),rfl⟩,step_free d x⟩
  · rintro ⟨g,f⟩
    funext w
    by_cases h : w ∈ (layer m d).cells.biUnion (geometry m).cell
    · obtain ⟨b,hb,hw⟩ := mem_biUnion.mp h
      change w ∈ cell b at hw
      rcases mem_insert.mp hw with rfl | hw
      · exact (g ⟨b,hb⟩).1.trans (congrArg (x (.inl (target b)) + ·)
          (increment_at d (x ∘ Sum.inr) b hb)).symm
      · obtain rfl := mem_singleton.mp hw
        exact (g ⟨b,hb⟩).2
    · exact (f ⟨w,h⟩).trans (step_free d x ⟨w,h⟩).symm

/-- The actual parallel two-site CNOT gates induce precisely one parity
addition at each occupied target. Every free site is an identity. -/
theorem layer_kraus (d : Phase) (p : (layer m d).Index) (y x : Wire m → F2) :
    (layer m d).kraus KrausGate.ev p y x = if y = step d x then 1 else 0 := by
  rw [Layer.kraus_apply]
  change (∏ b : (active d : Finset (Link m)), if gateOK x y b then (1 : ℂ) else 0) *
    (∏ w : (layer m d).Free, (1 : Matrix F2 F2 ℂ) (y w) (x w)) = _
  simp only [Matrix.one_apply,Fintype.prod_boole]
  by_cases h : y = step d x
  · obtain ⟨g,f⟩ := (step_iff d x y).mp h
    simp only [ite_eq_left g,ite_eq_left f,ite_eq_left h,one_mul]
  · have bad := mt (step_iff d x y).mpr h
    rw [ite_eq_right h]
    by_cases g : ∀ b : (active d : Finset (Link m)), gateOK x y b
    · rw [ite_eq_left g,ite_eq_right (fun f => bad ⟨g,f⟩),one_mul]
    · rw [ite_eq_right g,zero_mul]

/-- Syndrome of just the added seam checks in the existing merged matrix. -/
def syndrome (x : Data m → F2) (r : Row m) : F2 :=
  (surfaceMergeHZ m).row (.inr r) ⬝ᵥ x

theorem incidence (r : Row m) (q : Data m) :
    (∑ b : Link m, if control b = q then (if target b = r then (1 : F2) else 0) else 0) =
      surfaceMergeHZ m (.inr r) q := by
  simp only [Fintype.sum_sum_type]
  rcases q with (((⟨i,j⟩|z)|(⟨i,j⟩|z))|i) <;>
    simp only [control,target,surfaceMergeHZ,Matrix.of_apply,Sum.inl.injEq,Sum.inr.injEq,
      reduceCtorEq,ite_false,sum_const_zero,zero_add,add_zero,Prod.mk.injEq]
  all_goals simp [ite_and,openRepCheck]
  all_goals simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
  all_goals grind

private theorem total_increment (x : Data m → F2) (r : Row m) :
    increment .left x r + increment .right x r + increment .upper x r + increment .lower x r =
      syndrome x r := by
  have split (f : Link m → F2) :
      (∑ b ∈ active .left, f b) + (∑ b ∈ active .right, f b) +
        (∑ b ∈ active .upper, f b) + (∑ b ∈ active .lower, f b) = ∑ b, f b := by
    simp only [active,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    cases phase b <;> simp
  simp only [increment,Finset.sum_apply,split]
  unfold syndrome dotProduct
  simp_rw [Matrix.row_apply,← incidence,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp [ite_mul,Pi.single_apply,eq_comm]

theorem four_steps (a : Row m → F2) (x : Data m → F2) :
    step .lower (step .upper (step .right (step .left (Sum.elim a x)))) =
      Sum.elim (a + syndrome x) x := by
  funext w
  cases w with
  | inl r =>
    change a r + increment .left x r + increment .right x r +
      increment .upper x r + increment .lower x r = a r + syndrome x r
    rw [← total_increment]
    abel
  | inr q => rfl

/-- Four parallel layers; the bridge above and the bridge below a row use
different layers even when the adjacent row exists. -/
def interactions (m : ℕ) : Circuit (geometry m) KrausGate (System m) (System m) :=
  .step (layer m .left) fun _ => .step (layer m .right) fun _ =>
    .step (layer m .upper) fun _ => .ofLayer (layer m .lower)

private theorem mul_step (d : Phase) (p : (layer m d).Index)
    (M : Matrix (Wire m → F2) (Wire m → F2) ℂ) (y x : Wire m → F2) :
    (M * (layer m d).kraus KrausGate.ev p) y x = M y (step d x) := by
  simp [Matrix.mul_apply,layer_kraus,mul_ite]

theorem interactions_kraus (p : (interactions m).Index) (a : Row m → F2)
    (x : Data m → F2) (y : Wire m → F2) :
    (interactions m).kraus KrausGate.ev p y (Sum.elim a x) =
      if y = Sum.elim (a + syndrome x) x then 1 else 0 := by
  obtain ⟨pl,pr,pu,pd⟩ := p
  change (((((1 : Matrix (Wire m → F2) (Wire m → F2) ℂ) * (layer m .lower).kraus KrausGate.ev pd.1)
    * (layer m .upper).kraus KrausGate.ev pu) * (layer m .right).kraus KrausGate.ev pr)
    * (layer m .left).kraus KrausGate.ev pl) y (Sum.elim a x) = _
  rw [Matrix.one_mul]
  erw [mul_step .left pl,mul_step .right pr,mul_step .upper pu,layer_kraus,four_steps]

end LatticeSurgery.Seam

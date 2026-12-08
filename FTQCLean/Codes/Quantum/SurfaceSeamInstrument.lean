/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceSeamSchedule

/-!
# The ideal instrument for one seam ZZ merge

The input contains the two open patches. Preparation adds one |+⟩ data
bridge per interval and one |0⟩ check target per row. After four CNOT
layers the targets are read destructively in Z; the bridges stay in the
output patch. Every record is retained, including its individual gauge bits.
-/

open Finset Matrix ManyBody QuantumCircuit

namespace LatticeSurgery.Seam

variable {m : ℕ}

abbrev Patches (m : ℕ) := SurfaceQubit m ⊕ SurfaceQubit m

def InSystem (m : ℕ) : Wire m → Type :=
  Sum.elim (fun _ => Unit) (Sum.elim (fun _ => F2) (fun _ => Unit))

def OutSystem (m : ℕ) : Wire m → Type := Sum.elim (fun _ => Unit) (fun _ => F2)

instance (w : Wire m) : Fintype (InSystem m w) := by
  rcases w with r|(q|i) <;> dsimp [InSystem] <;> infer_instance
instance (w : Wire m) : DecidableEq (InSystem m w) := by
  rcases w with r|(q|i) <;> dsimp [InSystem] <;> infer_instance
instance (w : Wire m) : Fintype (OutSystem m w) := by
  cases w <;> dsimp [OutSystem] <;> infer_instance
instance (w : Wire m) : DecidableEq (OutSystem m w) := by
  cases w <;> dsimp [OutSystem] <;> infer_instance

def input (x : Patches m → F2) : Config (InSystem m)
  | .inl _ | .inr (.inr _) => ()
  | .inr (.inl q) => x q

def output (y : Data m → F2) : Config (OutSystem m)
  | .inl _ => ()
  | .inr q => y q

/-- The active inputs comprise exactly the two patch registers. The
one-dimensional check and bridge slots add no hidden input states. -/
def inputEquiv (m : ℕ) : (Patches m → F2) ≃ Config (InSystem m) where
  toFun := input
  invFun x q := x (.inr (.inl q))
  left_inv _ := rfl
  right_inv x := by funext w; rcases w with r|(q|i) <;> rfl

/-- The active output retains every data bridge and discards each target. -/
def outputEquiv (m : ℕ) : (Data m → F2) ≃ Config (OutSystem m) where
  toFun := output
  invFun y q := y (.inr q)
  left_inv _ := rfl
  right_inv y := by funext w; cases w <;> rfl

noncomputable def plusAmp : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private noncomputable def prepSite : (w : Wire m) → KrausFamily (InSystem m w) F2
  | .inl _ => .single fun b _ => if b = 0 then 1 else 0
  | .inr (.inl _) => .single (1 : Matrix F2 F2 ℂ)
  | .inr (.inr _) => .single fun _ _ => plusAmp

private def readSite : (w : Wire m) → KrausFamily F2 (OutSystem m w)
  | .inl _ => ⟨F2, fun r _ b => if b = r then 1 else 0⟩
  | .inr _ => .single (1 : Matrix F2 F2 ℂ)

noncomputable def prepare (m : ℕ) : Layer (geometry m) KrausGate (InSystem m) (System m) :=
  .ofOnsite prepSite

def readout (m : ℕ) : Layer (geometry m) KrausGate (System m) (OutSystem m) :=
  .ofOnsite readSite

private def outcome (p : (readout m).Index) (r : Row m) : F2 :=
  p.2 ⟨.inl r,by simp [readout,Layer.ofOnsite]⟩

noncomputable def round (m : ℕ) : Circuit (geometry m) KrausGate (InSystem m) (OutSystem m) :=
  (Circuit.ofLayer (prepare m)).comp ((interactions m).comp (Circuit.ofLayer (readout m)))

private noncomputable def parts (p : (round m).Index) :=
  (Circuit.ofLayer (prepare m)).compIndexEquiv
    ((interactions m).comp (Circuit.ofLayer (readout m))) p

private noncomputable def tailParts (p : (round m).Index) :=
  (interactions m).compIndexEquiv (Circuit.ofLayer (readout m)) (parts p).2

noncomputable def record (p : (round m).Index) := outcome (tailParts p).2.1

private abbrev prepUnique (w : Wire m) : Unique (prepSite w).Index := by
  rcases w with r|(q|i) <;> exact inferInstanceAs (Unique Unit)

private noncomputable def prepIndex : (prepare m).Index :=
  ⟨fun b => False.elim (notMem_empty _ b.2),fun w => (prepUnique w.1).default⟩

private def layerIndex (d : Phase) : (layer m d).Index := ⟨fun _ => (),fun _ => ()⟩

private theorem uniqueLayer (d : Phase) (p : (layer m d).Index) : layerIndex d = p :=
  Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)

private def readIndex (s : Row m → F2) : (readout m).Index :=
  ⟨fun b => False.elim (notMem_empty _ b.2),fun w => by
    rcases w with ⟨r|q,h⟩
    · exact s r
    · exact ()⟩

/-- Each read word occurs exactly once among the circuit indices. The
single-Kraus preparation and CNOT layers introduce no hidden outcomes. -/
noncomputable def recordEquiv (m : ℕ) : (round m).Index ≃ (Row m → F2) where
  toFun := record
  invFun s := ((Circuit.ofLayer (prepare m)).compIndexEquiv _).symm
    (⟨prepIndex,()⟩, ((interactions m).compIndexEquiv (Circuit.ofLayer (readout m))).symm
      (⟨layerIndex .left,layerIndex .right,layerIndex .upper,layerIndex .lower,()⟩,
        ⟨readIndex s,()⟩))
  left_inv p := by
    have prep (t : (prepare m).Index) : prepIndex = t :=
      Prod.ext (funext fun b => False.elim (notMem_empty _ b.2))
        (funext fun w => ((prepUnique w.1).uniq _).symm)
    have interactionsUnique (t : (interactions m).Index) :
        (⟨layerIndex .left,layerIndex .right,layerIndex .upper,layerIndex .lower,()⟩ :
          (interactions m).Index) = t := by
      obtain ⟨a,b,c,d,u⟩ := t
      rw [uniqueLayer _ a,uniqueLayer _ b,uniqueLayer _ c,uniqueLayer _ d]
      rfl
    have read (t : (readout m).Index) : readIndex (outcome t) = t := by
      apply Prod.ext
      · exact funext fun b => False.elim (notMem_empty _ b.2)
      · funext ⟨w,h⟩
        cases w <;> rfl
    apply ((Circuit.ofLayer (prepare m)).compIndexEquiv _).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · exact Sigma.ext (prep _) (heq_of_eq rfl)
    · apply ((interactions m).compIndexEquiv (Circuit.ofLayer (readout m))).injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext (interactionsUnique _) (Sigma.ext (read _) (heq_of_eq rfl))
  right_inv s := by
    simp only [record,tailParts,parts,Equiv.apply_symm_apply]
    rfl

private theorem delta {α : Type} [Fintype α] (x y : α → F2) :
    (∏ i, if x i = y i then (1 : ℂ) else 0) = if x = y then 1 else 0 := by
  classical
  simp only [Fintype.prod_boole,funext_iff]

private theorem prepare_apply (p : (prepare m).Index) (a : Row m → F2) (d : Data m → F2)
    (x : Patches m → F2) :
    (prepare m).kraus KrausGate.ev p (Sum.elim a d) (input x) =
      (if a = 0 then 1 else 0) * (if d ∘ Sum.inl = x then 1 else 0) * plusAmp ^ m := by
  erw [Layer.kraus_ofOnsite (Γ := geometry m) (G := KrausGate) KrausGate.ev prepSite p]
  erw [piKronecker_apply,Fintype.prod_sum_type,Fintype.prod_sum_type]
  change (∏ r, if a r = (0 : Row m → F2) r then (1 : ℂ) else 0) *
    ((∏ q, (1 : Matrix F2 F2 ℂ) ((d ∘ Sum.inl) q) (x q)) * ∏ _ : Fin m, plusAmp) = _
  simp only [Matrix.one_apply,delta,prod_const,card_univ,Fintype.card_fin,mul_assoc]

private theorem read_apply (p : (readout m).Index) (a : Row m → F2) (d y : Data m → F2) :
    (readout m).kraus KrausGate.ev p (output y) (Sum.elim a d) =
      (if a = outcome p then 1 else 0) * (if y = d then 1 else 0) := by
  erw [Layer.kraus_ofOnsite (Γ := geometry m) (G := KrausGate) KrausGate.ev readSite p]
  erw [piKronecker_apply,Fintype.prod_sum_type]
  change (∏ r, if a r = outcome p r then (1 : ℂ) else 0) *
    (∏ q, (1 : Matrix F2 F2 ℂ) (y q) (d q)) = _
  simp only [Matrix.one_apply,delta]

/-- Exact unnormalized branch entries in physical data coordinates. -/
noncomputable def branch (p : (round m).Index) : Matrix (Data m → F2) (Patches m → F2) ℂ :=
  ((round m).kraus KrausGate.ev p).submatrix output input

theorem branch_apply (p : (round m).Index) (y : Data m → F2) (x : Patches m → F2) :
    branch p y x = if syndrome y = record p ∧ y ∘ Sum.inl = x then plusAmp ^ m else 0 := by
  unfold branch
  rw [Matrix.submatrix_apply]
  erw [Circuit.kraus_comp KrausGate.ev (Circuit.ofLayer (prepare m)) _ p,
    Circuit.kraus_comp KrausGate.ev (interactions m) (Circuit.ofLayer (readout m)) _,
    Circuit.kraus_ofLayer KrausGate.ev (readout m),Circuit.kraus_ofLayer KrausGate.ev (prepare m)]
  let pr := (tailParts p).2.1
  let pi := (tailParts p).1
  let pp := (parts p).1.1
  change (((readout m).kraus KrausGate.ev pr * (interactions m).kraus KrausGate.ev pi) *
    (prepare m).kraus KrausGate.ev pp) (output y) (input x) = _
  rw [Matrix.mul_apply,← (Equiv.sumArrowEquivProdArrow (Row m) (Data m) F2).symm.sum_comp,
    Fintype.sum_prod_type]
  change (∑ a, ∑ d,
    ((readout m).kraus KrausGate.ev pr * (interactions m).kraus KrausGate.ev pi)
      (output y) (Sum.elim a d) *
      (prepare m).kraus KrausGate.ev pp (Sum.elim a d) (input x)) = _
  have evaluate (a : Row m → F2) (d : Data m → F2) :
      ((readout m).kraus KrausGate.ev pr * (interactions m).kraus KrausGate.ev pi)
        (output y) (Sum.elim a d) =
        (readout m).kraus KrausGate.ev pr (output y) (Sum.elim (a + syndrome d) d) := by
    erw [Matrix.mul_apply]
    simp only [interactions_kraus,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    rfl
  have term (a : Row m → F2) (d : Data m → F2) :
      ((readout m).kraus KrausGate.ev pr * (interactions m).kraus KrausGate.ev pi)
        (output y) (Sum.elim a d) * (prepare m).kraus KrausGate.ev pp (Sum.elim a d) (input x) =
        if a = 0 then (if d = y then
          (if syndrome y = record p ∧ y ∘ Sum.inl = x then plusAmp ^ m else 0) else 0) else 0 := by
    erw [evaluate a d,read_apply,prepare_apply]
    by_cases ha : a = 0
    · subst a
      by_cases hd : d = y
      · subst d
        by_cases fit : syndrome y = record p <;>
          by_cases copy : y ∘ Sum.inl = x <;> simp_all [record,pr]
      · simp [hd,Ne.symm hd]
    · simp [ha]
  calc
    _ = ∑ a : Row m → F2, ∑ d : Data m → F2, if a = 0 then (if d = y then
        (if syndrome y = record p ∧ y ∘ Sum.inl = x then plusAmp ^ m else 0) else 0) else 0 :=
      sum_congr rfl fun a _ => sum_congr rfl fun d _ => term a d
    _ = _ := by simp

end LatticeSurgery.Seam

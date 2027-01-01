/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.ParallelSchedule

/-!
# Simultaneous physical Z-target preparation and recorded readout

The data input includes both patches and every live bridge. All check targets
start in zero and their destructive Z bits are retained. The resulting
recorded Kraus matrix agrees with the previous seam and serial bulk scan
on the entire enlarged Hilbert space, before any final bridge X read.
-/

open Finset Matrix ManyBody QuantumCircuit
open LatticeSurgery.Seam.Noise (DataBits)
open LatticeSurgery.Seam.CircuitNoise (oldMask)

namespace LatticeSurgery.Seam.Parallel

variable {m : ℕ}

abbrev Bits (m : ℕ) := Site m → F2
abbrev Word (m : ℕ) := Check m → F2

def Boundary (m : ℕ) : Site m → Type := Sum.elim (fun _ => Unit) (fun _ => F2)
instance (w : Site m) : Fintype (Boundary m w) := by
  cases w <;> dsimp [Boundary] <;> infer_instance
instance (w : Site m) : DecidableEq (Boundary m w) := by
  cases w <;> dsimp [Boundary] <;> infer_instance

def label (x : DataBits m) : Config (Boundary m)
  | .inl _ => ()
  | .inr q => x q

private def prepSite : (w : Site m) → KrausFamily (Boundary m w) F2
  | .inl _ => .single fun a _ => if a = 0 then 1 else 0
  | .inr _ => .single (1 : Matrix F2 F2 ℂ)

private def endSite : (w : Site m) → KrausFamily F2 (Boundary m w)
  | .inl _ => ⟨F2,fun b _ a => if b = a then 1 else 0⟩
  | .inr _ => .single (1 : Matrix F2 F2 ℂ)

def prepare (m : ℕ) : Layer (grid m) KrausGate (Boundary m) (Register m) := .ofOnsite prepSite
def readout (m : ℕ) : Layer (grid m) KrausGate (Register m) (Boundary m) := .ofOnsite endSite

def ready (m : ℕ) : (prepare m).Index :=
  ⟨fun b => False.elim (notMem_empty _ b.property),fun w => by rcases w with ⟨_|_,_⟩ <;> exact ()⟩

def atRead (s : Word m) : (readout m).Index :=
  ⟨fun b => False.elim (notMem_empty _ b.property),fun w => by
    rcases w with ⟨r|q,_⟩
    · exact s r
    · exact ()⟩

def outcome (i : (readout m).Index) (j : Check m) : F2 :=
  i.2 ⟨.inl j,by simp [readout,Layer.ofOnsite]⟩

theorem pack_eq (a : Word m) (x : DataBits m) (w : Bits m) :
    Sum.elim a x = w ↔ (∀ r, a r = w (.inl r)) ∧ (∀ q, x q = w (.inr q)) := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  · rintro ⟨h,k⟩
    funext v
    cases v <;> solve | apply h | apply k

theorem prepare_apply (i : (prepare m).Index) (x : DataBits m) (w : Bits m) :
    (prepare m).kraus KrausGate.ev i w (label x) =
      if w = Sum.elim (0 : Word m) x then 1 else 0 := by
  erw [Layer.kraus_ofOnsite (Γ := grid m) (G := KrausGate) KrausGate.ev prepSite,
    piKronecker_apply,Fintype.prod_sum_type]
  change (∏ j, if w (.inl j) = 0 then (1 : ℂ) else 0) *
    (∏ q, (1 : Matrix F2 F2 ℂ) (w (.inr q)) (x q)) = _
  simp only [Matrix.one_apply,Fintype.prod_boole]
  have h : (w = Sum.elim (0 : Word m) x) ↔
      (∀ j, w (.inl j) = 0) ∧ (∀ q, w (.inr q) = x q) := by
    rw [eq_comm,pack_eq]
    exact and_congr (forall_congr' fun _ => eq_comm) (forall_congr' fun _ => eq_comm)
  simp only [h]
  split_ifs <;> simp_all

theorem read_apply (i : (readout m).Index) (y : DataBits m) (w : Bits m) :
    (readout m).kraus KrausGate.ev i (label y) w = if Sum.elim (outcome i) y = w then 1 else 0 := by
  erw [Layer.kraus_ofOnsite (Γ := grid m) (G := KrausGate) KrausGate.ev endSite,
    piKronecker_apply,Fintype.prod_sum_type]
  change (∏ j, if outcome i j = w (.inl j) then (1 : ℂ) else 0) *
    (∏ q, (1 : Matrix F2 F2 ℂ) (y q) (w (.inr q))) = _
  simp only [Matrix.one_apply,Fintype.prod_boole,pack_eq]
  split_ifs <;> simp_all

noncomputable def couplings (m : ℕ) :
    List Tick → Circuit (grid m) KrausGate (Register m) (Register m)
  | [] => .done _
  | d::ds => .step (stage m d) fun _ => couplings m ds

noncomputable def indices : (ds : List Tick) → (couplings m ds).Index
  | [] => ()
  | _::ds => ⟨⟨fun _ => (),fun _ => ()⟩,indices ds⟩

theorem couplings_apply (ds : List Tick) (i : (couplings m ds).Index) (a : Word m)
    (x : DataBits m) (v : Bits m) :
    (couplings m ds).kraus KrausGate.ev i v (Sum.elim a x) =
      if v = Sum.elim (a + delta ds x) x then 1 else 0 := by
  induction ds generalizing a with
  | nil =>
    change (1 : Matrix (Bits m) (Bits m) ℂ) v (Sum.elim a x) = _
    simp [delta,Matrix.one_apply]
  | cons d ds ih =>
    obtain ⟨j,k⟩ := i
    have K : (stage m d).kraus KrausGate.ev j =
        (fun y x : Bits m => if y = step d x then (1 : ℂ) else 0) :=
      Matrix.ext fun y x => stage_kraus d j y x
    change ((couplings m ds).kraus KrausGate.ev k * (stage m d).kraus KrausGate.ev j) v
      (Sum.elim a x) = _
    rw [K]
    erw [Matrix.mul_apply]
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    change (couplings m ds).kraus _ k v (Sum.elim (a + increment d x) x) = _
    rw [ih]
    congr 3
    exact add_assoc ..

noncomputable def instrument (m : ℕ) : Circuit (grid m) KrausGate (Boundary m) (Boundary m) :=
  .step (prepare m) fun _ => (couplings m ticks).comp (.ofLayer (readout m))

private noncomputable def parts (p : (instrument m).Index) :=
  (couplings m ticks).compIndexEquiv (.ofLayer (readout m)) p.2

noncomputable def record (p : (instrument m).Index) : Word m := outcome (parts p).2.1

noncomputable def capped (b : Word m) (A : Matrix (Bits m) (Bits m) ℂ) :=
  ((readout m).kraus KrausGate.ev (atRead b) *
    (A * (prepare m).kraus KrausGate.ev (ready m))).submatrix label label

theorem capped_eq (b : Word m) (A : Matrix (Bits m) (Bits m) ℂ) :
    capped b A = A.submatrix (Sum.elim b) (Sum.elim (0 : Word m)) := by
  ext y x
  rw [capped,Matrix.submatrix_apply,Matrix.mul_apply]
  simp only [read_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,Matrix.mul_apply,
    prepare_apply,mul_ite,mul_one,mul_zero,sum_ite_eq']
  rfl

private theorem only_couplings (ds : List Tick) (p q : (couplings m ds).Index) : p = q := by
  induction ds with
  | nil => exact Subsingleton.elim (α := Unit) p q
  | cons d ds ih =>
    rcases p with ⟨a,p⟩
    rcases q with ⟨b,q⟩
    have eq : a = b := Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
    subst b
    exact Sigma.ext rfl (heq_of_eq (ih p q))

/-- One native Kraus record per joint old/seam bit word, including the
zero operators corresponding to inconsistent words. -/
noncomputable def recordEquiv (m : ℕ) : (instrument m).Index ≃ Word m where
  toFun := record
  invFun b := ⟨ready m,((couplings m ticks).compIndexEquiv (.ofLayer (readout m))).symm
    (indices _,⟨atRead b,()⟩)⟩
  left_inv p := by
    rcases p with ⟨j,k⟩
    have eq : ready m = j := by
      apply Prod.ext
      · exact funext fun b => False.elim (notMem_empty _ b.property)
      · funext ⟨w,hw⟩
        cases w <;> rfl
    apply Sigma.ext eq
    apply heq_of_eq
    apply ((couplings m ticks).compIndexEquiv (.ofLayer (readout m))).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · apply only_couplings
    · apply Sigma.ext
      · apply Prod.ext
        · exact funext fun b => False.elim (notMem_empty _ b.property)
        · funext ⟨w,hw⟩
          cases w <;> rfl
      · exact heq_of_eq rfl
  right_inv b := by simp only [record,parts,Equiv.apply_symm_apply]; rfl

private theorem scan_diag (js : List (OldZ m)) (s : Early.OldWord m) :
    Early.scanRows js s = diagonal (fun x =>
      if ∀ j ∈ js, oldMask j ⬝ᵥ x = s j then (1 : ℂ) else 0) := by
  induction js with
  | nil => simp [Early.scanRows]
  | cons j js ih =>
    rw [show Early.scanRows (j::js) s = Early.scanRows js s * Early.rowBranch j (s j) by
      simp [Early.scanRows],ih,Early.rowBranch_eq,Bulk.read_eq,zproj,diagonal_mul_diagonal]
    congr 1
    funext x
    simp only [List.forall_mem_cons]
    change (if ∀ k ∈ js, oldMask k ⬝ᵥ x = s k then (1 : ℂ) else 0) *
      (if oldMask j ⬝ᵥ x = s j then 1 else 0) = _
    split_ifs <;> simp_all only [and_self,not_true_eq_false,one_mul,zero_mul,mul_zero]
    all_goals tauto

theorem serial_diag (s : Word m) : Time.observe s =
    diagonal (fun x => if surfaceMergeHZ m *ᵥ x = s then (1 : ℂ) else 0) := by
  rw [Time.observe,scan_diag,Noise.reread_eq,diagonal_mul_diagonal]
  congr 1
  funext x
  simp only [Finset.mem_toList,mem_univ,forall_const]
  have eq : surfaceMergeHZ m *ᵥ x = s ↔
      (∀ j, oldMask j ⬝ᵥ x = s (.inl j)) ∧ syndrome x = s ∘ Sum.inr := by
    constructor
    · rintro rfl
      exact ⟨fun _ => rfl,rfl⟩
    · rintro ⟨left,right⟩
      funext j
      cases j with
      | inl j => exact left j
      | inr j => exact congrFun right j
  simp only [eq,Function.comp_apply]
  split_ifs <;> simp_all

theorem instrument_eq (p : (instrument m).Index) :
    ((instrument m).kraus KrausGate.ev p).submatrix label label = Time.observe (record p) := by
  rw [serial_diag]
  ext y x
  erw [diagonal_apply]
  change (((couplings m ticks).comp (.ofLayer (readout m))).kraus KrausGate.ev p.2 *
    (prepare m).kraus KrausGate.ev p.1) (label y) (label x) = _
  rw [Matrix.mul_apply]
  simp only [prepare_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  erw [Circuit.kraus_comp KrausGate.ev (couplings m ticks) (.ofLayer (readout m)) p.2,
    Circuit.kraus_ofLayer KrausGate.ev (readout m),Matrix.mul_apply]
  change ∑ v, (readout m).kraus _ (parts p).2.1 (label y) v *
    (couplings m ticks).kraus _ (parts p).1 v (Sum.elim (0 : Word m) x) = _
  simp only [read_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,couplings_apply,
    delta_all,zero_add]
  change (if Sum.elim (record p) y = Sum.elim (surfaceMergeHZ m *ᵥ x) x then 1 else 0) = _
  have h : Sum.elim (record p) y = Sum.elim (surfaceMergeHZ m *ᵥ x) x ↔
      record p = surfaceMergeHZ m *ᵥ x ∧ y = x := by
    rw [pack_eq]; simp only [Sum.elim_inl,Sum.elim_inr,funext_iff]
  simp only [h]
  split_ifs <;> simp_all

end LatticeSurgery.Seam.Parallel

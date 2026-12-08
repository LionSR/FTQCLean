/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneVerification
import FTQCLean.Semantics.CircuitBridge
import QICLean.Circuit.Core.Parallel

/-!
# QICLean implementation of the two Steane zero encoders

Site `j` holds the candidate and verifier qubits at column `j`. In an encoder CNOT
clock the two banks apply independent copies of the same two-qubit Clifford. Only the
two participating columns form a cell. The gate on that cell is the product of the
local CNOT Kraus operators from the existing stabilizer circuit bridge.

A single extra Kraus factor at a scheduled location represents the deviation after
that operation. It does not introduce a second noisy clock.
-/

open Matrix Finset QuantumCircuit ManyBody FTQCLean.Semantics

namespace Steane713.Ancilla.QIC

abbrev geometry := Geometry.subsets Wire
abbrev PairSystem : Wire → Type := fun _ => Cell
abbrev PairLayer := Layer geometry KrausGate PairSystem PairSystem

/-- The distinguished index only chooses the trivial outcome of an unmeasured layer. -/
structure Clock where
  layer : PairLayer
  index : layer.Index
  only : ∀ p : layer.Index, p = index

def schedule (ls : List Clock) := QuantumCircuit.Circuit.seq (ls.map Clock.layer)

def scheduleIndex : (ls : List Clock) → (schedule ls).Index
  | [] => ()
  | l :: ls => ⟨l.index, scheduleIndex ls⟩

theorem scheduleIndex_unique (ls : List Clock) (p : (schedule ls).Index) :
    p = scheduleIndex ls := by
  induction ls with
  | nil => rfl
  | cons c ls ih =>
    obtain ⟨i,p⟩ := p
    cases c.only i
    exact congrArg (Sigma.mk c.index) (ih p)

/-- Execution on every QICLean Kraus path of a sequence. -/
def Runs (ls : List Clock) (u v : JointKet) : Prop :=
  ∀ p, (schedule ls).kraus KrausGate.ev p *ᵥ u = v

theorem Runs.nil (v : JointKet) : Runs [] v v := fun _ => Matrix.one_mulVec _

theorem Runs.cons {c : Clock} {ls : List Clock} {u v w : JointKet}
    (hc : ∀ i, c.layer.kraus KrausGate.ev i *ᵥ u = v) (hs : Runs ls v w) :
    Runs (c :: ls) u w := by
  rintro ⟨i,p⟩
  change ((schedule ls).kraus KrausGate.ev p * c.layer.kraus KrausGate.ev i) *ᵥ u = w
  rw [← Matrix.mulVec_mulVec, hc, hs p]

theorem Runs.append {ls rs : List Clock} {u v w : JointKet} (hl : Runs ls u v)
    (hr : Runs rs v w) : Runs (ls ++ rs) u w := by
  induction ls generalizing u with
  | nil =>
    have eq : u = v := (Matrix.one_mulVec u).symm.trans (hl (scheduleIndex []))
    exact eq ▸ hr
  | cons c ls ih =>
    rintro ⟨i,p⟩
    change (_ * c.layer.kraus KrausGate.ev i) *ᵥ u = _
    rw [← Matrix.mulVec_mulVec]
    apply ih (u := c.layer.kraus KrausGate.ev i *ᵥ u)
    intro q
    rw [Matrix.mulVec_mulVec]
    exact hl ⟨i,q⟩

noncomputable def onsite (U : Wire → Matrix Cell Cell ℂ) : Clock where
  layer := Layer.ofOnsite (fun j => KrausFamily.single (U j))
  index := ⟨fun b => (Finset.notMem_empty _ b.property).elim, fun _ => ()⟩
  only _ := Prod.ext (funext fun b => (Finset.notMem_empty _ b.property).elim)
    (funext fun _ => @Subsingleton.elim Unit _ _ _)

theorem onsite_kraus (U : Wire → Matrix Cell Cell ℂ) (i : (onsite U).layer.Index) :
    (onsite U).layer.kraus KrausGate.ev i = Matrix.piKronecker U := by
  exact QuantumCircuit.Layer.kraus_ofOnsite KrausGate.ev _ i

abbrev Bits (ι : Type) := ι → F2
abbrev Cells (ι : Type) := ι → Cell

def banks {ι : Type} (U V : Matrix (Bits ι) (Bits ι) ℂ) : Matrix (Cells ι) (Cells ι) ℂ :=
  Matrix.of fun p q => U (fun j => (p j).1) (fun j => (q j).1) *
    V (fun j => (p j).2) (fun j => (q j).2)

theorem banks_product (U V : Matrix Word Word ℂ) (u v : Ket) :
    banks U V *ᵥ product u v = product (U *ᵥ u) (V *ᵥ v) := by
  funext p
  let e := Equiv.arrowProdEquivProdArrow Wire (fun _ => F2) (fun _ => F2)
  change (∑ q : Joint, (U _ (e q).1 * V _ (e q).2) * (u (e q).1 * v (e q).2)) = _
  rw [← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, product, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

open Kronecker in
theorem onsite_banks (U V : Wire → Matrix F2 F2 ℂ) :
    Matrix.piKronecker (fun j => U j ⊗ₖ V j) = banks (Matrix.piKronecker U) (Matrix.piKronecker V)
        := by
  ext p q
  simp [Matrix.piKronecker_apply, banks, Finset.prod_mul_distrib]

noncomputable def Hfactor (j : Wire) : Matrix F2 F2 ℂ := if j ∈ pivots then Qubit.hadamard else 1

open Kronecker in
noncomputable def Hclock := onsite fun j => Hfactor j ⊗ₖ Hfactor j

theorem Hclock_run (u v : Ket) (i : Hclock.layer.Index) :
    Hclock.layer.kraus KrausGate.ev i *ᵥ product u v =
      product (hadamards *ᵥ u) (hadamards *ᵥ v) := by
  have e := onsite_kraus (fun j => Matrix.kroneckerMap (· * ·) (Hfactor j) (Hfactor j)) i
  rw [show Hclock.layer.kraus KrausGate.ev i = _ from e, onsite_banks, banks_product]
  rfl

/-- Place the two bank operators on the same region of columns. -/
noncomputable def regional (D : Finset Wire)
    (U V : Matrix (Bits ↥D) (Bits ↥D) ℂ) : Clock where
  layer := Layer.single D (KrausFamily.single (banks U V))
  index := ⟨fun b => by obtain ⟨b,h⟩ := b; obtain rfl := Finset.mem_singleton.mp h; exact (),
    fun _ => ()⟩
  only p := by
    apply Prod.ext _ (funext fun _ => @Subsingleton.elim Unit _ _ _)
    funext b
    obtain ⟨b,h⟩ := b
    obtain rfl := Finset.mem_singleton.mp h
    rfl


private theorem banks_place (D : Finset Wire) (U V : Matrix (Bits ↥D) (Bits ↥D) ℂ) :
    place (X := PairSystem) D (banks U V) =
      banks (ManyBody.place D U) (ManyBody.place D V) := by
  ext p q
  simp only [place_apply, banks, Matrix.of_apply, ManyBody.place_apply]
  split_ifs with hp hx hz <;>
    first | rfl | simp_all [Prod.ext_iff]

theorem regional_run (D : Finset Wire) (U V : Matrix (Bits ↥D) (Bits ↥D) ℂ)
    (u v : Ket) (i : (regional D U V).layer.Index) :
    (regional D U V).layer.kraus KrausGate.ev i *ᵥ product u v =
      product (ManyBody.place D U *ᵥ u) (ManyBody.place D V *ᵥ v) := by
  have h := Layer.kraus_single (Γ := geometry) (X := PairSystem) KrausGate.ev D
    (KrausFamily.single (banks U V)) i
  have eq : (regional D U V).layer.kraus KrausGate.ev i = _ := h.trans (banks_place D U V)
  rw [eq, banks_product]

def pins (g : Wire × Wire) : Finset Wire := {g.1, g.2}
def control (g : Wire × Wire) : ↥(pins g) := ⟨g.1, by simp [pins]⟩
def target (g : Wire × Wire) : ↥(pins g) := ⟨g.2, by simp [pins]⟩

/-- Evaluate the actual Clifford layer of the repository's QICLean bridge on the two
local wires. Only distinct pairs occur in the nine-gate hardware schedule. -/
noncomputable def localCNOT (g : Wire × Wire) : Matrix (Bits ↥(pins g)) (Bits ↥(pins g)) ℂ :=
  if h : g.1 ≠ g.2 then
    let gate := CliffordGate.CNOT (control g) (target g) (fun he => h (congrArg Subtype.val he))
    (StabGate.cliffLayer gate).kraus StabGate.ev default
  else 1

theorem place_localCNOT (g : Wire × Wire) (h : g.1 ≠ g.2) :
    ManyBody.place (pins g) (localCNOT g) = Clifford.cnot g.1 g.2 := by
  rw [localCNOT, dite_eq_left h, StabGate.kraus_cliffLayer]
  ext x y
  rw [ManyBody.place_apply]
  simp only [CliffordGate.toMatrix, Clifford.cnot, Matrix.of_apply]
  by_cases out : ∀ j ∉ pins g, x j = y j
  · rw [ite_eq_left out]
    congr 1
    apply propext
    constructor
    · intro he
      funext j
      by_cases hj : j ∈ pins g
      · have he' := congrFun he (⟨j,hj⟩ : ↥(pins g))
        by_cases ht : j = g.2
        · subst j; simpa [target, control] using he'
        · have hn : (⟨j,hj⟩ : ↥(pins g)) ≠ target g := fun eq => ht (congrArg Subtype.val eq)
          simpa [Function.update_of_ne hn, Function.update_of_ne ht] using he'
      · have hn : j ≠ g.2 := fun he => hj (he.symm ▸ (target g).property)
        exact (out j hj).trans (Function.update_of_ne hn ..).symm
    · intro he
      funext j
      by_cases ht : j = target g
      · subst j; simp [he, target, control]
      · have hn : j.val ≠ g.2 := fun eq => ht (Subtype.ext eq)
        simp [he, Function.update_of_ne ht, Function.update_of_ne hn]
  · rw [ite_eq_right out, ite_eq_right]
    intro he
    apply out
    intro j hj
    have hn : j ≠ g.2 := fun eq => hj (eq.symm ▸ (target g).property)
    simp [he, Function.update_of_ne hn]

noncomputable def CXclock (g : Wire × Wire) := regional (pins g) (localCNOT g) (localCNOT g)

theorem CX_run (gs : List (Wire × Wire)) (hg : ∀ g ∈ gs, g.1 ≠ g.2) (u v : Ket) :
    Runs (gs.map CXclock) (product u v) (product (cnotLayer gs u) (cnotLayer gs v)) := by
  rw [← physical_cnots gs hg, ← physical_cnots gs hg]
  induction gs generalizing u v with
  | nil => exact Runs.nil _
  | cons g gs ih =>
    apply Runs.cons
    · intro i
      have hr := regional_run (pins g) (localCNOT g) (localCNOT g) u v i
      rw [place_localCNOT g (hg _ (List.mem_cons_self ..))] at hr
      exact hr
    · exact ih (fun k hk => hg k (List.mem_cons_of_mem _ hk)) _ _

noncomputable def localError (l : EncoderLoc) (F : l.Error) :=
  (ManyBody.mem_supportedOperators_iff_exists_eq_place.mp F.property).choose

private theorem error_eq (l : EncoderLoc) (F : l.Error) :
    ManyBody.place l.sites (localError l F) = F.val :=
  (ManyBody.mem_supportedOperators_iff_exists_eq_place.mp F.property).choose_spec.symm

noncomputable def errorClock (bank : Bool) (l : EncoderLoc) (F : l.Error) : Clock :=
  if bank then regional l.sites 1 (localError l F) else regional l.sites (localError l F) 1

theorem errorClock_run (bank : Bool) (l : EncoderLoc) (F : l.Error) (u v : Ket)
    (i : (errorClock bank l F).layer.Index) :
    (errorClock bank l F).layer.kraus KrausGate.ev i *ᵥ product u v =
      if bank then product u (F.val *ᵥ v) else product (F.val *ᵥ u) v := by
  cases bank
  · have hr := regional_run l.sites (localError l F) 1 u v i
    rw [error_eq, ManyBody.place_one, Matrix.one_mulVec] at hr
    exact hr
  · have hr := regional_run l.sites 1 (localError l F) u v i
    rw [error_eq, ManyBody.place_one, Matrix.one_mulVec] at hr
    exact hr

end Steane713.Ancilla.QIC

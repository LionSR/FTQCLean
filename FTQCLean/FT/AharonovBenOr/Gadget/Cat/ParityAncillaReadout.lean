/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ParityAncilla

/-!
# A physical parity ancilla diagnostic and its polynomial row

A complete read of the Fourier output detects a phase on a specified
cat output site. This diagnostic consumes the tested ancilla. The
unread ancilla is available for an ideal polynomial parity row; that
row is interpreted using the existing zero-evaluation polynomial fiber.
-/

open Matrix ManyBody QuantumCircuit Polynomial

namespace FTQCLean.AharonovBenOr.Cat

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

private noncomputable def localPhase (s : Site I) (z : ZMod p) (j : Site I) (a : ZMod p) : ℂ :=
  QuditPauli.phaseChar p ((if j = s then z else 0) * a)

/-- An inserted phase at the specified cut, with identity on other wires. -/
noncomputable abbrev phaseLayer (s : Site I) (z : ZMod p) :
    Layer (geometry I) KrausGate (System I p) (System I p) :=
  Layer.ofOnsite fun j => KrausFamily.single (Matrix.diagonal (localPhase p s z j))

theorem phaseLayer_kraus (s : Site I) (z : ZMod p) (q : (phaseLayer p s z).Index) :
    (phaseLayer p s z).kraus KrausGate.ev q =
      Matrix.diagonal fun x : Word I p => QuditPauli.phaseChar p (z * x s) := by
  rw [Layer.kraus_ofOnsite]
  change (piKronecker fun j => Matrix.diagonal (localPhase p s z j)) = _
  rw [Matrix.piKronecker_diagonal]
  apply congrArg Matrix.diagonal
  funext x
  rw [Finset.prod_eq_single s]
  · simp [localPhase]
  · intro j _ hj
    simp [localPhase, hj]
  · exact fun h => (h (Finset.mem_univ _)).elim

noncomputable abbrev withPhase (js : List I) (s : Site I) (z : ZMod p) :
    Circuit (geometry I) KrausGate (EmptySystem I) (System I p) :=
  (preparation p js).comp (Circuit.ofLayer (phaseLayer p s z))

theorem withPhase_kraus (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (s : Site I) (z : ZMod p) (q : (withPhase p js s z).Index) (x : Word I p)
    (u : Config (EmptySystem I)) :
    (withPhase p js s z).kraus KrausGate.ev q x u = shiftedCat p s z x := by
  rw [Circuit.kraus_comp, Circuit.kraus_ofLayer, phaseLayer_kraus, Matrix.diagonal_mul,
    preparation_kraus p js hn hall, shiftedCat]

/-- Native basis readout on every site. Its output is the raw branch record. -/
abbrev probeLayer : Layer (geometry I) KrausGate (System I p) (EmptySystem I) :=
  Layer.ofOnsite fun _ => KrausFamily.discard (ZMod p)

def rawWord (q : (probeLayer (I := I) p).Index) : Word I p :=
  fun s => q.2 ⟨s, by simp [Layer.ofOnsite]⟩

theorem probeLayer_kraus (q : (probeLayer (I := I) p).Index)
    (u : Config (EmptySystem I)) (x : Word I p) :
    (probeLayer p).kraus KrausGate.ev q u x = if x = rawWord p q then 1 else 0 := by
  rw [Layer.kraus_ofOnsite, Matrix.piKronecker_apply]
  have entry (s : Site I) : (KrausFamily.discard (ZMod p)).op
      (q.2 ⟨s, by simp [Layer.ofOnsite]⟩) (u s) (x s) =
        if x s = rawWord p q s then 1 else 0 := by
    have hu : u s = PUnit.unit := Subsingleton.elim _ _
    change (Matrix.single (PUnit.unit : PUnit) (rawWord p q s) (1 : ℂ)) (u s) (x s) = _
    rw [hu, Matrix.single_apply]
    simp only [true_and]
    exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
  rw [Finset.prod_congr rfl (fun s _ => entry s), Fintype.prod_boole]
  exact ite_congr (propext funext_iff.symm) (fun _ => rfl) (fun _ => rfl)

noncomputable abbrev fourierWithPhase (js : List I) (s : Site I) (z : ZMod p) :
    Circuit (geometry I) KrausGate (EmptySystem I) (System I p) :=
  (withPhase p js s z).comp (parityFourier p).toCircuit

theorem fourierWithPhase_kraus (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (s : Site I) (z : ZMod p) (q : (fourierWithPhase p js s z).Index)
    (x : Word I p) (u : Config (EmptySystem I)) :
    (fourierWithPhase p js s z).kraus KrausGate.ev q x u =
      ((parityFourier p).op *ᵥ shiftedCat p s z) x := by
  rw [Circuit.kraus_comp, parityFourier_kraus, Matrix.mul_apply]
  simp only [withPhase_kraus p js hn hall]
  rfl

/-- The destructive diagnostic with an explicit single location for the
inserted phase. Exponent zero is the identity at that cut. -/
noncomputable abbrev diagnostic (js : List I) (s : Site I) (z : ZMod p) :
    Circuit (geometry I) KrausGate (EmptySystem I) (EmptySystem I) :=
  (fourierWithPhase p js s z).comp (Circuit.ofLayer (probeLayer p))

noncomputable def record (js : List I) (s : Site I) (z : ZMod p)
    (q : (diagnostic p js s z).Index) : Word I p :=
  rawWord p (((fourierWithPhase p js s z).compIndexEquiv (Circuit.ofLayer (probeLayer p)) q).2.1)

private def onsiteBranch {X Y : Site I → Type} [∀ i, Fintype (Y i)]
    (g : ∀ i, KrausFamily (X i) (Y i)) (outcome : ∀ i, (g i).Index) :
    (Layer.ofOnsite (Γ := geometry I) (G := KrausGate) g).Index :=
  ⟨fun c => (Finset.notMem_empty _ c.property).elim, fun j => outcome j.val⟩

/-- Choose the unique preparation indices and a specified physical raw word. -/
noncomputable def diagnosticIndex (js : List I) (s : Site I) (z : ZMod p) (r : Word I p) :
    (diagnostic p js s z).Index :=
  let blank := Circuit.ofLayer (blankLayer (I := I) p)
  let fan := ((seed p).comp (fanout p js)).toCircuit
  let first := (blank.compIndexEquiv fan).symm
    ⟨⟨onsiteBranch (fun _ => KrausFamily.prepare (0 : ZMod p)) (fun _ => ()), ()⟩, default⟩
  let insertPhase := Circuit.ofLayer (phaseLayer p s z)
  let second := ((preparation p js).compIndexEquiv insertPhase).symm
    ⟨first, ⟨onsiteBranch (fun j => KrausFamily.single (Matrix.diagonal (localPhase p s z j)))
      (fun _ => ()), ()⟩⟩
  let third := ((withPhase p js s z).compIndexEquiv (parityFourier p).toCircuit).symm
    ⟨second, default⟩
  ((fourierWithPhase p js s z).compIndexEquiv (Circuit.ofLayer (probeLayer p))).symm
    ⟨third, ⟨onsiteBranch (fun _ => KrausFamily.discard (ZMod p)) r, ()⟩⟩

/-- Each actual raw branch has its unnormalized physical amplitude. -/
theorem diagnostic_kraus (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (s : Site I) (z : ZMod p) (q : (diagnostic p js s z).Index)
    (u v : Config (EmptySystem I)) :
    (diagnostic p js s z).kraus KrausGate.ev q u v =
      if parity p (record p js s z q) = -z then amplitude p ^ Fintype.card I else 0 := by
  rw [Circuit.kraus_comp, Matrix.mul_apply]
  simp only [Circuit.kraus_ofLayer, probeLayer_kraus, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, fourierWithPhase_kraus p js hn hall]
  exact fourier_shiftedCat p s z (record p js s z q)

/-- Every prescribed raw word has a branch with the stated exact amplitude,
including zero-amplitude branches. -/
theorem diagnosticIndex_kraus (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (s : Site I) (z : ZMod p) (r : Word I p) (u v : Config (EmptySystem I)) :
    (diagnostic p js s z).kraus KrausGate.ev (diagnosticIndex p js s z r) u v =
      if parity p r = -z then amplitude p ^ Fintype.card I else 0 := by
  rw [diagnostic_kraus p js hn hall]
  have hr : record p js s z (diagnosticIndex p js s z r) = r := by
    simp only [record, diagnosticIndex, Equiv.apply_symm_apply]
    rfl
  rw [hr]

theorem reject_nonzero_phase (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (s : Site I) {z : ZMod p} (hz : z ≠ 0) (q : (diagnostic p js s z).Index)
    (h : parity p (record p js s z q) = 0) :
    (diagnostic p js s z).kraus KrausGate.ev q = 0 := by
  ext u v
  simp [diagnostic_kraus p js hn hall, h, hz, eq_comm]

/-- Weights for the row that reads the polynomial's evaluation at zero. -/
noncomputable def weightedWord (α : Site I → ZMod p) (w : Word I p) : Word I p :=
  fun s => zeroWeight α s * w s

/-- A word in the zero-label polynomial fiber has zero weighted parity.
The degree restriction states when the interpolation row is valid. -/
theorem parity_weighted_zeroLabel (α : Site I → ZMod p) (hα : Function.Injective α)
    (h₀ : ∀ s, α s ≠ 0) {d : ℕ} (hd : d < Fintype.card (Site I))
    (w : Word I p) (hw : w ∈ zeroLabelCode α h₀ d) :
    weightedWord p α w ∈ parityCode p := by
  obtain ⟨f, hf, hz, he⟩ := (mem_zeroLabelCode α h₀).mp hw
  have hf' : f.degree < Fintype.card (Site I) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hf.trans_lt hd)
  rw [mem_parityCode]
  change ∑ s, zeroWeight α s * w s = 0
  simp_rw [← he]
  rw [sum_zeroWeight_eval α hα f hf', hz]

/-- The record of the existing SUM instrument using this prepared parity
target reports the zero-label row without learning the word in its fiber. -/
theorem zeroLabel_record_amplitude (α : Site I → ZMod p) (hα : Function.Injective α)
    (h₀ : ∀ s, α s ≠ 0) {d : ℕ} (hd : d < Fintype.card (Site I))
    (u w r : Word I p) (hw : w ∈ zeroLabelCode α h₀ d) :
    syndromeBranch (weightedWord p α) (parityCode p) r u w =
      if u = w then syndromeTarget (parityCode p) r else 0 := by
  rw [syndromeBranch_apply]
  by_cases h : u = w
  · subst u
    have hp := parity_weighted_zeroLabel p α hα h₀ hd w hw
    simp only [ite_true, syndromeTarget, mem_parityCode, map_sub,
      (mem_parityCode p _).mp hp, sub_zero]
  · simp only [ite_eq_right h]

end FTQCLean.AharonovBenOr.Cat

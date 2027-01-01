/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.FormFlux
import FTQCLean.Machine.Transport.Network.WireCount

/-!
# Local commutators across a Rydberg pulse

Each CZ contributes at most one qubit to the change in a region's
commutator table. Its contribution is the alternating product of the
two X coordinates. It cancels exactly if both sites lie inside.
-/

open Finset Symp FlatCircuit Pauli

namespace AtomArray.Transport

variable {A I : Type} [Fintype A] [DecidableEq A]

local notation "Family" => I → Symp A F2

/-- Pairwise commutators inside a region of the plane. -/
def cutTable (p : A → Point) (U : Finset Point) (v : Family) : I → I → F2 :=
  ∑ i ∈ sites p U, fun j k => siteForm i (v j) (v k)

omit [DecidableEq A] in
theorem cutTable_apply (p : A → Point) (U : Finset Point) (v : Family) (j k : I) :
    cutTable p U v j k = ∑ i ∈ sites p U, siteForm i (v j) (v k) := by
  rw [cutTable, Finset.sum_apply, Finset.sum_apply]

private theorem cz_label {a b : A} {h : a ≠ b} {v w : Symp A F2}
    (e : (CircuitInstr.gate (.CZ a b h)).LabelStep v w) :
    x v = x w ∧
    z v = Function.update (Function.update (z w) a (z w a + x w b)) b (z w b + x w a) := by
  have hi (P : Pauli A) : (PauliAut.cz a b h)⁻¹ P = czFun a b P := by
    have hf : PauliAut.cz a b h (czFun a b P) = P := czFun_czFun h P
    exact (congrArg (fun Q => (PauliAut.cz a b h)⁻¹ Q) hf.symm).trans
      (PauliAut.inv_apply_apply _ _)
  change ((PauliAut.cz a b h)⁻¹).sympImage w = v at e
  rw [← e, PauliAut.sympImage_apply, hi]
  exact ⟨rfl, rfl⟩

private theorem cz_delta {a b : A} {h : a ≠ b} {v w u t : Symp A F2}
    (e : (CircuitInstr.gate (.CZ a b h)).LabelStep v w)
    (e' : (CircuitInstr.gate (.CZ a b h)).LabelStep u t) (i : A) :
    let D := x w a * x t b - x w b * x t a
    siteForm i w t = siteForm i v u +
      ((if i = a then D else 0) + (if i = b then -D else 0)) := by
  obtain ⟨hx, hz⟩ := cz_label e
  obtain ⟨hx', hz'⟩ := cz_label e'
  simp only [siteForm, hx, hz, hx', hz']
  by_cases ha : i = a
  · subst i
    simp [h]
    ring
  by_cases hb : i = b
  · subst i
    simp [ha]
    ring
  simp [ha, hb]

private theorem cz_flux {a b : A} {h : a ≠ b} (p : A → Point) (U : Finset Point)
    {v w : Family} (e : ∀ j, (CircuitInstr.gate (.CZ a b h)).LabelStep (v j) (w j)) :
    FormFlux (crosses U (p a, p b)) (cutTable p U v) (cutTable p U w) := by
  let X := fun i j => x (w j) i
  have he (j k : I) :
      let D := X a j * X b k - X b j * X a k
      cutTable p U w j k = cutTable p U v j k +
        ((if p a ∈ U then D else 0) + (if p b ∈ U then -D else 0)) := by
    intro D
    rw [cutTable_apply, cutTable_apply]
    simp_rw [cz_delta (e j) (e k)]
    simp only [sum_add_distrib, sum_ite_eq', mem_sites]
    rfl
  by_cases ha : p a ∈ U <;> by_cases hb : p b ∈ U
  · have hh : cutTable p U w = cutTable p U v :=
      funext fun j => funext fun k => by simpa [ha, hb] using he j k
    rw [hh, crosses, ite_eq_left (by simp [ha, hb])]
    exact .refl _
  · rw [crosses, ite_eq_right (by simp [ha, hb])]
    exact .one (X b) (X a) (fun j k => by simpa [ha, hb] using he j k)
  · rw [crosses, ite_eq_right (by simp [ha, hb])]
    exact .one (X a) (X b) (fun j k => by simpa [ha, hb, neg_sub] using he j k)
  have hh : cutTable p U w = cutTable p U v :=
    funext fun j => funext fun k => by simpa [ha, hb] using he j k
  rw [hh, crosses, ite_eq_left (by simp [ha, hb])]
  exact .refl _

/-- No matching hypothesis is needed for this accounting. If a pair
has identical endpoints, the machine drops it and it costs nothing. -/
theorem pulse_flux (p : A → Point) (U : Finset Point) (ps : List (A × A)) {v w : Family}
    (e : ∀ j, LabelPath (emitRydberg ps) (v j) (w j)) :
    FormFlux (crossings (pulseLinks p ps) U) (cutTable p U v) (cutTable p U w) := by
  induction ps generalizing v with
  | nil =>
    have he : v = w := funext fun j => e j
    rw [he]
    exact .refl _
  | cons pair ps ih =>
    rw [pulseLinks, List.map_cons, crossings, List.map_cons, List.sum_cons]
    by_cases hp : pair.1 = pair.2
    · have hi : emitRydberg (pair :: ps) = emitRydberg ps := by simp [emitRydberg, hp]
      rw [hi] at e
      rw [crosses, ite_eq_left (by simp [hp]), zero_add]
      exact ih e
    have hi : emitRydberg (pair :: ps) =
        CircuitInstr.gate (.CZ pair.1 pair.2 hp) :: emitRydberg ps := by simp [emitRydberg, hp]
    simp only [hi, LabelPath] at e
    choose y hy hz using e
    exact (cz_flux p U hy).trans (ih hz)

end AtomArray.Transport

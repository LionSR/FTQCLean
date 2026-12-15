/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Layers
import FTQCLean.FT.Tower.PhysFinalBasis

/-!
# Kraus operators of locations on disjoint qubits, and products over time steps

In Gottesman's basic model every location takes one time step, and the gates of one time step
act in parallel, no qubit being involved in more than one gate at a time
(`arXiv:1310.2984v3`, `References/arXiv/1310.2984/src/main.tex`, l.95 and l.111). For a CSS
circuit read with Kraus operators (`CSSTower.kraus`), this file supplies the two facts that turn a
sequential product of Kraus operators into a product over time steps.

* The Kraus operator of a location, with any basis, Pauli fault and outcome, acts on the qubits
  of the location only (`CSSTower.isSupportedOn_kraus`), so the Kraus operators of two locations
  on disjoint qubits commute (`CSSTower.kraus_commute_of_disjoint`).
* In any monoid, the sequential product along a list of locations, the first rightmost, is the
  product of the operators of the time steps (`FTQCLean.Tower.layerProd`) in time order as soon
  as every pair of locations that the list reads against the order of time has commuting factors
  (`FTQCLean.Tower.prod_reverse_map_eq_layerProd_of_commute`); the list need not be sorted.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, l.95 (every location takes one
time step) and l.111 (gates in parallel, no qubit in more than one gate at a time).

## Main statements

* `CSSTower.isSupportedOn_kraus`, `CSSTower.kraus_commute_of_disjoint`
* `FTQCLean.Tower.prod_reverse_map_eq_layerProd_of_commute`
-/

open Finset

namespace FTQCLean.Tower

variable {α : Type} {M : Type*} [Monoid M]

/-- The sequential product along a list, the first rightmost, is the left fold that multiplies
each new factor on the left. -/
theorem prod_reverse_map_mul_eq_foldl (L : List α) (g : α → M) (z : M) :
    (L.map g).reverse.prod * z = L.foldl (fun x a => g a * x) z := by
  induction L generalizing z with
  | nil => simp
  | cons a t ih => simp [← ih, mul_assoc]

variable {s : Finset α} {time : α → ℕ} {g : α → M}
  {hc : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → time a = time b → Commute (g a) (g b)}

/-- **A sequential product is the product over time steps when its inversions commute**
(Gottesman `arXiv:1310.2984v3`, l.95 and l.111): if the list `L` lists every location of `s`
exactly once, every time step is below `n`, and every pair of locations that `L` lists in the
opposite order of their time steps has commuting factors, then the product of the factors along
`L`, the first rightmost, is the product of the operators of the time steps `0, 1, …, n - 1`, the
first rightmost. -/
theorem prod_reverse_map_eq_layerProd_of_commute {L : List α} (hn : L.Nodup)
    (hs : ∀ a, a ∈ L ↔ a ∈ s)
    (hL : L.Pairwise fun a b => time b < time a → Commute (g a) (g b)) {n : ℕ}
    (ht : ∀ a ∈ L, time a < n) :
    (L.map g).reverse.prod = ((List.range n).map (layerProd s time g hc)).reverse.prod := by
  have : Std.Total fun a b : α => time a ≤ time b := ⟨fun _ _ => le_total _ _⟩
  have : IsTrans α fun a b => time a ≤ time b := ⟨fun _ _ _ => le_trans⟩
  have hp : L.Perm (L.insertionSort fun a b => time a ≤ time b) :=
    (List.perm_insertionSort _ _).symm
  have hsorted := List.pairwise_insertionSort (fun a b : α => time a ≤ time b) L
  rw [← prod_reverse_map_eq_layerProd (hc := hc) (hp.nodup_iff.1 hn)
    (fun a => hp.mem_iff.symm.trans (hs a)) hsorted fun a ha => ht a (hp.mem_iff.2 ha),
    ← mul_one (List.prod _), prod_reverse_map_mul_eq_foldl, ← mul_one (List.prod _),
    prod_reverse_map_mul_eq_foldl]
  refine hp.foldl_eq_of_inversions (fun a b hab hba z => ?_) 1
  by_cases e : a = b
  · rw [e]
  have hcomm : Commute (g a) (g b) := by
    rcases (List.pairwise_iff_forall_sublist.1 hsorted hba).lt_or_eq with h | h
    · exact List.pairwise_iff_forall_sublist.1 hL hab h
    · exact hc a ((hs a).1 (hab.subset (by simp))) b ((hs b).1 (hab.subset (by simp))) e h.symm
  simp only [← mul_assoc, hcomm.eq]

end FTQCLean.Tower

namespace CSSTower

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The Kraus operator of a location acts on its qubits only** (Gottesman
`arXiv:1310.2984v3`, l.111): for any basis, Pauli fault and outcome, the Kraus operator of a
location is supported on the qubits of the location. -/
theorem isSupportedOn_kraus (β : Bool) (op : Op Q) (f : Fault) (m : Bool) :
    ManyBody.IsSupportedOn (X := fun _ : Q => F2) (kraus β op f m) op.supp.toFinset := by
  have h0 : ManyBody.IsSupportedOn (X := fun _ : Q => F2)
      (0 : Matrix (Q → F2) (Q → F2) ℂ) op.supp.toFinset :=
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  have hpm : ∀ a b : Q → Bool, (∀ i, i ∉ op.supp → a i = false ∧ b i = false) →
      ManyBody.IsSupportedOn (X := fun _ : Q => F2) (pmat (toF a) (toF b)) op.supp.toFinset := by
    intro a b hab
    refine (Pauli.isSupportedOn_toMatrix _).mono fun i hi => ?_
    rw [List.mem_toFinset]
    by_contra h
    obtain ⟨ha, hb⟩ := hab i h
    simp [toF, ha, hb] at hi
  have hP : ManyBody.IsSupportedOn (X := fun _ : Q => F2)
      (pmat (toF (faultX op f)) (toF (faultZ op f))) op.supp.toFinset :=
    hpm _ _ fun i hi => by
      cases op <;> simp_all [faultX, faultZ, Op.supp]
  refine hP.mul ?_
  cases op with
  | prep q =>
    have hq : ∀ i, i ∉ (Op.prep q).supp → (Pi.single q m : Q → Bool) i = false ∧
        (0 : Q → Bool) i = false := fun i hi => by
      simp_all [Op.supp]
    cases β
    · simpa [baseKraus, toF] using (hpm _ 0 hq).mul (by
        simpa [Op.supp, GenPauli.support_Z] using
          Pauli.isSupportedOn_measProj (Pauli.Z q) (bf m))
    · simpa [baseKraus, toF] using (hpm 0 _ fun i hi => (hq i hi).symm).mul (by
        simpa [Op.supp, GenPauli.support_X] using
          Pauli.isSupportedOn_measProj (Pauli.X q) (bf m))
  | cnot a c hac =>
    cases m
    · cases β
      · simpa [baseKraus, Op.supp, CliffordGate.support, CliffordGate.toMatrix] using
          (CliffordGate.CNOT a c hac).isSupportedOn_toMatrix
      · simpa [baseKraus, Op.supp, CliffordGate.support, CliffordGate.toMatrix,
          Finset.pair_comm] using
          (CliffordGate.CNOT c a hac.symm).isSupportedOn_toMatrix
    · simpa [baseKraus] using h0
  | meas q =>
    cases β
    · simpa [baseKraus, Op.supp, GenPauli.support_Z] using
        Pauli.isSupportedOn_measProj (Pauli.Z q) (bf m)
    · simpa [baseKraus, Op.supp, GenPauli.support_X] using
        Pauli.isSupportedOn_measProj (Pauli.X q) (bf m)
  | wait q =>
    cases m
    · simpa [baseKraus] using ManyBody.isSupportedOn_one (X := fun _ : Q => F2) _
    · simpa [baseKraus] using h0

/-- **Kraus operators of locations on disjoint qubits commute** (Gottesman `arXiv:1310.2984v3`,
l.111), whatever their bases, faults and outcomes. -/
theorem kraus_commute_of_disjoint {op op' : Op Q} (h : op.supp.Disjoint op'.supp)
    (β β' : Bool) (f f' : Fault) (m m' : Bool) :
    Commute (kraus β op f m) (kraus β' op' f' m') :=
  (isSupportedOn_kraus β op f m).commute_of_disjoint (isSupportedOn_kraus β' op' f' m')
    (Finset.disjoint_left.2 fun _ ha hb =>
      List.disjoint_left.1 h (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb))

end CSSTower

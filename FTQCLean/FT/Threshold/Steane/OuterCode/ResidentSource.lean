/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Factory.ColumnCover

/-! # Physical cause of a data or report disturbance inside one EC

A faulty factory can displace its consumed candidate on a different wire.
The original address remains charged while its affected column is determined
by the actual first-success candidate of that half-round. -/

open Finset Steane713.Syndrome Steane713.Syndrome.WaitHistory Steane713.Syndrome.Extraction
open Steane713.Ancilla.FactoryHistory

namespace Steane713.Ancilla.Preparation.Outer.Resident

def ecColumn (h : Six) (s : Layout.ThreeRound.Address) : Wire :=
  match s.2.2 with
  | .factory .. => (h s.1 s.2.1).selectedWire
  | _ => siteColumn (E := Unit) (n := 0) (.inl ((),s))

theorem active_source (h : Six) (one : ∀ p a, (h p a).charged.card ≤ 1)
    {i : Wire} (active : i ∈ (normalizedEC h).activeColumns) :
    ∃ s : Layout.ThreeRound.Address, s.2.2 ∈ (h s.1 s.2.1).charged ∧ ecColumn h s = i := by
  obtain ⟨p,a,hit⟩ := (mem_filter.mp active).2
  let v := h p a
  rcases hit with ⟨k,hk⟩ | ⟨t,ht⟩
  · exact ⟨(p,a,k.site i),wait_hit v k i hk,by cases k <;> rfl⟩
  · rcases active_label_source v a t i ht with ext | anc
    · exact ⟨(p,a,t.site v.half.backup i),external_hit v t _ i ext,by cases t <;> rfl⟩
    · obtain ⟨same,l,_,hl⟩ := selected_charge (one p a) anc
      exact ⟨(p,a,.factory _ l),hl,same.symm⟩

/-- With a quiet EC, even an uncorrectable input has the Pauli exponents
of its true Hamming residual. The complete signed operator and its amplitude
are retained by the separate native branch transfer. -/
theorem quiet_exponents (D : EC) (quiet : ∀ i, i ∉ D.activeColumns) (P : Pauli Wire) :
    let R := (HadamardRect.representative (HadamardRect.syndromeOf P))⁻¹ * P
    (D.out P).x = R.x ∧ (D.out P).z = R.z := by
  have atLeaf (i : Wire) := D.quiet_active (quiet i) P
  have picked : D.picked P = (P.x,P.z) := Prod.ext
    (funext fun i => congrArg Prod.fst (atLeaf i).1)
    (funext fun i => congrArg Prod.snd (atLeaf i).1)
  have x : (D.beforeFrame P).x = P.x := funext fun i => congrArg Prod.fst (atLeaf i).2
  have z : (D.beforeFrame P).z = P.z := funext fun i => congrArg Prod.snd (atLeaf i).2
  change (D.out P).x = _ ∧ (D.out P).z = _
  simp only [EC.out,picked,PauliHistory.labelSector,HadamardRect.syndromeOf,GenPauli.mul_x,
    GenPauli.mul_z,x,z,and_self]

end Steane713.Ancilla.Preparation.Outer.Resident

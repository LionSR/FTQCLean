/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagFTEC
import FTQCLean.FT.LocationFlagCircuit

/-!
# Lookup decoders for flag error correction

The flag protocol `PauliFrame.flagFTEC` is fault tolerant once its decoder corrects every error of
weight at most one and, after a flag of generator `j`, every flagged error of `H j`
(`PauliFrame.flagFTEC_isFTEC`). A lookup table does this whenever errors of each class with the
same syndrome differ by a stabilizer. This file builds that table and reduces fault tolerance of
flag error correction for a code given by flagged circuits to a finite check.

## Main definitions

* `PauliFrame.lookup`: a decoder returning an error of a given set with the given syndrome.
* `PauliFrame.flagLookup`: the flag-aware lookup decoder.
* `PauliFrame.LocationFlagCircuit.hookList`: the flagged errors of a flagged circuit, as a list.
* `PauliFrame.circSpan`: the stabilizer space spanned by the measured operators of the circuits.

## Main statements

* `PauliFrame.flagFTEC_flagLookup_isFTEC`: flag error correction with the lookup decoder is
  fault tolerant for `t = 1` if single-qubit errors, and for each generator its flagged errors, are
  distinguishable up to stabilizers.
* `PauliFrame.flagCircuits_isFTEC`: the same for a code whose generators are measured by flagged
  circuits, with the distinguishability conditions stated over finite lists, so that they can be
  checked by `decide`.

Sources: R. Chao and B. W. Reichardt, *Quantum error correction with only two extra qubits*,
Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329; C. Chamberland and M. E. Beverland,
*Flag fault-tolerant error correction with arbitrary distance codes*, Quantum 2, 53 (2018),
arXiv:1708.02246.
-/

open Finset

namespace PauliFrame

section Lookup

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Classical in
/-- **The lookup decoder** for a set `S` of errors: an error of `S` with syndrome `s` if there is
one, otherwise any error with syndrome `s`, otherwise `0`. -/
noncomputable def lookup (M : κ → Symp ι F2) (S : Set (Symp ι F2)) (s : κ → F2) : Symp ι F2 :=
  if h : ∃ g ∈ S, syn M g = s then h.choose
  else if h' : ∃ g, syn M g = s then h'.choose else 0

/-- The lookup decoder returns a correction with the syndrome of the error. -/
theorem syn_lookup_syn (M : κ → Symp ι F2) (S : Set (Symp ι F2)) (x : Symp ι F2) :
    syn M (lookup M S (syn M x)) = syn M x := by
  unfold lookup
  split_ifs with h h'
  · exact h.choose_spec.2
  · exact h'.choose_spec
  · exact absurd ⟨x, rfl⟩ h'

/-- **The lookup decoder corrects every error of `S`** up to a stabilizer, if errors of `S` with
the same syndrome differ by a stabilizer. -/
theorem add_lookup_mem {M : κ → Symp ι F2} {S : Set (Symp ι F2)} {V : Submodule F2 (Symp ι F2)}
    (hS : ∀ g ∈ S, ∀ g' ∈ S, syn M g = syn M g' → g + g' ∈ V) {g : Symp ι F2} (hg : g ∈ S) :
    g + lookup M S (syn M g) ∈ V := by
  have h : ∃ g' ∈ S, syn M g' = syn M g := ⟨g, hg, rfl⟩
  rw [lookup, dite_eq_left_of_eq_true (eq_true h)]
  exact hS g hg _ h.choose_spec.1 h.choose_spec.2.symm

end Lookup

section FlagLookup

variable {ι : Type*} [Fintype ι] {Ψ : ℕ → Type*}

/-- **The flag-aware lookup decoder**: without a flag, the lookup decoder for errors of weight at
most one; after a flag of generator `j`, the lookup decoder for the flagged errors `H j`. -/
noncomputable def flagLookup (M : ℕ → Symp ι F2) (m : ℕ) (H : ℕ → Set (Symp ι F2)) :
    Option ℕ → (Fin m → F2) → Symp ι F2
  | none => lookup (fun j : Fin m => M j) {g | Symp.weight g ≤ 1}
  | some j => lookup (fun j : Fin m => M j) (H j)

theorem syn_flagLookup (M : ℕ → Symp ι F2) (m : ℕ) (H : ℕ → Set (Symp ι F2)) (o : Option ℕ)
    (x : Symp ι F2) :
    syn (fun j : Fin m => M j) (flagLookup M m H o (syn (fun j : Fin m => M j) x)) =
      syn (fun j : Fin m => M j) x := by
  cases o <;> exact syn_lookup_syn _ _ x

/-- **Flag error correction with the lookup decoder is fault tolerant for one fault**, if errors
of weight at most one with the same syndrome differ by a stabilizer, and so do the flagged errors
of each generator. -/
theorem flagFTEC_flagLookup_isFTEC {V : Submodule F2 (Symp ι F2)}
    {G : (j : ℕ) → LocationFlagGadget ι (Ψ j)} {M : ℕ → Symp ι F2} {m : ℕ} {H : ℕ → Set (Symp ι F2)}
    (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hspan : ∀ x, syn (fun j : Fin m => M j) x = 0 → x ∈ Symp.dual V)
    (hG : ∀ j, (G j).IsFlagStep (M j) (H j))
    (hD0 : ∀ g g', Symp.weight g ≤ 1 → Symp.weight g' ≤ 1 →
      syn (fun j : Fin m => M j) g = syn (fun j : Fin m => M j) g' → g + g' ∈ V)
    (hDF : ∀ j < m, ∀ g ∈ H j, ∀ g' ∈ H j,
      syn (fun j : Fin m => M j) g = syn (fun j : Fin m => M j) g' → g + g' ∈ V) :
    (flagFTEC G m (flagLookup M m H)).IsFTEC V 1 :=
  flagFTEC_isFTEC hV hMV hspan hG (syn_flagLookup M m H)
    (fun _ hg => add_lookup_mem (fun g hg g' hg' => hD0 g g' hg hg') hg)
    (fun j hj _ hg => add_lookup_mem (hDF j hj) hg)

end FlagLookup

section Circuits

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

/-- The single-qubit Pauli `(a, b)` on qubit `q`. -/
def sgl (q : ι) (a b : F2) : Symp ι F2 := Symp.mk (Pi.single q a) (Pi.single q b)

/-- A frame of weight at most one is a single-qubit Pauli. -/
theorem exists_sgl_of_weight_le_one [Nonempty ι] {g : Symp ι F2} (hg : Symp.weight g ≤ 1) :
    ∃ (q : ι) (a b : F2), g = sgl q a b := by
  rcases Finset.card_le_one_iff_subset_singleton.1 hg with ⟨q, hq⟩
  refine ⟨q, Symp.x g q, Symp.z g q, Symp.ext_xz ?_ ?_⟩ <;> funext i <;>
    by_cases hi : i = q
  · subst hi; simp [sgl]
  · have := x_z_eq_zero_of_notMem (v := g) (i := i) fun h => hi (by simpa using hq h)
    simp [sgl, hi, this.1]
  · subst hi; simp [sgl]
  · have := x_z_eq_zero_of_notMem (v := g) (i := i) fun h => hi (by simpa using hq h)
    simp [sgl, hi, this.2]

namespace LocationFlagCircuit

variable (C : LocationFlagCircuit ι w)

/-- The flagged error with suffix after gate `j` and the Pauli `(u, v)` on the qubit of gate
`j`. -/
def hook (j : Fin w) (u v : F2) : Symp ι F2 :=
  push C.pos (mask (sufN j.val) C.ctrl) + push C.pos (single1 j u v)

/-- **The flagged errors of a flagged circuit, as a list.** -/
def hookList : List (Symp ι F2) :=
  0 :: push C.pos (mask (sufN 0) C.ctrl) :: (List.finRange w).flatMap fun j =>
    if 0 < j.val ∧ j.val ≤ w - 2 then [C.hook j 0 0, C.hook j 0 1, C.hook j 1 0, C.hook j 1 1]
    else []

omit [Fintype ι] in
theorem mem_hookList {g : Symp ι F2} (hg : g ∈ C.hookSet) : g ∈ C.hookList := by
  rcases hg with rfl | rfl | ⟨j, u, v, h1, h2, rfl⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j,
      List.mem_finRange j, ?_⟩))
    simp only [h1, h2, and_self, ↓reduceIte]
    change C.hook j u v ∈ _
    fin_cases u <;> fin_cases v
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))

end LocationFlagCircuit

/-- The stabilizer space spanned by the measured operators of the first `r` circuits. -/
def circSpan (circ : ℕ → LocationFlagCircuit ι w) (r : ℕ) : Submodule F2 (Symp ι F2) :=
  Submodule.span F2 (Set.range fun j : Fin r => (circ j).pauli)

omit [DecidableEq ι] in
/-- The span of pairwise commuting vectors is isotropic. -/
theorem span_le_dual_of_form {κ : Type*} {S : κ → Symp ι F2}
    (h : ∀ i j, Symp.form (S i) (S j) = 0) :
    Submodule.span F2 (Set.range S) ≤ Symp.dual (Submodule.span F2 (Set.range S)) := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    exact h i j
  | zero => exact LinearMap.map_zero₂ _ _
  | add v w _ _ hv hw => rw [map_add, LinearMap.add_apply, hv, hw, add_zero]
  | smul c v _ hv => rw [map_smul, LinearMap.smul_apply, hv, smul_zero]

omit [Fintype ι] in
theorem sum_smul_mem_circSpan (circ : ℕ → LocationFlagCircuit ι w) {r : ℕ} (c : Fin r → F2) :
    ∑ i, c i • (circ i).pauli ∈ circSpan circ r :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Flag error correction for a code measured by flagged circuits is fault tolerant for one
fault**, given that the generators commute and that single-qubit errors, and for each generator its
flagged errors, with the same syndrome differ by one of the listed stabilizers `cs`. The hypotheses
are stated with lists and Boolean searches so that `decide` checks them over the listed errors
only. -/
theorem flagCircuits_isFTEC (hw : 2 ≤ w) (circ : ℕ → LocationFlagCircuit ι w) (r : ℕ)
    (hcomm : ∀ i j : Fin r, Symp.form (circ i).pauli (circ j).pauli = 0)
    (cs : List (Fin r → F2))
    (hD0 : ∀ (q q' : ι) (a b a' b' : F2),
      syn (fun j : Fin r => (circ j).pauli) (sgl q a b) =
        syn (fun j : Fin r => (circ j).pauli) (sgl q' a' b') →
      cs.any (fun c => decide (sgl q a b + sgl q' a' b' = ∑ i, c i • (circ i).pauli)) = true)
    (hDF : ∀ j : Fin r, (circ j).hookList.Forall fun g => (circ j).hookList.Forall fun g' =>
      syn (fun j : Fin r => (circ j).pauli) g = syn (fun j : Fin r => (circ j).pauli) g' →
      cs.any (fun c => decide (g + g' = ∑ i, c i • (circ i).pauli)) = true) :
    (flagFTEC (fun j => (circ j).gadget) r
      (flagLookup (fun j => (circ j).pauli) r fun j => (circ j).hookSet)).IsFTEC
      (circSpan circ r) 1 := by
  have : Nonempty ι := ⟨(circ 0).pos ⟨0, by omega⟩⟩
  refine flagFTEC_flagLookup_isFTEC (span_le_dual_of_form hcomm)
    (fun j hj => Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    (fun _ h => mem_dual_of_syn_eq_zero rfl h) (fun j => (circ j).isFlagStep hw) ?_ ?_
  · intro g g' hg hg' hs
    obtain ⟨q, a, b, rfl⟩ := exists_sgl_of_weight_le_one hg
    obtain ⟨q', a', b', rfl⟩ := exists_sgl_of_weight_le_one hg'
    obtain ⟨c, -, hc⟩ := List.any_eq_true.1 (hD0 q q' a b a' b' hs)
    rw [of_decide_eq_true hc]
    exact sum_smul_mem_circSpan circ c
  · intro j hj g hg g' hg' hs
    obtain ⟨c, -, hc⟩ := List.any_eq_true.1 (List.forall_iff_forall_mem.1
      (List.forall_iff_forall_mem.1 (hDF ⟨j, hj⟩) g ((circ j).mem_hookList hg)) g'
      ((circ j).mem_hookList hg') hs)
    rw [of_decide_eq_true hc]
    exact sum_smul_mem_circSpan circ c

end Circuits

end PauliFrame

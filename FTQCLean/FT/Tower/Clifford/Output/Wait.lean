/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Clifford.Output.Tower

/-!
# Outputs that wait before they are used

The outputs of a factory may have to wait before the main computation uses them. Here every output
of a circuit gets `u` waits after its last location.

## Main statements

* `STower.OutCircuit.hold`: the circuit with `u` waits on every output.
* `STower.OutCircuit.hold_out`: for all Pauli faults, the output after the waits is the output of
  the circuit with a Pauli error. The error on an output is zero unless one of its waits is faulty.
* `STower.OutCircuit.Tight.hold`: if the circuit has no unlisted waits, then neither has the
  circuit with the added waits.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 5 and 6 (the ancillas are prepared before they are used).
-/

open Finset Matrix

namespace STower

open CSSTower HTower MInj

namespace OutCircuit

variable {Out I : Type} [Fintype I] [DecidableEq I]

/-- The program with `u` waits on each of the qubits `o i`. -/
noncomputable def waitPre {Q : Type} (o : I → Q) (u : ℕ) : Pre Q where
  Lp := I × Fin u
  prog := ((univ : Finset I).toList ×ˢ List.finRange u).map fun x => (x, .wait (o x.1))
  nodup := by
    rw [List.map_map]
    exact (List.map_id _).symm ▸ (nodup_toList _).product (List.nodup_finRange u)
  complete := fun x => by
    rw [List.map_map]
    exact List.mem_map.2 ⟨x, List.mem_product.2 ⟨mem_toList.2 (mem_univ _), List.mem_finRange _⟩,
      rfl⟩
  basis _ := false
  noMeas := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    rfl

/-- **The circuit with `u` waits on every output**, after its last location. -/
noncomputable def hold (T : OutCircuit Out I) (u : ℕ) : Circuit Out :=
  postCat T.C (waitPre T.o u)

/-- The time steps of `hold`: the waits follow the last locations on the outputs. -/
def holdTime (T : OutCircuit Out I) (u : ℕ) : T.C.L ⊕ (I × Fin u) → ℕ :=
  Sum.elim T.tm fun x => T.tE + 1 + x.2

/-- **The outputs after their waits.** For all Pauli faults, the output of the circuit with the
waits is the output of the circuit with a Pauli error `f`, for every weight `g` of the records of
the circuit. The error on the output `i` is zero unless a wait of this output is faulty. -/
theorem hold_out (T : OutCircuit Out I) (u : ℕ) (F : T.C.L ⊕ (I × Fin u) → Fault) :
    ∃ f : (I → Bool) × (I → Bool),
      (∀ i, (∀ j, F (.inr (i, j)) = 0) → f.1 i = false ∧ f.2 i = false) ∧
      ∀ (g : (T.C.L → Bool) → ℂ) (a a' : I → Bool),
        ∑ r : T.C.L ⊕ (I × Fin u) → Bool,
            g (r ∘ Sum.inl) * (T.hold u).outVal F (opI T.o a a') r =
          F2.sign ℂ (F2.ofBool (sgnI f a a')) *
            ∑ ρ, g ρ * T.C.outVal (F ∘ Sum.inl) (opI T.o a a') ρ := by
  let E := waitPre T.o u
  let D := frun E.basis (fun _ => false) (fun _ => false) (F ∘ Sum.inr) E.prog 0
  refine ⟨(D.1.v ∘ T.o, D.2.v ∘ T.o), fun i hi => ?_, fun g a a' => ?_⟩
  · refine frun_zero E.noMeas {z | ∀ i, z = T.o i → ∀ j, F (.inr (i, j)) = 0} _ (F ∘ Sum.inr) ?_ 0
      (fun _ _ => ⟨rfl, rfl⟩) (T.o i) fun i' h j => T.inj h ▸ hi j
    intro y hy
    obtain ⟨⟨i, j⟩, -, rfl⟩ := List.mem_map.1 hy
    by_cases h : ∀ j, F (.inr (i, j)) = 0
    · exact Or.inr ⟨fun z hz i' h' => T.inj ((List.mem_singleton.1 hz).symm.trans h') ▸ h, h j⟩
    · exact Or.inl fun z hz h' => h (h' i (List.mem_singleton.1 hz))
  · have h1 : E.back 0 (some (opI T.o a a')) = some (opI T.o a a') :=
      MInj.sback_waits _ _ _ _ (fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
        exact ⟨_, rfl⟩) _
    refine (sum_outVal_postCat T.C E F h1 g).trans ?_
    rw [mul_sum]
    refine sum_congr rfl fun ρ _ => ?_
    have h2 : spair D (opI T.o a a') = sgnI (D.1.v ∘ T.o, D.2.v ∘ T.o) a a' := by
      change D.1.v ⬝ᵥ _ + D.2.v ⬝ᵥ _ = _
      rw [opI, dot_extend T.inj, dot_extend T.inj]
      rfl
    exact (congrArg (fun b => g ρ * (F2.sign ℂ (F2.ofBool b) * _)) h2).trans (mul_left_comm _ _ _)

theorem times_waitPre {Q : Type} [DecidableEq Q] {o : I → Q} (ho : Function.Injective o)
    (u : ℕ) (τ : I × Fin u → ℕ) (i : I) :
    times τ (waitPre o u).prog (o i) = (List.finRange u).map fun j => τ (i, j) := by
  have key : ∀ l : List I, l.Nodup →
      times τ ((l ×ˢ List.finRange u).map fun x => (x, Op.wait (o x.1))) (o i) =
        if i ∈ l then (List.finRange u).map fun j => τ (i, j) else [] := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons k l ih =>
      intro hl
      obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
      rw [List.product_cons, List.map_append, times_append, ih h2]
      by_cases hk : k = i
      · subst hk
        rw [ite_eq_right h1, ite_eq_left List.mem_cons_self, List.append_nil]
        simp [times, List.filter_map, Function.comp_def, Op.supp]
      · rw [times_eq_nil fun x hx h => ?_, List.nil_append]
        · simp [List.mem_cons, Ne.symm hk]
        · simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
          obtain ⟨j, -, rfl⟩ := hx
          exact hk (ho (List.mem_singleton.1 h)).symm
  exact (key _ (nodup_toList _)).trans (ite_eq_left (mem_toList.2 (mem_univ i)))

/-- **The waits leave no unlisted wait**, if the circuit has none. -/
theorem Tight.hold {T : OutCircuit Out I} (h : T.Tight) (u : ℕ) :
    Gaps 0 (T.holdTime u) (T.hold u).prog := by
  intro (z : T.C.Q)
  have h0 : times (T.holdTime u) (T.hold u).prog z =
      times T.tm T.C.prog z ++ times (fun x : I × Fin u => T.tE + 1 + x.2) (waitPre T.o u).prog z :=
    (times_append _ _ _ z).trans (congrArg₂ _ (times_map _ Sum.inl _ z) (times_map _ Sum.inr _ z))
  rw [h0]
  by_cases hz : ∃ i, z = T.o i
  · obtain ⟨i, rfl⟩ := hz
    have h1 := times_waitPre T.inj u (fun x : I × Fin u => T.tE + 1 + x.2) i
    rw [h1]
    refine List.isChain_append.2 ⟨h.gaps _, ?_, fun s hs t ht => ?_⟩
    · refine List.isChain_iff_getElem.2 fun n hn => ?_
      simp
      omega
    · obtain ⟨A, B, h2, h3, -⟩ := T.regs.last_spec i
      rw [← h2, times_append, times_cons, ite_eq_left
        (show T.o i ∈ (Op.wait (T.o i)).supp from List.mem_singleton_self _),
        times_eq_nil h3, List.getLast?_append] at hs
      have h4 : T.tE = s := (h.last i).symm.trans (by simpa using hs)
      have h5 : t = T.tE + 1 := by
        cases u with
        | zero => simp at ht
        | succ u => simpa [List.finRange_succ, eq_comm] using ht
      omega
  · have h1 : times (fun x : I × Fin u => T.tE + 1 + x.2) (waitPre T.o u).prog z = [] :=
      times_eq_nil fun x hx h1 => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
        exact hz ⟨_, List.mem_singleton.1 h1⟩
    rw [h1, List.append_nil]
    exact h.gaps z

end OutCircuit
end STower

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Compiled.PlaceRun

/-!
# The CSS circuit of an exRec placed elsewhere

The CSS circuit of an exRec (`AGP.OneBlock.Spec.circuit`) places its locations on the qubits
`Fin Q` with the labels `Fin n`. Inside the simulation `FT(C)` the same locations sit on other
qubits with other labels. This file shows that the two runs agree
(`AGP.OneBlock.Spec.run_circuit_agree`): along a map of qubits injective on a set `U` holding
every qubit of the exRec, and a map of labels injective on `0, …, n - 1`, with the same bases,
faults and tape at corresponding labels, the run of the CSS circuit and the run of its locations
placed elsewhere agree on `U` and on the records, from states that agree on them.

## Main statements

* `AGP.cssProg_eq_map`: the CSS program of a list of locations, as a map over its labels.
* `AGP.OneBlock.Spec.run_circuit_agree`: the CSS circuit of an exRec placed elsewhere.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Theorem 14.1.
-/

namespace AGP

open CSSTower

/-- **The CSS program of a list of locations** is the map over its labels `l, …, l + len - 1`. -/
theorem cssProg_eq_map (m : ℕ) [NeZero m] {L : Type} (lbl : ℕ → L) (l : ℕ) (os : List Op) :
    cssProg m lbl l os = (List.range' l os.length).map fun a =>
      (lbl a, (os.getD (a - l) (.restG 0)).place (Fin.ofNat m)) := by
  induction os generalizing l with
  | nil => rfl
  | cons o os ih =>
    rw [cssProg, ih, List.length_cons, List.range'_succ, List.map_cons, Nat.sub_self,
      List.getD_cons_zero, Op.toCSS_eq_place]
    congr 1
    refine List.map_congr_left fun a ha => ?_
    have ha' : l + 1 ≤ a := (List.mem_range'_1.mp ha).1
    have he : a - l = a - (l + 1) + 1 := by omega
    rw [he, List.getD_cons_succ]

namespace OneBlock.Spec

variable (D : Spec)

/-- **The CSS circuit of an exRec placed elsewhere**: along a map `ι` of qubits injective on a set
`U` of qubits below `Q` holding every qubit of the exRec, and a map `lab` of labels injective on
`0, …, n - 1`, with the bases of the picture `p` and the same faults and tape at corresponding
labels, the run of the CSS circuit and the run of its locations placed along `ι` and `lab` agree
on `U` and on the records, from states that agree on them. -/
theorem run_circuit_agree [NeZero D.n] [NeZero D.Q] {X L' : Type} [DecidableEq X] [DecidableEq L']
    {ι : ℕ → X} {U : Set ℕ} (hUQ : ∀ q ∈ U, q < D.Q) (hι : Set.InjOn ι U)
    (hops : ∀ a < D.n, ∀ q ∈ (D.opAt a).qubits, q ∈ U) {lab : ℕ → L'}
    (hlab : Set.InjOn lab {a | a < D.n}) (p : Pic) {β' : L' → Bool}
    (hβ : ∀ a < D.n, β' (lab a) = p.basis (D.opAt a).basis) {G : Fin D.n → PF} {F' : L' → PF}
    (hF : ∀ a < D.n, F' (lab a) = G (Fin.ofNat D.n a)) {ω : Fin D.n → Bool} {ω' : L' → Bool}
    (hω : ∀ a < D.n, ω' (lab a) = ω (Fin.ofNat D.n a)) {s : PSt (Fin D.Q) (Fin D.n)}
    {s' : PSt X L'} (hv : ∀ q ∈ U, s.v (Fin.ofNat D.Q q) = s'.v (ι q))
    (hr : ∀ a < D.n, s.r (Fin.ofNat D.n a) = s'.r (lab a)) :
    (∀ q ∈ U, (run (fun i => p.basis (D.circuit.basis i)) D.circuit.prog G ω s).v
        (Fin.ofNat D.Q q) =
      (run β' ((List.range D.n).map fun a => (lab a, (D.opAt a).place ι)) F' ω' s').v (ι q)) ∧
      ∀ a < D.n, (run (fun i => p.basis (D.circuit.basis i)) D.circuit.prog G ω s).r
          (Fin.ofNat D.n a) =
        (run β' ((List.range D.n).map fun a => (lab a, (D.opAt a).place ι)) F' ω' s').r
          (lab a) := by
  have hval : ∀ a < D.n, ((Fin.ofNat D.n a : Fin D.n) : ℕ) = a := fun a ha => by
    simp [Nat.mod_eq_of_lt ha]
  have hprog : D.circuit.prog = (List.range D.n).map fun a =>
      (Fin.ofNat D.n a, (D.opAt a).place (Fin.ofNat D.Q)) := by
    change cssProg D.Q (Fin.ofNat D.n) 0 (D.pre ++ D.post) = _
    rw [cssProg_eq_map, length_ops, List.range_eq_range']
    rfl
  have hι₁ : Set.InjOn (fun q : ℕ => (Fin.ofNat D.Q q : Fin D.Q)) U := fun a ha b hb h => by
    have := congrArg Fin.val h
    simpa [Fin.val_ofNat, Nat.mod_eq_of_lt (hUQ a ha), Nat.mod_eq_of_lt (hUQ b hb)] using this
  have hl₁ : Set.InjOn (fun a : ℕ => (Fin.ofNat D.n a : Fin D.n)) {a | a < D.n} :=
    fun a ha b hb h => by
      have := congrArg Fin.val h
      rwa [hval a ha, hval b hb] at this
  rw [hprog]
  have h := run_place_agree hι₁ hι hl₁ hlab D.opAt (List.range D.n)
    (fun a ha => List.mem_range.mp ha) (fun a ha q hq => hops a (List.mem_range.mp ha) q hq)
    (β₁ := fun i => p.basis (D.circuit.basis i)) (β₂ := β')
    (fun a ha => by
      rw [hβ a (List.mem_range.mp ha)]
      change p.basis (D.opAt (Fin.ofNat D.n a : ℕ)).basis = _
      rw [hval a (List.mem_range.mp ha)])
    (fun a ha => (hF a (List.mem_range.mp ha)).symm)
    (fun a ha => (hω a (List.mem_range.mp ha)).symm) hv hr
  exact ⟨h.1, fun a ha => h.2 a ha⟩

end OneBlock.Spec

end AGP

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Architecture
import FTQCLean.FT.NearestNeighbor.TwoLines.ParallelBook
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Nearest-neighbour circuits with preparations, measurements and waits

Gottesman's Proposition 15.3: every circuit has an equivalent one whose gates act only on nearest
neighbours, with at most `O(n³ T)` locations. `NearestNeighbor.compile`
(`FTQCLean.FT.Noise.Architecture`) proves it for lists of two-qubit gates on a line.
Here the circuit is the general one of Definition 10.1, `CRec.ACircuit`: it prepares its qubits, it
has measurements at any step and gates that depend on the records of earlier measurements, and its
number of locations `T` counts preparations, measurements and waits. The qubits are the vertices of
any connected graph `G`, whose edges are the pairs of nearest neighbours; `D`-dimensional boxes of
the square lattice are an example (`CRec.gridGraph_connected`).

A gate on the qubits `u`, `v` is replaced by SWAPs along a path from `u` to `v`, the gate on two
neighbours, and the SWAPs back (`CRec.exists_chain`); the instructions act one after the other. The
outcome law, of all records and the final measurement of all qubits, does not change, and the new
circuit has at most `4 n² T` locations (`CRec.exists_nearestNeighbour`), less than the `O(n³ T)` of
the book.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.1, Proposition 15.3 (p. 282), Definition 10.1.

## Main definitions

* `CRec.SQ`, `CRec.SA`, `CRec.withSwap`: the gate set with the SWAP gate added.
* `CRec.AInstr.IsNear`: an instruction on one qubit or two neighbours.
* `CRec.gridGraph`: the `D`-dimensional box of the square lattice.

## Main statements

* `CRec.exists_nearestNeighbour`: Proposition 15.3 on every connected graph.
* `CRec.exists_nearestNeighbour_grid`: on the `D`-dimensional lattice.
-/

open Finset

namespace CRec

open CompilingEmbedded HilbertMB.MemTower.FProg

/-! ### The SWAP gate -/

section Swap

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- **A SWAP placed on the register** is the SWAP of the two images. -/
theorem embMat_swap {e : κ → ι} (he : Function.Injective e) {a b : κ} (h : a ≠ b) :
    embMat e (Clifford.swap a b) = Clifford.swap (e a) (e b) := by
  rw [Clifford.swap_eq a b h, Clifford.swap_eq _ _ (he.ne h), embMat_mul he, embMat_mul he,
    embMat_cnot he, embMat_cnot he]

omit [DecidableEq κ] in
/-- **Conjugation by a SWAP moves a gate** (Gottesman, Section 15.2.1). -/
theorem swap_mul_embMat_mul_swap (u v : ι) (e : κ → ι) (M : Matrix (κ → F2) (κ → F2) ℂ) :
    Clifford.swap u v * embMat e M * Clifford.swap u v = embMat (Equiv.swap u v ∘ e) M := by
  ext s' s
  rw [NearestNeighbor.swap_mul_mul_swap_apply, embMat_apply, embMat_apply]
  simp only [Function.comp_assoc, Function.comp_apply]
  congr 1
  apply propext
  constructor
  · intro h i hi
    simpa using h (Equiv.swap u v i) fun k hk => hi k (by rw [hk, Equiv.swap_apply_self])
  · intro h i hi
    exact h (Equiv.swap u v i) fun k hk => hi k (by
      rw [← Equiv.swap_apply_self u v (e k), hk, Equiv.swap_apply_self])

omit [Fintype κ] [Fintype ι] in
/-- The SWAP of two different qubits is unitary. -/
theorem swap_mem_unitaryGroup [Fintype ι] {u v : ι} (h : u ≠ v) :
    Clifford.swap u v ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  rw [Clifford.swap_eq u v h]
  exact mul_mem (mul_mem (Clifford.cnot_mem_unitaryGroup h)
    (Clifford.cnot_mem_unitaryGroup h.symm)) (Clifford.cnot_mem_unitaryGroup h)

end Swap

variable {K : Type} {κ A : K → Type} {ι R : Type}

/-- The qubits of the gates with the SWAP gate added, the kind `none`. -/
abbrev SQ (κ : K → Type) (k : Option K) : Type := k.elim (Fin 2) κ

/-- The parameters of the gates with the SWAP gate added. -/
abbrev SA (A : K → Type) (k : Option K) : Type := k.elim Unit A

instance [∀ k, Fintype (κ k)] : ∀ k, Fintype (SQ κ k)
  | none => inferInstanceAs (Fintype (Fin 2))
  | some k => inferInstanceAs (Fintype (κ k))

instance [∀ k, DecidableEq (κ k)] : ∀ k, DecidableEq (SQ κ k)
  | none => inferInstanceAs (DecidableEq (Fin 2))
  | some k => inferInstanceAs (DecidableEq (κ k))

variable [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]

/-- **The gate set with the SWAP gate added.** -/
noncomputable def withSwap (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∀ k, SA A k → Matrix.unitaryGroup (SQ κ k → F2) ℂ
  | none => fun _ => ⟨Clifford.swap (0 : Fin 2) (1 : Fin 2),
      swap_mem_unitaryGroup (by decide : (0 : Fin 2) ≠ 1)⟩
  | some k => V k

variable [DecidableEq ι]

/-- **An instruction on one qubit or on two nearest neighbours.** -/
def AInstr.IsNear (G : SimpleGraph ι) (a : AInstr κ A ι R) : Prop :=
  (∃ q, a.foot = {q}) ∨ ∃ u v, G.Adj u v ∧ a.foot = {u, v}

/-- The SWAP of two qubits as an instruction. -/
def swapI {u v : ι} (h : u ≠ v) : AInstr (SQ κ) (SA A) ι R :=
  .gate none ⟨![u, v], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm h]⟩ fun _ => ()

omit [∀ k, DecidableEq (κ k)] in
theorem foot_swapI {u v : ι} (h : u ≠ v) :
    (swapI h : AInstr (SQ κ) (SA A) ι R).foot = {u, v} := by
  ext x
  simp only [AInstr.foot, swapI, mem_map, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    revert i
    exact Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩
  · rintro (rfl | rfl)
    · exact ⟨(0 : Fin 2), rfl⟩
    · exact ⟨(1 : Fin 2), rfl⟩

variable [Fintype ι]

/-- **The matrices of a chain of unitary instructions**: the gates `l`, the first acting first. -/
def Realizes (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ)
    (l : List (AInstr κ A ι R)) (U : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ) : Prop :=
  ∃ us : List ((R → F2) → Matrix (ι → F2) (ι → F2) ℂ),
    l.map (AInstr.toB V) = us.map BStep.unit ∧ ∀ ρ, (us.reverse.map fun U => U ρ).prod = U ρ

theorem Realizes.append {V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ}
    {l l' : List (AInstr κ A ι R)} {U U' : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ}
    (h : Realizes V l U) (h' : Realizes V l' U') : Realizes V (l ++ l') fun ρ => U' ρ * U ρ := by
  obtain ⟨us, h1, h2⟩ := h
  obtain ⟨us', h1', h2'⟩ := h'
  exact ⟨us ++ us', by rw [List.map_append, List.map_append, h1, h1'], fun ρ => by
    rw [List.reverse_append, List.map_append, List.prod_append, h2, h2']⟩

theorem realizes_swapI (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) {u v : ι} (h : u ≠ v) :
    Realizes (withSwap V) [(swapI h : AInstr (SQ κ) (SA A) ι R)] fun _ => Clifford.swap u v :=
  ⟨[fun _ => Clifford.swap u v], by
    simp only [List.map_cons, List.map_nil, AInstr.toB, swapI, withSwap]
    congr 2
    funext _
    exact embMat_swap (κ := Fin 2) (e := ![u, v]) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm h]) (a := 0) (b := 1) (by decide),
    fun ρ => by simp⟩

/-- **The SWAP chain of a gate** (Proposition 15.3): a gate on two qubits joined by a path of `G` is
the product of at most twice as many gates on nearest neighbours as the path has edges. -/
theorem exists_chain (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) (G : SimpleGraph ι) {k : K}
    {x₀ x₁ : κ k} (hx : x₀ ≠ x₁) (hκ : ∀ x, x = x₀ ∨ x = x₁) (f : (R → F2) → A k) {u v : ι}
    (p : G.Walk u v) (e : κ k ↪ ι) (hu : e x₀ = u) (hv : e x₁ = v) (hp : p.IsPath) :
    ∃ l : List (AInstr (SQ κ) (SA A) ι R), (∀ a ∈ l, a.IsNear G ∧ a.slot = none) ∧
      l.length ≤ 2 * p.length ∧
      Realizes (withSwap V) l fun ρ => embMat e (V k (f ρ)).val := by
  induction p generalizing e with
  | nil => exact absurd (e.injective (hu.trans hv.symm)) hx
  | @cons u w v h q ih =>
    by_cases hwv : w = v
    · subst hwv
      refine ⟨[.gate (some k) e f], fun a ha => ?_, ?_, ⟨[_], rfl, fun ρ => ?_⟩⟩
      · rw [List.mem_singleton.1 ha]
        refine ⟨Or.inr ⟨u, w, h, ?_⟩, rfl⟩
        change univ.map e = {u, w}
        ext y
        simp only [mem_map, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨x, rfl⟩
          rcases hκ x with rfl | rfl
          · exact Or.inl hu
          · exact Or.inr hv
        · rintro (rfl | rfl)
          · exact ⟨x₀, hu⟩
          · exact ⟨x₁, hv⟩
      · simp only [List.length_cons, List.length_nil, SimpleGraph.Walk.length_cons]
        omega
      · simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.prod_singleton]
        rfl
    · have hvu : v ≠ u := fun he => hx (e.injective (by rw [hu, hv, he]))
      obtain ⟨l, hl, hlen, hr⟩ := ih (e.trans (Equiv.swap u w).toEmbedding)
        (by simp [hu]) (by simp [hv, Equiv.swap_apply_of_ne_of_ne hvu (Ne.symm hwv)])
        (SimpleGraph.Walk.cons_isPath_iff h q |>.1 hp).1
      refine ⟨[swapI h.ne] ++ l ++ [swapI h.ne], fun a ha => ?_, ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with (rfl | ha) | rfl
        · exact ⟨Or.inr ⟨u, w, h, foot_swapI _⟩, rfl⟩
        · exact hl a ha
        · exact ⟨Or.inr ⟨u, w, h, foot_swapI _⟩, rfl⟩
      · simp only [List.length_append, List.length_cons, List.length_nil,
          SimpleGraph.Walk.length_cons]
        omega
      · obtain ⟨us, h1, h2⟩ := ((realizes_swapI V h.ne).append hr).append (realizes_swapI V h.ne)
        refine ⟨us, h1, fun ρ => ?_⟩
        rw [h2]
        have := swap_mul_embMat_mul_swap u w (Equiv.swap u w ∘ e) (V k (f ρ)).val
        rw [← Function.comp_assoc, show ⇑(Equiv.swap u w) ∘ ⇑(Equiv.swap u w) = id from by
          funext x; simp, Function.id_comp] at this
        exact (mul_assoc _ _ _).symm.trans this

instance [∀ k, Nonempty (κ k)] : ∀ k, Nonempty (SQ κ k)
  | none => inferInstanceAs (Nonempty (Fin 2))
  | some k => inferInstanceAs (Nonempty (κ k))

variable [Fintype R] [DecidableEq R]

/-- **An instruction by instructions on nearest neighbours**, with the same action on the
branches of the records and the same measurements. -/
theorem exists_near [∀ k, Nonempty (κ k)] (hκ : ∀ k, Fintype.card (κ k) ≤ 2)
    (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) {G : SimpleGraph ι} (hG : G.Connected)
    (a : AInstr κ A ι R) :
    ∃ l : List (AInstr (SQ κ) (SA A) ι R), (∀ b ∈ l, b.IsNear G) ∧
      l.filterMap AInstr.slot = a.slot.toList ∧ l.length ≤ 2 * Fintype.card ι ∧
      ∀ c c' : List (BStep ι R), brRun (c ++ l.map (AInstr.toB (withSwap V)) ++ c') =
        brRun (c ++ [a.toB V] ++ c') := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.2 hG.nonempty
  cases a with
  | meas q s =>
    exact ⟨[.meas q s], fun b hb => by
      rw [List.mem_singleton.1 hb]
      exact Or.inl ⟨q, rfl⟩, rfl, by simp only [List.length_singleton]; omega, fun _ _ => rfl⟩
  | gate k e f =>
    have x₀ : κ k := Classical.arbitrary _
    by_cases h1 : ∃ x₁, x₀ ≠ x₁
    · obtain ⟨x₁, hx⟩ := h1
      have h2 : ∀ x, x = x₀ ∨ x = x₁ := fun x => by
        by_contra hn
        simp only [not_or] at hn
        have : #({x, x₀, x₁} : Finset (κ k)) = 3 := card_eq_three.2 ⟨_, _, _, hn.1, hn.2, hx, rfl⟩
        have := (card_le_univ ({x, x₀, x₁} : Finset (κ k))).trans (hκ k)
        omega
      obtain ⟨p, hp⟩ := hG.exists_isPath (e x₀) (e x₁)
      obtain ⟨l, hl, hlen, us, hus, hprod⟩ := exists_chain V G hx h2 f p e rfl rfl hp
      refine ⟨l, fun b hb => (hl b hb).1, List.filterMap_eq_nil_iff.2 fun b hb => (hl b hb).2,
        hlen.trans (Nat.mul_le_mul_left _ hp.length_lt.le), fun c c' => ?_⟩
      rw [hus, brRun_append_units]
      simp only [hprod]
      rfl
    · simp only [not_exists, not_not] at h1
      refine ⟨[.gate (some k) e f], fun b hb => ?_, rfl, by
        simp only [List.length_singleton]; omega, fun _ _ => rfl⟩
      rw [List.mem_singleton.1 hb]
      refine Or.inl ⟨e x₀, ?_⟩
      change univ.map e = {e x₀}
      ext y
      simp only [mem_map, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨x, hx⟩ => by rw [← hx, ← h1 x], fun hy => ⟨x₀, hy.symm⟩⟩

/-- **Proposition 15.3 on a connected graph of qubits** (Gottesman, p. 282). Let `c` be a circuit
(Definition 10.1, `CRec.ACircuit`) with preparations, gates on one or two qubits chosen by the
records, measurements at any step and waits, on the `n` vertices of a connected graph `G`. There is
a circuit `c'`, with the SWAP gate added to the gate set, whose instructions act on one qubit or two
nearest neighbours of `G`, with the same joint law of all records and the final measurement of all
qubits, and with at most `4 n² T` locations, where `T` is the number of locations of `c`. -/
theorem exists_nearestNeighbour [∀ k, Nonempty (κ k)] (hκ : ∀ k, Fintype.card (κ k) ≤ 2)
    (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) {G : SimpleGraph ι} (hG : G.Connected)
    (c : ACircuit κ A ι R) :
    ∃ c' : ACircuit (SQ κ) (SA A) ι R, (∀ L ∈ c'.layers, ∀ a ∈ L, a.IsNear G) ∧
      aLaw (withSwap V) c' = aLaw V c ∧ c'.size ≤ 4 * Fintype.card ι ^ 2 * c.size := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.2 hG.nonempty
  choose F h1 h2 h3 h4 using exists_near (R := R) hκ V hG
  have hslot : ∀ l : List (AInstr κ A ι R),
      (l.flatMap F).filterMap AInstr.slot = l.filterMap AInstr.slot := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.filterMap_append, ih, h2]
      cases h : a.slot <;> simp [h]
  have hrun : ∀ (l : List (AInstr κ A ι R)) (p : List (BStep ι R)),
      brRun (p ++ (l.flatMap F).map (AInstr.toB (withSwap V))) =
        brRun (p ++ l.map (AInstr.toB V)) := fun l => by
    induction l with
    | nil => intro p; rfl
    | cons a l ih =>
      intro p
      rw [List.flatMap_cons, List.map_append, ← List.append_assoc, h4, ih, List.map_cons,
        List.append_assoc, List.singleton_append]
  have hlen : ∀ l : List (AInstr κ A ι R),
      (l.flatMap F).length ≤ 2 * Fintype.card ι * l.length := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, mul_add, mul_one, add_comm]
      exact Nat.add_le_add ih (h3 a)
  let c' : ACircuit (SQ κ) (SA A) ι R :=
    { layers := (c.layers.flatten.flatMap F).map fun a => [a]
      nodup := by rw [← List.flatMap_def, List.flatMap_singleton', hslot]; exact c.nodup
      disj := layersDisj_singletons _ _ }
  refine ⟨c', fun L hL a ha => ?_, ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hL
    obtain ⟨d, -, hd⟩ := List.mem_flatMap.1 hb
    rw [List.mem_singleton.1 ha]
    exact h1 d b hd
  · have h := hrun c.layers.flatten []
    simp only [List.nil_append] at h
    unfold aLaw brLaw
    simp only [c', ← List.flatMap_def, List.flatMap_singleton', h]
  · have h5 : c'.size ≤ 2 * (Fintype.card ι * (c'.layers.length + 1)) :=
      sizeT_le c'.disj fun a => by
        cases a with
        | gate k e f => exact Finset.univ_nonempty.map
        | meas q s => exact Finset.singleton_nonempty q
    have h6 : c'.layers.length ≤ 2 * Fintype.card ι * c.layers.flatten.length := by
      simpa only [c', List.length_map] using hlen _
    have h7 : c.layers.flatten.length + 1 ≤ c.size := by
      unfold ACircuit.size sizeT
      omega
    calc c'.size ≤ 2 * (Fintype.card ι * (2 * Fintype.card ι * c.layers.flatten.length + 1)) :=
          h5.trans (by gcongr)
      _ ≤ 2 * (Fintype.card ι * (2 * Fintype.card ι * (c.layers.flatten.length + 1))) := by
          gcongr
          nlinarith
      _ ≤ 2 * (Fintype.card ι * (2 * Fintype.card ι * c.size)) := by gcongr
      _ = _ := by ring

/-! ### The `D`-dimensional square lattice -/

/-- **The box of side `m` of the `D`-dimensional square lattice**: two sites are nearest neighbours
if they differ by one in one coordinate (`Geometry.LineAdj`). -/
def gridGraph (D m : ℕ) : SimpleGraph (Fin D → Fin m) where
  Adj p q := ∃ i, Geometry.LineAdj (p i) (q i) ∧ ∀ j, j ≠ i → p j = q j
  symm := ⟨fun _ _ ⟨i, h, h'⟩ => ⟨i, h.symm, fun j hj => (h' j hj).symm⟩⟩
  loopless := ⟨fun p ⟨i, h, _⟩ => by unfold Geometry.LineAdj at h; omega⟩

/-- One coordinate can be moved to `0` by steps between neighbours. -/
theorem reachable_update {D m : ℕ} (p : Fin D → Fin (m + 1)) (i : Fin D) :
    ∀ x : ℕ, ∀ hx : x < m + 1, (gridGraph D (m + 1)).Reachable (Function.update p i ⟨x, hx⟩)
      (Function.update p i 0)
  | 0, _ => SimpleGraph.Reachable.rfl
  | x + 1, hx => by
    refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ⟨i, ?_, fun j hj => ?_⟩)
      (reachable_update p i x (by omega))
    · simp only [Function.update_self]
      exact Or.inr rfl
    · simp [Function.update_of_ne hj]

/-- **The boxes of the lattice are connected.** -/
theorem gridGraph_connected (D m : ℕ) : (gridGraph D (m + 1)).Connected := by
  have h : ∀ (s : Finset (Fin D)) (p : Fin D → Fin (m + 1)),
      (gridGraph D (m + 1)).Reachable p fun i => if i ∈ s then 0 else p i := fun s p => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      refine ih.trans ?_
      have h := reachable_update (fun i => if i ∈ s then 0 else p i) i (p i) (p i).isLt
      convert h using 1
      · funext j
        by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [Function.update_of_ne hj]
      · funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
  have h0 : ∀ p, (gridGraph D (m + 1)).Reachable p 0 := fun p => by
    convert h univ p using 1
    funext i
    simp
  exact { preconnected := fun p q => (h0 p).trans (h0 q).symm, nonempty := ⟨0⟩ }

/-- **Proposition 15.3 on the `D`-dimensional square lattice** (Gottesman, p. 282: "the qubits are
arranged on some sort of regular `D`-dimensional structure (most often a square grid)"): a circuit
on the `n = (m + 1) ^ D` sites of a box has an equivalent one, with gates on one qubit or two
nearest neighbours and at most `4 n³ T` locations. -/
theorem exists_nearestNeighbour_grid [∀ k, Nonempty (κ k)] (hκ : ∀ k, Fintype.card (κ k) ≤ 2)
    (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) (D m : ℕ)
    (c : ACircuit κ A (Fin D → Fin (m + 1)) R) :
    ∃ c' : ACircuit (SQ κ) (SA A) (Fin D → Fin (m + 1)) R,
      (∀ L ∈ c'.layers, ∀ a ∈ L, a.IsNear (gridGraph D (m + 1))) ∧
      aLaw (withSwap V) c' = aLaw V c ∧ c'.size ≤ 4 * ((m + 1) ^ D) ^ 3 * c.size := by
  obtain ⟨c', h1, h2, h3⟩ := exists_nearestNeighbour hκ V (gridGraph_connected D m) c
  refine ⟨c', h1, h2, h3.trans ?_⟩
  rw [Fintype.card_pi_const, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.pow_pos (Nat.succ_pos m)) (by norm_num)))

end CRec

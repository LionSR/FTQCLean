/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.MagicInject

/-!
# The threshold theorem with magic states injected inside the tower

The tower of `MTower` takes its magic states as a noiseless input encoded `l` times
(`MTower.encIn`). Here the magic states are injected inside the tower: the level `k + 1` is the
injection encoder of every register qubit (`MInj.epre`, 18 physical locations, noisy) followed by
`FT` of the level `k`, so the physical register `σ` (raw magic states) enters at the top level
and is encoded by noisy encoders at every level, those of the lower levels being compiled by the
higher ones. This is the non-fault-tolerant encoding of Gottesman's Section 13.4 (L11774,
L11813) done level by level.

## The model

* `MInj.JLevel`, `MInj.JLevel.next`: `B_{k+1} = preCat (FT (B_k')) (encoders)`, where `B_k'` is
  `B_k` with its waits on unprepared qubits outside the register turned into preparations
  (`MInj.fixT`); flags, decoders and owners as in `MTower.ILevel.next`; the register qubits of
  `B_{k+1}` are the encoder inputs, their first locations the encoder input waits.
* `MInj.MagicIn`: the magic qubits of a circuit with feed-forward `A` (never prepared, first
  location a plain wait of rank `0`, Hadamard and phase gates on magic or prepared qubits);
  `MInj.withWaits`, `MInj.MagicIn.ofWaits`: any circuit with its magic qubits gets input waits,
  without changing its ideal law (`MInj.adaptLaw_withWaits`).
* The noise: Pauli faults at every location of the level `n` (encoders of all levels included),
  adversarial local stochastic (`AdvNoise`), possibly depending on the logical record, as in
  `MTower.anoisyI`.

## Main statements

* `MInj.jReduction` (**level reduction with injection**): `LevelReduction` between consecutive
  levels; the malignant sets of a location are the pairs of its extended rectangle, and at the
  first location on a register qubit also the 18 single locations of its encoder.
* `MInj.inj_statDist_le_of_advNoise`, `MInj.inj_statDist_le` (**Theorem 14.7 with injected
  magic states**): for `p ≤ p_th / 2`, `p_th = 1 / 327645`, the outcome distribution of the level
  `n` is within `|L| p_th (p / p_th) ^ (2 ^ n) + 37 |R| p` of the adaptive Born law of `A` on
  `σ`. The Clifford part is suppressed doubly exponentially; every injected magic state carries
  an error `O(p)` independent of `n` (`MInj.ωRate_le`), as injection should.
* `MInj.tInj_inj_statDist_le`: the `T` gate by injection (`MTower.tInj`) with its input
  `|0⟩ ⊗ |A⟩` injected inside the tower: within `8 p_th (p / p_th) ^ (2 ^ n) + 74 p` of
  `((2 + √2) / 4, (2 - √2) / 4)`.

## What remains

* **Distillation inside the tower.** The injected states have error `O(p)` at every level; to
  make it arbitrarily small, Protocol 13.4 (`DistillCircuit`) must consume them inside the
  tower. Its analysis needs the tolerance of the distillation circuit to bad *input* locations
  whose Pauli faults depend on the logical record (the faults that `MInj.bornLawI_inj` moves to
  the first locations depend on the slice `κ`), which `MTower.anoisyI` allows but
  `DistillCircuit.gadget_output_T` does not state.
* The compositions `MagicCompiled`, `MagicRealize`, `MagicLocal` and the delayed variant still
  use `MTower`; re-deriving them over `MInj.jlevel` is routine but not done.
* Pauli faults only; CP faults are not covered.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2, 13.4 (L11774, L11813), 14.4 (Procedure 14.1, Theorem 14.6),
14.7 (Definition 14.9, Theorem 14.7) and Theorem 10.4.
-/

open Matrix Finset

open scoped ComplexOrder

namespace MInj

open CSSTower HTower STower ATower MTower

/-! ### Waits on unprepared qubits outside a register -/

section FixT

variable {Out : Type}

/-- **`C` with its waits on the qubits not yet prepared and not in `T` turned into
preparations** (`CSSTower.fixP T`): the register `T` keeps its waits. -/
abbrev fixT (C : STower.Circuit Out) (T : Finset C.Q) : STower.Circuit Out where
  Q := C.Q
  L := C.L
  prog := fixP T C.prog
  nodup := by rw [map_fst_fixP]; exact C.nodup
  complete := fun l => by rw [map_fst_fixP]; exact C.complete l
  basis := C.basis
  readout := C.readout
  had := C.had
  ph := C.ph
  dg := C.dg

/-- **Turning the waits outside the register into preparations changes no Born law**, if the
Hadamard and phase gates act on qubits of the register or prepared earlier. -/
theorem recDistI_fixT (C : STower.Circuit Out) {T : Finset C.Q} {S : Set C.Q} (hST : S ⊆ ↑T)
    (hC : PrepFirstH (fun l => C.had l || C.ph l) S C.prog)
    (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) :
    recDistI (fixT C T) ρ F = recDistI C ρ F := by
  refine eq_of_fhat_eq fun a => ?_
  rw [fourier_recDistI, fourier_recDistI]
  have h := (sback_fixP C.basis C.had C.ph C.dg a F C.prog S T hST hC).1
  change (trace (ρ * pmatO (sback C.basis C.had C.ph C.dg a F (fixP T C.prog)
    (some (0, 0, 0))))).re = _
  rw [h]
  rfl

theorem bornLawI_fixT [DecidableEq Out] (C : STower.Circuit Out) {T : Finset C.Q}
    {S : Set C.Q} (hST : S ⊆ ↑T) (hC : PrepFirstH (fun l => C.had l || C.ph l) S C.prog)
    (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) :
    bornLawI (fixT C T) ρ F = bornLawI C ρ F := by
  funext x
  rw [bornLawI_eq, bornLawI_eq, recDistI_fixT C hST hC]

end FixT

/-! ### First locations and prepared qubits -/

section Struct

variable {Q L : Type}

theorem FirstOn.cons {q : Q} {s : L} {P : List (L × Op Q)} (h : FirstOn q s P) (y : L × Op Q)
    (hy : q ∉ y.2.supp) : FirstOn q s (y :: P) := by
  obtain ⟨P1, P2, rfl, hP1⟩ := h
  refine ⟨y :: P1, P2, rfl, fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hP1 x hx

theorem FirstOn.head (q : Q) (s : L) (P : List (L × Op Q)) : FirstOn q s ((s, .wait q) :: P) :=
  ⟨[], P, rfl, fun _ h => absurd h List.not_mem_nil⟩

theorem FirstOn.cases {q : Q} {s : L} {x : L × Op Q} {P : List (L × Op Q)}
    (h : FirstOn q s (x :: P)) : x = (s, .wait q) ∨ (q ∉ x.2.supp ∧ FirstOn q s P) := by
  obtain ⟨P1, P2, he, hP1⟩ := h
  rcases P1 with _ | ⟨y, P1⟩
  · exact Or.inl (List.cons.inj he).1
  · obtain ⟨rfl, rfl⟩ := List.cons.inj he
    exact Or.inr ⟨hP1 _ List.mem_cons_self, P1, P2, rfl,
      fun z hz => hP1 z (List.mem_cons_of_mem _ hz)⟩

variable [DecidableEq Q]

theorem supp_fixP_head (T : Finset Q) (x : L × Op Q) (P : List (L × Op Q)) :
    ∃ x' T', fixP T (x :: P) = x' :: fixP T' P ∧ x'.1 = x.1 ∧ x'.2.supp = x.2.supp ∧
      T ⊆ T' := by
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q => exact ⟨_, _, rfl, rfl, rfl, Finset.subset_insert _ _⟩
  | cnot a b h => exact ⟨_, _, rfl, rfl, rfl, subset_rfl⟩
  | meas q => exact ⟨_, _, rfl, rfl, rfl, subset_rfl⟩
  | wait q =>
    by_cases hq : q ∈ T
    · exact ⟨(l, .wait q), T, by simp [fixP, hq], rfl, rfl, subset_rfl⟩
    · exact ⟨(l, .prep q), insert q T, by simp [fixP, hq], rfl, rfl, Finset.subset_insert _ _⟩

/-- **The first location on a qubit of the register stays a wait** when the other waits on
unprepared qubits become preparations. -/
theorem firstOn_fixP {q : Q} {s : L} :
    ∀ {P : List (L × Op Q)} {T : Finset Q}, q ∈ T → FirstOn q s P → FirstOn q s (fixP T P)
  | [], _, _, h => by
    obtain ⟨P1, P2, he, -⟩ := h
    simp at he
  | x :: P, T, hq, h => by
    rcases h.cases with rfl | ⟨hx, h⟩
    · simp only [fixP, hq, ↓reduceIte]
      exact FirstOn.head q s _
    · obtain ⟨x', T', he, -, hs, hT⟩ := supp_fixP_head T x P
      rw [he]
      exact (firstOn_fixP (hT hq) h).cons x' (by rw [hs]; exact hx)

omit [DecidableEq Q] in
/-- `PrepFirstH` for a relabeled program. -/
theorem prepFirstH_map {L' : Type} (f : L → L') (had : L' → Bool) :
    ∀ {S : Set Q} {P : List (L × Op Q)}, PrepFirstH (fun l => had (f l)) S P →
      PrepFirstH had S (P.map fun x => (f x.1, x.2))
  | _, [], _ => trivial
  | S, (l, op) :: P, h => by
    cases op with
    | prep q => exact prepFirstH_map f had (S := insert q S) (P := P) h
    | cnot a b _ => exact ⟨h.1, h.2.1, prepFirstH_map f had h.2.2⟩
    | meas q => exact ⟨h.1, prepFirstH_map f had h.2⟩
    | wait q => exact ⟨h.1, prepFirstH_map f had h.2⟩

omit [DecidableEq Q] in
theorem prepSet_map {L' : Type} (f : L → L') {P : List (L × Op Q)} :
    prepSet P ⊆ prepSet (P.map fun x => (f x.1, x.2)) :=
  fun _ ⟨l, h⟩ => ⟨f l, List.mem_map.mpr ⟨_, h, rfl⟩⟩

end Struct

section FirstMore

variable {Q L : Type}

theorem FirstOn.append {q : Q} {s : L} {A : List (L × Op Q)} (h : FirstOn q s A)
    (B : List (L × Op Q)) : FirstOn q s (A ++ B) := by
  obtain ⟨P1, P2, rfl, hP1⟩ := h
  exact ⟨P1, P2 ++ B, by simp, hP1⟩

theorem FirstOn.prepend {q : Q} {s : L} {A B : List (L × Op Q)} (hA : ∀ x ∈ A, q ∉ x.2.supp)
    (h : FirstOn q s B) : FirstOn q s (A ++ B) := by
  obtain ⟨P1, P2, rfl, hP1⟩ := h
  refine ⟨A ++ P1, P2, by simp, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact hA x hx
  · exact hP1 x hx

theorem FirstOn.map {L' : Type} {q : Q} {s : L} {P : List (L × Op Q)} (h : FirstOn q s P)
    (f : L → L') : FirstOn q (f s) (P.map fun x => (f x.1, x.2)) := by
  obtain ⟨P1, P2, rfl, hP1⟩ := h
  refine ⟨P1.map fun x => (f x.1, x.2), P2.map fun x => (f x.1, x.2), by simp, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hP1 y hy

end FirstMore

/-! ### The injection prefix acts on prepared qubits -/

section InjFacts

variable {B R : Type}

theorem prepFirst_eblock (ι : R → B) (r : R) {S : Set (B × Fin 7)} (h : (ι r, 2) ∈ S) :
    PrepFirst S (eblock ι r) := by
  simp only [eblock, encProg, List.map_cons, List.map_nil, mapOp7]
  simp [PrepFirst, h]

theorem encProg_prep : ∀ i : Fin 7, i ≠ 2 → ∃ k, (k, Op.prep i) ∈ encProg := by
  intro i hi
  fin_cases i
  · exact ⟨1, by simp [encProg]⟩
  · exact ⟨2, by simp [encProg]⟩
  · exact absurd rfl hi
  · exact ⟨3, by simp [encProg]⟩
  · exact ⟨4, by simp [encProg]⟩
  · exact ⟨5, by simp [encProg]⟩
  · exact ⟨6, by simp [encProg]⟩

variable [Fintype R] [DecidableEq R]

theorem mem_prepSet_epre (ι : R → B) (r : R) (i : Fin 7) (hi : i ≠ 2) :
    (ι r, i) ∈ prepSet (epre ι).prog := by
  obtain ⟨k, hk⟩ := encProg_prep i hi
  refine ⟨(r, k), List.mem_flatMap.mpr ⟨r, Finset.mem_toList.mpr (Finset.mem_univ r), ?_⟩⟩
  simp only [eblock, List.map_map]
  exact List.mem_map.mpr ⟨(k, .prep i), hk, rfl⟩

theorem prepFirst_epre (ι : R → B) {S : Set (B × Fin 7)} (h : ∀ r, (ι r, 2) ∈ S) :
    PrepFirst S (epre ι).prog :=
  PrepFirst.flatMap fun r _ => prepFirst_eblock ι r (h r)

/-- **The encoder of `r` begins with the wait on its input.** -/
theorem firstOn_epre {ι : R → B} (hι : Function.Injective ι) (r : R) :
    FirstOn (ι r, 2) (r, 0) (epre ι).prog := by
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem (Finset.mem_toList.mpr (Finset.mem_univ r))
  have hn : r ∉ l1 := by
    have := Finset.nodup_toList (Finset.univ : Finset R)
    rw [hl] at this
    exact fun hm => (List.nodup_append.mp this).2.2 _ hm _ List.mem_cons_self rfl
  have e : (epre ι).prog = l1.flatMap (eblock ι) ++ (((r, 0), .wait (ι r, 2)) ::
      ((eblock ι r).tail ++ l2.flatMap (eblock ι))) := by
    change (Finset.univ : Finset R).toList.flatMap (eblock ι) = _
    rw [hl, List.flatMap_append, List.flatMap_cons]
    rfl
  rw [e]
  refine FirstOn.prepend (fun x hx hm => ?_) (FirstOn.head _ _ _)
  obtain ⟨r', hr', hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨y, -, rfl⟩ := mem_eblock hx
  have := hι (supp_mapOp7 _ _ hm)
  exact hn (this ▸ hr')

/-- The simulation acts on qubits that the injection has prepared. -/
theorem prepFirstH_sft_inj {Out : Type} (C : STower.Circuit Out) (ι : R → C.Q)
    (hS : PrepFirstS (Set.range ι) C.prog) :
    PrepFirstH (sft C).gates (Set.range (injQ C ι) ∪ prepSet (injPre C ι).prog)
      (sft C).prog := by
  have e : (sft C).gates = ftHad C.prog C.gates := funext fun s => ftHad_or C.prog C.had C.ph s
  rw [e]
  refine (prepFirstH_flatMap C.nodup C.gates C.prog _ hS fun _ h => h).mono fun y hy => ?_
  obtain ⟨q, ⟨r, rfl⟩, hq⟩ := hy
  obtain ⟨b, i⟩ := y
  simp only at hq
  subst hq
  by_cases hi : i = 2
  · subst hi
    exact Or.inl ⟨r, rfl⟩
  · exact Or.inr (mem_prepSet_epre (fun r => dB C (ι r)) r i hi)

end InjFacts

/-! ### The levels -/

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

variable (A R) in
/-- **A level of the tower with magic states injected at every level**: a circuit `B`, its flags
on a logical record, the decoder of the logical record, the owners of the locations, the
register qubits `ι` and the first locations `wl` on them. -/
structure JLevel where
  /-- The circuit of the level. -/
  B : STower.Circuit (A.C.L → Bool)
  /-- The Hadamard flags on a logical record. -/
  hadK : (A.C.L → Bool) → B.L → Bool
  /-- The phase flags on a logical record. -/
  phK : (A.C.L → Bool) → B.L → Bool
  /-- The decoder of the logical record. -/
  roK : (A.C.L → Bool) → (B.L → Bool) → A.C.L → Bool
  /-- The logical location owning a location. -/
  own : B.L → A.C.L
  /-- The register qubits. -/
  ι : R → B.Q
  /-- The first location on every register qubit. -/
  wl : R → B.L

namespace JLevel

variable (lv : JLevel A R)

/-- The level with the register `σ` on its register qubits, `|0⟩` elsewhere. -/
noncomputable def toI (σ : Matrix (R → F2) (R → F2) ℂ) : ILevel A where
  B := lv.B
  hadK := lv.hadK
  phK := lv.phK
  roK := lv.roK
  own := lv.own
  inp := embed lv.ι σ

/-- The register qubits, as a finite set. -/
def regT : Finset lv.B.Q := Finset.univ.image lv.ι

omit [DecidableEq R] in
theorem range_subset_regT : Set.range lv.ι ⊆ ↑lv.regT := by
  rintro _ ⟨r, rfl⟩
  simp [regT]

omit [DecidableEq R] in
theorem coe_regT : (↑lv.regT : Set lv.B.Q) = Set.range lv.ι := by
  ext q
  simp [regT]

omit [DecidableEq R] in
theorem mem_regT (r : R) : lv.ι r ∈ lv.regT := lv.range_subset_regT ⟨r, rfl⟩

/-- The program of the level with the waits outside the register turned into preparations. -/
abbrev fP : List (lv.B.L × Op lv.B.Q) := fixP lv.regT lv.B.prog

/-- **The next level**: the injection prefix of the register followed by `FT` of the level (its
waits outside the register turned into preparations), the gates of the level as transversal
gates, the decoder of `FT` composed with that of the level; the register qubits are the inputs
of the encoders, whose first locations are their waits. -/
noncomputable def next : JLevel A R where
  B := preCat (sft (fixT lv.B lv.regT)) (injPre (fixT lv.B lv.regT) lv.ι)
  hadK κ := Sum.elim (fun _ => false) (ftHad lv.fP (lv.hadK κ))
  phK κ := Sum.elim (fun _ => false) (ftHad lv.fP (lv.phK κ))
  roK κ ρ := lv.roK κ (decRecS lv.fP (lv.hadK κ) (lv.phK κ) lv.B.basis false (ρ ∘ Sum.inr))
  own := Sum.elim (fun x => lv.own (lv.wl x.1)) fun s => lv.own (owner lv.fP s)
  ι := injQ (fixT lv.B lv.regT) lv.ι
  wl r := Sum.inl (r, 0)

theorem slice_next (σ : Matrix (R → F2) (R → F2) ℂ) (κ : A.C.L → Bool) :
    (lv.next.toI σ).slice κ = preCat (sft (fixT ((lv.toI σ).slice κ) lv.regT))
      (injPre (fixT ((lv.toI σ).slice κ) lv.regT) lv.ι) :=
  rfl

end JLevel

/-! ### The invariants of the levels -/

variable (A) in
/-- **The invariants of a level**: those of `MTower.IGood` (causal flags, program sorted by the
owners, causal decoder); the register qubits are distinct, every Hadamard and phase gate acts on
a register qubit or a prepared one, the first location on every register qubit is a plain wait,
on no two qubits the same, owned by a logical location of minimal rank. -/
structure JGood (lv : JLevel A R) : Prop where
  flags : ∀ κ κ' s, (∀ i, A.rk i < A.rk (lv.own s) → κ i = κ' i) →
    lv.hadK κ s = lv.hadK κ' s ∧ lv.phK κ s = lv.phK κ' s
  sorted : lv.B.prog.Pairwise fun x y => A.rk (lv.own x.1) ≤ A.rk (lv.own y.1)
  ro : ∀ κ κ' ρ ρ' i, (∀ j, A.rk j < A.rk i → κ j = κ' j) →
    (∀ t, A.rk (lv.own t) ≤ A.rk i → ρ t = ρ' t) → lv.roK κ ρ i = lv.roK κ' ρ' i
  inj : Function.Injective lv.ι
  pf : ∀ κ, PrepFirstH (fun l => lv.hadK κ l || lv.phK κ l) (Set.range lv.ι) lv.B.prog
  first : ∀ r, FirstOn (lv.ι r) (lv.wl r) lv.B.prog
  wlf : ∀ κ r, lv.hadK κ (lv.wl r) = false ∧ lv.phK κ (lv.wl r) = false
  wlinj : Function.Injective lv.wl
  minr : ∀ r t, A.rk (lv.own (lv.wl r)) ≤ A.rk (lv.own t)

namespace JGood

variable {lv : JLevel A R}

theorem igood (hg : JGood A lv) {σ : Matrix (R → F2) (R → F2) ℂ} (hσ : IsDensity σ) :
    IGood A (lv.toI σ) :=
  ⟨hg.flags, hg.sorted, hg.ro, isDensity_embed hg.inj hσ⟩

omit [DecidableEq R] in
theorem sorted_fP (hg : JGood A lv) :
    lv.fP.Pairwise fun x y => A.rk (lv.own x.1) ≤ A.rk (lv.own y.1) := by
  have h1 : (lv.B.prog.map Prod.fst).Pairwise fun a b => A.rk (lv.own a) ≤ A.rk (lv.own b) :=
    List.pairwise_map.mpr hg.sorted
  rw [← map_fst_fixP lv.regT] at h1
  exact (List.pairwise_map (R := fun a b => A.rk (lv.own a) ≤ A.rk (lv.own b))
    (f := Prod.fst)).mp h1

theorem pf_next (hg : JGood A lv) (κ : A.C.L → Bool) :
    PrepFirstH (fun l => lv.next.hadK κ l || lv.next.phK κ l) (Set.range lv.next.ι)
      lv.next.B.prog := by
  have hS : PrepFirstS (Set.range lv.ι) lv.fP := by
    rw [← lv.coe_regT]
    exact prepFirstS_fixP lv.range_subset_regT (hg.pf κ).prepFirst
  refine PrepFirstH.append ?_ ?_
  · refine prepFirstH_map Sum.inl _ (PrepFirstH.of_prepFirst ?_ fun x _ q _ hh => ?_)
    · exact prepFirst_epre _ fun r => ⟨r, rfl⟩
    · rcases hh with hh | hh
  · exact prepFirstH_map Sum.inr _ ((prepFirstH_sft_inj (reflag (fixT lv.B lv.regT) (lv.hadK κ)
      (lv.phK κ) (lv.roK κ)) lv.ι hS).mono (Set.union_subset_union_right _ (prepSet_map _)))

/-- **The invariants pass to the next level.** -/
theorem next (hg : JGood A lv) : JGood A lv.next where
  flags κ κ' s h := by
    rcases s with x | s
    · exact ⟨rfl, rfl⟩
    · have h' := hg.flags κ κ' (owner lv.fP s) h
      exact ⟨ftHad_congr _ _ s h'.1, ftHad_congr _ _ s h'.2⟩
  sorted := by
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.mpr
        (List.pairwise_of_forall_mem_list fun _ _ _ _ => hg.minr _ _)
    · exact List.pairwise_map.mpr (pairwise_ftProg (fun l => A.rk (lv.own l)) hg.sorted_fP)
    · intro a ha b hb
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
      exact hg.minr _ _
  ro κ κ' ρ ρ' i hκ hρ := by
    refine hg.ro _ _ _ _ i hκ fun t ht => ?_
    refine decRecS_causal (fixT lv.B lv.regT).nodup (fun l => A.rk (lv.own l)) hg.sorted_fP _ _
      t (fun l hl => hg.flags κ κ' l fun j hj => hκ j ?_) fun s hs =>
        hρ (Sum.inr s) (le_trans hs ht)
    exact lt_of_lt_of_le hj (le_trans hl ht)
  inj := injQ_injective hg.inj
  pf := hg.pf_next
  first r := by
    have := ((firstOn_epre (dB_injective (C := fixT lv.B lv.regT) hg.inj) r).map
      (Sum.inl (β := (sft (fixT lv.B lv.regT)).L))).append
      ((sft (fixT lv.B lv.regT)).prog.map fun x => (Sum.inr x.1, x.2))
    exact this
  wlf _ _ := ⟨rfl, rfl⟩
  wlinj r r' h := by
    have := Sum.inl_injective h
    exact congrArg Prod.fst this
  minr r t := by
    rcases t with x | s
    · exact hg.minr _ _
    · exact hg.minr _ _

end JGood

variable (A R) in
/-- **The magic register of a circuit with feed-forward**: injective qubits `ι` (the magic
qubits), never prepared, whose first locations `wl` are plain waits of minimal rank; every
Hadamard and phase gate acts on a magic qubit or on a prepared qubit. -/
structure MagicIn where
  /-- The magic qubits. -/
  ι : R → A.C.Q
  /-- The first location on every magic qubit. -/
  wl : R → A.C.L
  inj : Function.Injective ι
  pf : ∀ κ, PrepFirstH (fun l => A.had κ l || A.ph κ l) (Set.range ι) A.C.prog
  first : ∀ r, FirstOn (ι r) (wl r) A.C.prog
  wlf : ∀ κ r, A.had κ (wl r) = false ∧ A.ph κ (wl r) = false
  wlinj : Function.Injective wl
  minr : ∀ r l, A.rk (wl r) ≤ A.rk l

/-- The level `0`: the circuit; its logical record is its record. -/
def jlevel0 (M : MagicIn A R) : JLevel A R where
  B := reflag A.C A.C.had A.C.ph id
  hadK := A.had
  phK := A.ph
  roK _ r := r
  own l := l
  ι := M.ι
  wl := M.wl

/-- **The tower with magic states injected at every level.** -/
noncomputable def jlevel (M : MagicIn A R) : ℕ → JLevel A R
  | 0 => jlevel0 M
  | k + 1 => (jlevel M k).next

omit [Fintype R] [DecidableEq R] in
theorem jgood_level0 (M : MagicIn A R) : JGood A (jlevel0 M) where
  flags κ κ' s h := A.causal.flags κ κ' s h
  sorted := A.causal.sorted
  ro _ _ _ _ i _ h := h i le_rfl
  inj := M.inj
  pf := M.pf
  first := M.first
  wlf := M.wlf
  wlinj := M.wlinj
  minr r t := M.minr r t

theorem jgood_level (M : MagicIn A R) : ∀ k, JGood A (jlevel M k)
  | 0 => jgood_level0 M
  | k + 1 => (jgood_level M k).next

/-! ### Level reduction -/

theorem mem_phiS {Out' : Type} {C : STower.Circuit Out'} {wl : R → C.L}
    {Φ : Finset ((R × Fin 18) ⊕ (sft C).L)} {s : (sft C).L} (h : s ∈ phiS C wl Φ) :
    Sum.inr s ∈ Φ ∨ ∃ r, (∃ k, Sum.inl (r, k) ∈ Φ) ∧
      ∃ i : Fin 7, s = gs C.prog (wl r) (Sum.inr (false, i)) := by
  classical
  unfold phiS at h
  exact (Finset.mem_filter.mp h).2

section Mal

variable {Out R : Type} [Fintype R] [DecidableEq R]

/-- The extended rectangle of a location of `C` in `FT(C)`. -/
noncomputable def rectS (C : STower.Circuit Out) (L : C.L) : Finset (sft C).L :=
  (wir C.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) L fun _ => false

/-- **The malignant sets of a location of `C`** in the injection encoders and `FT(C)`: the pairs of
locations of its extended rectangle (Procedure 14.1), and, for the first location on a qubit of the
input, every single location of the encoder of that qubit. -/
noncomputable def malS (C : STower.Circuit Out) (wl : R → C.L) (L : C.L) :
    Finset (Finset ((R × Fin 18) ⊕ (sft C).L)) :=
  ((rectS C L).powersetCard 2).image (Finset.map ⟨Sum.inr, Sum.inr_injective⟩) ∪
    (Finset.univ.filter fun r => wl r = L).biUnion fun r =>
      Finset.univ.image fun k : Fin 18 => {Sum.inl (r, k)}

/-- **The bad locations have pairwise disjoint malignant sets of faults.** -/
theorem exists_wit_phiS (C : STower.Circuit Out) (wl : R → C.L)
    (Φ : Finset ((R × Fin 18) ⊕ (sft C).L)) :
    ∃ g : C.L → Finset ((R × Fin 18) ⊕ (sft C).L),
      (∀ L ∈ badX C.nodup (phiS C wl Φ), g L ∈ malS C wl L ∧ g L ⊆ Φ) ∧
      ∀ L ∈ badX C.nodup (phiS C wl Φ), ∀ L' ∈ badX C.nodup (phiS C wl Φ), L ≠ L' →
        Disjoint (g L) (g L') := by
  obtain ⟨g0, hg0, hd0⟩ := (wir C.nodup).exists_disjoint_witness_full (t := 1) (phiS C wl Φ)
  let hit : C.L → Prop := fun L => ∃ r, wl r = L ∧ ∃ k, Sum.inl (r, k) ∈ Φ
  have : DecidablePred hit := fun _ => Classical.propDecidable _
  let g : C.L → Finset ((R × Fin 18) ⊕ (sft C).L) := fun L =>
    if h : hit L then {Sum.inl (h.choose, h.choose_spec.2.choose)}
    else (g0 L).map ⟨Sum.inr, Sum.inr_injective⟩
  have hgad : ∀ L, ∀ s ∈ g0 L, ∀ r, (∃ k, Sum.inl (r, k) ∈ Φ) →
      ∀ i : Fin 7, s = gs C.prog (wl r) (Sum.inr (false, i)) →
      g0 L ∈ (rectS C L).powersetCard 2 → hit L := by
    intro L s hs r hk i he hm
    have hsub := (Finset.mem_powersetCard.mp hm).1 hs
    rw [he] at hsub
    have h1 := (wir C.nodup).mem_exRec.mp hsub
    have h2 := ((wir C.nodup).inExRec_gad (Le := Bool × HLoc)
      (Lg := fun _ => HLoc) L _ (wl r) _).mp h1
    exact ⟨r, h2, hk⟩
  refine ⟨g, fun L hL => ?_, fun L hL L' hL' hne => ?_⟩
  · by_cases h : hit L
    · simp only [g, h, ↓reduceDIte]
      refine ⟨?_, ?_⟩
      · unfold malS
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨h.choose,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h.choose_spec.1,
          ?_⟩)
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      · exact Finset.singleton_subset_iff.mpr h.choose_spec.2.choose_spec
    · simp only [g, h, ↓reduceDIte]
      obtain ⟨hm, hsub⟩ := hg0 L hL
      refine ⟨?_, fun x hx => ?_⟩
      · unfold malS
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨g0 L, hm, rfl⟩)
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hx
        rcases mem_phiS (hsub hs) with h1 | ⟨r, hk, i, he⟩
        · exact h1
        · exact absurd (hgad L s hs r hk i he hm) h
  · by_cases h : hit L <;> by_cases h' : hit L' <;>
      simp only [g, h, h', ↓reduceDIte]
    · refine Finset.disjoint_singleton.mpr fun he => hne ?_
      have := congrArg Prod.fst (Sum.inl_injective he)
      simp only at this
      rw [← h.choose_spec.1, ← h'.choose_spec.1, this]
    · exact Finset.disjoint_singleton_left.mpr fun hm => by
        obtain ⟨s, -, hs⟩ := Finset.mem_map.mp hm
        exact Sum.inr_ne_inl hs
    · exact Finset.disjoint_singleton_right.mpr fun hm => by
        obtain ⟨s, -, hs⟩ := Finset.mem_map.mp hm
        exact Sum.inr_ne_inl hs
    · exact (Finset.disjoint_map _).mpr (hd0 L hL L' hL' hne)

/-- **The rate of a location after level reduction.** -/
theorem sum_malS_le (C : STower.Circuit Out) (wl : R → C.L) {p : (R × Fin 18) ⊕ (sft C).L → ℝ}
    (hp0 : ∀ l, 0 ≤ p l) {c ω : ℝ} (hc : ∀ s, p (Sum.inr s) ≤ c)
    (hk : ∀ r k, k ≠ 0 → p (Sum.inl (r, k)) ≤ c) (hω : ∀ r, p (Sum.inl (r, 0)) ≤ ω) (L : C.L) :
    ∑ S ∈ malS C wl L, ∏ l ∈ S, p l ≤
      327645 * c ^ 2 + ∑ _r ∈ Finset.univ.filter (fun r => wl r = L), (17 * c + ω) := by
  have hf0 : ∀ S : Finset ((R × Fin 18) ⊕ (sft C).L), 0 ≤ ∏ l ∈ S, p l := fun S =>
    Finset.prod_nonneg fun l _ => hp0 l
  unfold malS
  refine (le_of_add_le_of_nonneg_left (Finset.sum_union_inter).le
    (Finset.sum_nonneg fun S _ => hf0 S)).trans (add_le_add ?_ ?_)
  · rw [Finset.sum_image fun T _ T' _ h => Finset.map_injective _ h]
    calc ∑ T ∈ (rectS C L).powersetCard 2, ∏ l ∈ T.map ⟨Sum.inr, Sum.inr_injective⟩, p l
        ≤ ∑ _T ∈ (rectS C L).powersetCard 2, c ^ 2 := by
          refine Finset.sum_le_sum fun T hT => ?_
          calc ∏ l ∈ T.map ⟨Sum.inr, Sum.inr_injective⟩, p l
              ≤ ∏ _l ∈ T.map ⟨Sum.inr, Sum.inr_injective⟩, c :=
                Finset.prod_le_prod₀ (fun _ _ => hp0 _) fun l hl => by
                  obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hl
                  exact hc s
            _ = c ^ 2 := by
                rw [Finset.prod_const, Finset.card_map, (Finset.mem_powersetCard.mp hT).2]
      _ = ((#(rectS C L)).choose 2 : ℝ) * c ^ 2 := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ ((810 : ℕ).choose 2 : ℝ) * c ^ 2 := by
          gcongr
          exact card_exRec_le C.toHCircuit.toCircuit L _
      _ = 327645 * c ^ 2 := by norm_num [Nat.choose_two_right]
  · have hd : (↑(Finset.univ.filter fun r => wl r = L) : Set R).PairwiseDisjoint
        fun r => Finset.univ.image fun k : Fin 18 =>
          ({Sum.inl (r, k)} : Finset ((R × Fin 18) ⊕ (sft C).L)) := by
      intro r _ r' _ hne
      refine Finset.disjoint_left.mpr fun S hS hS' => hne ?_
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨k', -, he⟩ := Finset.mem_image.mp hS'
      have := congrArg Prod.fst (Sum.inl_injective (Finset.singleton_inj.mp he))
      exact this.symm
    rw [Finset.sum_biUnion hd]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Finset.sum_image fun k _ k' _ h => by
      have := Sum.inl_injective (Finset.singleton_inj.mp h)
      exact congrArg Prod.snd this]
    have e : ∀ k : Fin 18, ∏ l ∈ ({Sum.inl (r, k)} : Finset ((R × Fin 18) ⊕ (sft C).L)), p l =
        p (Sum.inl (r, k)) := fun k => Finset.prod_singleton p _
    refine (Finset.sum_congr rfl fun k _ => e k).trans_le ?_
    rw [Fin.sum_univ_succ]
    have h17 : ∑ k : Fin 17, p (Sum.inl (r, k.succ)) ≤ 17 * c := by
      calc ∑ k : Fin 17, p (Sum.inl (r, k.succ)) ≤ ∑ _k : Fin 17, c :=
            Finset.sum_le_sum fun k _ => hk r _ (Fin.succ_ne_zero k)
        _ = 17 * c := by simp
    linarith [hω r]

end Mal

namespace JLevel

variable (lv : JLevel A R)

/-- **The malignant sets of a location of a level** (`malS`). -/
noncomputable def malJ (L : lv.B.L) : Finset (Finset lv.next.B.L) :=
  malS (fixT lv.B lv.regT) lv.wl L

end JLevel

variable [Fintype Out] [DecidableEq Out]

/-- **Level reduction for the tower with injected magic states** (Section 13.2 with Lemma 14.5,
Procedure 14.1 and Theorem 14.6): the next level and a level, both on the register `σ`, form a
`LevelReduction`. The bad locations are those of the Steane tower for the faults of `FT`
together with the transversal waits of the first locations on the register qubits whose encoder
is faulty; the malignant sets add the single locations of the encoder at the first location on
every register qubit. -/
noncomputable def jReduction (lv : JLevel A R) (hg : JGood A lv)
    {σ : Matrix (R → F2) (R → F2) ℂ} (hσ : IsDensity σ) :
    LevelReduction (anoisyI (lv.next.toI σ) (hg.next.igood hσ))
      (anoisyI (lv.toI σ) (hg.igood hσ)) where
  bad Φ := badX (fixT lv.B lv.regT).nodup (phiS (fixT lv.B lv.regT) lv.wl Φ)
  malignant := lv.malJ
  sim {Φ} G := by
    have hS : ∀ κ, ∃ G' : lv.B.L → Fault,
        (∀ l, l ∉ badX (fixT lv.B lv.regT).nodup (phiS (fixT lv.B lv.regT) lv.wl Φ) →
          G' l = 0) ∧
        bornLawI ((lv.toI σ).slice κ) (lv.toI σ).inp G' =
          bornLawI ((lv.next.toI σ).slice κ) (lv.next.toI σ).inp (G.val κ) := fun κ => by
      have hP : PrepFirstS (Set.range lv.ι) lv.fP := by
        rw [← lv.coe_regT]
        exact prepFirstS_fixP lv.range_subset_regT (hg.pf κ).prepFirst
      obtain ⟨G', h1, h2⟩ := bornLawI_inj (C := fixT ((lv.toI σ).slice κ) lv.regT) hg.inj hP
        (wl := lv.wl) (fun r => firstOn_fixP (lv.mem_regT r) (hg.first r))
        (fun r => (hg.wlf κ r).1) (fun r => (hg.wlf κ r).2) hσ (G.property.1 κ)
      refine ⟨G', h1, ?_⟩
      rw [← bornLawI_fixT ((lv.toI σ).slice κ) lv.range_subset_regT (hg.pf κ)]
      exact h2
    choose G' hG' hlaw using hS
    have he : (lv.toI σ).lawG G' = (lv.next.toI σ).lawG G.val := by
      funext x
      simp only [ILevel.lawG, hlaw]
    exact ⟨⟨G', fun κ => hG' κ, he ▸ G.property.2⟩, he⟩
  exists_disjoint_witness Φ := exists_wit_phiS (fixT lv.B lv.regT) lv.wl Φ

/-! ### The rates -/

namespace JLevel

variable (lv : JLevel A R)

omit [Fintype Out] [DecidableEq Out] in
/-- **The rate of a location after level reduction**: at most `C(810, 2) c²` from the pairs of
its extended rectangle, plus, at the first location on a register qubit, the rates of the 18
locations of its encoder (`ω` at its input wait, `c` elsewhere). -/
theorem sum_malJ_le {p : lv.next.B.L → ℝ} (hp0 : ∀ l, 0 ≤ p l) {c ω : ℝ}
    (hc : ∀ s, p (Sum.inr s) ≤ c) (hk : ∀ r k, k ≠ 0 → p (Sum.inl (r, k)) ≤ c)
    (hω : ∀ r, p (Sum.inl (r, 0)) ≤ ω) (L : lv.B.L) :
    ∑ S ∈ lv.malJ L, ∏ l ∈ S, p l ≤
      327645 * c ^ 2 + ∑ _r ∈ Finset.univ.filter (fun r => lv.wl r = L), (17 * c + ω) :=
  sum_malS_le (fixT lv.B lv.regT) lv.wl hp0 hc hk hω L

end JLevel

/-! ### The threshold theorem with injected magic states -/

/-- The rate bound of the ordinary locations after `n` level reductions, from the rate `c`. -/
noncomputable def cRate : ℕ → ℝ → ℝ
  | 0, c => c
  | n + 1, c => cRate n (327645 * c ^ 2)

/-- The rate bound of the first locations on the register after `n` level reductions, from the
rates `c` (ordinary locations) and `ω` (first locations). -/
noncomputable def ωRate : ℕ → ℝ → ℝ → ℝ
  | 0, _, ω => ω
  | n + 1, c, ω => ωRate n (327645 * c ^ 2) (327645 * c ^ 2 + 17 * c + ω)

theorem cRate_eq : ∀ (n : ℕ) (c : ℝ), cRate n c = (327645 * c) ^ (2 ^ n) / 327645
  | 0, c => by simp [cRate]
  | n + 1, c => by
    rw [cRate, cRate_eq n, pow_succ' 2 n, pow_mul]
    congr 2
    ring

/-- **The register locations accumulate the encoder rates**: below `p_th / 2` the rate of the
first locations grows by at most `36 c`. -/
theorem ωRate_le : ∀ (n : ℕ) {c : ℝ} (ω : ℝ), 0 ≤ c → 327645 * c ≤ 1 / 2 →
    ωRate n c ω ≤ ω + 36 * c
  | 0, c, ω, hc, _ => by simp [ωRate]; linarith
  | n + 1, c, ω, hc, hK => by
    have h1 : 327645 * c ^ 2 ≤ c / 2 := by nlinarith
    have h2 : 0 ≤ 327645 * c ^ 2 := by positivity
    have h3 : 327645 * (327645 * c ^ 2) ≤ 1 / 2 := by nlinarith
    have := ωRate_le n (327645 * c ^ 2 + 17 * c + ω) h2 h3
    rw [ωRate]
    linarith

section Main

variable (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ} (hσ : IsDensity σ)

/-- The noisy circuit of the level `k` of the tower with injected magic states, on the register
`σ`. -/
noncomputable abbrev jnoisy (k : ℕ) : NoisyCircuit (jlevel M k).B.L Out :=
  anoisyI ((jlevel M k).toI σ) ((jgood_level M k).igood hσ)

/-- The level reductions of the tower with injected magic states. -/
noncomputable abbrev jred (k : ℕ) : LevelReduction (jnoisy M hσ (k + 1)) (jnoisy M hσ k) :=
  jReduction (jlevel M k) (jgood_level M k) hσ

/-- **The ideal outcome distribution of the tower is the adaptive Born law of the circuit on the
register.** -/
theorem jnoisy_zero_ideal :
    (jnoisy M hσ 0).ideal = A.adaptLaw (embed M.ι σ) :=
  anoisyI_level_zero_ideal (isDensity_embed M.inj hσ)

variable {I : Type} [Fintype I]

/-- **Level reduction from the level `n` to the level `0`** (`LevelReduction.reduce` iterated):
the same hidden variable and outcome distribution. -/
noncomputable def redTo : (n : ℕ) → AdvNoise (jnoisy M hσ n) I → AdvNoise (jnoisy M hσ 0) I
  | 0, ν => ν
  | n + 1, ν => redTo n ((jred M hσ n).reduce ν)

theorem redTo_out : ∀ (n : ℕ) (ν : AdvNoise (jnoisy M hσ n) I), (redTo M hσ n ν).out = ν.out
  | 0, _ => rfl
  | n + 1, ν => (redTo_out n _).trans ((jred M hσ n).reduce_out ν)

/-- **The rates after level reduction to the level `0`**: from the rate `c` of the ordinary
locations and `ω` of the first locations on the register qubits of the level `n`. -/
theorem rate_reduceTower : ∀ (n : ℕ) (ν : AdvNoise (jnoisy M hσ n) I) {c ω : ℝ}, 0 ≤ c →
    (∀ l, (∀ r, l ≠ (jlevel M n).wl r) → ν.rate l ≤ c) →
    (∀ r, ν.rate ((jlevel M n).wl r) ≤ ω) →
    (∀ l, (∀ r, l ≠ M.wl r) → (redTo M hσ n ν).rate l ≤
      cRate n c) ∧
    ∀ r, (redTo M hσ n ν).rate (M.wl r) ≤ ωRate n c ω
  | 0, _, _, _, _, hc, hω => ⟨hc, hω⟩
  | n + 1, ν, c, ω, hc0, hc, hω => by
    have hg := jgood_level M n
    have hle : ∀ l, (jred M hσ n).rate ν.rate l ≤ 327645 * c ^ 2 +
        ∑ _r ∈ Finset.univ.filter (fun r => (jlevel M n).wl r = l), (17 * c + ω) :=
      (jlevel M n).sum_malJ_le ν.rate_nonneg
        (fun s => hc _ fun r h => Sum.inr_ne_inl h)
        (fun r k hk => hc _ fun r' h => hk (congrArg Prod.snd (Sum.inl_injective h)))
        hω
    refine rate_reduceTower n ((jred M hσ n).reduce ν) (by positivity) (fun l hl => ?_)
      fun r => ?_
    · rw [LevelReduction.reduce_rate]
      refine (hle l).trans ?_
      have : Finset.univ.filter (fun r => (jlevel M n).wl r = l) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun r _ h => hl r h.symm
      rw [this, Finset.sum_empty, add_zero]
    · rw [LevelReduction.reduce_rate]
      refine (hle _).trans ?_
      have : Finset.univ.filter (fun r' => (jlevel M n).wl r' = (jlevel M n).wl r) = {r} := by
        ext r'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hg.wlinj h, fun h => h ▸ rfl⟩
      rw [this, Finset.sum_singleton]
      linarith

/-- **Theorem 14.7 for Clifford + `T` circuits with magic states injected inside the tower,
adversarial form.** Let `A` be a Clifford circuit with causal feed-forward whose magic qubits
`M.ι` are never prepared and first wait (`MagicIn`), `σ` a register of magic states. At every
level of the tower the magic qubits are injected into the code by a physical encoder of 18
locations (`epre`), which is itself compiled by the higher levels. For every adversarial local
stochastic noise of rate at most `p ≤ p_th / 2` on all the locations of the level `n`, encoders
included, the outcome distribution is within `|L| p_th (p / p_th) ^ (2 ^ n) + 37 |R| p` of the
adaptive Born law of `A` on `σ`: the Clifford part is protected as in the threshold theorem,
and every injected magic state carries an error of order `p` (Section 13.2: injection is not
fault-tolerant; distillation reduces it). -/
theorem inj_statDist_le_of_advNoise {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold / 2)
    (n : ℕ) (ν : AdvNoise (jnoisy M hσ n) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (A.adaptLaw (embed M.ι σ)) ≤
      Fintype.card A.C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) +
        Fintype.card R * (37 * p) := by
  have hK : 327645 * p ≤ 1 / 2 := by
    rw [towerThreshold_eq] at hp
    linarith
  rw [← jnoisy_zero_ideal M hσ, ← redTo_out M hσ n ν]
  refine (AdvNoise.statDist_out_ideal_le_sum_rate _).trans ?_
  obtain ⟨hC, hΩ⟩ := rate_reduceTower M hσ n ν hp0 (fun l _ => hν l) fun r => hν _
  have hc0 : 0 ≤ cRate n p := by
    rw [cRate_eq]
    positivity
  have hω : ωRate n p p ≤ 37 * p := by
    have := ωRate_le n p hp0 hK
    linarith
  have hct : cRate n p = towerThreshold * (p / towerThreshold) ^ (2 ^ n) := by
    rw [cRate_eq, towerThreshold_eq, one_div, div_inv_eq_mul, mul_comm p, inv_mul_eq_div]
  have hcard : ((Finset.univ.image M.wl).card : ℝ) ≤ Fintype.card R := by
    exact_mod_cast Finset.card_image_le.trans_eq Finset.card_univ
  calc ∑ l : A.C.L, (redTo M hσ n ν).rate l
      ≤ ∑ l : A.C.L, (cRate n p + if l ∈ Finset.univ.image M.wl then 37 * p else 0) := by
        refine Finset.sum_le_sum fun l _ => ?_
        split_ifs with h
        · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp h
          linarith [hΩ r]
        · have : ∀ r, l ≠ M.wl r := fun r he =>
            h (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, he.symm⟩)
          linarith [hC l this]
    _ = Fintype.card A.C.L * cRate n p + (Finset.univ.image M.wl).card * (37 * p) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        rw [hct]
        gcongr

include hσ in
/-- **Theorem 14.7 for Clifford + `T` circuits with magic states injected inside the tower.**
Let the Pauli faults on the level `n` of the tower (encoders of every level included) be local
stochastic of rate at most `p ≤ p_th / 2`, `p_th = 1 / 327645`. Then the physical outcome
distribution of the level `n` on the register `σ` at the inputs of its encoders (`|0⟩`
elsewhere), its controller decoding in time order, is within
`|L| p_th (p / p_th) ^ (2 ^ n) + 37 |R| p` of the adaptive Born law of `A` on `σ`. -/
theorem inj_statDist_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold / 2) (n : ℕ)
    (ν : AdvNoise (snoisy (jlevel M n).B) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist (fun x => ∑ i, ν.w i * ((jlevel M n).toI σ).physLaw (ν.real i).val x)
        (A.adaptLaw (embed M.ι σ)) ≤
      Fintype.card A.C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) +
        Fintype.card R * (37 * p) := by
  have hg := (jgood_level M n).igood hσ
  let ν' : AdvNoise (jnoisy M hσ n) I :=
    { w := ν.w
      w_nonneg := ν.w_nonneg
      w_sum := ν.w_sum
      path := ν.path
      real := fun i => ⟨fun _ => (ν.real i).val, fun _ => (ν.real i).property, by
        convert ILevel.isProbDist_physLaw hg (ν.real i).val using 1
        exact ILevel.lawG_const hg _⟩
      rate := ν.rate
      sum_superset_le := ν.sum_superset_le }
  have h := inj_statDist_le_of_advNoise M hσ hp0 hp n ν' hν
  convert h using 2
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [anoisyI_out_const ((jlevel M n).toI σ) hg (ν'.real i) (ν.real i).val rfl]

end Main

/-! ### Input waits on the magic qubits -/

section Waits

/-- **The input waits**: a wait on every register qubit. -/
noncomputable def waitPre {Q : Type} (ι : R → Q) : Pre Q where
  Lp := R
  prog := (Finset.univ : Finset R).toList.map fun r => (r, .wait (ι r))
  nodup := by
    rw [List.map_map]
    exact (Finset.nodup_toList _).map fun _ _ h => h
  complete := fun r => by
    rw [List.map_map]
    exact List.mem_map.mpr ⟨r, Finset.mem_toList.mpr (Finset.mem_univ r), rfl⟩
  basis _ := false
  noMeas := by
    intro x hx
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
    rfl

theorem sback_waits {Q L : Type} [Fintype Q] [DecidableEq Q] (β dg a : L → Bool) :
    ∀ (P : List (L × Op Q)), (∀ x ∈ P, ∃ q, x.2 = .wait q) → ∀ W : PW Q,
      sback β (fun _ => false) (fun _ => false) dg a 0 P W = W
  | [], _, _ => rfl
  | x :: P, h, W => by
    rw [sback_cons, sback_waits β dg a P (fun y hy => h y (List.mem_cons_of_mem _ hy)) W]
    obtain ⟨q, hq⟩ := h x List.mem_cons_self
    rcases W with _ | w
    · rfl
    · obtain ⟨l, op⟩ := x
      simp only at hq
      subst hq
      simp only [Option.bind_some, Pi.zero_apply, sstep_plainWait]
      simp [eterm, sgn4]

theorem waitPre_back {Q : Type} [Fintype Q] [DecidableEq Q] (ι : R → Q) (W : PW Q) :
    (waitPre ι).back 0 W = W :=
  sback_waits _ _ _ _ (fun x hx => by
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, rfl⟩) W

/-- **A circuit with feed-forward preceded by a measurement-free prefix** `E`: the locations of
the prefix have rank `0` and no Hadamard or phase flag, those of the circuit their rank plus one. -/
noncomputable def withPre (A : FCircuit Out) (E : Pre A.C.Q) : FCircuit Out where
  C := preCat A.C E
  had κ := Sum.elim (fun _ => false) (A.had (κ ∘ Sum.inr))
  ph κ := Sum.elim (fun _ => false) (A.ph (κ ∘ Sum.inr))
  rk := Sum.elim (fun _ => 0) fun l => A.rk l + 1
  causal :=
    { sorted := by
        refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
        · exact List.pairwise_map.mpr (List.pairwise_of_forall_mem_list fun _ _ _ _ => le_rfl)
        · exact List.pairwise_map.mpr (A.causal.sorted.imp fun h => Nat.add_le_add_right h 1)
        · intro a ha b _
          obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
          exact Nat.zero_le _
      flags := fun κ κ' s h => by
        rcases s with x | l
        · exact ⟨rfl, rfl⟩
        · exact A.causal.flags (κ ∘ Sum.inr) (κ' ∘ Sum.inr) l fun j hj =>
            h (Sum.inr j) (Nat.succ_lt_succ hj) }

omit [Fintype Out] in
/-- **A prefix invisible on the input changes no ideal outcome distribution**: if the Heisenberg
evolution through the fault-free prefix `E` has the same expectations on `ρ` as the operator
itself, then `withPre A E` has the outcome distribution of `A` on `ρ`. -/
theorem adaptLaw_withPre (A : FCircuit Out) (E : Pre A.C.Q)
    (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ)
    (hE : ∀ W, (trace (ρ * pmatO (E.back 0 W))).re = (trace (ρ * pmatO W)).re) :
    (withPre A E).adaptLaw ρ = A.adaptLaw ρ := by
  funext x
  unfold FCircuit.adaptLaw
  have hr : ∀ κ : E.Lp ⊕ A.C.L → Bool,
      recDistI (reflag (withPre A E).C ((withPre A E).had κ) ((withPre A E).ph κ)
        (withPre A E).C.readout) ρ 0 =
      liftR (reflag A.C (A.had (κ ∘ Sum.inr)) (A.ph (κ ∘ Sum.inr)) A.C.readout) E
        (recDistI (reflag A.C (A.had (κ ∘ Sum.inr)) (A.ph (κ ∘ Sum.inr)) A.C.readout) ρ 0) :=
    fun κ => recDistI_preCat (reflag A.C (A.had (κ ∘ Sum.inr)) (A.ph (κ ∘ Sum.inr))
      A.C.readout) E ρ 0 ρ 0 fun c => hE _
  refine (Finset.sum_congr rfl fun κ _ => congrArg
    (fun z => if (withPre A E).C.readout κ = x then z else (0 : ℝ))
      (congrFun (hr κ) κ)).trans ?_
  unfold liftR
  change (∑ κ : E.Lp ⊕ A.C.L → Bool, if A.C.readout (κ ∘ Sum.inr) = x then
    (if κ ∘ Sum.inl = 0 then recDistI (reflag A.C (A.had (κ ∘ Sum.inr)) (A.ph (κ ∘ Sum.inr))
      A.C.readout) ρ 0 (κ ∘ Sum.inr) else 0) else 0) = _
  rw [← (Equiv.sumArrowEquivProdArrow E.Lp A.C.L Bool).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single (0 : E.Lp → Bool)]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have e1 : ((Equiv.sumArrowEquivProdArrow E.Lp A.C.L Bool).symm (0, r)) ∘ Sum.inl = 0 := by
      funext l; rfl
    have e2 : ((Equiv.sumArrowEquivProdArrow E.Lp A.C.L Bool).symm (0, r)) ∘ Sum.inr = r := by
      funext l; rfl
    change (if A.C.readout (_ ∘ Sum.inr) = x then _ else _) = _
    simp only [e1, e2, ↓reduceIte]
    rfl
  · intro b _ hb
    refine Finset.sum_eq_zero fun r _ => ?_
    have e1 : ((Equiv.sumArrowEquivProdArrow E.Lp A.C.L Bool).symm (b, r)) ∘ Sum.inl = b := by
      funext l; rfl
    simp [e1, hb]
  · simp

/-- **A circuit with feed-forward preceded by a wait on every magic qubit.** -/
noncomputable def withWaits (A : FCircuit Out) (ι : R → A.C.Q) : FCircuit Out :=
  withPre A (waitPre ι)

omit [Fintype Out] in
/-- **The input waits change no ideal outcome distribution.** -/
theorem adaptLaw_withWaits (A : FCircuit Out) (ι : R → A.C.Q)
    (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) :
    (withWaits A ι).adaptLaw ρ = A.adaptLaw ρ :=
  adaptLaw_withPre A _ ρ fun W => by rw [waitPre_back]

/-- **The magic register of a circuit with input waits**: injective magic qubits on which every
Hadamard and phase gate acts unless the qubit is prepared earlier. -/
noncomputable def MagicIn.ofWaits (A : FCircuit Out) {ι : R → A.C.Q} (hι : Function.Injective ι)
    (hA : ∀ κ, PrepFirstH (fun l => A.had κ l || A.ph κ l) (Set.range ι) A.C.prog) :
    MagicIn (withWaits A ι) R where
  ι := ι
  wl := Sum.inl
  inj := hι
  pf κ := by
    refine PrepFirstH.append (prepFirstH_map Sum.inl _ (PrepFirstH.of_prepFirst
      (PrepFirst.of_forall fun x hx => ?_) fun x _ q _ hh => ?_))
      ((prepFirstH_map Sum.inr _ (hA (κ ∘ Sum.inr))).mono Set.subset_union_left)
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
      trivial
    · simp [withWaits, withPre] at hh
  first r := by
    obtain ⟨l1, l2, hl⟩ := List.append_of_mem (Finset.mem_toList.mpr (Finset.mem_univ r))
    have hn : r ∉ l1 := by
      have := Finset.nodup_toList (Finset.univ : Finset R)
      rw [hl] at this
      exact fun hm => (List.nodup_append.mp this).2.2 _ hm _ List.mem_cons_self rfl
    have e : (waitPre ι).prog = l1.map (fun r => (r, .wait (ι r))) ++
        ((r, .wait (ι r)) :: l2.map fun r => (r, .wait (ι r))) := by
      change (Finset.univ : Finset R).toList.map _ = _
      rw [hl, List.map_append, List.map_cons]
      rfl
    have h1 : FirstOn (ι r) r (waitPre ι).prog := by
      rw [e]
      refine FirstOn.prepend (fun x hx hm => ?_) (FirstOn.head _ _ _)
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hx
      simp only [Op.supp, List.mem_singleton] at hm
      exact hn (hι hm ▸ hr')
    exact (h1.map Sum.inl).append _
  wlf _ _ := ⟨rfl, rfl⟩
  wlinj := Sum.inl_injective
  minr _ _ := Nat.zero_le _

end Waits

/-! ### The `T` injection with its magic state injected inside the tower -/

section Example

theorem prepFirstH_univ {Q L : Type} (had : L → Bool) :
    ∀ P : List (L × Op Q), PrepFirstH had Set.univ P
  | [] => trivial
  | (l, op) :: P => by
    cases op with
    | prep q =>
      change PrepFirstH had (insert q Set.univ) P
      rw [Set.insert_eq_of_mem (Set.mem_univ q)]
      exact prepFirstH_univ had P
    | cnot a b h => exact ⟨Set.mem_univ _, Set.mem_univ _, prepFirstH_univ had P⟩
    | meas q => exact ⟨Set.mem_univ _, prepFirstH_univ had P⟩
    | wait q => exact ⟨fun _ => Set.mem_univ _, prepFirstH_univ had P⟩

/-- **The register on all qubits is the input.** -/
theorem embed_id {Q : Type} [Fintype Q] [DecidableEq Q] (σ : Matrix (Q → F2) (Q → F2) ℂ) :
    embed id σ = σ := by
  have h : isoM (id : Q → Q) = 1 := by
    ext x t
    have e : ext id t = t := funext fun q =>
      Function.Injective.extend_apply Function.injective_id t 0 q
    simp [isoM, e, Matrix.one_apply]
  simp [embed, h]

/-- **The magic register of the `T` injection**: both of its input qubits, `|0⟩ ⊗ |A⟩`, each
injected through an input wait. -/
noncomputable def tMagic : MagicIn (withWaits tInj id) (Fin 2) :=
  MagicIn.ofWaits tInj Function.injective_id fun _ => by
    rw [Set.range_id]
    exact prepFirstH_univ _ _

/-- **The `T` gate with its magic state injected inside the tower**: for `0 ≤ p ≤ p_th / 2` and
every local stochastic Pauli noise of rate at most `p` on all the locations of the level `n`
(the encoders of the injected states included), the physical outcome distribution of the level
`n` on `|0⟩ ⊗ |A⟩` at the inputs of its encoders is within
`8 p_th (p / p_th) ^ (2 ^ n) + 74 p` of `((2 + √2) / 4, (2 - √2) / 4)`, the statistics of
`T† |+⟩` measured in the `X` basis. -/
theorem tInj_inj_statDist_le {I : Type} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold / 2) (n : ℕ) (ν : AdvNoise (snoisy (jlevel tMagic n).B) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist (fun x => ∑ i, ν.w i * ((jlevel tMagic n).toI rhoA).physLaw (ν.real i).val x)
        (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤
      8 * (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) + 2 * (37 * p) := by
  have h := inj_statDist_le tMagic isDensity_rhoA hp0 hp n ν hν
  have e : embed tMagic.ι rhoA = rhoA := embed_id rhoA
  rw [e, adaptLaw_withWaits, tInj_adaptLaw] at h
  have hc : Fintype.card (withWaits tInj id).C.L = 8 := by
    change Fintype.card (Fin 2 ⊕ Fin 6) = 8
    simp
  convert h using 3 <;> simp [hc]

end Example

end MInj

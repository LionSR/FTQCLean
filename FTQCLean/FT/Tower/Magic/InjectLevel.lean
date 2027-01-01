/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.Inject

/-!
# One level of a tower with injected magic states

One level of the tower in which the magic states are injected level by level (Gottesman,
Sections 13.2 and 13.4, Procedure 14.1 and Lemma 14.5): the injection encoder of every register
qubit followed by `FT` of the level below, whose waits on unprepared qubits outside the register
are turned into preparations.

* `MInj.fixT`: those waits turned into preparations, without a change of the outcome law.
* `MInj.FirstOn`, `MInj.PrepFirstH`: the first location on a qubit, gates on prepared qubits only.
* `MInj.JLevel`, `MInj.JLevel.next`: a level and the next one.
* `LateMagic.JPre`, `LateMagic.JGood`: the invariants of a level without and with the order of
  its program (causal flags, causal decoder, distinct register qubits, gates on prepared qubits,
  plain waits as first locations on the register qubits). The rank of the first locations plays
  no role; only the towers whose magic states enter at the beginning ask it to be minimal
  (`MInj.JGood`).
* `LateMagic.JGood.next_pre`: the next level satisfies the first.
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

/-- The Born law of the outcome is that of the original circuit. -/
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

/-- A location away from `q` in front of a program does not change its first location on `q`. -/
theorem FirstOn.cons {q : Q} {s : L} {P : List (L × Op Q)} (h : FirstOn q s P) (y : L × Op Q)
    (hy : q ∉ y.2.supp) : FirstOn q s (y :: P) := by
  obtain ⟨P1, P2, rfl, hP1⟩ := h
  refine ⟨y :: P1, P2, rfl, fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hP1 x hx

/-- A wait on `q` in front of a program is its first location on `q`. -/
theorem FirstOn.head (q : Q) (s : L) (P : List (L × Op Q)) : FirstOn q s ((s, .wait q) :: P) :=
  ⟨[], P, rfl, fun _ h => absurd h List.not_mem_nil⟩

/-- The first location on `q` is the head of the program, or the head is away from `q`. -/
theorem FirstOn.cases {q : Q} {s : L} {x : L × Op Q} {P : List (L × Op Q)}
    (h : FirstOn q s (x :: P)) : x = (s, .wait q) ∨ (q ∉ x.2.supp ∧ FirstOn q s P) := by
  obtain ⟨P1, P2, he, hP1⟩ := h
  rcases P1 with _ | ⟨y, P1⟩
  · exact Or.inl (List.cons.inj he).1
  · obtain ⟨rfl, rfl⟩ := List.cons.inj he
    exact Or.inr ⟨hP1 _ List.mem_cons_self, P1, P2, rfl,
      fun z hz => hP1 z (List.mem_cons_of_mem _ hz)⟩

variable [DecidableEq Q]

/-- `fixP` changes the head of a program without changing its label or its support. -/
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
/-- Relabelling a program keeps its prepared qubits. -/
theorem prepSet_map {L' : Type} (f : L → L') {P : List (L × Op Q)} :
    prepSet P ⊆ prepSet (P.map fun x => (f x.1, x.2)) :=
  fun _ ⟨l, h⟩ => ⟨f l, List.mem_map.mpr ⟨_, h, rfl⟩⟩

end Struct

section FirstMore

variable {Q L : Type}

/-- Appending a program does not change the first location on `q`. -/
theorem FirstOn.append {q : Q} {s : L} {A : List (L × Op Q)} (h : FirstOn q s A)
    (B : List (L × Op Q)) : FirstOn q s (A ++ B) := by
  obtain ⟨P1, P2, rfl, hP1⟩ := h
  exact ⟨P1, P2 ++ B, by simp, hP1⟩

/-- A program away from `q` in front does not change the first location on `q`. -/
theorem FirstOn.prepend {q : Q} {s : L} {A B : List (L × Op Q)} (hA : ∀ x ∈ A, q ∉ x.2.supp)
    (h : FirstOn q s B) : FirstOn q s (A ++ B) := by
  obtain ⟨P1, P2, rfl, hP1⟩ := h
  refine ⟨A ++ P1, P2, by simp, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact hA x hx
  · exact hP1 x hx

/-- The first location on `q` of a relabelled program. -/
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

/-- The encoder of `r` acts on prepared qubits when its input is one. -/
theorem prepFirst_eblock (ι : R → B) (r : R) {S : Set (B × Fin 7)} (h : (ι r, 2) ∈ S) :
    PrepFirst S (eblock ι r) := by
  simp only [eblock, encProg, List.map_cons, List.map_nil, mapOp7]
  simp [PrepFirst, h]

/-- The encoder prepares every qubit of its block except the input qubit `2`. -/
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

/-- The injection prefix prepares every qubit of its blocks except the inputs. -/
theorem mem_prepSet_epre (ι : R → B) (r : R) (i : Fin 7) (hi : i ≠ 2) :
    (ι r, i) ∈ prepSet (epre ι).prog := by
  obtain ⟨k, hk⟩ := encProg_prep i hi
  refine ⟨(r, k), List.mem_flatMap.mpr ⟨r, Finset.mem_toList.mpr (Finset.mem_univ r), ?_⟩⟩
  simp only [eblock, List.map_map]
  exact List.mem_map.mpr ⟨(k, .prep i), hk, rfl⟩

/-- The injection prefix acts on prepared qubits when the encoder inputs are. -/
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
/-- The register qubits lie in `regT`. -/
theorem range_subset_regT : Set.range lv.ι ⊆ ↑lv.regT := by
  rintro _ ⟨r, rfl⟩
  simp [regT]

omit [DecidableEq R] in
/-- `regT` is the range of the register. -/
theorem coe_regT : (↑lv.regT : Set lv.B.Q) = Set.range lv.ι := by
  ext q
  simp [regT]

omit [DecidableEq R] in
/-- Every register qubit lies in `regT`. -/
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

/-- The slices of the next level: the injection prefix followed by `FT` of the slice. -/
theorem slice_next (σ : Matrix (R → F2) (R → F2) ℂ) (κ : A.C.L → Bool) :
    (lv.next.toI σ).slice κ = preCat (sft (fixT ((lv.toI σ).slice κ) lv.regT))
      (injPre (fixT ((lv.toI σ).slice κ) lv.regT) lv.ι) :=
  rfl

end JLevel

end MInj

namespace LateMagic

open CSSTower HTower STower ATower MTower MInj

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

variable (A) in
/-- **The invariants of a level that do not depend on the order of its program**: causal flags
and decoder, distinct register qubits, every Hadamard and phase gate on a register qubit or a
prepared one, the first location on every register qubit a plain wait, on no two the same. -/
structure JPre (lv : JLevel A R) : Prop where
  flags : ∀ κ κ' s, (∀ i, A.rk i < A.rk (lv.own s) → κ i = κ' i) →
    lv.hadK κ s = lv.hadK κ' s ∧ lv.phK κ s = lv.phK κ' s
  ro : ∀ κ κ' ρ ρ' i, (∀ j, A.rk j < A.rk i → κ j = κ' j) →
    (∀ t, A.rk (lv.own t) ≤ A.rk i → ρ t = ρ' t) → lv.roK κ ρ i = lv.roK κ' ρ' i
  inj : Function.Injective lv.ι
  pf : ∀ κ, PrepFirstH (fun l => lv.hadK κ l || lv.phK κ l) (Set.range lv.ι) lv.B.prog
  first : ∀ r, FirstOn (lv.ι r) (lv.wl r) lv.B.prog
  wlf : ∀ κ r, lv.hadK κ (lv.wl r) = false ∧ lv.phK κ (lv.wl r) = false
  wlinj : Function.Injective lv.wl

variable (A) in
/-- **The invariants of a level**: those of `LateMagic.JPre`, and the program is sorted by the
ranks of the owners. -/
structure JGood (lv : JLevel A R) : Prop extends JPre A lv where
  sorted : lv.B.prog.Pairwise fun x y => A.rk (lv.own x.1) ≤ A.rk (lv.own y.1)

/-- The invariants of `MTower.IGood` hold on every register. -/
theorem JGood.igood {lv : JLevel A R} (hg : JGood A lv) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) : IGood A (lv.toI σ) :=
  ⟨hg.flags, hg.sorted, hg.ro, isDensity_embed hg.inj hσ⟩

section Next

variable {lv : JLevel A R}

omit [DecidableEq R] in
/-- The program with its waits outside the register turned into preparations is sorted. -/
theorem JGood.sorted_fP (hg : JGood A lv) :
    lv.fP.Pairwise fun x y => A.rk (lv.own x.1) ≤ A.rk (lv.own y.1) := by
  have h1 : (lv.B.prog.map Prod.fst).Pairwise fun a b => A.rk (lv.own a) ≤ A.rk (lv.own b) :=
    List.pairwise_map.mpr hg.sorted
  rw [← map_fst_fixP lv.regT] at h1
  exact (List.pairwise_map (R := fun a b => A.rk (lv.own a) ≤ A.rk (lv.own b))
    (f := Prod.fst)).mp h1

/-- The unfilled next level keeps "prepared first". -/
theorem JGood.pf_next (hg : JGood A lv) (κ : A.C.L → Bool) :
    PrepFirstH (fun l => lv.next.hadK κ l || lv.next.phK κ l) (Set.range lv.next.ι)
      lv.next.B.prog := by
  have hS : PrepFirstS (Set.range lv.ι) lv.fP := by
    rw [← lv.coe_regT]
    exact prepFirstS_fixP lv.range_subset_regT (hg.pf κ).prepFirst
  have h2 := prepFirstH_flatMap (fixT lv.B lv.regT).nodup
    (fun l => lv.hadK κ l || lv.phK κ l) lv.fP _ hS fun _ h => h
  refine PrepFirstH.append ?_ ?_
  · refine prepFirstH_map Sum.inl _ (PrepFirstH.of_prepFirst ?_ fun x _ q _ hh => ?_)
    · exact prepFirst_epre _ fun r => ⟨r, rfl⟩
    · rcases hh with hh | hh
  · refine prepFirstH_map Sum.inr _ ?_
    have e : (fun s => lv.next.hadK κ (Sum.inr s) || lv.next.phK κ (Sum.inr s)) =
        ftHad lv.fP (fun l => lv.hadK κ l || lv.phK κ l) :=
      funext fun s => ftHad_or lv.fP (lv.hadK κ) (lv.phK κ) s
    rw [e]
    refine h2.mono fun y hy => ?_
    obtain ⟨q, ⟨r, rfl⟩, hq⟩ := hy
    obtain ⟨b, i⟩ := y
    simp only at hq
    subst hq
    by_cases hi : i = 2
    · subst hi
      exact Or.inl ⟨r, rfl⟩
    · exact Or.inr (prepSet_map _ (mem_prepSet_epre (fun r => dB (fixT lv.B lv.regT) (lv.ι r))
        r i hi))

/-- **The unfilled next level keeps the invariants that do not depend on the order.** -/
theorem JGood.next_pre (hg : JGood A lv) : JPre A lv.next where
  flags κ κ' s h := by
    rcases s with x | s
    · exact ⟨rfl, rfl⟩
    · have h' := hg.flags κ κ' (owner lv.fP s) h
      exact ⟨ftHad_congr _ _ s h'.1, ftHad_congr _ _ s h'.2⟩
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

end Next

end LateMagic

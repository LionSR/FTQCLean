/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSCompileEmbed
import FTQCLean.FT.Threshold.CSSRestrict

/-!
# The two coupling orders of AGP's EC gadget are dual

AGP's EC gadget with switch locations (`AGP.ecS D k z`) couples its two verified ancillas to the
data in one of two orders: the `|0̄⟩` ancilla first (`z = true`) or the `|+̄⟩` ancilla first
(`z = false`). This file shows that the two are dual to each other. The dual of a location
(`AGP.Op.dual`, conjugation by the transversal Hadamard) exchanges the preparations and
measurements of the two bases and reverses a `CNOT`. The dual of the EC gadget coupling `|0̄⟩`
first, with its two ancillas exchanged (`AGP.Compile.ecDual`), consists of the locations of the EC
gadget coupling `|+̄⟩` first. The order differs only in six pairs of adjacent parts on disjoint
qubits (`AGP.Compile.ecS_false_eq`), and exchanging them does not change the run of the CSS
circuit (`AGP.Compile.run_ecS_dual`, by `CSSTower.run_append_comm`). The dual of a program runs
in the other picture as the program does (`AGP.run_place_dual`). So the picture `Z` of the EC
gadget coupling `|+̄⟩` first is the picture `X` of the one coupling `|0̄⟩` first, with its ancillas
exchanged, and the other way round.

## Main definitions

* `AGP.Op.dual`, `AGP.Op.dualPF`, `AGP.Pic.swap`: the dual of a location and of its fault, and the
  other picture.
* `AGP.Compile.ancSwap`, `AGP.Compile.ecDual`: the dual EC gadget with its ancillas exchanged.
* `AGP.Compile.swapSegs`: the six pairs of adjacent parts of an EC gadget exchanged.

## Main statements

* `AGP.Compile.ecS_false_eq`: the EC gadget coupling `|+̄⟩` first is the dual of the one coupling
  `|0̄⟩` first, with its paired parts exchanged.
* `AGP.Compile.run_swapSegs`, `AGP.Compile.run_ecS_dual`: exchanging the paired parts keeps the
  run.
* `AGP.Op.step_place_dual`, `AGP.run_place_dual`: the dual of a program runs in the other picture
  as the program does, with the dual faults (`AGP.Op.dualPF`).

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §7.2.2, Figs. 7, 11;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
§14.7.4.
-/

namespace AGP

deriving instance DecidableEq for Op

/-- **The dual of a location** (conjugation by the transversal Hadamard): the preparations and
measurements of the two bases are exchanged and a `CNOT` is reversed. -/
def Op.dual : Op → Op
  | prep0 q => prepP q
  | prepP q => prep0 q
  | cnot c t => cnot t c
  | measZ q => measX q
  | measX q => measZ q
  | restG q => restG q
  | restM q => restM q

/-- The other picture. -/
def Pic.swap : Pic → Pic
  | .X => .Z
  | .Z => .X

/-- The dual of the fault of a location: the two flips of a `CNOT` are exchanged. -/
def Op.dualPF : Op → CSSTower.PF → CSSTower.PF
  | cnot _ _, f => ((f.1.2, f.1.1), f.2)
  | _, f => f

/-- The qubits of the dual of a location are its qubits, read backwards for a `CNOT`. -/
theorem Op.qubits_dual (o : Op) : o.dual.qubits = o.qubits.reverse := by
  cases o <;> rfl

/-- **The dual of a location acts in the other picture as the location does**: with the bases
read in the two pictures and the dual fault. -/
theorem Op.step_place_dual {X L : Type} [DecidableEq X] [DecidableEq L] (ι : ℕ → X) (p : Pic)
    (o : Op) (ho : ∀ c t, o = .cnot c t → ι c ≠ ι t) (l : L) (f : CSSTower.PF) (w : Bool)
    (s : CSSTower.PSt X L) :
    CSSTower.step (p.swap.basis o.dual.basis) l (o.dual.place ι) (o.dualPF f) w s =
      CSSTower.step (p.basis o.basis) l (o.place ι) f w s := by
  cases o with
  | cnot c t =>
    have h := ho c t rfl
    have h' : ι t ≠ ι c := fun e => h e.symm
    cases p <;>
      simp only [dual, place, h, h', dite_false, Pic.swap, Pic.basis, basis, dualPF,
        CSSTower.step, Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;>
      rw [Function.update_comm h]
  | _ => cases p <;> rfl

/-- **The dual of a program runs in the other picture as the program does.** -/
theorem run_place_dual {X L : Type} [DecidableEq X] [DecidableEq L] (ι : ℕ → X) (p : Pic)
    (G : L → CSSTower.PF) (ω : L → Bool) (P : List (L × Op))
    (hP : ∀ x ∈ P, ∀ c t, x.2 = .cnot c t → ι c ≠ ι t)
    (β : L → Bool) (hβ : ∀ x ∈ P, β x.1 = p.basis x.2.basis) (β' : L → Bool)
    (hβ' : ∀ x ∈ P, β' x.1 = p.swap.basis x.2.dual.basis) (G' : L → CSSTower.PF)
    (hG : ∀ x ∈ P, G' x.1 = x.2.dualPF (G x.1)) (s : CSSTower.PSt X L) :
    CSSTower.run β' (P.map fun x => (x.1, x.2.dual.place ι)) G' ω s =
      CSSTower.run β (P.map fun x => (x.1, x.2.place ι)) G ω s := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    have hx := List.mem_cons_self (a := x) (l := P)
    simp only [List.map_cons, CSSTower.run_cons]
    rw [hβ' x hx, hG x hx, hβ x hx, Op.step_place_dual ι p x.2 (hP x hx)]
    exact ih (fun y hy => hP y (List.mem_cons_of_mem _ hy))
      (fun y hy => hβ y (List.mem_cons_of_mem _ hy)) (fun y hy => hβ' y (List.mem_cons_of_mem _ hy))
      (fun y hy => hG y (List.mem_cons_of_mem _ hy)) _

/-- The qubits of a CSS location placed along `ι` are images of its qubits. -/
theorem Op.mem_supp_place {X : Type} [DecidableEq X] {ι : ℕ → X} {o : Op} {q : X}
    (h : q ∈ (o.place ι).supp) : ∃ n ∈ o.qubits, ι n = q := by
  cases o with
  | cnot c t =>
    simp only [Op.place] at h
    split_ifs at h <;> simp_all [CSSTower.Op.supp, Op.qubits, eq_comm]
  | _ => simp_all [Op.place, CSSTower.Op.supp, Op.qubits, eq_comm]

namespace Compile

/-- The exchange of the two ancillas of the EC gadget of index `0`: the `|0̄⟩` ancilla and its
verifier (`14, …, 27`) with the `|+̄⟩` ancilla and its verifier (`28, …, 41`). -/
def ancSwap (n : ℕ) : ℕ :=
  if 14 ≤ n ∧ n < 28 then n + 14 else if 28 ≤ n ∧ n < 42 then n - 14 else n

/-- **The dual of the EC gadget** of index `0` with the order `z`, with its two ancillas
exchanged. -/
def ecDual (z : Bool) : List Op :=
  (ecS 0 0 z).map fun o => o.dual.relabel ancSwap

/-- The part of length `n` of a list from the position `a`. -/
def seg {α : Type*} (l : List α) (a n : ℕ) : List α :=
  (l.drop a).take n

/-- **The six pairs of adjacent parts of an EC gadget exchanged**: the encoders of the two
ancillas, the `CNOT`s and the measurements of their verification, their rests, their switch
locations, and their final measurements; the coupling to the data stays in place. -/
def swapSegs {α : Type*} (l : List α) : List α :=
  seg l 36 36 ++ (seg l 0 36 ++ (seg l 79 7 ++ (seg l 72 7 ++ (seg l 93 7 ++ (seg l 86 7 ++
    (seg l 107 7 ++ (seg l 100 7 ++ (seg l 121 7 ++ (seg l 114 7 ++ (seg l 128 14 ++
      (seg l 149 7 ++ seg l 142 7)))))))))))

theorem map_swapSegs {α γ : Type*} (f : α → γ) (l : List α) :
    (swapSegs l).map f = swapSegs (l.map f) := by
  simp [swapSegs, seg, List.map_take, List.map_drop]

/-- **The EC gadget coupling the `|+̄⟩` ancilla first is the dual of the one coupling the `|0̄⟩`
ancilla first**, with its ancillas exchanged and its paired parts exchanged. -/
theorem ecS_false_eq : ecS 0 0 false = swapSegs (ecDual true) := by
  decide +kernel

/-- Two lists of locations act on disjoint qubits. -/
def QApart (A B : List Op) : Bool :=
  A.all fun o => B.all fun o' => o.qubits.all fun n => !(o'.qubits.contains n)

/-- The qubits of the dual EC gadget are below `42`. -/
theorem lt_of_mem_ecDual : ∀ o ∈ ecDual true, ∀ n ∈ o.qubits, n < 42 := by
  decide +kernel

/-- The paired parts of the dual EC gadget act on disjoint qubits. -/
theorem qApart_ecDual :
    QApart (seg (ecDual true) 0 36) (seg (ecDual true) 36 36) = true ∧
      QApart (seg (ecDual true) 72 7) (seg (ecDual true) 79 7) = true ∧
      QApart (seg (ecDual true) 86 7) (seg (ecDual true) 93 7) = true ∧
      QApart (seg (ecDual true) 100 7) (seg (ecDual true) 107 7) = true ∧
      QApart (seg (ecDual true) 114 7) (seg (ecDual true) 121 7) = true ∧
      QApart (seg (ecDual true) 142 7) (seg (ecDual true) 149 7) = true := by
  decide +kernel

section Run

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (β : L → Bool) (G : L → CSSTower.PF)
  (ω : L → Bool)

/-- **Exchanging the paired parts keeps the run** of a program of 156 locations whose paired
parts are apart. -/
theorem run_swapSegs (P : List (L × CSSTower.Op Q)) (hP : P.length = 156)
    (h1 : CSSTower.Apart (seg P 0 36) (seg P 36 36))
    (h2 : CSSTower.Apart (seg P 72 7) (seg P 79 7))
    (h3 : CSSTower.Apart (seg P 86 7) (seg P 93 7))
    (h4 : CSSTower.Apart (seg P 100 7) (seg P 107 7))
    (h5 : CSSTower.Apart (seg P 114 7) (seg P 121 7))
    (h6 : CSSTower.Apart (seg P 142 7) (seg P 149 7)) (s : CSSTower.PSt Q L) :
    CSSTower.run β (swapSegs P) G ω s = CSSTower.run β P G ω s := by
  have key : ∀ a n m, a + n = m → P.drop a = seg P a n ++ P.drop m := fun a n m h => by
    rw [seg, ← h, ← List.drop_drop]
    exact (List.take_append_drop n _).symm
  have hend : P.drop 156 = [] := List.drop_eq_nil_of_le (by omega)
  have e : P = seg P 0 36 ++ (seg P 36 36 ++ (seg P 72 7 ++ (seg P 79 7 ++ (seg P 86 7 ++
      (seg P 93 7 ++ (seg P 100 7 ++ (seg P 107 7 ++ (seg P 114 7 ++ (seg P 121 7 ++
        (seg P 128 14 ++ (seg P 142 7 ++ seg P 149 7))))))))))) := by
    conv_lhs => rw [← List.drop_zero (l := P), key 0 36 36 rfl, key 36 36 72 rfl, key 72 7 79 rfl,
      key 79 7 86 rfl, key 86 7 93 rfl, key 93 7 100 rfl, key 100 7 107 rfl, key 107 7 114 rfl,
      key 114 7 121 rfl, key 121 7 128 rfl, key 128 14 142 rfl, key 142 7 149 rfl,
      key 149 7 156 rfl, hend, List.append_nil]
  conv_rhs => rw [e]
  unfold swapSegs
  exact CSSTower.run_swap_then β G ω h1 (CSSTower.run_swap_then β G ω h2
    (CSSTower.run_swap_then β G ω h3 (CSSTower.run_swap_then β G ω h4
      (CSSTower.run_swap_then β G ω h5 (CSSTower.run_append_congr β G ω _
        fun t => by simpa using (CSSTower.run_append_comm β G ω h6 [] t).symm))))) s

end Run

/-- Parts of a list of labelled AGP locations with distinct labels on disjoint qubits, placed
injectively, are apart. -/
theorem apart_place {Lb X : Type} [DecidableEq X] (ι : ℕ → X) {A B : List (Lb × Op)}
    (hl : ∀ x ∈ A, ∀ y ∈ B, x.1 ≠ y.1) (hq : QApart (A.map Prod.snd) (B.map Prod.snd) = true)
    (hι : ∀ x ∈ A, ∀ y ∈ B, ∀ n ∈ x.2.qubits, ∀ m ∈ y.2.qubits, ι n = ι m → n = m) :
    CSSTower.Apart (A.map fun x => (x.1, x.2.place ι)) (B.map fun x => (x.1, x.2.place ι)) := by
  intro x hx y hy
  obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
  obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
  refine ⟨hl x' hx' y' hy', fun q hqx hqy => ?_⟩
  obtain ⟨n, hn, rfl⟩ := Op.mem_supp_place hqx
  obtain ⟨m, hm, he⟩ := Op.mem_supp_place hqy
  obtain rfl := hι x' hx' y' hy' n hn m hm he.symm
  have h1 := List.all_eq_true.mp hq x'.2 (List.mem_map.mpr ⟨x', hx', rfl⟩)
  have h2 := List.all_eq_true.mp h1 y'.2 (List.mem_map.mpr ⟨y', hy', rfl⟩)
  have h3 := List.all_eq_true.mp h2 n hn
  simp [hm] at h3

/-- A part of a list is a sublist. -/
theorem seg_sublist {α : Type*} (l : List α) (a n : ℕ) : (seg l a n).Sublist l :=
  (List.take_sublist _ _).trans (List.drop_sublist _ _)

/-- Two adjacent parts of a list form a part. -/
theorem seg_append_seg {α : Type*} (l : List α) (a n m : ℕ) :
    seg l a n ++ seg l (a + n) m = seg l a (n + m) := by
  rw [seg, seg, seg, List.take_add, List.drop_drop]

/-- **The dual of the EC gadget coupling `|0̄⟩` first, with its ancillas exchanged, runs as the
EC gadget coupling `|+̄⟩` first**: a labelled program whose locations are those of the dual
gadget, placed injectively, has the same run as its reordering by `swapSegs`, whose locations are
those of `AGP.ecS 0 0 false`. -/
theorem run_ecS_dual {Lb X : Type} [DecidableEq Lb] [DecidableEq X] (ι : ℕ → X)
    (hι : ∀ n < 42, ∀ m < 42, ι n = ι m → n = m) (Lp : List (Lb × Op))
    (hLp : Lp.map Prod.snd = ecDual true) (hnd : (Lp.map Prod.fst).Nodup) (β : Lb → Bool)
    (G : Lb → CSSTower.PF) (ω : Lb → Bool) (s : CSSTower.PSt X Lb) :
    (swapSegs Lp).map Prod.snd = ecS 0 0 false ∧
      CSSTower.run β ((swapSegs Lp).map fun x => (x.1, x.2.place ι)) G ω s =
        CSSTower.run β (Lp.map fun x => (x.1, x.2.place ι)) G ω s := by
  refine ⟨by rw [map_swapSegs, hLp, ecS_false_eq], ?_⟩
  have hlen : Lp.length = 156 := by
    rw [← List.length_map (f := Prod.snd), hLp]
    decide +kernel
  have hlt : ∀ x ∈ Lp, ∀ n ∈ x.2.qubits, n < 42 := fun x hx =>
    lt_of_mem_ecDual x.2 (hLp ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hseg : ∀ a n, seg (Lp.map fun x => (x.1, x.2.place ι)) a n =
      (seg Lp a n).map fun x => (x.1, x.2.place ι) := fun a n => by
    simp [seg, List.map_take, List.map_drop]
  have hpair : ∀ a n m, QApart (seg (ecDual true) a n) (seg (ecDual true) (a + n) m) = true →
      CSSTower.Apart (seg (Lp.map fun x => (x.1, x.2.place ι)) a n)
        (seg (Lp.map fun x => (x.1, x.2.place ι)) (a + n) m) := fun a n m hq => by
    rw [hseg, hseg]
    have hsub := (seg_sublist Lp a (n + m))
    rw [← seg_append_seg] at hsub
    have hnd' := (hnd.sublist (hsub.map Prod.fst))
    rw [List.map_append, List.nodup_append] at hnd'
    refine apart_place ι (fun x hx y hy he => hnd'.2.2 _ (List.mem_map.mpr ⟨x, hx, rfl⟩) _
        (List.mem_map.mpr ⟨y, hy, rfl⟩) he) ?_ fun x hx y hy n' hn m' hm he => ?_
    · simpa [seg, List.map_take, List.map_drop, hLp] using hq
    · exact hι n' (hlt x ((seg_sublist Lp a n).subset hx) n' hn) m'
        (hlt y ((seg_sublist Lp (a + n) m).subset hy) m' hm) he
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := qApart_ecDual
  rw [map_swapSegs]
  exact run_swapSegs β G ω _ (by simp [hlen]) (hpair 0 36 36 q1) (hpair 72 7 7 q2)
    (hpair 86 7 7 q3) (hpair 100 7 7 q4) (hpair 114 7 7 q5) (hpair 142 7 7 q6) s

end Compile

end AGP

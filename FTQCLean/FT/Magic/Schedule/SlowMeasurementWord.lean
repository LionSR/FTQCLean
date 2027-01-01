/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.PaddedFactory

/-!
# Clifford + `T` words with slow measurements: the circuit that waits

Gottesman, Section 15.3.2 (pp. 289–291). With slow measurements a magic state injection cannot
finish at once: "to complete a magic state injection protocol, we need to wait for the time
needed to do a measurement", and during that time "we continue doing error correction while we
are waiting". `MagicRealize.circ g` realizes a Clifford + `T` word with the correction of every
injection chosen at the next location. This file builds the circuit `SlowMeas.dcirc g d` of the
same word in which the correction of every injection is applied `d + 1` time steps after the
measurement of the magic qubit, and in each of the `d` intermediate time steps every qubit of the
register has a wait location. In the tower a wait location is a rectangle with its own error
correction, so the waiting qubits are kept under error correction, and the noise of the waiting
time is counted.

## Main definitions

* `SlowMeas.dprog g d`, `SlowMeas.drk`, `SlowMeas.dcirc g d`: the gadget of the gate `g i` is its
  first two locations (`RGate.ops`: for `T`, `T†` the `CNOT` to the magic qubit and its `Z`
  measurement) at the times `(d + 3) i` and `(d + 3) i + 1`, then `d` rounds of waits on the
  whole register at the times `(d + 3) i + 2 + t`, then its third location (the correction) at
  the time `(d + 3) i + d + 2`. The register is measured at the time `(d + 3) k`.

## Main statements

* `SlowMeas.wIns_dprog`: the program is that of `MagicRealize.circ g` with waits inserted.
* `SlowMeas.fLatent_dcirc` (latency `d + 1`), `SlowMeas.fStamped_dcirc`, `SlowMeas.head_dcirc`
  (time stamps from `0`).
* `SlowMeas.adaptLaw_dcirc`: on every input, the ideal law is that of `MagicRealize.circ g`.
* `SlowMeas.card_dcirc_L`: `3 k + d k |ι| + |ι|` locations.

## Restrictions

The waits of the waiting time are inserted in the gadget of every gate, also of the Hadamard
gates and `CNOT`s (which have nothing to wait for): the time steps are uniform. Circuits are
sequential, as everywhere in the tower.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.2, pp. 289–291; Section 13.2.
-/

open Matrix Finset

namespace SlowMeas

open CSSTower HTower STower ATower MTower MInj DistillTower MagicRealize DRec CDist
  CompilingBudget

/-! ### Programs with waits inserted, stretches of time -/

section Lists

variable {Q L J : Type}

/-- **Waits in front of a program with waits inserted**: a list of waits labelled `inr` put in
front of a program with waits inserted is again one. -/
theorem wIns_waits_append {P : List (L × Op Q)} {P' : List ((L ⊕ J) × Op Q)} (h : WIns P P') :
    ∀ W : List ((L ⊕ J) × Op Q), (∀ x ∈ W, ∃ j q, x = (Sum.inr j, Op.wait q)) →
      WIns P (W ++ P')
  | [], _ => h
  | x :: W, hW => by
    obtain ⟨j, q, rfl⟩ := hW x List.mem_cons_self
    exact .pad j q (wIns_waits_append h W fun y hy => hW y (List.mem_cons_of_mem _ hy))

/-- **Waits inserted block by block**: if every block of `f'` is the block of `f` with waits
inserted, the concatenation of the blocks of `f'` is that of `f` with waits inserted. -/
theorem wIns_flatMap {α : Type} {f : α → List (L × Op Q)} {f' : α → List ((L ⊕ J) × Op Q)}
    (h : ∀ a, WIns (f a) (f' a)) : ∀ l : List α, WIns (l.flatMap f) (l.flatMap f')
  | [] => .nil
  | a :: l => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a).append (wIns_flatMap h l)

/-- **A nonempty stretch at one time**: locations all at the time `a` span the times `a` to
`a + 1`. -/
theorem span_const {α : Type} {g : α → ℕ} {P : List α} {a : ℕ} (hne : P ≠ [])
    (h : ∀ x ∈ P, g x = a) : Span g P a (a + 1) where
  chain := List.Pairwise.isChain (List.pairwise_of_forall_mem_list fun x hx y hy => by
    change g x ≤ g y ∧ g y ≤ g x + 1
    rw [h x hx, h y hy]
    exact ⟨le_rfl, Nat.le_succ a⟩)
  head y hy := h y (List.mem_of_mem_head? hy)
  last y hy := by rw [h y (List.mem_of_getLast? hy)]
  nil hn := absurd hn hne

end Lists

/-! ### The Born weights of a program with waits inserted -/

section Law

variable {Q L J : Type} [DecidableEq L] [DecidableEq J]

/-- **The waits record nothing**: along a program with waits inserted, a record `false` at the
inserted waits stays `false` there. -/
theorem foldl_comp_inr_of_wIns {P : List (L × Op Q)} {P' : List ((L ⊕ J) × Op Q)} (h : WIns P P')
    (β : L ⊕ J → Bool) (F : L ⊕ J → Fault) (m : L ⊕ J → Bool) :
    ∀ r : L ⊕ J → Bool, r ∘ Sum.inr = 0 →
      (P'.foldl (fun r x => qupd x.1 x.2 (m x.1 + flipOf (β x.1) (F x.1)) r) r) ∘ Sum.inr =
        0 := by
  induction h with
  | nil => exact fun _ hr => hr
  | orig x _ ih =>
    intro r hr
    refine ih _ (funext fun j => ?_)
    obtain ⟨l, op⟩ := x
    cases op with
    | meas q =>
      change Function.update r (Sum.inl l)
        (m (Sum.inl l) + flipOf (β (Sum.inl l)) (F (Sum.inl l))) (Sum.inr j) = _
      rw [Function.update_of_ne Sum.inr_ne_inl]
      exact congrFun hr j
    | _ => exact congrFun hr j
  | pad j q _ ih => exact fun r hr => ih r hr

/-- **The record of a branch with waits inserted**: `false` at the inserted waits, that of the
original program elsewhere. -/
theorem qrec_eq_of_wIns {P : List (L × Op Q)} {P' : List ((L ⊕ J) × Op Q)} (h : WIns P P')
    (β : L → Bool) (m : L ⊕ J → Bool) :
    qrec (Sum.elim β fun _ => false) 0 P' m = Sum.elim (qrec β 0 P (m ∘ Sum.inl)) 0 := by
  have eF : (0 : L ⊕ J → Fault) = Sum.elim (0 : L → Fault) fun _ => 0 := by
    funext l
    rcases l with l | l <;> rfl
  have h1 : qrec (Sum.elim β fun _ => false) 0 P' m ∘ Sum.inl = qrec β 0 P (m ∘ Sum.inl) := by
    unfold qrec
    rw [eF]
    exact h.qrec_foldl β 0 m 0 0 rfl
  have h2 : qrec (Sum.elim β fun _ => false) 0 P' m ∘ Sum.inr = 0 :=
    foldl_comp_inr_of_wIns h _ _ m 0 rfl
  rw [← h1, ← h2, Sum.elim_comp_inl_inr]

variable [Fintype Q] [DecidableEq Q] [Fintype L] [Fintype J]

/-- **The Born weights with waits inserted**: if every inserted wait is a location of `P'`, the
record `r` has the Born weight in `P'` of the record `r ∘ inl` in `P` when `r` is `false` at the
inserted waits, and the weight `0` otherwise (a branch with the outcome `1` at an inserted wait
has the Kraus operator `0`). -/
theorem sum_branch_of_wIns {P : List (L × Op Q)} {P' : List ((L ⊕ J) × Op Q)} (h : WIns P P')
    (hc : ∀ j, ∃ q, (Sum.inr j, Op.wait q) ∈ P') (β had ph dg : L → Bool)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (r : L ⊕ J → Bool) :
    (∑ m : L ⊕ J → Bool, if qrec (Sum.elim β fun _ => false) 0 P' m = r then
      (trace (skprod (Sum.elim β fun _ => false) (Sum.elim had fun _ => false)
        (Sum.elim ph fun _ => false) (Sum.elim dg fun _ => false) 0 P' m * ρ *
        (skprod (Sum.elim β fun _ => false) (Sum.elim had fun _ => false)
          (Sum.elim ph fun _ => false) (Sum.elim dg fun _ => false) 0 P' m)ᴴ)).re else 0) =
    if r ∘ Sum.inr = 0 then ∑ m : L → Bool, if qrec β 0 P m = r ∘ Sum.inl then
      (trace (skprod β had ph dg 0 P m * ρ * (skprod β had ph dg 0 P m)ᴴ)).re else 0
    else 0 := by
  rw [← (Equiv.sumArrowEquivProdArrow L J Bool).symm.sum_comp, Fintype.sum_prod_type]
  split_ifs with hr
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single (0 : J → Bool)]
    · have hm : ∀ j, (Equiv.sumArrowEquivProdArrow L J Bool).symm (m, 0) (Sum.inr j) = false :=
        fun _ => rfl
      rw [h.skprod β had ph dg _ hm, qrec_eq_of_wIns h β]
      have e : (Equiv.sumArrowEquivProdArrow L J Bool).symm (m, 0) ∘ Sum.inl = m := rfl
      have hiff : Sum.elim (qrec β 0 P m) 0 = r ↔ qrec β 0 P m = r ∘ Sum.inl := by
        rw [← Sum.elim_comp_inl_inr r, hr, Sum.elim_comp_inl]
        exact ⟨fun h' => congrArg (· ∘ Sum.inl) h', fun h' => by rw [h']⟩
      simp only [e, hiff]
    · intro m2 _ hm2
      obtain ⟨j, hj⟩ : ∃ j, m2 j = true := by
        by_contra hn
        push Not at hn
        exact hm2 (funext fun j => (by simpa using hn j : m2 j = false))
      obtain ⟨q, hq⟩ := hc j
      rw [DistillCircuit.skprod_eq_zero_of_mem _ _ _ _ _ hq _ (by
        change skraus false false false false (.wait q) 0 (m2 j) = 0
        rw [hj, skraus_wait]
        rfl)]
      simp
    · simp
  · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun m2 _ =>
      ite_eq_right fun he => hr ?_
    rw [← he, qrec_eq_of_wIns h β]
    rfl

end Law

section Circuit

variable {ι : Type} {k : ℕ} (g : Fin k → RGate ι) (d : ℕ)

/-- The locations: those of `MagicRealize.circ g` (three per gate and the final measurements),
and the waits `(i, t, q)` of the round `t` of the waiting time of the gate `i` on the register
qubit `q`. -/
abbrev DL (ι : Type) (k d : ℕ) : Type := (Fin k × Fin 3 ⊕ ι) ⊕ (Fin k × Fin d × ι)

variable [Fintype ι]

/-- **The waiting time of the gate `i`**: `d` rounds, each a wait on every register qubit. -/
noncomputable def waitsB (i : Fin k) : List (DL ι k d × Op (ι ⊕ Fin k)) :=
  (List.finRange d ×ˢ (Finset.univ : Finset ι).toList).map fun p =>
    (.inr (i, p.1, p.2), .wait (.inl p.2))

/-- **The gadget of the gate `i` with a slow measurement**: its first two locations, the waiting
time, and its last location (the correction of an injection). -/
noncomputable def gadB (i : Fin k) : List (DL ι k d × Op (ι ⊕ Fin k)) :=
  [(.inl (.inl (i, 0)), (g i).ops i 0), (.inl (.inl (i, 1)), (g i).ops i 1)] ++ waitsB d i ++
    [(.inl (.inl (i, 2)), (g i).ops i 2)]

/-- **The program**: the gadgets in order, then the `Z` measurement of the register. -/
noncomputable def dprog : List (DL ι k d × Op (ι ⊕ Fin k)) :=
  (List.finRange k).flatMap (gadB g d) ++
    (progM (k := k) (ι := ι)).map fun x => (.inl x.1, x.2)

omit [Fintype ι] in
/-- **The time of a location**: the gadget of the gate `i` occupies the times
`(d + 3) i, …, (d + 3) i + d + 2`. -/
def drk : DL ι k d → ℕ
  | .inl (.inl (i, j)) => (d + 3) * i.val + if j = 2 then d + 2 else j.val
  | .inl (.inr _) => (d + 3) * k
  | .inr (i, t, _) => (d + 3) * i.val + 2 + t.val

/-- **The program is that of the word with waits inserted.** -/
theorem wIns_dprog : WIns (progG g ++ progM) (dprog g d) := by
  have e : progG g = (List.finRange k).flatMap fun i =>
      [((.inl (i, 0) : Fin k × Fin 3 ⊕ ι), (g i).ops i 0), (.inl (i, 1), (g i).ops i 1),
        (.inl (i, 2), (g i).ops i 2)] := by
    rw [progG, show (List.finRange k ×ˢ List.finRange 3) = (List.finRange k).flatMap
      (fun a => (List.finRange 3).map (Prod.mk a)) from rfl, List.map_flatMap]
    rfl
  rw [e]
  refine WIns.append (wIns_flatMap (fun i => ?_) _) (WIns.map_inl _)
  rw [gadB, List.append_assoc]
  refine WIns.append (P₁ := [_, _]) (.orig _ (.orig _ .nil))
    (wIns_waits_append (.orig _ .nil) _ fun x hx => ?_)
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
  exact ⟨_, _, rfl⟩

/-- Distinct locations have distinct labels. -/
theorem nodup_dprog : ((dprog g d).map Prod.fst).Nodup := by
  rw [dprog, List.map_append, List.nodup_append, List.map_flatMap, List.nodup_flatMap]
  refine ⟨⟨fun i _ => ?_, (List.nodup_finRange k).imp fun {i i'} hne => ?_⟩, ?_, ?_⟩
  · have hw : ((waitsB (ι := ι) d i).map Prod.fst).Nodup := by
      rw [waitsB, List.map_map]
      exact ((List.nodup_finRange d).product (Finset.nodup_toList (Finset.univ : Finset ι))).map
        fun p p' h => by
          simpa [Prod.ext_iff] using h
    simp only [gadB, List.map_append, List.map_cons, List.map_nil, List.nodup_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, hw]
    simp [waitsB, Fin.ext_iff]
  · refine List.disjoint_left.mpr fun a ha hb => ?_
    simp only [gadB, waitsB, List.map_append, List.map_map, List.mem_append, List.mem_map,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      Function.comp_apply] at ha hb
    rcases ha with ((rfl | rfl) | ⟨p, -, rfl⟩) | rfl <;>
      rcases hb with ((he | he) | ⟨p', -, he⟩) | he <;> simp_all
  · simp only [progM, List.map_map]
    exact (Finset.nodup_toList _).map fun a b h => by simpa using h
  · intro a ha b hb
    simp only [List.mem_flatMap, gadB, waitsB, List.map_append, List.map_map, List.mem_append,
      List.mem_map, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      Function.comp_apply] at ha
    simp only [progM, List.map_map, List.mem_map, Function.comp_apply] at hb
    obtain ⟨q, -, rfl⟩ := hb
    rcases ha with ⟨i, -, ((rfl | rfl) | ⟨p, -, rfl⟩) | rfl⟩ <;> simp

/-- Every label is the label of a location. -/
theorem complete_dprog (l : DL ι k d) : l ∈ (dprog g d).map Prod.fst := by
  rw [dprog, List.map_append, List.mem_append, List.map_flatMap, List.mem_flatMap]
  rcases l with (⟨i, j⟩ | q) | ⟨i, t, q⟩
  · refine Or.inl ⟨i, List.mem_finRange i, ?_⟩
    fin_cases j <;> simp [gadB]
  · exact Or.inr (by simp [progM])
  · exact Or.inl ⟨i, List.mem_finRange i, by simp [gadB, waitsB]⟩

/-- **A word on an empty register has no location**: every gate acts on a register qubit, so
there is no gate, and there is no qubit to measure. -/
theorem dprog_eq_nil [IsEmpty ι] : dprog g d = [] := by
  have hk : k = 0 := by
    by_contra hk
    rcases g ⟨0, Nat.pos_of_ne_zero hk⟩ with j | j | j | ⟨j, -, -⟩ <;> exact isEmptyElim j
  subst hk
  simp [dprog, progM]

/-- **The waiting time of the gate `i` spans `d` time steps**: its round `t` is at the time
`(d + 3) i + 2 + t` (a round is nonempty when the register is). -/
theorem span_waitsB [Nonempty ι] (i : Fin k) :
    Span (fun y : DL ι k d × Op (ι ⊕ Fin k) => drk d y.1) (waitsB d i)
      ((d + 3) * i.val + 2) ((d + 3) * i.val + 2 + d) := by
  have e : waitsB d i = (List.finRange d).flatMap fun t => (Finset.univ : Finset ι).toList.map
      fun q => ((.inr (i, t, q) : DL ι k d), Op.wait (.inl q : ι ⊕ Fin k)) := by
    rw [waitsB, show List.finRange d ×ˢ (Finset.univ : Finset ι).toList =
      (List.finRange d).flatMap (fun t => (Finset.univ : Finset ι).toList.map (Prod.mk t)) from
        rfl, List.map_flatMap]
    simp only [List.map_map]
    rfl
  rw [e]
  have h := Span.flatMap_finRange (g := fun y : DL ι k d × Op (ι ⊕ Fin k) => drk d y.1) 1 d
    ((d + 3) * i.val + 2) (fun t => (Finset.univ : Finset ι).toList.map
      fun q => ((.inr (i, t, q) : DL ι k d), Op.wait (.inl q : ι ⊕ Fin k))) fun t => by
      rw [mul_one, mul_one, ← add_assoc]
      refine span_const ?_ fun x hx => ?_
      · simp
      · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
        rfl
  simpa using h

/-- **The gadget of the gate `i` spans the times `(d + 3) i` to `(d + 3) (i + 1)`.** -/
theorem span_gadB (i : Fin k) :
    Span (fun y : DL ι k d × Op (ι ⊕ Fin k) => drk d y.1) (gadB g d i)
      (i.val * (d + 3)) ((i.val + 1) * (d + 3)) := by
  have : Nonempty ι := by rcases g i with j | j | j | ⟨j, -, -⟩ <;> exact ⟨j⟩
  have h0 := span_const (g := fun y : DL ι k d × Op (ι ⊕ Fin k) => drk d y.1)
    (P := [(.inl (.inl (i, 0)), (g i).ops i 0)]) (a := (d + 3) * i.val) (List.cons_ne_nil _ _)
    (by simp [drk])
  have h1 := span_const (g := fun y : DL ι k d × Op (ι ⊕ Fin k) => drk d y.1)
    (P := [(.inl (.inl (i, 1)), (g i).ops i 1)]) (a := (d + 3) * i.val + 1)
    (List.cons_ne_nil _ _) (by simp [drk])
  have h2 := span_const (g := fun y : DL ι k d × Op (ι ⊕ Fin k) => drk d y.1)
    (P := [(.inl (.inl (i, 2)), (g i).ops i 2)]) (a := (d + 3) * i.val + 2 + d)
    (List.cons_ne_nil _ _) (by simp [drk]; omega)
  have h := ((h0.append h1).append (span_waitsB d i)).append h2
  rw [show i.val * (d + 3) = (d + 3) * i.val by ring,
    show (i.val + 1) * (d + 3) = (d + 3) * i.val + 2 + d + 1 by ring]
  exact h

/-- **The program is time stamped from the time `0`**: the gadgets span the times `0` to
`(d + 3) k`, and the measurements are at the time `(d + 3) k`. -/
theorem isChain_dprog : List.IsChain (fun x y => TStep (drk d) x.1 y.1) (dprog g d) ∧
    ∀ y ∈ (dprog g d).head?, drk d y.1 = 0 := by
  have hG := Span.flatMap_finRange (g := fun y : DL ι k d × Op (ι ⊕ Fin k) => drk d y.1) (d + 3)
    k 0 (gadB g d) fun t => by simpa using span_gadB g d t
  rw [zero_add, Nat.mul_comm] at hG
  have hM : ∀ x ∈ (progM (k := k) (ι := ι)).map (fun x => ((Sum.inl x.1 : DL ι k d), x.2)),
      drk d x.1 = (d + 3) * k := by
    intro x hx
    simp only [progM, List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨q, -, rfl⟩ := hx
    rfl
  refine ⟨List.IsChain.append hG.chain (List.Pairwise.isChain (List.pairwise_of_forall_mem_list
    fun x hx y hy => ?_)) fun x hx y hy => ?_, fun y hy => ?_⟩
  · change drk d x.1 ≤ drk d y.1 ∧ drk d y.1 ≤ drk d x.1 + 1
    rw [hM x hx, hM y hy]
    omega
  · have h1 := hG.last x hx
    have h2 := hM y (List.mem_of_mem_head? hy)
    change drk d x.1 ≤ drk d y.1 ∧ drk d y.1 ≤ drk d x.1 + 1
    rw [h2]
    omega
  · rw [dprog] at hy
    rcases hP : (List.finRange k).flatMap (gadB g d) with _ | ⟨z, P⟩
    · rw [hP] at hG hy
      rw [List.nil_append] at hy
      rw [hM y (List.mem_of_mem_head? hy), ← hG.nil rfl]
    · rw [hP] at hG hy
      simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact hG.head z (by simp)

/-- The program is sorted by the times. -/
theorem sorted_dprog : (dprog g d).Pairwise fun x y => drk d x.1 ≤ drk d y.1 := by
  have h := (List.isChain_map (fun x : DL ι k d × Op (ι ⊕ Fin k) => drk d x.1)
    (R := (· ≤ ·))).mpr ((isChain_dprog g d).1.imp fun _ _ h => h.1)
  exact List.pairwise_map.mp (List.isChain_iff_pairwise.mp h)

omit [Fintype ι] in
/-- **The feed-forward is causal, with latency `d + 1`**: the correction `(i, 2)` reads the
outcome of `(i, 1)`, made `d + 1` time steps earlier. -/
theorem dflags (r r' : DL ι k d → Bool) (s : DL ι k d)
    (h : ∀ j, drk d j + (d + 1) ≤ drk d s → r j = r' j) :
    Sum.elim (phL g (r ∘ Sum.inl)) (fun _ => false) s =
      Sum.elim (phL g (r' ∘ Sum.inl)) (fun _ => false) s := by
  rcases s with (⟨i, j⟩ | q) | w
  · simp only [Sum.elim_inl, phL, Function.comp_apply]
    by_cases hj : j = 2
    · subst hj
      rw [h (.inl (.inl (i, 1))) (by simp [drk]; omega)]
    · have : (j == 2) = false := by simpa using hj
      simp only [this, Bool.false_and]
  · rfl
  · rfl

variable [DecidableEq ι]

/-- **The circuit of a Clifford + `T` register word with slow measurements**: the circuit
`MagicRealize.circ g` in which the correction of every injection is applied `d + 1` time steps
after the measurement of its magic qubit, every register qubit waiting (a wait location on each)
in each of the `d` intermediate time steps (Gottesman, Section 15.3.2). -/
noncomputable def dcirc : FCircuit (ι → F2) where
  C :=
    { Q := ι ⊕ Fin k
      L := DL ι k d
      prog := dprog g d
      nodup := nodup_dprog g d
      complete := complete_dprog g d
      basis := Sum.elim (fun _ => false) fun _ => false
      readout := fun r q => F2.ofBool (r (.inl (.inr q)))
      had := Sum.elim (hadL g) fun _ => false
      ph := Sum.elim (phL g 0) fun _ => false
      dg := Sum.elim (dgL g) fun _ => false }
  had _ := Sum.elim (hadL g) fun _ => false
  ph r := Sum.elim (phL g (r ∘ Sum.inl)) fun _ => false
  rk := drk d
  causal :=
    { sorted := sorted_dprog g d
      flags := fun r r' s h => ⟨rfl, dflags g d r r' s fun j hj => h j (by omega)⟩ }

omit [DecidableEq ι] in
/-- **The number of locations**: three per gate, `d |ι|` waits per gate, one final measurement per
register qubit. -/
theorem card_dcirc_L :
    Fintype.card (DL ι k d) = 3 * k + d * k * Fintype.card ι + Fintype.card ι := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **Latency `d + 1`**: every gate of `dcirc g d` chosen at the time `τ` reads only the outcomes
of the measurements of the times at most `τ - (d + 1)`. -/
theorem fLatent_dcirc : FLatent (dcirc g d) (d + 1) :=
  fun r r' s h => ⟨rfl, dflags g d r r' s h⟩

/-- **The times are time stamps**: along the program the time increases by at most one from a
location to the next. -/
theorem fStamped_dcirc : FStamped (dcirc g d) :=
  (isChain_dprog g d).1

/-- **The circuit starts at the time `0`.** -/
theorem head_dcirc : ∀ y ∈ (dcirc g d).C.prog.head?, (dcirc g d).rk y.1 = 0 :=
  (isChain_dprog g d).2

/-- **The waiting time changes no ideal outcome distribution**: on every input the circuit with
slow measurements has the outcome distribution of `MagicRealize.circ g`. -/
theorem adaptLaw_dcirc (ρ : Matrix (ι ⊕ Fin k → F2) (ι ⊕ Fin k → F2) ℂ) :
    (dcirc g d).adaptLaw ρ = (circ g).adaptLaw ρ := by
  funext x
  unfold FCircuit.adaptLaw
  have hc : ∀ j : Fin k × Fin d × ι, ∃ q, ((Sum.inr j : DL ι k d), Op.wait q) ∈ dprog g d := by
    rintro ⟨i, t, q⟩
    exact ⟨.inl q, by simp [dprog, gadB, waitsB]⟩
  have hr : ∀ r : DL ι k d → Bool,
      recDistI (reflag (dcirc g d).C ((dcirc g d).had r) ((dcirc g d).ph r)
        (dcirc g d).C.readout) ρ 0 r =
      if r ∘ Sum.inr = 0 then recDistI (reflag (circ g).C ((circ g).had (r ∘ Sum.inl))
        ((circ g).ph (r ∘ Sum.inl)) (circ g).C.readout) ρ 0 (r ∘ Sum.inl) else 0 :=
    fun r => sum_branch_of_wIns (wIns_dprog g d) hc (fun _ => false) (hadL g) (phL g (r ∘ Sum.inl))
      (dgL g) ρ r
  refine (Finset.sum_congr rfl fun r _ => congrArg
    (fun z => if (dcirc g d).C.readout r = x then z else (0 : ℝ)) (hr r)).trans ?_
  refine ((Equiv.sumArrowEquivProdArrow (Fin k × Fin 3 ⊕ ι) (Fin k × Fin d × ι)
    Bool).symm.sum_comp _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (0 : Fin k × Fin d × ι → Bool)]
  · have h0 : (Equiv.sumArrowEquivProdArrow (Fin k × Fin 3 ⊕ ι) (Fin k × Fin d × ι) Bool).symm
        (r, 0) ∘ Sum.inr = 0 := rfl
    rw [ite_eq_left h0]
    rfl
  · intro r2 _ hr2
    change (if _ then (if r2 = 0 then _ else _) else _) = (0 : ℝ)
    simp [hr2]
  · simp

end Circuit

end SlowMeas

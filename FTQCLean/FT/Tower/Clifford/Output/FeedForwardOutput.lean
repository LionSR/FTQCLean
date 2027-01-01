/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Clifford.Output.Tower
import FTQCLean.FT.Tower.Clifford.AdaptiveThreshold

/-!
# The output state of the tower with feed-forward

`OutCircuit.tower_out` describes the output state of the Steane tower for a circuit with fixed
gates. Here the Hadamard and phase gates of the circuit depend on earlier measurement outcomes.

At every level a controller decodes the logical record `κ` in the order of time and applies the
gates chosen on `κ`. For a fixed `κ` (a *slice*) the gates are fixed, so `OutCircuit.step` applies
to it. The faults of the lower levels and the Pauli error of the outputs may then depend on `κ`.
This file proves that the slices fit together.

* `OutCircuit.Flags`: a circuit whose gates depend on a logical record, and `Flags.base`,
  `Flags.next`, `Flags.tower`: the circuit itself, the next level, all levels.
* `Flags.dec`: the logical record that the controller decodes; `Flags.causal_dec`: the gates that
  it applies depend only on earlier outcomes.
* `Flags.sum_physVal`: the outcomes have total probability one, for all faults.
* `Flags.tower_out`: the output state of all levels is a mixture over `κ` of outputs of the circuit
  with a Pauli error. The weights sum to one, and the outputs that can have an error do not depend
  on `κ`.
* `Flags.tower_out_exact`: without a set of faults that is malignant for the circuit or for an
  output, the output is exact.

## Limits

* The physical faults are Pauli faults that do not depend on the outcomes. The faults of the circuit
  and of the lower levels may depend on `κ`. The induction does not need more, because it runs on
  one slice at a time, with `κ` fixed. Physical faults that depend on the
  measured syndromes are not covered: `OutCircuit.step` sums over all records with the same decoded
  record, for one fault pattern.
* All qubits start in prepared states `|0⟩` or `|+⟩`. There are no magic states here.

Source: D. Gottesman, *Fault-tolerant quantum computation with constant overhead*,
`arXiv:1310.2984v3`, the ancilla factories of the Main Theorem.
-/

open Finset Matrix

namespace STower

open CSSTower HTower ATower

/-- Without a Pauli operator, the output on a record is the probability of the record. -/
theorem Circuit.outVal_one {Out : Type} (C : Circuit Out) (F : C.L → Fault) (r : C.L → Bool) :
    C.outVal F (0, 0, 0) r = C.recDist F r := by
  unfold outVal recDist
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [pmat4_zero, Matrix.mul_one, Matrix.mul_apply, Circuit.branchProb, Complex.ofReal_sum]
    exact sum_congr rfl fun u _ => (Complex.normSq_eq_conj_mul_self).symm
  · rfl

/-- Waits after the locations keep the order of the times. -/
theorem pairwise_padP {Q L : Type} {n : L → Q → ℕ} (rk : L → ℕ) {P : List (L × Op Q)}
    (h : P.Pairwise fun x y => rk x.1 ≤ rk y.1) :
    (padP n P).Pairwise fun x y => rk (padBase x.1) ≤ rk (padBase y.1) := by
  have h0 : ∀ x : L × Op Q, ∀ y ∈ (Sum.inl x.1, x.2) :: waitsAt n x, padBase y.1 = x.1 := by
    intro x y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · rfl
    · obtain ⟨q, -, i, rfl⟩ := mem_waitsAt.1 hy
      rfl
  refine List.pairwise_flatMap.2 ⟨fun x _ => ?_, h.imp fun {x y} hxy a ha b hb => ?_⟩
  · exact List.pairwise_of_forall_mem_list fun a ha b hb => by rw [h0 x a ha, h0 x b hb]
  · rw [h0 x a ha, h0 y b hb]
    exact hxy

/-- Without a Pauli operator on the outputs, `opI` is the identity. -/
theorem opI_zero {I Q : Type} {o : I → Q} (ho : Function.Injective o) :
    opI o 0 0 = (0, 0, 0) := by
  have h : Function.extend o (0 : I → Bool) (fun _ => false) = 0 := by
    funext q
    by_cases hq : ∃ i, o i = q
    · obtain ⟨i, rfl⟩ := hq
      exact ho.extend_apply _ _ i
    · exact Function.extend_apply' _ _ _ hq
  exact Prod.ext rfl (Prod.ext h h)

/-! ### The controller -/

/-- **A causal decoder**: the logical outcome `j` decoded from the record `r`, with the gates chosen
on the logical record `κ`, depends only on the logical outcomes before `j` and on the outcomes up to
the time of `j`. -/
def CausalDec {J L : Type} (rJ : J → ℕ) (rk : L → ℕ) (ro : (J → Bool) → (L → Bool) → J → Bool) :
    Prop :=
  ∀ κ κ' r r' j, (∀ i, rJ i < rJ j → κ i = κ' i) → (∀ t, rk t ≤ rJ j → r t = r' t) →
    ro κ r j = ro κ' r' j

namespace CausalDec

variable {J L : Type} [Finite J] {rJ : J → ℕ} {rk : L → ℕ} {ro : (J → Bool) → (L → Bool) → J → Bool}

/-- **The controller**: for every record there is one logical record that is decoded with the gates
chosen on itself. -/
theorem existsUnique (h : CausalDec rJ rk ro) (r : L → Bool) : ∃! κ, ro κ r = κ :=
  existsUnique_fix rJ (fun κ => ro κ r) fun κ κ' j h' => h κ κ' r r j h' fun _ _ => rfl

/-- The logical record that the controller decodes, in the order of time. -/
noncomputable def dec (h : CausalDec rJ rk ro) (r : L → Bool) : J → Bool :=
  (h.existsUnique r).choose

theorem eq_iff (h : CausalDec rJ rk ro) (r : L → Bool) (κ : J → Bool) :
    ro κ r = κ ↔ κ = h.dec r :=
  ⟨fun h' => (h.existsUnique r).unique h' (h.existsUnique r).choose_spec.1,
    fun h' => h' ▸ (h.existsUnique r).choose_spec.1⟩

theorem dec_congr (h : CausalDec rJ rk ro) {r r' : L → Bool} (j : J)
    (hr : ∀ t, rk t ≤ rJ j → r t = r' t) : h.dec r j = h.dec r' j := by
  have key : ∀ n, ∀ i, rJ i = n → rJ i ≤ rJ j → h.dec r i = h.dec r' i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi hij
      rw [← (h.eq_iff r _).2 rfl, ← (h.eq_iff r' _).2 rfl]
      exact h _ _ _ _ i (fun i' hi' => ih _ (hi ▸ hi') i' rfl (by omega))
        fun t ht => hr t (ht.trans hij)
  exact key _ j rfl le_rfl

end CausalDec

namespace OutCircuit

variable {I J : Type} [Fintype I] [DecidableEq I]

/-- **Feed-forward on a level of the tower.** The gates of the circuit `T` depend on a logical
record `κ : J → Bool`: `had κ` and `ph κ` are the Hadamard and phase flags, and `ro κ r` is the
logical record decoded from the record `r` of `T`, if the gates are those of `κ`. The ranks `rk`
and `rJ` are times. The gates of a location depend only on the logical record before its time, and
the logical record at `j` only on the logical record before `j` and the outcomes up to `j`. The
correction of the outputs is `cor κ r`. -/
structure Flags (T : OutCircuit Unit I) (rJ : J → ℕ) where
  /-- The Hadamard flags on a logical record. -/
  had : (J → Bool) → T.C.L → Bool
  /-- The phase flags on a logical record. -/
  ph : (J → Bool) → T.C.L → Bool
  /-- The logical record decoded from a record, with the gates of a logical record. -/
  ro : (J → Bool) → (T.C.L → Bool) → J → Bool
  /-- The correction of the outputs. -/
  cor : (J → Bool) → (T.C.L → Bool) → (I → Bool) × (I → Bool)
  /-- The time of a location. -/
  rk : T.C.L → ℕ
  /-- The time at the end. -/
  top : ℕ
  le_top : ∀ l, rk l ≤ top
  /-- The locations act on prepared qubits, for every logical record. -/
  pf : ∀ κ, PrepFirstH (fun l => had κ l || ph κ l) ∅ T.C.prog
  /-- The last wait of an output is not a gate. -/
  plain : ∀ κ i, had κ (T.regs.last i) = false ∧ ph κ (T.regs.last i) = false
  sorted : T.C.prog.Pairwise fun x y => rk x.1 ≤ rk y.1
  flags : ∀ κ κ' s, (∀ j, rJ j < rk s → κ j = κ' j) → had κ s = had κ' s ∧ ph κ s = ph κ' s
  causal : CausalDec rJ rk ro

namespace Flags

variable {T : OutCircuit Unit I} {rJ : J → ℕ}

/-- The circuit with the gates chosen on the logical record `κ`. -/
def slice (X : Flags T rJ) (κ : J → Bool) : OutCircuit Unit I where
  C := reflag T.C (X.had κ) (X.ph κ) fun _ => ()
  o := T.o
  inj := T.inj
  regs :=
    { reg := T.regs.reg
      closed := T.regs.closed
      disjoint := T.regs.disjoint
      only := T.regs.only
      last := T.regs.last
      last_mem := T.regs.last_mem
      last_spec := T.regs.last_spec
      plain := X.plain κ }
  pf := X.pf κ
  tm := T.tm
  tE := T.tE

/-- **A circuit with feed-forward**: the gates `had r`, `ph r` depend causally on the record `r` of
the circuit itself. -/
def base (T : OutCircuit Unit I) (had ph : (T.C.L → Bool) → T.C.L → Bool)
    (cor : (T.C.L → Bool) → (I → Bool) × (I → Bool)) (rk : T.C.L → ℕ)
    (hc : Causal T.C had ph rk) (pf : ∀ r, PrepFirstH (fun l => had r l || ph r l) ∅ T.C.prog)
    (plain : ∀ r i, had r (T.regs.last i) = false ∧ ph r (T.regs.last i) = false) :
    Flags T rk where
  had := had
  ph := ph
  ro _ r := r
  cor _ r := cor r
  rk := rk
  top := univ.sup rk
  le_top l := le_sup (mem_univ l)
  pf := pf
  plain := plain
  sorted := hc.sorted
  flags := hc.flags
  causal _ _ _ _ j _ h := h j le_rfl

/-- **Feed-forward on the next level.** The gates of the next level are those of the Steane
simulation of the slice, and the controller decodes with the decoder of the slice. -/
noncomputable def next (w : ℕ) (X : Flags T rJ) : Flags (T.next w) rJ where
  had κ := ((X.slice κ).next w).C.had
  ph κ := ((X.slice κ).next w).C.ph
  ro κ r := X.ro κ ((X.slice κ).decN w r)
  cor κ r := (X.slice κ).corN w r + X.cor κ ((X.slice κ).decN w r)
  rk s := Sum.elim (fun s => X.rk (owner T.C.fixC.prog s)) (fun _ => X.top)
    (padBase (n := T.core.gap w) s)
  top := X.top
  le_top s := by
    have h : ∀ x : (sft T.C.fixC).L ⊕ (I × Fin 12),
        Sum.elim (fun s => X.rk (owner T.C.fixC.prog s)) (fun _ => X.top) x ≤ X.top := by
      rintro (s | s)
      · exact X.le_top _
      · exact le_rfl
    exact h _
  pf κ := ((X.slice κ).next w).pf
  plain κ i := ((X.slice κ).next w).regs.plain i
  sorted := by
    refine pairwise_padP (n := T.core.gap w)
      (Sum.elim (fun s => X.rk (owner T.C.fixC.prog s)) fun _ => X.top) ?_
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 (pairwise_ftProg X.rk
      (pairwise_fixP X.rk ∅ X.sorted)), List.pairwise_map.2 (List.pairwise_of_forall
        fun _ _ => le_rfl), fun x hx y hy => ?_⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hy
    exact X.le_top _
  flags κ κ' s h := by
    rcases s with (s | s) | s
    · have h1 := X.flags κ κ' (owner T.C.fixC.prog s) h
      exact ⟨ftHad_congr _ _ s h1.1, ftHad_congr _ _ s h1.2⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  causal κ κ' r r' j hκ hr := by
    refine X.causal κ κ' _ _ j hκ fun t ht => ?_
    refine decRecS_causal T.C.fixC.nodup X.rk (pairwise_fixP X.rk ∅ X.sorted) _ _ t
      (fun l hl => X.flags κ κ' l fun i hi => hκ i ?_) fun s hs => hr (.inl (.inl s)) ?_
    · exact lt_of_lt_of_le hi (hl.trans ht)
    · exact le_trans hs ht

theorem slice_next (w : ℕ) (X : Flags T rJ) (κ : J → Bool) :
    (X.next w).slice κ = (X.slice κ).next w := rfl

/-- **Feed-forward on all levels of the tower.** -/
noncomputable def tower (w : ℕ) (X : Flags T rJ) : ∀ k, Flags (T.tower w k) rJ
  | 0 => X
  | k + 1 => (X.tower w k).next w

/-! ### The output on one logical record -/

omit [DecidableEq I] in
theorem sgnI_zero_left (a a' : I → Bool) : sgnI (0 : (I → Bool) × (I → Bool)) a a' = false := by
  simp only [sgnI, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, add_zero]
  rfl

/-- Sums over the records of a level, through the decoded records. -/
theorem _root_.STower.sum_records {R R₁ : Type} [Fintype R] [Fintype R₁] [DecidableEq R₁]
    (dec : R → R₁) (c : R → Bool) {O : R → ℂ} {O₁ : R₁ → ℂ} {u : ℂ}
    (h : ∀ r₁, ∑ r, (if dec r = r₁ then F2.sign ℂ (F2.ofBool (c r)) else 0) * O r =
      u * O₁ r₁) (g : R₁ → ℂ) :
    ∑ r, g (dec r) * (F2.sign ℂ (F2.ofBool (c r)) * O r) = u * ∑ r₁, g r₁ * O₁ r₁ := by
  rw [mul_sum]
  simp only [mul_left_comm u, ← h, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp [ite_mul, mul_ite]

/-- The locations that fail do not depend on the gates. -/
theorem slice_bad (w : ℕ) (X : Flags T rJ) (κ : J → Bool) (Φ : Finset (T.next w).C.L) :
    (X.slice κ).bad w Φ = T.bad w Φ := rfl

/-- The locations next to an output do not depend on the gates. -/
theorem slice_near (w : ℕ) (X : Flags T rJ) (κ : J → Bool) (i : I) :
    (X.slice κ).near w i = T.near w i := rfl

/-- One level on the logical record `κ`: `OutCircuit.step`, where the sets `bad` and `near` are
those of `T` and do not depend on `κ`. -/
theorem slice_step (w : ℕ) (X : Flags T rJ) (κ : J → Bool) {Φ : Finset (T.next w).C.L}
    {F : (T.next w).C.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ (G : T.C.L → Fault) (e : (I → Bool) × (I → Bool)), (∀ l, l ∉ T.bad w Φ → G l = 0) ∧
      (∀ i, Disjoint (T.near w i) Φ → e.1 i = false ∧ e.2 i = false) ∧
      ∀ (a a' : I → Bool) (s : (X.slice κ).C.L → Bool),
        ∑ r : ((X.slice κ).next w).C.L → Bool, (if (X.slice κ).decN w r = s then
          F2.sign ℂ (F2.ofBool (sgnI ((X.slice κ).corN w r) a a')) else 0) *
            ((X.slice κ).next w).C.outVal F (opI ((X.slice κ).next w).o a a') r =
        F2.sign ℂ (F2.ofBool (sgnI e a a')) * (X.slice κ).C.outVal G (opI (X.slice κ).o a a') s :=
          by
  obtain ⟨G, e, h1, h2, h3⟩ := (X.slice κ).step w (Φ := Φ) (F := F) hF
  refine ⟨G, e, ?_, ?_, h3⟩
  · rw [← X.slice_bad w κ Φ]
    exact h1
  · intro i hi
    rw [← X.slice_near w κ i] at hi
    exact h2 i hi

/-- **The outputs of the tower on the logical record `κ`.** The gates are those chosen on `κ`, so
this is a circuit without feed-forward, and `OutCircuit.step` applies at every level. The faults `G`
and the error `e` depend on `κ`, but the sets `common` and `wit` do not. -/
theorem slice_out [Fintype J] (w : ℕ) (X : Flags T rJ) (κ : J → Bool) (k : ℕ) :
    ∀ {Φ : Finset (T.tower w k).C.L} {F : (T.tower w k).C.L → Fault}, (∀ s, s ∉ Φ → F s = 0) →
    ∃ (G : T.C.L → Fault) (e : (I → Bool) × (I → Bool)),
      ((∀ M ∈ T.common w k, ¬ M ⊆ Φ) → G = 0) ∧
      (∀ i, (∀ M ∈ T.wit w i k, ¬ M ⊆ Φ) → e.1 i = false ∧ e.2 i = false) ∧
      ∀ a a' : I → Bool,
        ∑ r, (if (X.tower w k).ro κ r = κ then F2.sign ℂ (F2.ofBool (sgnI ((X.tower w k).cor κ r) a
          a')) else 0) *
            ((X.tower w k).slice κ).C.outVal F (opI (T.tower w k).o a a') r =
        F2.sign ℂ (F2.ofBool (sgnI e a a')) *
          ∑ s, (if X.ro κ s = κ then F2.sign ℂ (F2.ofBool (sgnI (X.cor κ s) a a')) else 0) *
            (X.slice κ).C.outVal G (opI T.o a a') s := by
  induction k with
  | zero =>
    intro Φ F hF
    refine ⟨F, 0, fun h => funext fun l => hF l fun hl => h {l}
      (mem_image_of_mem _ (mem_univ l)) (singleton_subset_iff.2 hl), fun _ _ => ⟨rfl, rfl⟩,
      fun a a' => ?_⟩
    rw [sgnI_zero_left]
    exact (one_mul _).symm
  | succ k ih =>
    intro Φ F hF
    obtain ⟨G₁, e₁, h1, h2, h3⟩ := (X.tower w k).slice_step w κ (Φ := Φ) (F := F) hF
    obtain ⟨G, e, h4, h5, h6⟩ := ih (Φ := (T.tower w k).bad w Φ) (F := G₁) h1
    refine ⟨G, e₁ + e, fun h => h4 fun M hM hs => ?_, fun i hi => ?_, fun a a' => ?_⟩
    · obtain ⟨N, hN, hs⟩ := (T.tower w k).exists_graft w hs
      exact h N (mem_biUnion.2 ⟨M, hM, hN⟩) hs
    · obtain ⟨x1, x2⟩ := h2 i (disjoint_left.2 fun l hl hs => hi {l}
        (mem_union_left _ (mem_image_of_mem _ hl)) (singleton_subset_iff.2 hs))
      obtain ⟨y1, y2⟩ := h5 i fun M hM hs => by
        obtain ⟨N, hN, hs⟩ := (T.tower w k).exists_graft w hs
        exact hi N (mem_union_right _ (mem_biUnion.2 ⟨M, hM, hN⟩)) hs
      exact ⟨(congrArg₂ (· + ·) x1 y1).trans rfl, (congrArg₂ (· + ·) x2 y2).trans rfl⟩
    · let g : ((T.tower w k).C.L → Bool) → ℂ := fun r₁ =>
        if (X.tower w k).ro κ r₁ = κ then F2.sign ℂ (F2.ofBool (sgnI ((X.tower w k).cor κ r₁) a a'))
          else 0
      have h7 := sum_records (((X.tower w k).slice κ).decN w)
        (fun r => sgnI (((X.tower w k).slice κ).corN w r) a a') (h3 a a') g
      rw [sgnI_add, bf_add, F2.sign_add, mul_assoc, ← h6 a a']
      refine Eq.trans (sum_congr rfl fun r _ => ?_) h7
      rw [← mul_assoc]
      refine congrArg (· * _) ?_
      change (if (X.tower w k).ro κ (((X.tower w k).slice κ).decN w r) = κ then
        F2.sign ℂ (F2.ofBool (sgnI (((X.tower w k).slice κ).corN w r +
          (X.tower w k).cor κ (((X.tower w k).slice κ).decN w r)) a a')) else 0) = g _ * _
      simp only [g]
      split_ifs
      · rw [sgnI_add, bf_add, F2.sign_add, mul_comm]
      · rw [zero_mul]

/-! ### The output with the controller -/

omit [DecidableEq I] in
theorem sgnI_zero_right (e : (I → Bool) × (I → Bool)) : sgnI e 0 0 = false := by
  simp only [sgnI, dotProduct_zero, add_zero]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- Without a Pauli operator on the outputs, the output on a record is its probability. -/
theorem slice_outVal_zero (X : Flags T rJ) (κ : J → Bool) (F : T.C.L → Fault) (r : T.C.L → Bool) :
    (X.slice κ).C.outVal F (opI T.o 0 0) r = (X.slice κ).C.recDist F r :=
  by
  have h : opI (X.slice κ).o 0 0 = (0, 0, 0) := opI_zero (X.slice κ).inj
  exact (congrArg (fun v => (X.slice κ).C.outVal F v r) h).trans ((X.slice κ).C.outVal_one F r)

section Controller

variable [Finite J] (X : Flags T rJ)

/-- The logical record that the controller decodes, in the order of time. -/
noncomputable def dec (r : T.C.L → Bool) : J → Bool := X.causal.dec r

omit [Fintype I] [DecidableEq I] in
/-- The gates that the controller applies depend only on earlier outcomes. -/
theorem causal_dec : Causal T.C (fun r => X.had (X.dec r)) (fun r => X.ph (X.dec r)) X.rk where
  sorted := X.sorted
  flags _ _ s h := X.flags _ _ s fun j hj =>
    X.causal.dec_congr j fun t ht => h t (lt_of_le_of_lt ht hj)

/-- **The output of the circuit with the controller** on the record `r`, for the faults `F`,
corrected as the record says, and tested by the Pauli operator with the words `a`, `a'`. -/
noncomputable def physVal (F : T.C.L → Fault) (a a' : I → Bool) (r : T.C.L → Bool) : ℂ :=
  F2.sign ℂ (F2.ofBool (sgnI (X.cor (X.dec r) r) a a')) * (X.slice (X.dec r)).C.outVal F (opI T.o a
    a') r

omit [DecidableEq I] in
/-- **The outcomes of the circuit with the controller have total probability one.** -/
theorem sum_physVal (F : T.C.L → Fault) : ∑ r, X.physVal F 0 0 r = 1 := by
  have h := sum_adaptive_recDist T.C _ _ F X.rk X.causal_dec fun _ => ()
  have h1 : ∀ r, X.physVal F 0 0 r =
      ((reflag T.C (X.had (X.dec r)) (X.ph (X.dec r)) fun _ => ()).recDist F r : ℂ) := fun r => by
    rw [physVal, sgnI_zero_right]
    exact (one_mul _).trans (X.slice_outVal_zero _ F r)
  rw [sum_congr rfl fun r _ => h1 r, ← Complex.ofReal_sum, h, Complex.ofReal_one]

omit [DecidableEq I] in
/-- The sum over the records, sorted by the logical record that the controller decodes. -/
theorem sum_physVal_eq [Fintype J] [DecidableEq J] (F : T.C.L → Fault) (a a' : I → Bool) :
    ∑ r, X.physVal F a a' r = ∑ κ, ∑ r,
      (if X.ro κ r = κ then F2.sign ℂ (F2.ofBool (sgnI (X.cor κ r) a a')) else 0) *
        (X.slice κ).C.outVal F (opI T.o a a') r := by
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp only [X.causal.eq_iff, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

end Controller

/-- **The output state of the tower with feed-forward.** For every fault path `F` in `Φ` on the
level `k` of the tower, there are for every logical record `κ` faults `G κ` of the circuit and a
Pauli error `e κ` of the outputs such that the output of the tower, corrected as its record says, is
the mixture over `κ` of the outputs of the circuit on the record `κ`, with the faults `G κ` and the
error `e κ`. The weights of `κ` sum to one. The faults `G κ` are zero unless `Φ` contains a set of
`common`, and the error of the output `i` is zero unless `Φ` contains a set of `wit i`: the places
that can have an error do not depend on `κ`. -/
theorem tower_out [Fintype J] [DecidableEq J] (w : ℕ) (X : Flags T rJ) (k : ℕ)
    {Φ : Finset (T.tower w k).C.L} {F : (T.tower w k).C.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ (G : (J → Bool) → T.C.L → Fault) (e : (J → Bool) → (I → Bool) × (I → Bool)),
      ((∀ M ∈ T.common w k, ¬ M ⊆ Φ) → G = 0) ∧
      (∀ i, (∀ M ∈ T.wit w i k, ¬ M ⊆ Φ) → ∀ κ, (e κ).1 i = false ∧ (e κ).2 i = false) ∧
      (∑ κ, ∑ s, (if X.ro κ s = κ then ((X.slice κ).C.recDist (G κ) s) else 0) = 1) ∧
      ∀ a a' : I → Bool, ∑ r, (X.tower w k).physVal F a a' r =
        ∑ κ, F2.sign ℂ (F2.ofBool (sgnI (e κ) a a')) *
          ∑ s, (if X.ro κ s = κ then F2.sign ℂ (F2.ofBool (sgnI (X.cor κ s) a a')) else 0) *
            (X.slice κ).C.outVal (G κ) (opI T.o a a') s := by
  choose G e h1 h2 h3 using fun κ => X.slice_out w κ k hF
  have h4 : ∀ a a' : I → Bool, ∑ r, (X.tower w k).physVal F a a' r = _ := fun a a' =>
    ((X.tower w k).sum_physVal_eq F a a').trans (sum_congr rfl fun κ _ => h3 κ a a')
  refine ⟨G, e, fun h => funext fun κ => h1 κ h, fun i hi κ => h2 κ i hi, ?_, h4⟩
  have h5 := ((X.tower w k).sum_physVal F).symm.trans (h4 0 0)
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_one, h5]
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun κ _ => ?_
  rw [sgnI_zero_right, Complex.ofReal_sum]
  refine Eq.trans (sum_congr rfl fun s _ => ?_) (one_mul _).symm
  rw [slice_outVal_zero, sgnI_zero_right]
  split_ifs
  · exact (one_mul _).symm
  · exact (zero_mul _).symm

/-- **The output is exact unless the faults are malignant.** If the fault path contains no set of
`common` and no set of `wit i` for any output `i`, the corrected output state of the tower with its
controller is that of the circuit with its controller, without faults. -/
theorem tower_out_exact [Finite J] (w : ℕ) (X : Flags T rJ) (k : ℕ)
    {Φ : Finset (T.tower w k).C.L} {F : (T.tower w k).C.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0)
    (hc : ∀ M ∈ T.common w k, ¬ M ⊆ Φ) (hw : ∀ i, ∀ M ∈ T.wit w i k, ¬ M ⊆ Φ)
    (a a' : I → Bool) :
    ∑ r, (X.tower w k).physVal F a a' r = ∑ s, X.physVal 0 a a' s := by
  classical
  have := Fintype.ofFinite J
  obtain ⟨G, e, h1, h2, -, h3⟩ := X.tower_out w k hF
  rw [h3, X.sum_physVal_eq 0 a a', h1 hc]
  refine sum_congr rfl fun κ _ => ?_
  have h4 : e κ = 0 := Prod.ext (funext fun i => (h2 i (hw i) κ).1)
    (funext fun i => (h2 i (hw i) κ).2)
  rw [h4, sgnI_zero_left]
  exact one_mul _

end Flags

end OutCircuit

end STower

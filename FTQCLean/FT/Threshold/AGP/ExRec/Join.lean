/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.ExRec.Layout
import FTQCLean.FT.Threshold.AGP.ExRec.LeadingEC

/-!
# The blocks of an exRec are distinct, and its leading EC gadgets run apart

Two facts used to read the run of an exRec of `FT(C)` (`AGP.Compile.ft`) as the run of its
certificate (`AGP.Compile.exSpec`):

* **The blocks of an exRec are distinct** (`AGP.Compile.injOn_exBlk`): the data blocks of the
  location and the ancilla blocks of its EC gadgets are distinct blocks of `FT(C)` when the links of
  the EC gadgets are, so the placement `at7 (exBlk d ec)` of the qubits of the exRec is injective
  on the qubits of its blocks (`AGP.Compile.injOn_at7`).
* **EC gadgets on disjoint qubits run apart** (`CSSTower.run_flatMap_apart`): in the run of parts
  of a program on pairwise disjoint sets of qubits, each set of qubits and the records of its part
  evolve as in the run of that part alone. In `FT(C)` the leading EC gadgets of an exRec run inside
  the parts replacing the producers of its input links, at different times; on the qubits of
  each of them the state at the consumer is the run of that EC gadget alone
  (`AGP.Compile.run_prefixProg_ecQubits`), and this lemma joins them into one run.

## Main statements

* `AGP.Compile.injOn_at7`, `AGP.Compile.injOn_exBlk`: the placement of an exRec is injective.
* `CSSTower.run_flatMap_apart`: parts of a program on disjoint qubits run apart.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5, §8.1;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Theorem 14.1.
-/

namespace CSSTower

variable {Q L ι : Type} [DecidableEq Q] [DecidableEq L]

/-- **Parts of a program on disjoint qubits run apart**: if the parts `A i` (`i ∈ is`, without
repetition) act inside pairwise disjoint sets `S i` of qubits and have distinct labels, then in the
run of all of them in turn, the qubits of `S i` and the records of `A i` evolve as in the run of
`A i` alone, from states that agree on them. -/
theorem run_flatMap_apart (S : ι → Q → Bool) (A : ι → List (L × Op Q)) {is : List ι}
    (his : is.Nodup) (hnd : ((is.flatMap A).map Prod.fst).Nodup)
    (hin : ∀ i ∈ is, ∀ x ∈ A i, ∀ q ∈ x.2.supp, S i q = true)
    (hdis : ∀ i ∈ is, ∀ i' ∈ is, i ≠ i' → ∀ q, S i q = true → S i' q = false)
    (β : L → Bool) (G : L → PF) (ω : L → Bool) {i : ι} (hi : i ∈ is) {s s' : PSt Q L}
    (hv : ∀ q, S i q = true → s.v q = s'.v q) (hr : ∀ x ∈ A i, s.r x.1 = s'.r x.1) :
    (∀ q, S i q = true → (run β (is.flatMap A) G ω s).v q = (run β (A i) G ω s').v q) ∧
      ∀ x ∈ A i, (run β (is.flatMap A) G ω s).r x.1 = (run β (A i) G ω s').r x.1 := by
  classical
  have hmem : ∀ x ∈ is.flatMap A, ∃ i' ∈ is, x ∈ A i' := fun x hx => by
    simpa using hx
  have hfilt : (is.flatMap A).filter (·.2.inside (S i)) = A i := by
    rw [List.filter_flatMap]
    rw [AGP.Compile.flatMap_eq_of_unique (fun i' => (A i').filter (·.2.inside (S i))) his hi
      fun i' hi' hne =>
        filter_inside_eq_nil _ fun x hx q hq => hdis i' hi' i hi hne q (hin i' hi' x hx q hq)]
    exact filter_inside_eq_self _ (hin i hi)
  have hins : ∀ x ∈ is.flatMap A, x.2.inside (S i) = true → x ∈ A i := fun x hx h => by
    rw [← hfilt]
    exact List.mem_filter.mpr ⟨hx, h⟩
  have h := run_filter_inside (S i) β G ω (is.flatMap A) hnd (fun x hx hout q hq => by
      obtain ⟨i', hi', hx'⟩ := hmem x hx
      by_cases hii : i' = i
      · subst hii
        rw [Op.inside, List.all_eq_false] at hout
        obtain ⟨a, ha, hSa⟩ := hout
        exact absurd (hin i' hi' x hx' a ha) (by simpa using hSa)
      · exact hdis i' hi' i hi hii q (hin i' hi' x hx' q hq)) (s := s) (s' := s') hv
    fun x hx h => hr x (hins x hx h)
  rw [hfilt] at h
  refine ⟨h.1, fun x hx => h.2 x ?_ ?_⟩
  · exact List.mem_flatMap.mpr ⟨i, hi, hx⟩
  · exact List.all_eq_true.mpr fun q hq => hin i hi x hx q hq

end CSSTower

namespace AGP

namespace Compile

/-- **The placement of the qubits of an exRec is injective** on the qubits of a set of blocks on
which the blocks are distinct. -/
theorem injOn_at7 {X : Type} {B : ℕ → X} {A : Set ℕ} (h : Set.InjOn B A) :
    Set.InjOn (at7 B) {n | n / 7 ∈ A} := by
  intro n hn m hm hnm
  simp only [at7, Prod.mk.injEq] at hnm
  have h1 : n / 7 = m / 7 := h hn hm hnm.1
  have h2 : n % 7 = m % 7 := by
    have := congrArg Fin.val hnm.2
    simpa [Fin.ofNat] using this
  omega

variable {Q L Lk : Type}

/-- The ancilla blocks of the EC gadget of a link are its own blocks. -/
theorem ecBlk_eq_eb (q : Q) (k : Lk) {c : ℕ} (hc1 : 2 ≤ c) (hc2 : c < 6) :
    ecBlk (L := L) q k c = CSSTower.eb k (decide (4 ≤ c)) (if c % 2 = 0 then 0 else 1) := by
  obtain rfl | rfl | rfl | rfl : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
  all_goals rfl

/-- **The blocks of an exRec are distinct**: the data blocks `D ⊆ {0, 1}` along `d`, distinct and
not ancilla blocks of an EC gadget, and the ancilla blocks of the EC gadgets of indices `e < m`
along the blocks of distinct links `ks e`. -/
theorem injOn_exBlk {d : ℕ → CSSTower.BN Q L Lk} {qs : ℕ → Q} {ks : ℕ → Lk} {D : Set ℕ}
    {m : ℕ} (hD : ∀ c ∈ D, c < 2) (hd : Set.InjOn d D)
    (hde : ∀ c ∈ D, ∀ k h i, d c ≠ CSSTower.eb k h i) (hks : Set.InjOn ks {e | e < m}) :
    Set.InjOn (exBlk d fun e => ecBlk (qs e) (ks e)) (D ∪ {c | 2 ≤ c ∧ (c - 2) / 4 < m}) := by
  have hanc : ∀ c, 2 ≤ c → (c - 2) / 4 < m →
      exBlk d (fun e => ecBlk (qs e) (ks e)) c = CSSTower.eb (ks ((c - 2) / 4))
        (decide (4 ≤ (c - 2) % 4 + 2)) (if ((c - 2) % 4 + 2) % 2 = 0 then 0 else 1) :=
    fun c hc _ => by
      have h2 : ¬ c < 2 := by omega
      simp only [exBlk, h2, ↓reduceIte]
      exact ecBlk_eq_eb _ _ (by omega) (by omega)
  have hdat : ∀ c ∈ D, exBlk d (fun e => ecBlk (qs e) (ks e)) c = d c := fun c hc => by
    simp [exBlk, hD c hc]
  intro c hc c' hc' h
  rcases hc with hc | ⟨hc1, hc2⟩ <;> rcases hc' with hc' | ⟨hc1', hc2'⟩
  · rw [hdat c hc, hdat c' hc'] at h
    exact hd hc hc' h
  · rw [hdat c hc, hanc c' hc1' hc2'] at h
    exact absurd h (hde c hc _ _ _)
  · rw [hdat c' hc', hanc c hc1 hc2] at h
    exact absurd h.symm (hde c' hc' _ _ _)
  · rw [hanc c hc1 hc2, hanc c' hc1' hc2'] at h
    simp only [CSSTower.eb, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have he : (c - 2) / 4 = (c' - 2) / 4 := hks hc2 hc2' h1
    have hr2 : decide (4 ≤ (c - 2) % 4 + 2) = decide (4 ≤ (c' - 2) % 4 + 2) := h2
    have hr : (c - 2) % 4 = (c' - 2) % 4 := by
      simp only [decide_eq_decide] at hr2
      split_ifs at h3 with ha hb hb <;> omega
    omega

end Compile

end AGP

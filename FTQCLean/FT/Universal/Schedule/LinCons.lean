/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.CompiledDistilled
import FTQCLean.FT.Universal.Schedule.LinProg

/-!
# A parallel schedule of the consumer of a Clifford + `T` word

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (locations
in time steps, a wait location on every idle qubit) and Theorem 10.4 (the size
`O(T polylog (T / ε))` for an ideal circuit of `T` locations, wait locations included).

A word `g : Fin k → RGate ι` comes with steps `σ : Fin k → ℕ`; `WSched g σ` says that gates
sharing a step, or listed against the order of their steps, act on disjoint qubits. The ideal
circuit in time steps has, besides its `k` gates and the preparation and measurement of its
`m` qubits, the wait locations of every qubit between its first and its last gate, at most the
span `wspan g σ q`. The consumer `CDist.ccirc g` realizes the gate `i` by three locations; here
they run at the steps `B + 1 + 3 σ i`, `+ 1`, `+ 2`, the preparation of a qubit or ancilla and
the input wait of a magic state one step before, and the final measurement of a qubit one step
after its last gate. The schedule is valid, the magic state of the gate `i` is touched only in
the three steps from `B + 3 σ i`, and the spans of the consumer are three times those of the
word plus a constant per qubit and per gate.

## Main definitions

* `FProg.gateQs`, `FProg.WSched`: the qubits of a gate, a word in time steps.
* `FProg.gatesOn`, `FProg.wspan`, `FProg.wfirst`, `FProg.wlast`: the gates on a qubit and the
  steps from its first to its last gate.
* `FProg.consTime`: the steps of the consumer.

## Main statements

* `FProg.opSched_consTime`: the schedule of the consumer is valid.
* `FProg.consTime_tQ`: the window of a magic state.
* `FProg.sum_opSpan_consTime_le`: the spans of the consumer.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open CSSTower MTower MInj MagicRealize CDist

variable {ι : Type}

/-- **The qubits of a gate of a word.** -/
def gateQs : RGate ι → List ι
  | .had j => [j]
  | .t j => [j]
  | .tdg j => [j]
  | .cx c u _ => [c, u]

variable {k : ℕ}

/-- **A word in time steps** (Definition 10.1): the gate `i` at the step `σ i`; two gates whose
steps are not in the order of the word act on disjoint qubits. -/
def WSched (g : Fin k → RGate ι) (σ : Fin k → ℕ) : Prop :=
  ∀ i j, i < j → σ j ≤ σ i → (gateQs (g i)).Disjoint (gateQs (g j))

variable [DecidableEq ι]

/-- **The gates acting on the qubit `q`.** -/
def gatesOn (g : Fin k → RGate ι) (q : ι) : Finset (Fin k) :=
  univ.filter fun i => q ∈ gateQs (g i)

/-- **The span of the qubit `q` in a word in time steps**: the number of steps from its first
to its last gate; `0` with at most one gate on `q`. The wait locations of `q` in the ideal
circuit are at most this number. -/
def wspan (g : Fin k → RGate ι) (σ : Fin k → ℕ) (q : ι) : ℕ :=
  (gatesOn g q ×ˢ gatesOn g q).sup fun p => σ p.2 - σ p.1

/-- **The step of the first gate on `q`**; `0` without a gate on `q`. -/
def wfirst (g : Fin k → RGate ι) (σ : Fin k → ℕ) (q : ι) : ℕ :=
  if h : (gatesOn g q).Nonempty then (gatesOn g q).inf' h σ else 0

/-- **The step of the last gate on `q`**; `0` without a gate on `q`. -/
def wlast (g : Fin k → RGate ι) (σ : Fin k → ℕ) (q : ι) : ℕ :=
  (gatesOn g q).sup σ

variable [Fintype ι]

/-- **The steps of the consumer of a word in time steps**, from the step `B`: the gate `i` at
`B + 1 + 3 σ i`, `+ 1`, `+ 2`; the input wait of its magic state and the preparation of its
ancilla at `B + 3 σ i`; the preparation of a qubit of the register at `B + 3 wfirst`, its final
measurement at `B + 3 wlast + 4`. -/
def consTime (g : Fin k → RGate ι) (σ : Fin k → ℕ) (B : ℕ) :
    TIdx g ⊕ ((ι ⊕ CIdx g) ⊕ (Fin k × Fin 3 ⊕ ι)) → ℕ
  | .inl i => B + 3 * σ i.val
  | .inr (.inl (.inl j)) => B + 3 * wfirst g σ j
  | .inr (.inl (.inr c)) => B + 3 * σ c.val
  | .inr (.inr (.inl (i, jj))) => B + 1 + 3 * σ i + jj.val
  | .inr (.inr (.inr j)) => B + 3 * wlast g σ j + 4

/-! ### The gates on a qubit -/

omit [Fintype ι] in
/-- The gate `i` acts on `q` exactly when `q` is one of its qubits. -/
theorem mem_gatesOn {g : Fin k → RGate ι} {q : ι} {i : Fin k} :
    i ∈ gatesOn g q ↔ q ∈ gateQs (g i) := by
  simp [gatesOn]

omit [Fintype ι] in
/-- The first gate on `q` is not after any gate on `q`. -/
theorem wfirst_le {g : Fin k → RGate ι} (σ : Fin k → ℕ) {q : ι} {i : Fin k}
    (h : i ∈ gatesOn g q) : wfirst g σ q ≤ σ i := by
  simp only [wfirst, show (gatesOn g q).Nonempty from ⟨i, h⟩, ↓reduceDIte]
  exact Finset.inf'_le _ h

omit [Fintype ι] in
/-- The last gate on `q` is not before any gate on `q`. -/
theorem le_wlast {g : Fin k → RGate ι} (σ : Fin k → ℕ) {q : ι} {i : Fin k}
    (h : i ∈ gatesOn g q) : σ i ≤ wlast g σ q :=
  Finset.le_sup (f := σ) h

omit [Fintype ι] in
/-- The first gate on `q` is not after its last gate. -/
theorem wfirst_le_wlast (g : Fin k → RGate ι) (σ : Fin k → ℕ) (q : ι) :
    wfirst g σ q ≤ wlast g σ q := by
  by_cases h : (gatesOn g q).Nonempty
  · obtain ⟨i, hi⟩ := h
    exact (wfirst_le σ hi).trans (le_wlast σ hi)
  · simp only [wfirst, h, ↓reduceDIte]
    exact Nat.zero_le _

omit [Fintype ι] in
/-- The steps from the first to the last gate on `q` are at most its span. -/
theorem wlast_sub_wfirst_le (g : Fin k → RGate ι) (σ : Fin k → ℕ) (q : ι) :
    wlast g σ q - wfirst g σ q ≤ wspan g σ q := by
  by_cases h : (gatesOn g q).Nonempty
  · obtain ⟨i₁, hi₁, e₁⟩ := Finset.exists_mem_eq_sup _ h σ
    obtain ⟨i₀, hi₀, e₀⟩ := Finset.exists_mem_eq_inf' h σ
    simp only [wlast, e₁, wfirst, h, ↓reduceDIte, e₀]
    exact Finset.le_sup (f := fun p : Fin k × Fin k => σ p.2 - σ p.1)
      (s := gatesOn g q ×ˢ gatesOn g q) (b := (i₀, i₁)) (Finset.mem_product.mpr ⟨hi₀, hi₁⟩)
  · simp only [wfirst, wlast, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sup_empty]
    exact Nat.zero_le _

/-! ### The locations of the consumer -/

omit [DecidableEq ι] [Fintype ι] in
/-- **The qubits of a location of a gadget** are qubits of the gate and its ancilla. -/
theorem mem_supp_ops {α : Type} (G : RGate ι) (a : α) (jj : Fin 3) {q : ι ⊕ α}
    (h : q ∈ (G.ops a jj).supp) : (∃ j ∈ gateQs G, q = .inl j) ∨ q = .inr a := by
  cases G <;> fin_cases jj <;> simp_all [RGate.ops, Op.supp, gateQs]

omit [DecidableEq ι] [Fintype ι] in
/-- **The last location of an injection** does not act on its ancilla. -/
theorem val_le_one_of_inr_mem {α : Type} {G : RGate ι} (hG : G.isT = true) (a b : α)
    (jj : Fin 3) (h : (.inr b : ι ⊕ α) ∈ (G.ops a jj).supp) : jj.val ≤ 1 := by
  cases G <;> fin_cases jj <;> simp_all [RGate.ops, Op.supp, RGate.isT]

omit [DecidableEq ι] [Fintype ι] in
/-- **Locations of the gadgets of two gates** on disjoint qubits, with distinct ancillas, act
on disjoint qubits. -/
theorem disjoint_ops {α : Type} {G G' : RGate ι} {a a' : α} (ha : a ≠ a')
    (h : (gateQs G).Disjoint (gateQs G')) (jj jj' : Fin 3) :
    (G.ops a jj).supp.Disjoint (G'.ops a' jj').supp := by
  intro q h1 h2
  rcases mem_supp_ops G a jj h1 with ⟨j, hj, rfl⟩ | rfl <;>
    rcases mem_supp_ops G' a' jj' h2 with ⟨j', hj', e⟩ | e
  · exact h hj (Sum.inl_injective e ▸ hj')
  · exact Sum.inl_ne_inr e
  · exact Sum.inr_ne_inl e
  · exact ha (Sum.inr_injective e)

omit [DecidableEq ι] [Fintype ι] in
/-- The pairs of a gate and a location of its gadget, listed in the lexicographic order. -/
theorem pairwise_finRange_product (k : ℕ) :
    (List.finRange k ×ˢ List.finRange 3).Pairwise
      fun p p' => p.1 < p'.1 ∨ (p.1 = p'.1 ∧ p.2 < p'.2) := by
  rw [show (List.finRange k ×ˢ List.finRange 3) = (List.finRange k).flatMap
    (fun a => (List.finRange 3).map (Prod.mk a)) from rfl, List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange 3).imp fun h => Or.inr ⟨rfl, h⟩
  · refine (List.pairwise_lt_finRange k).imp fun h => ?_
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨j, _, rfl⟩ := hx
    obtain ⟨j', _, rfl⟩ := hy
    exact Or.inl h

omit [DecidableEq ι] [Fintype ι] in
/-- **The ancilla of a location of a gadget** is the ancilla of its gate. -/
theorem inr_mem_ops {α : Type} {G : RGate ι} {a b : α} {jj : Fin 3}
    (h : (.inr b : ι ⊕ α) ∈ (G.ops a jj).supp) : b = a := by
  rcases mem_supp_ops G a jj h with ⟨j, -, e⟩ | e
  · exact absurd e Sum.inr_ne_inl
  · exact Sum.inr_injective e

omit [DecidableEq ι] [Fintype ι] in
/-- **The register qubits of a location of a gadget** are qubits of its gate. -/
theorem inl_mem_ops {α : Type} {G : RGate ι} {a : α} {j : ι} {jj : Fin 3}
    (h : (.inl j : ι ⊕ α) ∈ (G.ops a jj).supp) : j ∈ gateQs G := by
  rcases mem_supp_ops G a jj h with ⟨j', hj', e⟩ | e
  · exact Sum.inl_injective e ▸ hj'
  · exact absurd e Sum.inl_ne_inr

omit [DecidableEq ι] [Fintype ι] in
/-- The prepared qubits are distinct. -/
theorem pQ_injective (g : Fin k → RGate ι) : Function.Injective (pQ g) := by
  rintro (j | c) (j' | c') h
  · exact congrArg Sum.inl (Sum.inl_injective h)
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective h))

/-- **The program of the consumer**, written out: the input waits, the preparations, the
gadgets in the order of the gates and the final measurements. -/
noncomputable def consProg (g : Fin k → RGate ι) :
    List ((TIdx g ⊕ ((ι ⊕ CIdx g) ⊕ (Fin k × Fin 3 ⊕ ι))) × Op (ι ⊕ Fin k)) :=
  (univ : Finset (TIdx g)).toList.map (fun r => (.inl r, .wait (tQ g r))) ++
    ((univ : Finset (ι ⊕ CIdx g)).toList.map (fun p => (.inr (.inl p), .prep (pQ g p))) ++
      ((List.finRange k ×ˢ List.finRange 3).map
          (fun p => (.inr (.inr (.inl p)), (g p.1).ops p.1 p.2)) ++
        (univ : Finset ι).toList.map (fun q => (.inr (.inr (.inr q)), .meas (.inl q)))))

/-- **The program of the consumer**, written out. -/
theorem prog_ccirc (g : Fin k → RGate ι) : (ccirc g).C.prog = consProg g := by
  simp [ccirc, pcirc, withWaits, withPre, waitPre, prepPre, circ, progG, progM, consProg,
    Function.comp_def]

omit [DecidableEq ι] in
/-- **The locations of the consumer**: an input wait, a preparation, a location of a gadget or a
final measurement. -/
theorem mem_consProg {g : Fin k → RGate ι}
    {x : (TIdx g ⊕ ((ι ⊕ CIdx g) ⊕ (Fin k × Fin 3 ⊕ ι))) × Op (ι ⊕ Fin k)}
    (hx : x ∈ consProg g) :
    (∃ r, x = (.inl r, .wait (tQ g r))) ∨ (∃ p, x = (.inr (.inl p), .prep (pQ g p))) ∨
      (∃ i jj, x = (.inr (.inr (.inl (i, jj))), (g i).ops i jj)) ∨
        ∃ q, x = (.inr (.inr (.inr q)), .meas (.inl q)) := by
  simp only [consProg, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and, List.mem_product, List.mem_finRange, and_true, Prod.exists] at hx
  rcases hx with ⟨r, rfl⟩ | ⟨p, rfl⟩ | ⟨i, jj, rfl⟩ | ⟨q, rfl⟩
  · exact Or.inl ⟨r, rfl⟩
  · exact Or.inr (Or.inl ⟨p, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, jj, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨q, rfl⟩))

omit [DecidableEq ι] [Fintype ι] in
/-- **A bound on the steps between any two locations on `q`** bounds the span of `q`. -/
theorem opSpan_le_of_pair {L Q : Type} [DecidableEq L] [DecidableEq Q] (θ : L → ℕ)
    {P : List (L × Op Q)} {q : Q} {c : ℕ}
    (h : ∀ x ∈ P, ∀ y ∈ P, q ∈ x.2.supp → q ∈ y.2.supp → θ y.1 - θ x.1 ≤ c) :
    opSpan θ P q ≤ c := by
  have hm : ∀ l ∈ labelsOn P q, ∃ x ∈ P, q ∈ x.2.supp ∧ x.1 = l := by
    intro l hl
    simp only [labelsOn, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hl
    obtain ⟨x, ⟨hx, hq⟩, rfl⟩ := hl
    exact ⟨x, hx, hq, rfl⟩
  refine Finset.sup_le fun p hp => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
  obtain ⟨x, hx, hqx, ex⟩ := hm _ h1
  obtain ⟨y, hy, hqy, ey⟩ := hm _ h2
  rw [← ex, ← ey]
  exact h x hx y hy hqx hqy

omit [DecidableEq ι] [Fintype ι] in
/-- **A window containing every step on `q` bounds the span of `q`.** -/
theorem opSpan_le_of_forall {L Q : Type} [DecidableEq L] [DecidableEq Q] (θ : L → ℕ)
    {P : List (L × Op Q)} {q : Q} {a b : ℕ}
    (h : ∀ x ∈ P, q ∈ x.2.supp → a ≤ θ x.1 ∧ θ x.1 ≤ b) : opSpan θ P q ≤ b - a :=
  opSpan_le_of_pair θ fun x hx y hy hqx hqy => by
    have := h x hx hqx
    have := h y hy hqy
    omega

/-! ### The schedule -/

/-- **The flags of the consumer read only the records of their own gate.** -/
theorem phIndep_ccirc {g : Fin k → RGate ι}
    {z l : TIdx g ⊕ ((ι ⊕ CIdx g) ⊕ (Fin k × Fin 3 ⊕ ι))}
    (h : ∀ i jj jj', z = .inr (.inr (.inl (i, jj))) → l ≠ .inr (.inr (.inl (i, jj')))) :
    PhIndep (ccirc g).ph z l := by
  intro κ κ' hκ
  rcases l with r | p | ⟨i, jj⟩ | q
  · rfl
  · rfl
  · change (jj == 2 && (g i).ff (κ (.inr (.inr (.inl (i, 1)))))) =
      (jj == 2 && (g i).ff (κ' (.inr (.inr (.inl (i, 1))))))
    exact congrArg (fun b => jj == 2 && (g i).ff b) (hκ _ fun e => h i 1 jj e.symm rfl)
  · rfl

/-- **Two locations of the consumer not of the same gate** satisfy the condition of a schedule
as soon as their qubits are disjoint when their steps are out of order. -/
theorem sched_pair {g : Fin k → RGate ι}
    {θ : TIdx g ⊕ ((ι ⊕ CIdx g) ⊕ (Fin k × Fin 3 ⊕ ι)) → ℕ}
    {x y : (TIdx g ⊕ ((ι ⊕ CIdx g) ⊕ (Fin k × Fin 3 ⊕ ι))) × Op (ι ⊕ Fin k)}
    (hl : ∀ i jj jj', x.1 = .inr (.inr (.inl (i, jj))) → y.1 ≠ .inr (.inr (.inl (i, jj'))))
    (hd : θ y.1 ≤ θ x.1 → x.2.supp.Disjoint y.2.supp) :
    θ y.1 ≤ θ x.1 → x.2.supp.Disjoint y.2.supp ∧ PhIndep (ccirc g).ph x.1 y.1 ∧
      PhIndep (ccirc g).ph y.1 x.1 :=
  fun h => ⟨hd h, phIndep_ccirc hl, phIndep_ccirc fun i jj jj' h1 h2 => hl i jj' jj h2 h1⟩

/-- **The schedule of the written-out program of the consumer is valid.** -/
theorem opSched_consProg {g : Fin k → RGate ι} {σ : Fin k → ℕ} (hσ : WSched g σ) (B : ℕ) :
    OpSched (L := TIdx g ⊕ ((ι ⊕ CIdx g) ⊕ (Fin k × Fin 3 ⊕ ι))) (ccirc g).ph
      (consTime g σ B) (consProg g) := by
  unfold OpSched consProg
  refine List.pairwise_append.mpr ⟨?_, List.pairwise_append.mpr ⟨?_,
    List.pairwise_append.mpr ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [List.pairwise_map]
    refine (Finset.nodup_toList _).imp fun {r r'} hne =>
      sched_pair (fun _ _ _ h => by simp at h) fun _ => ?_
    simpa [Op.supp] using fun h => hne (tQ_injective g h).symm
  · rw [List.pairwise_map]
    refine (Finset.nodup_toList _).imp fun {p p'} hne =>
      sched_pair (fun _ _ _ h => by simp at h) fun _ => ?_
    simpa [Op.supp] using fun h => hne (pQ_injective g h).symm
  · rw [List.pairwise_map]
    refine (pairwise_finRange_product k).imp fun {p p'} h => ?_
    obtain ⟨i, jj⟩ := p
    obtain ⟨i', jj'⟩ := p'
    rcases h with h | ⟨rfl, h⟩
    · refine sched_pair (fun a b c h1 h2 => ?_) fun hle => ?_
      · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h1 h2
        exact h.ne (h1.1.trans h2.1.symm)
      · simp only [consTime] at hle
        have := jj.isLt
        have := jj'.isLt
        exact disjoint_ops h.ne (hσ i i' h (by omega)) jj jj'
    · intro hle
      simp only [consTime] at hle
      simp only [Fin.lt_def] at h
      omega
  · rw [List.pairwise_map]
    refine (Finset.nodup_toList _).imp fun {q q'} hne =>
      sched_pair (fun _ _ _ h => by simp at h) fun _ => ?_
    simpa [Op.supp] using fun h => hne h.symm
  · intro x hx y hy
    obtain ⟨⟨i, jj⟩, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
    refine sched_pair (fun _ _ _ _ h => by simp at h) fun hle => ?_
    simp only [Op.supp, List.disjoint_singleton]
    intro hq
    have := le_wlast σ (mem_gatesOn.mpr (inl_mem_ops hq))
    have := jj.isLt
    simp only [consTime] at hle
    omega
  · intro x hx y hy
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨⟨i, jj⟩, -, rfl⟩ := List.mem_map.mp hy
      refine sched_pair (fun _ _ _ h => by simp at h) fun hle => ?_
      simp only [Op.supp, List.singleton_disjoint]
      intro hq
      rcases p with j | c
      · have := wfirst_le σ (mem_gatesOn.mpr (inl_mem_ops hq))
        simp only [consTime] at hle
        omega
      · have e := inr_mem_ops hq
        subst e
        simp only [consTime] at hle
        omega
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
      refine sched_pair (fun _ _ _ h => by simp at h) fun hle => ?_
      rcases p with j | c
      · simp only [Op.supp, pQ, Sum.elim_inl, List.disjoint_singleton, List.mem_singleton,
          Sum.inl.injEq]
        have := wfirst_le_wlast g σ q
        intro e
        subst e
        simp only [consTime] at hle
        omega
      · simp [Op.supp, pQ]
  · intro x hx y hy
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
      refine sched_pair (fun _ _ _ h => by simp at h) fun _ => ?_
      simpa [Op.supp] using fun h => pQ_notMem g p r h.symm
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨⟨i, jj⟩, -, rfl⟩ := List.mem_map.mp hy
      refine sched_pair (fun _ _ _ h => by simp at h) fun hle => ?_
      simp only [Op.supp, List.singleton_disjoint]
      intro hq
      have e := inr_mem_ops hq
      subst e
      simp only [consTime] at hle
      omega
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
      refine sched_pair (fun _ _ _ h => by simp at h) fun _ => ?_
      simp [Op.supp, tQ]

/-- **The schedule of the consumer is valid** for a word in time steps. -/
theorem opSched_consTime {g : Fin k → RGate ι} {σ : Fin k → ℕ} (hσ : WSched g σ) (B : ℕ) :
    OpSched (ccirc g).ph (consTime g σ B) (ccirc g).C.prog := by
  rw [prog_ccirc]
  exact opSched_consProg hσ B

/-- **The window of a magic state** in the written-out program of the consumer. -/
theorem consTime_tQ_of_mem {g : Fin k → RGate ι} {σ : Fin k → ℕ} {B : ℕ} (i : TIdx g)
    {x : (TIdx g ⊕ ((ι ⊕ CIdx g) ⊕ (Fin k × Fin 3 ⊕ ι))) × Op (ι ⊕ Fin k)}
    (hx : x ∈ consProg g) (hq : tQ g i ∈ x.2.supp) :
    B + 3 * σ i.val ≤ consTime g σ B x.1 ∧ consTime g σ B x.1 < B + 3 * σ i.val + 3 := by
  rcases mem_consProg hx with ⟨r, rfl⟩ | ⟨p, rfl⟩ | ⟨i', jj, rfl⟩ | ⟨q, rfl⟩
  · have e : tQ g i = tQ g r := by simpa [Op.supp] using hq
    cases tQ_injective g e
    simp only [consTime]
    omega
  · exact absurd (by simpa [Op.supp] using hq) (pQ_notMem g p i)
  · have hi : i.val = i' := inr_mem_ops hq
    subst hi
    have := val_le_one_of_inr_mem i.property i.val i.val jj hq
    simp only [consTime]
    omega
  · simp [Op.supp, tQ] at hq

/-- **The window of a magic state**: the locations on the magic qubit of the gate `i` are at
the steps `B + 3 σ i`, `+ 1`, `+ 2`. -/
theorem consTime_tQ {g : Fin k → RGate ι} {σ : Fin k → ℕ} {B : ℕ} (i : TIdx g)
    {x : (ccirc g).C.L × Op (ccirc g).C.Q} (hx : x ∈ (ccirc g).C.prog)
    (hq : tQ g i ∈ x.2.supp) :
    B + 3 * σ i.val ≤ consTime g σ B x.1 ∧ consTime g σ B x.1 < B + 3 * σ i.val + 3 := by
  rw [prog_ccirc] at hx
  exact consTime_tQ_of_mem i hx hq

/-- **The spans of the written-out program of the consumer.** -/
theorem sum_opSpan_consProg_le (g : Fin k → RGate ι) (σ : Fin k → ℕ) (B : ℕ) :
    ∑ q : ι ⊕ Fin k, opSpan (consTime g σ B) (consProg g) q ≤
      3 * ∑ j, wspan g σ j + 4 * Fintype.card ι + 3 * k := by
  have h1 : ∀ j : ι, opSpan (consTime g σ B) (consProg g) (.inl j) ≤ 3 * wspan g σ j + 4 := by
    intro j
    refine (opSpan_le_of_forall _ (a := B + 3 * wfirst g σ j) (b := B + 3 * wlast g σ j + 4)
      fun x hx hq => ?_).trans ?_
    · rcases mem_consProg hx with ⟨r, rfl⟩ | ⟨p | c, rfl⟩ | ⟨i, jj, rfl⟩ | ⟨q, rfl⟩
      · simp [Op.supp, tQ] at hq
      · have e : j = p := by simpa [Op.supp, pQ] using hq
        subst e
        have := wfirst_le_wlast g σ j
        simp only [consTime]
        omega
      · simp [Op.supp, pQ] at hq
      · have hi : i ∈ gatesOn g j := mem_gatesOn.mpr (inl_mem_ops hq)
        have := wfirst_le σ hi
        have := le_wlast σ hi
        have := jj.isLt
        simp only [consTime]
        omega
      · have e : j = q := by simpa [Op.supp] using hq
        subst e
        have := wfirst_le_wlast g σ j
        simp only [consTime]
        omega
    · have := wlast_sub_wfirst_le g σ j
      omega
  have h2 : ∀ i : Fin k, opSpan (consTime g σ B) (consProg g) (.inr i) ≤ 3 := by
    intro i
    refine (opSpan_le_of_forall _ (a := B + 3 * σ i) (b := B + 3 * σ i + 3)
      fun x hx hq => ?_).trans (by omega)
    rcases mem_consProg hx with ⟨r, rfl⟩ | ⟨p | c, rfl⟩ | ⟨i', jj, rfl⟩ | ⟨q, rfl⟩
    · have e : i = r.val := by simpa [Op.supp, tQ] using hq
      subst e
      simp only [consTime]
      omega
    · simp [Op.supp, pQ] at hq
    · have e : i = c.val := by simpa [Op.supp, pQ] using hq
      subst e
      simp only [consTime]
      omega
    · have e : i = i' := inr_mem_ops hq
      subst e
      have := jj.isLt
      simp only [consTime]
      omega
    · simp [Op.supp] at hq
  rw [Fintype.sum_sum_type]
  calc ∑ j, opSpan (consTime g σ B) (consProg g) (.inl j) +
        ∑ i, opSpan (consTime g σ B) (consProg g) (.inr i) ≤
        ∑ j : ι, (3 * wspan g σ j + 4) + ∑ i : Fin k, 3 :=
      add_le_add (sum_le_sum fun j _ => h1 j) (sum_le_sum fun i _ => h2 i)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      ring

/-- **The spans of the consumer**: three times the spans of the word, four per qubit and three
per gate. -/
theorem sum_opSpan_consTime_le (g : Fin k → RGate ι) (σ : Fin k → ℕ) (B : ℕ) :
    ∑ q, opSpan (consTime g σ B) (ccirc g).C.prog q ≤
      3 * ∑ j, wspan g σ j + 4 * Fintype.card ι + 3 * k := by
  rw [prog_ccirc]
  exact sum_opSpan_consProg_le g σ B

end FProg

end MemTower

end HilbertMB

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.Repetition.Instance
import FTQCLean.Binary.F2

/-!
# The repetition-code round at gate level

This file defines one round of the repetition-code memory as a circuit of gates and proves that
it equals the configuration expansion `RepetitionRound.round`. Hence
`RepetitionInstance.repetition_memory_bound` is a statement about this circuit
(`repetition_circuit_bound`).

States are amplitude functions on computational basis strings.

## The circuit (`roundCircuit`)

1. **Data noise.** On each data qubit `i`, in turn, the operator `(1 + β_i) I + α_i X_i`
   (`dataGate`).
2. **Ancilla preparation.** `N` fresh ancillas in `|0⟩` (`prep`).
3. **Syndrome extraction.** For each check `j`, `CNOT(j → a_j)` and `CNOT(j + 1 → a_j)`
   (`cnot`), from the data qubits to ancilla `a_j`.
4. **Ancilla noise.** On each ancilla `j`, in turn, the operator `(1 + c_j) I + m_j X_{a_j}`
   (`ancGate`). The `X` term flips the recorded parity: this is the **misreport**.
5. **Readout.** Every ancilla is measured and the outcome `0` is kept: the amplitude at ancilla
   string `0` (`roundCircuit`).

The noise sits at fixed locations: data faults before the checks, ancilla faults just before
readout. An `X` fault on a data qubit between the two CNOTs of a check is not a separate
location in this circuit.

## What is not proved

`Z`-type faults are excluded, as in `RepetitionRound`.
-/

open Finset

namespace RepetitionCircuit

open RepetitionMemory RepetitionRound RepetitionSectors RepetitionInstance

/-! ### A layer of single-site gates -/

section Layer

variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]

/-- A single-site gate `Σ_t w t X_i ^ (sh t)`, acting on amplitudes. -/
def gate (w : T → ℂ) (sh : T → ZMod 2) (i : ι) (h : (ι → ZMod 2) → ℂ) : (ι → ZMod 2) → ℂ :=
  fun x => ∑ t, w t * h (x + Pi.single i (sh t))

/-- The gates on the sites of `l`, the last site of `l` applied first. -/
def layer (w : ι → T → ℂ) (sh : T → ZMod 2) (l : List ι) (h : (ι → ZMod 2) → ℂ) :
    (ι → ZMod 2) → ℂ :=
  l.foldr (fun i g => gate (w i) sh i g) h

/-- The flips of a choice of terms. -/
def shiftOf (sh : T → ZMod 2) (σ : ι → T) : ι → ZMod 2 := fun i => sh (σ i)

/-- **A layer is the sum over choices of terms**, one term on each site of `l`. -/
theorem layer_eq (w : ι → T → ℂ) (sh : T → ZMod 2) (t0 : T) (hsh : sh t0 = 0) (l : List ι)
    (hl : l.Nodup) (h : (ι → ZMod 2) → ℂ) (x : ι → ZMod 2) :
    layer w sh l h x = ∑ σ ∈ univ.filter (fun σ : ι → T => ∀ i, i ∉ l → σ i = t0),
      (l.map fun i => w i (σ i)).prod * h (x + shiftOf sh σ) := by
  induction l generalizing x with
  | nil =>
    have hS : univ.filter (fun σ : ι → T => ∀ i, i ∉ ([] : List ι) → σ i = t0) =
        {fun _ => t0} := by
      ext σ; simp only [mem_filter, mem_univ, true_and, List.not_mem_nil, not_false_eq_true,
        forall_const, mem_singleton]
      exact ⟨fun h => funext h, fun h i => by rw [h]⟩
    have h0 : shiftOf sh (fun _ : ι => t0) = 0 := funext fun _ => hsh
    rw [hS, sum_singleton, h0, List.map_nil, List.prod_nil, one_mul, add_zero]; rfl
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
    have hj' : ∀ i ∈ l, i ≠ j := fun i hi h => hj (h ▸ hi)
    change ∑ t, w j t * layer w sh l h (x + Pi.single j (sh t)) = _
    simp only [ih hl, mul_sum]
    rw [← sum_product']
    refine sum_bij' (fun p _ => Function.update p.2 j p.1)
      (fun σ _ => (σ j, Function.update σ j t0))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_product, mem_filter, mem_univ, true_and] at hp ⊢
      intro i hi
      rw [Function.update_of_ne (fun h => hi (by simp [h]))]
      exact hp i fun h => hi (List.mem_cons_of_mem _ h)
    · intro σ hσ
      simp only [mem_product, mem_filter, mem_univ, true_and] at hσ ⊢
      intro i hi
      by_cases hij : i = j
      · subst hij; simp
      · rw [Function.update_of_ne hij]
        exact hσ i fun h => (List.mem_cons.1 h).elim hij hi
    · intro p hp
      simp only [mem_product, mem_filter, mem_univ, true_and] at hp
      have hpj : p.2 j = t0 := hp j hj
      refine Prod.ext (by simp) (funext fun i => ?_)
      by_cases hij : i = j
      · subst hij; simp [hpj]
      · simp [Function.update_of_ne hij]
    · intro σ _
      simp
    · intro p hp
      simp only [mem_product, mem_filter, mem_univ, true_and] at hp
      have hpj : p.2 j = t0 := hp j hj
      have hmap : (l.map fun i => w i (Function.update p.2 j p.1 i)) =
          l.map fun i => w i (p.2 i) :=
        List.map_congr_left fun i hi => by rw [Function.update_of_ne (hj' i hi)]
      have hsh' : shiftOf sh (Function.update p.2 j p.1) =
          Pi.single j (sh p.1) + shiftOf sh p.2 := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [shiftOf, hpj, hsh]
        · simp [shiftOf, hij]
      simp only [List.map_cons, List.prod_cons, Function.update_self, hmap, hsh', add_assoc]
      ring

omit [DecidableEq T] in
/-- The whole layer, on every site. -/
theorem layer_univ (w : ι → T → ℂ) (sh : T → ZMod 2) (t0 : T) (hsh : sh t0 = 0)
    (l : List ι) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (h : (ι → ZMod 2) → ℂ) (x : ι → ZMod 2) :
    layer w sh l h x = ∑ σ : ι → T, (l.map fun i => w i (σ i)).prod * h (x + shiftOf sh σ) := by
  classical
  rw [layer_eq w sh t0 hsh l hl, filter_true_of_mem fun σ _ i hi => absurd (hall i) hi]

end Layer

/-! ### The gates of the round -/

variable {N : ℕ}

/-- The data noise `(1 + β) I + α X_i` on data qubit `i`. -/
def dataGate (a b : ℂ) (i : Fin (N + 1)) (h : (Fin (N + 1) → ZMod 2) → ℂ) :
    (Fin (N + 1) → ZMod 2) → ℂ :=
  fun y => (1 + b) * h y + a * h (y + Pi.single i 1)

/-- The data noise layer, as the gates on all data qubits. -/
def dataLayer (P : Params N) (f : (Fin (N + 1) → ZMod 2) → ℂ) : (Fin (N + 1) → ZMod 2) → ℂ :=
  (List.finRange (N + 1)).foldr (fun i g => dataGate (P.α i) (P.β i) i g) f

/-- Fresh ancillas in `|0…0⟩`. -/
def prep (f : (Fin (N + 1) → ZMod 2) → ℂ) : (Fin (N + 1) → ZMod 2) → (Fin N → ZMod 2) → ℂ :=
  fun y z => if z = 0 then f y else 0

/-- `CNOT` from data qubit `i` to ancilla `j`. -/
def cnot (i : Fin (N + 1)) (j : Fin N) (g : (Fin (N + 1) → ZMod 2) → (Fin N → ZMod 2) → ℂ) :
    (Fin (N + 1) → ZMod 2) → (Fin N → ZMod 2) → ℂ :=
  fun y z => g y (z + Pi.single j (y i))

/-- The syndrome extraction: for each check `j`, `CNOT(j → a_j)` and `CNOT(j + 1 → a_j)`. -/
def cnots (l : List (Fin N)) (g : (Fin (N + 1) → ZMod 2) → (Fin N → ZMod 2) → ℂ) :
    (Fin (N + 1) → ZMod 2) → (Fin N → ZMod 2) → ℂ :=
  l.foldr (fun j g => cnot j.castSucc j (cnot j.succ j g)) g

/-- The ancilla noise `(1 + c) I + m X_{a_j}` on ancilla `j`. -/
def ancGate (c m : ℂ) (j : Fin N) (g : (Fin (N + 1) → ZMod 2) → (Fin N → ZMod 2) → ℂ) :
    (Fin (N + 1) → ZMod 2) → (Fin N → ZMod 2) → ℂ :=
  fun y z => (1 + c) * g y z + m * g y (z + Pi.single j 1)

/-- **One round as a circuit**: data noise, ancilla preparation, the `2N` CNOTs, ancilla noise,
and readout postselected on the ancilla string `0`. -/
def roundCircuit (P : Params N) (f : (Fin (N + 1) → ZMod 2) → ℂ) : (Fin (N + 1) → ZMod 2) → ℂ :=
  fun y => (List.finRange N).foldr (fun j g => ancGate (P.c j) (P.m j) j g)
    (cnots (List.finRange N) (prep (dataLayer P f))) y 0

/-! ### The circuit equals the configuration expansion -/

/-- The data gate is a gate with terms `I`, `β I`, `α X`. -/
theorem dataLayer_eq (P : Params N) (f : (Fin (N + 1) → ZMod 2) → ℂ) :
    dataLayer P f = layer (fun i => ![1, P.β i, P.α i]) (fun t => if t = 2 then 1 else 0)
      (List.finRange (N + 1)) f := by
  unfold dataLayer layer
  congr 1
  funext i g y
  simp only [dataGate, gate, Fin.sum_univ_three]
  simp; ring

theorem gate_two {ι : Type*} [DecidableEq ι] (w : Fin 2 → ℂ) (i : ι) (h : (ι → ZMod 2) → ℂ)
    (x : ι → ZMod 2) :
    gate w (fun t : Fin 2 => if t = 1 then (1 : ZMod 2) else 0) i h x =
      w 0 * h x + w 1 * h (x + Pi.single i 1) := by
  simp [gate, Fin.sum_univ_two]

/-- The ancilla gate is a gate with terms `(1 + c) I`, `m X`. -/
theorem ancLayer_eq (P : Params N) (l : List (Fin N))
    (g : (Fin (N + 1) → ZMod 2) → (Fin N → ZMod 2) → ℂ) (y : Fin (N + 1) → ZMod 2) :
    l.foldr (fun j g => ancGate (P.c j) (P.m j) j g) g y =
      layer (fun j => ![1 + P.c j, P.m j]) (fun t => if t = 1 then 1 else 0) l (g y) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons]
    funext z
    change _ = gate ![1 + P.c j, P.m j] (fun t : Fin 2 => if t = 1 then (1 : ZMod 2) else 0) j
      (layer (fun j => ![1 + P.c j, P.m j]) (fun t : Fin 2 => if t = 1 then (1 : ZMod 2) else 0) l
        (g y)) z
    rw [gate_two, ← ih]
    rfl

theorem cnots_eq (l : List (Fin N)) (g : (Fin (N + 1) → ZMod 2) → (Fin N → ZMod 2) → ℂ)
    (y : Fin (N + 1) → ZMod 2) (z : Fin N → ZMod 2) :
    cnots l g y z = g y (z + (l.map fun j => Pi.single j (syn y j)).sum) := by
  induction l generalizing z with
  | nil => simp [cnots]
  | cons j l ih =>
    change cnots l g y (z + Pi.single j (y j.castSucc) + Pi.single j (y j.succ)) = _
    rw [ih, List.map_cons, List.sum_cons, show syn y j = y j.castSucc + y j.succ from rfl,
      Pi.single_add]
    congr 1; abel

theorem sum_single_syn (y : Fin (N + 1) → ZMod 2) :
    ((List.finRange N).map fun j => Pi.single j (syn y j)).sum = syn y := by
  rw [← Fin.sum_univ_def]
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

/-- The check factor, summed over the check configurations. -/
theorem sum_chi (P : Params N) (σ1 : Fin (N + 1) → Fin 3) (s : Fin N → ZMod 2) :
    ∑ σ2 : Fin N → Fin 2, chi P (σ1, σ2) s =
      ∏ j, ((1 + P.c j) * (if s j = 0 then 1 else 0) + P.m j * (if s j = 1 then 1 else 0)) := by
  unfold chi
  dsimp only
  refine ((Fintype.prod_sum (κ := fun _ : Fin N => Fin 2) (fun j (t : Fin 2) =>
    if t = 0 then (if s j = 0 then (1 : ℂ) else 0) else
      (if s j = 0 then P.c j else P.m j))).symm).trans ?_
  · refine prod_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_two]
    rcases F2.eq_zero_or_eq_one (s j) with h | h <;> simp [h]

theorem ind_eq_prod (z s : Fin N → ZMod 2) :
    (if z + s = 0 then (1 : ℂ) else 0) = ∏ j, if z j = s j then 1 else 0 := by
  rw [prod_boole]
  congr 1
  apply propext
  constructor
  · intro h j _
    have := congrFun h j
    simp only [Pi.add_apply, Pi.zero_apply] at this
    rcases F2.eq_zero_or_eq_one (z j) with h1 | h1 <;> rcases F2.eq_zero_or_eq_one (s j) with h2 |
      h2 <;> rw [h1, h2] at this ⊢ <;>
      revert this <;> decide
  · intro h; funext j; rw [Pi.add_apply, h j (mem_univ j)]; exact zz _

theorem anc_term (P : Params N) (s : Fin N → ZMod 2) (D : ℂ) (x : Fin N → Fin 2) :
    (∏ j, ![1 + P.c j, P.m j] (x j)) *
      (if shiftOf (fun t : Fin 2 => if t = 1 then (1 : ZMod 2) else 0) x + s = 0 then D else 0) =
    D * ∏ j, (![1 + P.c j, P.m j] (x j) *
      if shiftOf (fun t : Fin 2 => if t = 1 then (1 : ZMod 2) else 0) x j = s j then 1 else 0) := by
  rw [prod_mul_distrib, ← ind_eq_prod]
  split_ifs <;> ring

theorem sum_anc (P : Params N) (s : Fin N → ZMod 2) :
    ∑ x : Fin N → Fin 2, ∏ j, (![1 + P.c j, P.m j] (x j) *
      if shiftOf (fun t : Fin 2 => if t = 1 then (1 : ZMod 2) else 0) x j = s j then 1 else 0) =
      ∏ j, ((1 + P.c j) * (if s j = 0 then 1 else 0) + P.m j * (if s j = 1 then 1 else 0)) := by
  refine ((Fintype.prod_sum (κ := fun _ : Fin N => Fin 2) (fun j (t : Fin 2) =>
    ![1 + P.c j, P.m j] t * if (if t = 1 then (1 : ZMod 2) else 0) = s j then (1 : ℂ) else 0)).symm
    ).trans (prod_congr rfl fun j _ => ?_)
  rw [Fin.sum_univ_two]
  rcases F2.eq_zero_or_eq_one (s j) with h | h <;> simp [h]

/-- **The gate-level round is the configuration expansion.** -/
theorem roundCircuit_eq (P : Params N) : roundCircuit (N := N) P = round P := by
  funext f y
  have hsh3 : (fun t : Fin 3 => if t = 2 then (1 : ZMod 2) else 0) 0 = 0 := by decide
  have hsh2 : (fun t : Fin 2 => if t = 1 then (1 : ZMod 2) else 0) 0 = 0 := by decide
  simp only [roundCircuit, ancLayer_eq]
  rw [layer_univ _ (fun t : Fin 2 => if t = 1 then (1 : ZMod 2) else 0) 0 hsh2 _
    (List.nodup_finRange N) List.mem_finRange]
  simp only [cnots_eq, sum_single_syn, prep, zero_add, dataLayer_eq]
  rw [layer_univ _ (fun t : Fin 3 => if t = 2 then (1 : ZMod 2) else 0) 0 hsh3 _
    (List.nodup_finRange (N + 1)) List.mem_finRange]
  simp only [← Fin.prod_univ_def, anc_term, ← mul_sum, sum_anc]
  simp only [RepetitionRound.round, Fintype.sum_prod_type]
  rw [sum_mul]
  refine sum_congr rfl fun σ1 _ => ?_
  rw [← sum_chi P σ1 (syn y), mul_sum]
  refine sum_congr rfl fun σ2 _ => ?_
  rw [show flips (σ1, σ2) = shiftOf (fun t : Fin 3 => if t = 2 then (1 : ZMod 2) else 0) σ1
    from rfl]
  simp only [amp]
  ring

/-! ### The memory bound for the circuit -/

/-- `n` rounds of the circuit, with parameters `Ps 0, …, Ps (n - 1)`. -/
def physCircuit (Ps : ℕ → Params N) :
    ℕ → ((Fin (N + 1) → ZMod 2) → ℂ) → (Fin (N + 1) → ZMod 2) → ℂ
  | 0, f => f
  | n + 1, f => roundCircuit (Ps n) (physCircuit Ps n f)

theorem physCircuit_eq (Ps : ℕ → Params N) (n : ℕ) (f : (Fin (N + 1) → ZMod 2) → ℂ) :
    physCircuit Ps n f = phys Ps n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [physCircuit, phys, ih, roundCircuit_eq]

/-- **The repetition-code memory bound for the gate-level circuit.** This is
`RepetitionInstance.repetition_memory_bound` for `M` rounds of `roundCircuit`: data noise
`(1 + β_i) I + α_i X_i`, fresh ancillas, `CNOT`s, ancilla noise `(1 + c_j) I + m_j X` (the
misreport), and readout postselected on `0`, with all of `|α|, |β|, |c|, |m|` at most `q`.

**The conclusion.** Let `v` be the unnormalized accepted vector after `M` rounds from `|0…0⟩`.
If `2 (2N + 1) q ≤ 1/128` and `D = bnd N q M ≤ 1/4`, then the sum over the syndrome sectors `w` of
the norms of the part of `v` that a minimum-weight decoder decodes as logical `1` is at most
`4 D` times the norm of the no-syndrome sector `w = 0`. This is a ratio of amplitude norms, not a
probability or a trace distance; junk with logical bit `0` is not bounded. The gates need not be
unitary or contractions, and the parameters may vary from round to round.

**No conflict with `docs/research/postselection/coherent_postselection.md` (C), result 1** (and (E),
its extension to local baths): there the postselected repetition memory has no threshold, because
the CNOT fault `exp(−iθ |0⟩⟨0|_data ⊗ Y_anc)` flips the ancilla only when the data bit is `0`, so
acceptance weakly measures the logical bit. Here there is no fault on the `CNOT`s, and the ancilla
fault `(1 + c_j) I + m_j X` does not depend on the data; the model is symmetric under the global
`X`, so acceptance has no logical bias. The bound `D ≤ 1/4` also limits `M` to `≲ s^{−d}`,
`s = 128 (2N + 1) q`. -/
theorem repetition_circuit_bound (Ps : ℕ → Params N) {q : ℝ} (hP : ∀ r, (Ps r).Bounded q)
    (hx : 2 * (2 * N + 1) * q ≤ 1 / 128) (M : ℕ) (hD : bnd N q M ≤ 1 / 4) :
    GradedLeakage.l1 (MemorylessPostselection.qv 0 (sect (physCircuit Ps M zstate))) ≤
      4 * bnd N q M * ‖sect (physCircuit Ps M zstate) 0‖ := by
  rw [physCircuit_eq]
  exact repetition_memory_bound Ps hP hx M hD

end RepetitionCircuit

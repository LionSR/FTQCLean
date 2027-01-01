/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.PermutationCat.Cat
import FTQCLean.Machine.Transport.Array.Ancillas
import FTQCLean.Machine.Transport.Array.Records

/-!
# An eight-matching cat circuit for a moving atom array

Prepare Bell pairs. In each intermediate matching compare the output arms to one
bank of flags and the references to a *different* bank, indexed by a derangement.
The two CNOTs writing a given flag may occur in either order. Use the references
themselves as the last bank of flags. Read every flag in the computational basis.

The hardware implementation uses the selective-translation grid and readout zone
of `ArraySpec`. We count Rydberg matchings separately from motion and elapsed time.
The complete flat circuit has an exact branch formula, including impossible records.
-/

open Finset Matrix Equiv ConstantOverheadCSS PauliFrame.ECCircuit PermutationCat

namespace AtomArray.Transport.Cat

noncomputable section

section Edges

variable {I A : Type} [Fintype I]

/-- Pair corresponding entries of two disjoint banks. -/
def pairs (a b : I → A) : List (A × A) :=
  univ.toList.map fun i => (a i, b i)

theorem pairs_matching {a b : I → A} (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j) :
    ((pairs a b).flatMap fun e => [e.1, e.2]).Nodup := by
  rw [pairs, List.flatMap_map, List.nodup_flatMap]
  refine ⟨fun i _ => by simp [hab], (nodup_toList _).imp fun {i j} hij => ?_⟩
  simp [Function.onFun, ha.eq_iff, hb.eq_iff, hab, Ne.symm (hab i j), Ne.symm hij]

theorem pairs_apply [DecidableEq A] (a b : I → A) (hab : ∀ i j, a i ≠ b j)
    (x : A → F2) (w : A) :
    (pairs a b).foldr cxMap x w = x w + ∑ i, if w = b i then x (a i) else 0 := by
  classical
  have ht : ∀ g ∈ pairs a b, ∀ h ∈ pairs a b, g.1 ≠ h.2 := by
    simp [pairs, hab]
  rw [foldr_cxMap _ ht, pairs, List.map_map, ← List.sum_toFinset _ (nodup_toList _),
    toList_toFinset]
  rfl

end Edges

variable {V : Type} {s : ℕ}

/-- Output arms, reference arms, and one bank of flags per intermediate matching. -/
abbrev W (V : Type) (s : ℕ) := Wire V V (Fin s × V)

/-- One record bit per comparison. The references give the last bank. -/
abbrev Record (V : Type) (s : ℕ) := V ⊕ (Fin s × V)

theorem card_wires [Fintype V] :
    Fintype.card (W V s) = (s + 2) * Fintype.card V := by
  simp only [W, Wire, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Read the record in comparison order. -/
def decode (z : Record V s → F2) : Fin (s + 1) → V → F2 :=
  Fin.snoc (α := fun _ => V → F2) (fun k i => z (.inr (k, i))) (fun i => z (.inl i))

@[simp] theorem decode_first (z : Record V s → F2) (j : Fin s) (i : V) :
    decode z j.castSucc i = z (.inr (j, i)) := by simp [decode]

@[simp] theorem decode_last (z : Record V s → F2) (i : V) :
    decode z (Fin.last s) i = z (.inl i) := by simp [decode]

variable [Fintype V] (p : Fin (s + 1) → Perm V) (τ : Perm (Fin s))

/-- CNOT from the reference to the output in each Bell pair. -/
def bell : List (W V s × W V s) :=
  pairs (fun i => .inr (.inl i)) (fun i : V => .inl i)

/-- Output CNOTs and reference CNOTs are staggered by `τ`. -/
def comparePairs (j : Fin s) : List (W V s × W V s) :=
  pairs (fun i => .inl (p j.castSucc i)) (fun i => .inr (.inr (j, i))) ++
    pairs (fun i : V => .inr (.inl i)) (fun i => .inr (.inr (τ j, i)))

/-- Erase the last reference bit by comparing into it directly. -/
def closePairs : List (W V s × W V s) :=
  pairs (fun i => .inl (p (Fin.last s) i)) (fun i => .inr (.inl i))

theorem bell_matching :
    ((bell (V := V) (s := s)).flatMap fun e => [e.1, e.2]).Nodup :=
  pairs_matching (by intro i j; simp) (by intro i j; simp) (by simp)

theorem compare_matching (hτ : ∀ j, τ j ≠ j) (j : Fin s) :
    ((comparePairs p τ j).flatMap fun e => [e.1, e.2]).Nodup := by
  rw [comparePairs, List.flatMap_append, List.nodup_append]
  refine ⟨pairs_matching (by intro i k; simp) (by intro i k; simp) (by simp),
    pairs_matching (by intro i k; simp) (by intro i k; simp) (by simp), ?_⟩
  rintro w hw _ hw' rfl
  simp only [pairs, List.flatMap_map, List.mem_flatMap, mem_toList, mem_univ, true_and] at hw hw'
  obtain ⟨i, hi⟩ := hw
  obtain ⟨k, hk⟩ := hw'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hk
  rcases hi with rfl | rfl <;> simp [Ne.symm (hτ j)] at hk

theorem close_matching : ((closePairs p).flatMap fun e => [e.1, e.2]).Nodup :=
  pairs_matching (by intro i j; simp) (by intro i j; simp) (by simp)

theorem gate_count :
    (bell (V := V) (s := s)).length + (∑ j, (comparePairs p τ j).length) +
      (closePairs p).length = 2 * (s + 1) * Fintype.card V := by
  simp [bell, pairs, comparePairs, closePairs]
  ring

variable [DecidableEq V]

/-- The increments to each flag in one simultaneous pulse. -/
def delta (j : Fin s) (d a : V → F2) (k : Fin s × V) : F2 :=
  (if k.1 = j then d (p j.castSucc k.2) else 0) +
  (if k.1 = τ j then a k.2 else 0)

theorem bell_apply (ψ : (W V s → F2) → ℂ) (d a : V → F2) (b : Fin s × V → F2) :
    (zeroOp (controlled bell) *ᵥ ψ) (wires d a b) = ψ (wires (d + a) a b) := by
  rw [zeroOp_controlled bell_matching]
  congr 1
  funext w
  rw [bell, pairs_apply _ _ (by simp)]
  rcases w with i | i | k <;> simp [wires]

theorem close_apply (ψ : (W V s → F2) → ℂ) (d a : V → F2) (b : Fin s × V → F2) :
    (zeroOp (controlled (closePairs p)) *ᵥ ψ) (wires d a b) =
      ψ (wires d (a + d ∘ p (Fin.last s)) b) := by
  rw [zeroOp_controlled (close_matching p)]
  congr 1
  funext w
  rw [closePairs, pairs_apply _ _ (by simp)]
  rcases w with i | i | k <;> simp [wires]

theorem compare_apply (hτ : ∀ j, τ j ≠ j) (j : Fin s)
    (ψ : (W V s → F2) → ℂ) (d a : V → F2) (b : Fin s × V → F2) :
    (zeroOp (controlled (comparePairs p τ j)) *ᵥ ψ) (wires d a b) =
      ψ (wires d a (b + delta p τ j d a)) := by
  rw [zeroOp_controlled (compare_matching p τ hτ j)]
  congr 1
  funext w
  rw [comparePairs, List.foldr_append, pairs_apply _ _ (by simp)]
  simp_rw [pairs_apply (A := W V s) (fun i : V => .inr (.inl i))
    (fun i => .inr (.inr (τ j, i))) (by simp)]
  rcases w with i | i | ⟨k, i⟩
  · simp [wires]
  · simp [wires]
  · simp only [wires, Sum.elim_inr, Sum.elim_inl, Sum.inr.injEq, reduceCtorEq,
      Prod.mk.injEq, ite_false, sum_const_zero, add_zero, Pi.add_apply, delta]
    by_cases hk : k = j <;> by_cases hk' : k = τ j <;>
      simp [hk, hk', hτ j, (hτ j).symm, add_comm]


section Sequence

variable {A : Type} {n : ℕ}

/-- Concatenation in increasing time order. -/
def layers (L : Fin n → FlatCircuit A) : FlatCircuit A := (List.ofFn L).flatten

theorem layers_succ (L : Fin (n + 1) → FlatCircuit A) :
    layers L = L 0 ++ layers (fun j => L j.succ) := by
  rw [layers, List.ofFn_succ, List.flatten_cons]
  rfl

theorem numMeas_layers (L : Fin n → FlatCircuit A) (h : ∀ j, (L j).numMeas = 0) :
    (layers L).numMeas = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [layers_succ, FlatCircuit.numMeas_append, h, ih _ (fun j => h j.succ),
      zero_add]

theorem implements_layers [Fintype A] [DecidableEq A] {params : Params} {u D T : ℕ}
    {F : ℕ → ℕ} {R : Finset Point} {q : A → Point} (hq : ∀ i, q i ∈ R)
    (L : Fin n → FlatCircuit A) (h : ∀ j, Implements params u F R q q (L j) D T) :
    Implements params u F R q q (layers L) (n * D) (n * T) := by
  induction n with
  | zero => rw [zero_mul, zero_mul]; exact Implements.nil hq
  | succ n ih =>
    rw [layers_succ, Nat.succ_mul, Nat.succ_mul, add_comm _ D, add_comm _ T]
    exact (h 0).append (ih _ (fun j => h j.succ))

private theorem layers_apply (L : Fin n → FlatCircuit (W V s))
    (D : Fin n → Fin s × V → F2) (d a : V → F2)
    (h : ∀ j (ψ : (W V s → F2) → ℂ) b,
      (zeroOp (L j) *ᵥ ψ) (wires d a b) = ψ (wires d a (b + D j)))
    (ψ : (W V s → F2) → ℂ) (b : Fin s × V → F2) :
    (zeroOp (layers L) *ᵥ ψ) (wires d a b) = ψ (wires d a (b + ∑ j, D j)) := by
  induction n generalizing ψ with
  | zero =>
    change ((1 : Matrix _ _ ℂ) *ᵥ ψ) _ = _
    simp
  | succ n ih =>
    rw [layers_succ, zeroOp_append, ← mulVec_mulVec, ih _ (fun j => D j.succ)
      (fun j => h j.succ), h, Fin.sum_univ_succ, add_assoc, add_comm _ (D 0)]

end Sequence

omit [Fintype V] [DecidableEq V] in
/-- The two flag writers each contribute once. This identity also applies when
the controls change between matchings. -/
theorem sum_delta (d : Fin s → V → F2) (a : V → F2) (k : Fin s) (i : V) :
    (∑ j, delta p τ j (d j) a (k, i)) = a i + d k (p k.castSucc i) := by
  simp only [delta, sum_add_distrib, ← Equiv.symm_apply_eq τ]
  simp [add_comm]

/-- Bell initialization including the initial Raman layer. -/
def start : FlatCircuit (W V s) :=
  hadamards (xSites V V (Fin s × V)) ++ controlled bell

/-- Part of the preparation before the final measurements. -/
def body : FlatCircuit (W V s) :=
  start ++ layers (fun j => controlled (comparePairs p τ j)) ++ controlled (closePairs p)

/-- All gates of the preparation and all its measurements. -/
def circuit : FlatCircuit (W V s) := body p τ ++ readoutLayer (auxiliary V (Record V s))

theorem numMeas_body : (body p τ).numMeas = 0 := by
  rw [body, start, FlatCircuit.numMeas_append, FlatCircuit.numMeas_append,
    FlatCircuit.numMeas_append, numMeas_hadamards, numMeas_controlled,
    numMeas_layers _ (fun _ => numMeas_controlled _), numMeas_controlled]

/-- Record labels in bijection with the actual readout strings. -/
def outcome : (Record V s → F2) ≃ (Fin (circuit p τ).numMeas → F2) :=
  record (body p τ) (numMeas_body p τ)

/-- The number of moves and pulses counts the return to the initial layout, even
for measured atoms. The time bound charges for transport at every scale. -/
theorem implements {t u : ℕ} {F ticks : ℕ → ℕ} {params : Params}
    (h : ArraySpec params t u F ticks) (layout : W V s ↪ Slot (t + 1))
    (hN : Fintype.card (W V s) ≤ 4 ^ t) (hτ : ∀ j, τ j ≠ j) :
    Implements params u F (footprint t) (centre layout) (centre layout) (circuit p τ)
      ((s + 2) * (48 * (t + 1) + 5) + 6)
      ((s + 2) * layerTime params t ticks + params.tRaman + 2 * ticks 0 +
        2 * ticks (t + 1) + params.tMeasure) := by
  have hc := fun i => square_subset_footprint t (centre_mem layout i)
  have hb := h.toGridSpec.controlled (square_subset_footprint t) layout hN
    (bell_matching (V := V) (s := s))
  have hm := implements_layers hc (fun j => controlled (comparePairs p τ j)) (fun j =>
    h.toGridSpec.controlled (square_subset_footprint t) layout hN (compare_matching p τ hτ j))
  have hf := h.toGridSpec.controlled (square_subset_footprint t) layout hN (close_matching p)
  have hh := Implements.hadamards (params := params) (F := F) (u := u) hc
    (xSites_nodup (Q := V) (X := V) (Z := Fin s × V))
  have hr := h.readoutLayer layout (auxiliary_nodup (Q := V) (B := Record V s))
  exact ((((hh.append hb).append hm).append hf).append hr).mono
    (by rw [Nat.add_mul]; omega) (by rw [Nat.add_mul]; omega)

/-- Initial state, all atoms in the computational zero state. -/
def vacuum : (W V s → F2) → ℂ :=
  initAncilla .inl 0 *ᵥ (fun d : V → F2 => if d = 0 then 1 else 0)

theorem vacuum_apply (x : W V s → F2) : vacuum x = if x = 0 then 1 else 0 := by
  obtain ⟨d, a, b, rfl⟩ := wires_cases x
  have h0 : (0 : W V s → F2) = wires 0 0 0 := by
    funext i
    rcases i with i | i | k <;> rfl
  rw [vacuum, zero_wires V V (Fin s × V), init_data]
  simp only [← zero_wires V V (Fin s × V), h0, wires_inj]
  change (if a = 0 ∧ b = 0 then if d = 0 then 1 else 0 else 0) = _
  split_ifs <;> grind

/-- Amplitude of every Bell label before readout. -/
def scale (V : Type) [Fintype V] : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card V

theorem start_apply (d a : V → F2) (b : Fin s × V → F2) :
    (zeroOp start *ᵥ vacuum) (wires d a b) = if d = a ∧ b = 0 then scale V else 0 := by
  rw [start, zeroOp_append, ← mulVec_mulVec, bell_apply, vacuum, xSites_prepare]
  change hadRow 0 a * (if b = 0 then if d + a = 0 then 1 else 0 else 0) = _
  simp only [F2.vec_add_eq_zero_iff, hadRow, zero_dotProduct, sgn_zero, mul_one, scale]
  by_cases hd : d = a <;> simp [hd, mul_ite]

theorem middle_apply (hτ : ∀ j, τ j ≠ j)
    (ψ : (W V s → F2) → ℂ) (d a : V → F2) (b : Fin s × V → F2) :
    (zeroOp (layers (fun j => controlled (comparePairs p τ j))) *ᵥ ψ) (wires d a b) =
      ψ (wires d a (b + fun k => a k.2 + d (p k.1.castSucc k.2))) := by
  rw [layers_apply _ (fun j => delta p τ j d a) _ _ (fun j ψ b =>
    compare_apply p τ hτ j ψ d a b)]
  have h : (∑ j, delta p τ j d a) = fun k => a k.2 + d (p k.1.castSucc k.2) := by
    funext k
    rw [Finset.sum_apply]
    exact sum_delta p τ (fun _ => d) a k.1 k.2
  rw [h]

omit [Fintype V] [DecidableEq V] in
theorem parity_iff (d a : V → F2) (b : Fin s × V → F2) :
    parity p d = decode (Sum.elim a b) ↔
      d = a + d ∘ p (Fin.last s) ∧ b = fun k => d k.2 + d (p k.1.castSucc k.2) := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun k => ?_⟩
    · have he := congrFun (congrFun h (Fin.last s)) i
      simp only [parity, decode_last, Sum.elim_inl] at he
      simp only [Pi.add_apply, Function.comp_apply, ← he, add_assoc, F2.add_self, add_zero]
    · exact ((congrFun (congrFun h k.1.castSucc) k.2).trans (decode_first _ _ _)).symm
  · rintro ⟨ha, rfl⟩
    funext j i
    cases j using Fin.lastCases with
    | cast j => rw [decode_first]; rfl
    | last =>
      rw [decode_last]
      change d i + d (p (Fin.last s) i) = a i
      have he := congrFun ha i
      simp only [Pi.add_apply, Function.comp_apply] at he
      rw [he, add_assoc, F2.add_self, add_zero]

theorem body_apply (hτ : ∀ j, τ j ≠ j) (d : V → F2) (z : Record V s → F2) :
    (zeroOp (body p τ) *ᵥ vacuum) (Sum.elim d z) =
      if parity p d = decode z then scale V else 0 := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, z = Sum.elim a b :=
    ⟨fun i => z (.inl i), fun k => z (.inr k), by funext i; cases i <;> rfl⟩
  rw [body, zeroOp_append, ← mulVec_mulVec, zeroOp_append, ← mulVec_mulVec,
    show Sum.elim d (Sum.elim a b) = wires d a b from rfl,
    close_apply, middle_apply p τ hτ, start_apply]
  simp only [F2.vec_add_eq_zero_iff, parity_iff]
  by_cases hd : d = a + d ∘ p (Fin.last s)
  · rw [← hd]
  · simp [hd]

/-- **Exact measured state.** The full circuit on zero input has amplitude
`2^(-|V|/2)` precisely on the words whose parities match the reported bits and
whose discarded atoms contain those bits. -/
theorem branch (hτ : ∀ j, τ j ≠ j) (z z' : Record V s → F2) (d : V → F2) :
    ((circuit p τ).branchOp (outcome p τ z) *ᵥ vacuum) (Sum.elim d z') =
      if z' = z ∧ parity p d = decode z then scale V else 0 := by
  let qs := auxiliary V (Record V s)
  change (FlatCircuit.branchOp (body p τ ++ readoutLayer qs)
    ((FlatCircuit.splitRecord _ _).symm (0, bits qs (Sum.elim 0 z))) *ᵥ vacuum) _ = _
  rw [FlatCircuit.branchOp_splitRecord_symm, ← mulVec_mulVec, readoutLayer_mulVec]
  simp only [qs, forall_auxiliary, Sum.elim_inr]
  change (if ∀ i, z' i = z i then (zeroOp (body p τ) *ᵥ vacuum) (Sum.elim d z')
    else 0) = _
  simp only [← funext_iff, body_apply p τ hτ]
  by_cases hz : z' = z <;> simp [hz]

/-- Reference reuse and response order for the seven-permutation construction. -/
def stagger : Perm (Fin 6) := Equiv.addRight 1

theorem stagger_ne : ∀ j, stagger j ≠ j := by decide

/-- On every possible record the two complementary words occur with precisely
the same amplitude. Any one solution `x` of the parity constraints is a Pauli
frame. For empty width the two descriptions coincide. -/
theorem branch_cat (hτ : ∀ j, τ j ≠ j) (hp : PermutationExpansion.Expands p)
    {z : Record V s → F2} {x : V → F2} (hx : parity p x = decode z) (d : V → F2) :
    ((circuit p τ).branchOp (outcome p τ z) *ᵥ vacuum) (Sum.elim d z) =
      if d = x ∨ d = x + fun _ => 1 then scale V else 0 := by
  have he : parity p d = decode z ↔ d = x ∨ d = x + fun _ => 1 := by
    rw [← hx, eq_comm, parity_eq_iff hp]
    constructor
    · rintro ⟨b, rfl⟩
      rcases F2.eq_zero_or_eq_one b with h | h
      · left
        rw [h, show (fun _ : V => (0 : F2)) = 0 from rfl, add_zero]
      · exact Or.inr (by rw [h])
    · rintro (rfl | rfl)
      · exact ⟨0, (add_zero d).symm⟩
      · exact ⟨1, rfl⟩
  simp only [branch p τ hτ, he, true_and]

end

end AtomArray.Transport.Cat

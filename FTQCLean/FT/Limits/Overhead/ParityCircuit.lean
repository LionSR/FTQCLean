/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.Overhead.TimeOverhead
import Mathlib.Algebra.CharP.Two

/-!
# Constant space overhead forces a logarithmic time overhead

`NoisyReads.exists_parity_circuit`: the parity of `W * D` bits is computed without noise on `W`
qubits in depth `D + ⌈log₂ W⌉`, by gates on at most two qubits which read at most one bit each.
`NoisyReads.parity_spacetime_le`: with noisy gates the number of sites times the depth is at least
of order `W * D * log (W * D)`.
`NoisyReads.time_overhead` puts them together: on `O(W)` sites the depth grows by a factor of order
`log (W * D)`, for every `D ≥ ⌈log₂ W⌉`.

## Source and scope

Q. T. Nguyen and C. A. Pattison, *Quantum fault tolerance with constant-space and logarithmic-time
overheads*, arXiv:2411.03632, Outlook: "We suspect that the classical functions witnessing the
`Ω(log W)` classical FT overhead lower bound in [Gács–Gál] can be extended to the setting of FTQC
without auxiliary classical computation." The theorem confirms this for the parity.
S. Han and Z. Liu, arXiv:2609.28461, achieve constant space and `O(log)` time overhead.

The input is a classical string, and the noisy circuit reads it only through its noisy gates, a
bounded number of bits per gate. One can also think of `W * D` unknown gates, each either the
identity or a bit flip, which can be applied any number of times, but only with noise. This is the
setting without a noiseless classical computer that knows the input: such a computer could find the
parity alone. Everything that does not read the input may be noiseless and instantaneous. The noise
replaces the sites of a gate by the maximally mixed state with probability `p`; the bound does not
apply to erasures whose positions are heralded.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace NoisyReads

variable {ι α V : Type*} [DecidableEq V]

/-- Add `c` and the bits of the sites in `S` to the bit of the site `i`. -/
def shear (i : V) (S : Finset V) (c : ZMod 2) (s : V → ZMod 2) : V → ZMod 2 :=
  Function.update s i (s i + (c + ∑ j ∈ S, s j))

theorem shear_of_ne {i v : V} (h : v ≠ i) (S : Finset V) (c : ZMod 2) (s : V → ZMod 2) :
    shear i S c s v = s v := Function.update_of_ne h _ _

theorem shear_self (i : V) (S : Finset V) (c : ZMod 2) (s : V → ZMod 2) :
    shear i S c s i = s i + (c + ∑ j ∈ S, s j) := Function.update_self _ _ _

theorem shear_shear {i : V} {S : Finset V} (hi : i ∉ S) (c : ZMod 2) (s : V → ZMod 2) :
    shear i S c (shear i S c s) = s := by
  funext v
  by_cases hv : v = i
  · subst hv
    rw [shear_self, shear_self, sum_congr rfl fun j hj =>
      shear_of_ne (ne_of_mem_of_not_mem hj hi) S c s, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rw [shear_of_ne hv, shear_of_ne hv]

/-- The unitary channel of the permutation `shear i S c` of the computational basis. -/
def shearMap (i : V) (S : Finset V) (c : ZMod 2) :
    Matrix (V → ZMod 2) (V → ZMod 2) ℂ →ₗ[ℂ] Matrix (V → ZMod 2) (V → ZMod 2) ℂ where
  toFun ρ := ρ.submatrix (shear i S c) (shear i S c)
  map_add' ρ σ := by ext u w; rfl
  map_smul' r ρ := by ext u w; rfl

theorem shearMap_apply (i : V) (S : Finset V) (c : ZMod 2)
    (ρ : Matrix (V → ZMod 2) (V → ZMod 2) ℂ) (u w : V → ZMod 2) :
    shearMap i S c ρ u w = ρ (shear i S c u) (shear i S c w) := rfl

theorem shearMap_single {i : V} {S : Finset V} (hi : i ∉ S) (c : ZMod 2) (s : V → ZMod 2)
    [DecidableEq (V → ZMod 2)] : shearMap i S c (single s s 1) =
      single (shear i S c s) (shear i S c s) 1 := by
  ext u v
  simp only [shearMap_apply, single_apply]
  have h : ∀ u, s = shear i S c u ↔ shear i S c s = u := fun u =>
    ⟨fun h => by rw [h, shear_shear hi], fun h => by rw [← h, shear_shear hi]⟩
  simp only [h]

theorem actsOn_shearMap {i : V} {S : Finset V} (hi : i ∉ S) (c : ZMod 2) :
    ActsOn (insert i S) (shearMap i S c) where
  pos ρ hρ := hρ.submatrix _
  reduced_eq ρ := by
    set A := insert i S with hA
    let e : ({v // v ∈ A} → ZMod 2) → V → ZMod 2 := fun a v => if h : v ∈ A then a ⟨v, h⟩ else 0
    let g : ({v // v ∈ A} → ZMod 2) → {v // v ∈ A} → ZMod 2 := fun a v => shear i S c (e a) v
    have he : ∀ a, e (g a) = shear i S c (e a) := fun a => by
      funext v
      by_cases hv : v ∈ A
      · simp [e, g, hv]
      · rw [shear_of_ne (fun h => hv (by rw [h]; exact mem_insert_self i S))]
        simp [e, hv]
    have hg : Function.Involutive g := fun a => by
      funext v
      change shear i S c (e (g a)) v = a v
      rw [he, shear_shear hi]
      simp [e]
    have hcut : ∀ a w, shear i S c ((cut A).symm (a, w)) = (cut A).symm (g a, w) := by
      intro a w
      have h1 : ∀ v ∈ A, (cut (X := ZMod 2) A).symm (a, w) v = e a v := fun v hv => by
        simp [cut, e, hv]
      funext v
      by_cases hv : v ∈ A
      · have h2 : (cut (X := ZMod 2) A).symm (g a, w) v = shear i S c (e a) v := by
          simp [cut, g, hv]
        rw [h2]
        by_cases hvi : v = i
        · subst hvi
          rw [shear_self, shear_self, h1 v hv,
            sum_congr rfl fun j hj => h1 j (mem_insert_of_mem hj)]
        · rw [shear_of_ne hvi, shear_of_ne hvi, h1 v hv]
      · rw [shear_of_ne (fun h => hv (by rw [h]; exact mem_insert_self i S))]
        simp [cut, hv]
    ext u w
    simp only [reduced, partialTraceLeft_apply, submatrix_apply, shearMap_apply, hcut]
    exact Equiv.sum_comp hg.toPerm fun a => ρ ((cut A).symm (a, u)) ((cut A).symm (a, w))

/-- The gate that adds `c x` and the bits of the sites in `S` to the bit of the site `i`, as a
gate without noise. -/
theorem isScrambledGate_shearMap {i : V} {S : Finset V} (hi : i ∉ S) {I : Finset ι}
    {c : (ι → α) → ZMod 2} (hc : ∀ x y, (∀ j ∈ I, x j = y j) → c x = c y) :
    IsScrambledGate 0 (insert i S) I fun x => shearMap i S (c x) where
  congr x y h := by rw [hc x y h]
  gate x := ⟨_, actsOn_shearMap hi (c x), by simp⟩

section Tree

variable [Fintype V] {D : ℕ}

/-- The gate that reads the bit `(i, j)` of the input into the site `i`. -/
def readGate (i : V) (j : Fin D) (next : Protocol (V × Fin D) Bool (V → ZMod 2)) :
    Protocol (V × Fin D) Bool (V → ZMod 2) :=
  .read {(i, j)} (fun x => shearMap i ∅ (bit (x (i, j)))) next

/-- The controlled-NOT gate from the site `v` to the site `i`. -/
def cnotGate (i v : V) (next : Protocol (V × Fin D) Bool (V → ZMod 2)) :
    Protocol (V × Fin D) Bool (V → ZMod 2) :=
  .read ∅ (fun _ => shearMap i {v} 0) next

theorem accept_readGate (i : V) (j : Fin D) (next : Protocol (V × Fin D) Bool (V → ZMod 2))
    (x : V × Fin D → Bool) (s : V → ZMod 2) :
    (readGate i j next).accept x (single s s 1) =
      next.accept x (single (shear i ∅ (bit (x (i, j))) s) (shear i ∅ (bit (x (i, j))) s) 1) := by
  simp only [Protocol.accept, readGate, Protocol.val, disjoint_empty_right, ite_true,
    shearMap_single (notMem_empty i)]

theorem accept_cnotGate {i v : V} (h : i ≠ v) (next : Protocol (V × Fin D) Bool (V → ZMod 2))
    (x : V × Fin D → Bool) (s : V → ZMod 2) :
    (cnotGate i v next).accept x (single s s 1) =
      next.accept x (single (shear i {v} 0 s) (shear i {v} 0 s) 1) := by
  simp only [Protocol.accept, cnotGate, Protocol.val, disjoint_empty_right, ite_true,
    shearMap_single (notMem_singleton.2 h)]

theorem isCircuit_readGate {i : V} {j : Fin D} {next : Protocol (V × Fin D) Bool (V → ZMod 2)}
    {t : ℕ} {b : V → ℕ} (ht : t < b i)
    (h : next.IsCircuit 0 1 2 fun v => if v = i then t else b v) :
    (readGate i j next).IsCircuit 0 1 2 b := by
  refine ⟨by simp, {i}, singleton_nonempty i, by simp,
    isScrambledGate_shearMap (notMem_empty i) fun x y hxy => ?_, t, by simpa using ht, ?_⟩
  · rw [hxy _ (mem_singleton_self _)]
  · simpa using h

theorem isCircuit_cnotGate {i v : V} (hiv : i ≠ v)
    {next : Protocol (V × Fin D) Bool (V → ZMod 2)} {t : ℕ} {b : V → ℕ}
    (hi : t < b i) (hv : t < b v)
    (h : next.IsCircuit 0 1 2 fun w => if w = i ∨ w = v then t else b w) :
    (cnotGate i v next).IsCircuit 0 1 2 b := by
  refine ⟨by simp, {i, v}, insert_nonempty _ _, card_le_two,
    isScrambledGate_shearMap (notMem_singleton.2 hiv) fun _ _ _ => rfl, t, ?_, ?_⟩
  · simp [hi, hv]
  · simpa using h

/-- Reading the bits `(i, j)`, `j ∈ l`, into the site `i`. -/
theorem exists_reads (i : V) (l : List (Fin D)) :
    ∃ F : Protocol (V × Fin D) Bool (V → ZMod 2) → Protocol (V × Fin D) Bool (V → ZMod 2),
      (∀ next t b, t + l.length ≤ b i → (next.IsCircuit 0 1 2 fun v => if v = i then t else b v) →
        (F next).IsCircuit 0 1 2 b) ∧ (∀ next, next.GatesOnly → (F next).GatesOnly) ∧
      ∀ next x s, (F next).accept x (single s s 1) =
        next.accept x (single (shear i ∅ (l.map fun j => bit (x (i, j))).sum s)
          (shear i ∅ (l.map fun j => bit (x (i, j))).sum s) 1) := by
  induction l with
  | nil =>
    refine ⟨id, fun next t b ht h => h.mono fun v => ?_, fun _ h => h, fun next x s => ?_⟩
    · split_ifs with hv
      · rw [hv]; simpa using ht
      · exact le_rfl
    · have : shear i ∅ 0 s = s := by simp [shear]
      simp [this]
  | cons j l ih =>
    obtain ⟨F, h1, h0, h2⟩ := ih
    refine ⟨fun next => readGate i j (F next), fun next t b ht h => ?_, h0, fun next x s => ?_⟩
    · rw [List.length_cons] at ht
      refine isCircuit_readGate (t := t + l.length) (by omega) (h1 next t _ (by simp) ?_)
      convert h using 2 with v
      split_ifs <;> rfl
    · rw [accept_readGate, h2]
      have : shear i ∅ (l.map fun j => bit (x (i, j))).sum (shear i ∅ (bit (x (i, j))) s) =
          shear i ∅ ((j :: l).map fun j => bit (x (i, j))).sum s := by
        simp [shear, add_assoc]
      rw [this]

/-- Reading the bits of the sites in `S` and collecting their sum at the site `i`, in depth
`D + L` if `#S ≤ 2 ^ L`. -/
theorem exists_tree (L : ℕ) (S : Finset V) (hS : #S ≤ 2 ^ L) {i : V} (hi : i ∈ S) :
    ∃ F : Protocol (V × Fin D) Bool (V → ZMod 2) → Protocol (V × Fin D) Bool (V → ZMod 2),
      (∀ next t b, (∀ v ∈ S, t + D + L ≤ b v) →
        (next.IsCircuit 0 1 2 fun v => if v ∈ S then t else b v) → (F next).IsCircuit 0 1 2 b) ∧
      (∀ next, next.GatesOnly → (F next).GatesOnly) ∧
      ∀ next x s, (∀ v ∈ S, s v = 0) → ∃ s' : V → ZMod 2, (∀ v ∉ S, s' v = s v) ∧
        s' i = ∑ v ∈ S, ∑ j, bit (x (v, j)) ∧
        (F next).accept x (single s s 1) = next.accept x (single s' s' 1) := by
  induction L generalizing S i with
  | zero =>
    obtain rfl : S = {i} := by
      obtain ⟨v, rfl⟩ := card_eq_one.1 (le_antisymm (by simpa using hS) (card_pos.2 ⟨i, hi⟩))
      rw [mem_singleton.1 hi]
    obtain ⟨F, h1, h0, h2⟩ := exists_reads (D := D) i (List.finRange D)
    refine ⟨F, fun next t b hb h => h1 next t b (by simpa using hb) (by simpa using h), h0,
      fun next x s hs => ⟨_, fun v hv => shear_of_ne (by simpa using hv) _ _ _, ?_, h2 next x s⟩⟩
    rw [shear_self, hs i hi, sum_singleton, sum_empty, zero_add, add_zero]
    exact (List.sum_ofFn (f := fun j => bit (x (i, j)))).symm ▸ by rw [List.ofFn_eq_map]
  | succ L ih =>
    by_cases hS' : #S ≤ 2 ^ L
    · obtain ⟨F, h1, h0, h2⟩ := ih S hS' hi
      exact ⟨F, fun next t b hb h => h1 next t b (fun v hv => by have := hb v hv; omega) h, h0, h2⟩
    have hc : 2 ^ L ≤ #(S.erase i) := by rw [card_erase_of_mem hi]; omega
    obtain ⟨S₂, hS₂, hcard⟩ := exists_subset_card_eq hc
    obtain ⟨v, hv⟩ : S₂.Nonempty := card_pos.1 (by rw [hcard]; positivity)
    have hi₂ : i ∉ S₂ := fun h => notMem_erase i S (hS₂ h)
    have hS₂S : S₂ ⊆ S := hS₂.trans (erase_subset i S)
    have hiv : i ≠ v := fun h => hi₂ (h ▸ hv)
    obtain ⟨F₁, h1, h0, h1'⟩ := ih (S \ S₂) (by
      rw [card_sdiff_of_subset hS₂S, hcard]; rw [pow_succ] at hS; omega)
      (mem_sdiff.2 ⟨hi, hi₂⟩)
    obtain ⟨F₂, h2, h0', h2'⟩ := ih S₂ hcard.le hv
    refine ⟨fun next => F₁ (F₂ (cnotGate i v next)), fun next t b hb h => ?_,
      fun next h => h0 _ (h0' (cnotGate i v next) h), fun next x s hs => ?_⟩
    · refine h1 _ (t + 1) b (fun w hw => by have := hb w (mem_sdiff.1 hw).1; omega)
        (h2 _ (t + 1) _ (fun w hw => ?_) ?_)
      · have := hb w (hS₂S hw)
        simp only [mem_sdiff, hw, not_true, and_false, ite_false]
        omega
      · refine isCircuit_cnotGate (t := t) hiv ?_ ?_ (h.mono fun w => ?_)
        · simp [hi, hi₂]
        · simp [hv]
        · by_cases hw : w ∈ S
          · by_cases hw₂ : w ∈ S₂ <;> simp only [hw, hw₂, mem_sdiff, ite_true, not_true, and_false,
              not_false_eq_true, and_self] <;> split_ifs <;> omega
          · have hw₂ : w ∉ S₂ := fun h => hw (hS₂S h)
            have hwi : w ≠ i := fun h => hw (h ▸ hi)
            have hwv : w ≠ v := fun h => hw₂ (h ▸ hv)
            simp [hw, hw₂, hwi, hwv]
    · obtain ⟨s₁, a1, b1, c1⟩ := h1' (F₂ (cnotGate i v next)) x s fun w hw =>
        hs w (mem_sdiff.1 hw).1
      obtain ⟨s₂, a2, b2, c2⟩ := h2' (cnotGate i v next) x s₁ fun w hw => by
        rw [a1 w (fun h => (mem_sdiff.1 h).2 hw), hs w (hS₂S hw)]
      refine ⟨shear i {v} 0 s₂, fun w hw => ?_, ?_, ?_⟩
      · rw [shear_of_ne (fun h => hw (by rw [h]; exact hi)), a2 w (fun h => hw (hS₂S h)),
          a1 w (fun h => hw (mem_sdiff.1 h).1)]
      · rw [shear_self, zero_add, sum_singleton, a2 i hi₂, b1, b2, sum_sdiff hS₂S]
      · rw [c1, c2, accept_cnotGate hiv]

end Tree

section Overhead

variable {W D : ℕ}

/-- **The parity of `W * D` bits is computed by a noiseless circuit on `W` qubits in depth
`D + ⌈log₂ W⌉`**: `D` layers read the bits, each into its own qubit, and a tree of controlled-NOT
gates adds the qubits. All gates act on at most two qubits and read at most one input bit. -/
theorem exists_parity_circuit (hW : 0 < W) :
    ∃ P : Protocol (Fin W × Fin D) Bool (Fin W → ZMod 2),
      P.IsCircuit 0 1 2 (fun _ => D + Nat.clog 2 W) ∧ P.GatesOnly ∧
        Computes P (single 0 0 1) parity 0 := by
  obtain ⟨F, h1, h0, h2⟩ := exists_tree (D := D) (Nat.clog 2 W) (univ : Finset (Fin W))
    (by simpa using Nat.le_pow_clog one_lt_two W) (mem_univ ⟨0, hW⟩)
  set E : Matrix (Fin W → ZMod 2) (Fin W → ZMod 2) ℂ :=
    diagonal fun s => if s ⟨0, hW⟩ = 1 then 1 else 0 with hE
  refine ⟨F (.done E), h1 _ 0 _ (fun v _ => by simp) ⟨?_, ?_⟩, h0 _ trivial, fun x => ?_⟩
  · refine PosSemidef.diagonal fun s => ?_
    dsimp only
    split_ifs <;> simp
  · rw [hE, ← diagonal_one, diagonal_sub]
    refine PosSemidef.diagonal fun s => ?_
    dsimp only
    split_ifs <;> simp
  · obtain ⟨s, -, hs, h3⟩ := h2 (.done E) x 0 fun _ _ => rfl
    have h4 : s ⟨0, hW⟩ = ∑ i, bit (x i) := by rw [hs, Fintype.sum_prod_type]
    have h5 : (Protocol.done E : Protocol (Fin W × Fin D) Bool _).accept x (single s s 1) =
        if ∑ i, bit (x i) = 1 then 1 else 0 := by
      simp only [Protocol.accept, Protocol.val, zero_mul, add_zero, hE, ← h4]
      rw [trace_mul_single]
      split_ifs with h <;> simp [h]
    rw [h3, h5]
    unfold parity
    by_cases h : ∑ i, bit (x i) = 1 <;> simp [h]

/-- **Noisy circuits for the parity need logarithmically more space-time.** Let a circuit of depth
`T` on the sites `V`, of local dimension `|X|`, compute the parity of `W * D` bits with error at
most `δ`. If each gate reads at most `k` input bits, acts on at most `a` sites and scrambles them
with probability `p`, then `|V| * T` is at least of order `W * D * log (W * D)`. -/
theorem parity_spacetime_le {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Nonempty X] {p δ : ℝ} {k a T : ℕ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hk : 0 < k) (hδ0 : 0 ≤ δ)
    (hδ : δ < 1 / 2) {P : Protocol (Fin W × Fin D) Bool (V → X)}
    (hP : P.IsCircuit p k a fun _ => T) {ρ : Matrix (V → X) (V → X) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hf : Computes P ρ parity δ) :
    (1 - 2 * δ) ^ 2 / 6 * (W * D) * Real.log ((1 - 2 * δ) ^ 2 * (W * D)) ≤
      k * (Fintype.card V * T) * Real.log (k * ((Fintype.card X : ℝ) ^ a) ^ 2 / p) := by
  have := circuit_influence_le hp0 hp1 hk hδ0 hδ hP hρ hρ1 hf
  rwa [influence_parity, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    at this

/-- **Constant space overhead forces a logarithmic time overhead.** For all `W` and
`D ≥ ⌈log₂ W⌉` there is a noiseless circuit of one- and two-qubit gates on `W` qubits, of depth
`D + ⌈log₂ W⌉`, such that every noisy circuit for the same function on at most `A * W` sites has
depth `T ≥ c * log (c' * W * D) * (D + ⌈log₂ W⌉)`, where `c` and `c'` depend only on `A`, the error
`δ`, the noise rate `p`, the number `k` of input bits per gate, the number `a` of sites per gate and
the local dimension. The noisy circuit may use noiseless and instantaneous quantum instruments and
classical processing, as long as these do not depend on the input. -/
theorem time_overhead (hW : 0 < W) (hD : 0 < D) (hWD : Nat.clog 2 W ≤ D) :
    ∃ P₀ : Protocol (Fin W × Fin D) Bool (Fin W → ZMod 2),
      P₀.IsCircuit 0 1 2 (fun _ => D + Nat.clog 2 W) ∧ P₀.GatesOnly ∧
      Computes P₀ (single 0 0 1) parity 0 ∧
      ∀ (V X : Type) [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] [Nonempty X]
        (p δ A : ℝ) (k a T : ℕ) (P : Protocol (Fin W × Fin D) Bool (V → X))
        (ρ : Matrix (V → X) (V → X) ℂ), 0 < p → p ≤ 1 → 0 < k → 0 ≤ δ → δ < 1 / 2 →
        (Fintype.card V : ℝ) ≤ A * W → P.IsCircuit p k a (fun _ => T) → ρ.PosSemidef →
        ρ.trace = 1 → Computes P ρ parity δ →
        (1 - 2 * δ) ^ 2 * Real.log ((1 - 2 * δ) ^ 2 * (W * D)) * ((D + Nat.clog 2 W : ℕ) : ℝ) ≤
          12 * k * A * Real.log (k * ((Fintype.card X : ℝ) ^ a) ^ 2 / p) * T := by
  obtain ⟨P₀, h1, h0, h2⟩ := exists_parity_circuit (D := D) hW
  refine ⟨P₀, h1, h0, h2, ?_⟩
  intro V X _ _ _ _ _ p δ A k a T P ρ hp0 hp1 hk hδ0 hδ hV hP hρ hρ1 hf
  have key := parity_spacetime_le hp0 hp1 hk hδ0 hδ hP hρ hρ1 hf
  have hW' : (0 : ℝ) < W := Nat.cast_pos.2 hW
  have hD' : (0 : ℝ) < D := Nat.cast_pos.2 hD
  have hX : (1 : ℝ) ≤ Fintype.card X := Nat.one_le_cast.2 Fintype.card_pos
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hl : 0 ≤ Real.log (k * ((Fintype.card X : ℝ) ^ a) ^ 2 / p) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hp0, one_mul]
    have : (1 : ℝ) ≤ ((Fintype.card X : ℝ) ^ a) ^ 2 := one_le_pow₀ (one_le_pow₀ hX)
    nlinarith
  set l := Real.log (k * ((Fintype.card X : ℝ) ^ a) ^ 2 / p)
  set m := Real.log ((1 - 2 * δ) ^ 2 * (W * D))
  have hA : 0 ≤ A := by
    have : 0 ≤ A * W := (Nat.cast_nonneg _).trans hV
    exact nonneg_of_mul_nonneg_left this hW'
  have hR : 0 ≤ 12 * k * A * l * T := by positivity
  rcases le_or_gt m 0 with hm | hm
  · refine le_trans ?_ hR
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hm)
      (Nat.cast_nonneg _)
  · have h3 : (k : ℝ) * (Fintype.card V * T) * l ≤ k * (A * W * T) * l := by gcongr
    have h4 : (1 - 2 * δ) ^ 2 * m * D ≤ 6 * k * A * l * T := by
      refine le_of_mul_le_mul_left ?_ hW'
      linarith [key.trans h3]
    have h5 : ((D + Nat.clog 2 W : ℕ) : ℝ) ≤ 2 * D := by exact_mod_cast (by omega)
    calc (1 - 2 * δ) ^ 2 * m * ((D + Nat.clog 2 W : ℕ) : ℝ)
        ≤ (1 - 2 * δ) ^ 2 * m * (2 * D) := by gcongr
      _ ≤ 12 * k * A * l * T := by linarith

end Overhead

end NoisyReads

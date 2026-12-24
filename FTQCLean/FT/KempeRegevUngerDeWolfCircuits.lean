/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.KempeRegevUngerDeWolf

/-!
# Kempe-Regev-Unger-de Wolf: one-qubit channels, non-layered circuits and CNOT circuits

`FTQCLean.FT.KempeRegevUngerDeWolf` proves the upper bound of Kempe, Regev, Unger and de Wolf
on the threshold (Gottesman, Section 16.4, titled only in the 2026 draft) for layered circuits in
which every qubit is depolarized at every level and the gates are unitaries. This file completes
the model of the paper:

* **one-qubit gates are arbitrary qubit channels**, with or without noise (Lemma 8 of the paper
  and Case 2 of Lemma 7);
* **circuits need not be layered**: the gates act one after the other, each with depolarizing
  noise on its own input qubits, and the invariant is indexed by the *depth* of each wire
  (`dist` in the paper, the consistent sets of Section 3);
* **probabilistic mixtures of gates** (Observation 6);
* **circuits whose only multi-qubit gate is the `CNOT`** forget their input as soon as the
  depolarizing strength exceeds `1 - 1 / √2 ≈ 29.3%` (Section 4 of the paper).

## One-qubit maps (Lemma 8)

A linear map `G` on the operators of the register is a *one-qubit map on `i` with parameter `β`*
(`KRUW.IsQubitMap`) if it commutes with the twirls of the other qubits, does not change the
partial trace over `i` (`twirl i ∘ G = twirl i`, trace preservation on `i`), and
`‖G Y‖² ≤ 2 (1 - β) ‖twirl_i Y‖² + β ‖Y‖²` for every `Y`, with `0 ≤ β ≤ 1`. In the Pauli basis of
qubit `i` the last condition is the inequality of Lemma 8,
`δ'(X)² + δ'(Y)² + δ'(Z)² ≤ (1 - β) δ(I)² + β (δ(X)² + δ(Y)² + δ(Z)²)`, applied to every Pauli
string of the other qubits. The class contains

* conjugation by a one-qubit unitary, with `β = 1` (`KRUW.isQubitMap_conj`);
* depolarizing noise, with `β = (1 - q) ^ 2` (`KRUW.isQubitMap_depolSite`);
* the maps `J` of Ruskai, Szarek and Werner (`KRUW.rswCore`): in the Pauli basis
  `I ↦ I + t Z`, `X ↦ λ₁ X`, `Y ↦ λ₂ Y`, `Z ↦ λ₁ λ₂ Z`, for `|λ₁|, |λ₂| ≤ 1` and
  `t ^ 2 ≤ (1 - λ₁ ^ 2) (1 - λ₂ ^ 2)`, with `β = max λ₁² λ₂²` (`KRUW.isQubitMap_rswCore`, the
  Cauchy-Schwarz step of the paper's proof); among them the reset to `|0⟩`
  (`λ₁ = λ₂ = 0`, `t = 1`) and amplitude damping (`λ₁ = λ₂ = √(1 - γ)`, `t = γ`);

and it is closed under composition (`KRUW.IsQubitMap.comp`, `β = β₁ β₂`) and convex combination
(`KRUW.isQubitMap_sum`, the average of the `β`s). Hence every map `∑ₖ wₖ U₁ₖ ∘ Jₖ ∘ U₂ₖ` is in
the class (`KRUW.isQubitMap_rswHull`). By the characterization of qubit channels of Ruskai,
Szarek and Werner, which the paper cites and which is not formalized here, every qubit channel
is of this form; this is exactly the paper's proof of Lemma 8.

## The invariant with depths (Lemma 7)

A *depth function* `d : ι → ℕ` records for each wire the number of noisy gates in its past (the
`dist` of the paper). `KRUW.DepthBound c θ d X` says that `X` is traceless and
`L_V(X) ≤ c 2^|V| θ^m` for every set `V` of qubits all of depth at least `m`. A step `Φ`
*preserves the bound* from `d` to `d'` (`KRUW.Preserves`) if it maps every `X` bounded at `d`
to one bounded at `d'`, for every `c ≥ 0`:

* `KRUW.preserves_noisyGate`: a unitary on a set `A` of at most `k` qubits after depolarizing
  noise of strength `q` on `A`, if `(1 + (1 - q) ^ 2) ^ k ≤ 2 θ`, raises the depth of the qubits
  of `A` to at most one plus the least depth on `A` (Case 1 of the paper);
* `KRUW.preserves_qubitMap`: a noise-free one-qubit map changes no depth;
* `KRUW.preserves_noisyQubitMap`: a one-qubit map followed by depolarizing noise of strength
  `q₁` raises the depth of its qubit by one if `1 + (1 - q₁) ^ 2 ≤ 2 θ` (Case 2 of the paper);
* `KRUW.preserves_sum`: probabilistic mixtures of steps (Observation 6);
* `KRUW.preserves_noisyLayer`: the levels of `FTQCLean.FT.KempeRegevUngerDeWolf` (noise on every
  qubit and a layer with norm light cone factor `k`) raise every depth by one;
* `KRUW.preserves_noisyCNOT` (**Section 4**): a `CNOT` after depolarizing noise on its two
  qubits, if `(1 + (1 - q) ^ 2) / 2 + (1 - q) ^ 4 ≤ θ`. The `CNOT` permutes the Pauli strings of
  its qubits without mapping `I ⊗ P` with `P ≠ I` to a string trivial on the target, or `P ⊗ I`
  to a string trivial on the control (`KRUW.twirl_target_cnot_conj_eq_zero`,
  `KRUW.twirl_control_cnot_conj_eq_zero`), which removes one term from the bound.

## Results

* `KRUW.sq_sub_le_of_preserves`: **Theorem 1 for arbitrary circuits**: if every step of a circuit
  preserves the bound, then for any two input states and every test on output qubits `S` of
  depth at least `m`, the squared difference of the probabilities is at most
  `2 ^ (|S| + 1) θ ^ m`.
* `KRUW.sq_sub_le_of_layers_qubitMaps`: the layered model of `FTQCLean.FT.KempeRegevUngerDeWolf`
  with arbitrary noise-free one-qubit maps between the levels.
* `KRUW.Gate`, `KRUW.circuitMap`, `KRUW.depthAfter`, `KRUW.sq_sub_le_circuit`: **non-layered
  circuits** of noisy `k`-qubit unitaries, noisy `CNOT`s, and noise-free or noisy one-qubit maps,
  with the depth of every wire computed gate by gate.
* `KRUW.noisyGate_threshold`: for gates on at most `k ≥ 2` qubits and
  `q > 1 - √(2 ^ (1 / k) - 1)` there is `θ < 1` with the bound `2 ^ (|S| + 1) θ ^ m` for every
  such circuit (`KRUW.exists_theta_noisyGate`).
* `KRUW.cnot_threshold`: **the `29.3%` bound**: for `q > 1 - 1 / √2` (`KRUW.sq_one_sub_lt_half`;
  every `q ≥ 0.293`, `KRUW.sq_one_sub_lt_half_of_le`), circuits of noisy `CNOT`s, noisy one-qubit
  unitaries and arbitrary one-qubit maps (in particular every map of the Ruskai-Szarek-Werner
  hull) forget their input exponentially in the depth of the output qubits
  (`KRUW.exists_theta_cnot`); `KRUW.cnot_chain_forgets`: a chain of `T` noisy `CNOT`s on two
  qubits has squared bias at most `8 θ ^ T`.

## Not formalized

The Ruskai-Szarek-Werner theorem itself (every qubit channel is a convex combination of maps
`U₁ ∘ J ∘ U₂`) is cited, as in the paper; the class `KRUW.IsQubitMap` is closed under the operations
of that decomposition and contains its building blocks. `FTQCLean.FT.KRUWQubitChannels` shows
directly that every qubit channel is in the class, so the bounds hold for arbitrary qubit channels
without the citation. Mixtures of multi-qubit gates are not a constructor of `Gate`: Observation 6
is proved for one step (`KRUW.preserves_sum`), not built into the circuits. The test bound carries
the factor `2` of `FTQCLean.FT.KempeRegevUngerDeWolf` (from `‖M‖² ≤ 2 ^ n`).

Sources: J. Kempe, O. Regev, F. Unger and R. de Wolf, *Upper bounds on the noise threshold for
fault-tolerant quantum computing*, ICALP 2008, arXiv:0802.1464 (Observation 6, Lemmas 7 and 8,
Section 4); M. B. Ruskai, S. Szarek and E. Werner, *An analysis of completely-positive
trace-preserving maps on M₂*, Linear Algebra Appl. 347 (2002) 159-187; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 16.4 (titled only).
-/

open Matrix Finset FreshAncilla UpperBounds
open scoped ComplexOrder MatrixOrder

namespace KRUW

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Flipping one bit -/

section Flip

omit [Fintype ι] in
theorem flipAt_apply_self (i : ι) (x : ι → ZMod 2) : flipAt i x i = x i + 1 := by
  simp [flipAt]

omit [Fintype ι] in
theorem flipAt_apply_of_ne {i j : ι} (h : j ≠ i) (x : ι → ZMod 2) : flipAt i x j = x j := by
  simp [flipAt, Function.update_of_ne h]

omit [Fintype ι] in
theorem flipAt_comm (i j : ι) (x : ι → ZMod 2) :
    flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  by_cases hij : i = j
  · subst hij; rfl
  funext k
  by_cases hki : k = i
  · subst hki
    rw [flipAt_apply_self, flipAt_apply_of_ne hij, flipAt_apply_of_ne hij, flipAt_apply_self]
  by_cases hkj : k = j
  · subst hkj
    rw [flipAt_apply_of_ne hki, flipAt_apply_self, flipAt_apply_self, flipAt_apply_of_ne hki]
  rw [flipAt_apply_of_ne hki, flipAt_apply_of_ne hkj, flipAt_apply_of_ne hkj,
    flipAt_apply_of_ne hki]

theorem zmod2_add_one_ne (a : ZMod 2) : a + 1 ≠ a := by
  rcases Matrix.zmod_two_cases a with h | h <;> rw [h] <;> decide

theorem zmod2_eq_add_one_of_ne {a b : ZMod 2} (h : a ≠ b) : b = a + 1 := by
  revert a b
  decide

/-- The sign `(-1) ^ c` of a bit. -/
def bitSign (c : ZMod 2) : ℂ := if c = 0 then 1 else -1

theorem bitSign_add_one (c : ZMod 2) : bitSign (c + 1) = -bitSign c := by
  rcases Matrix.zmod_two_cases c with h | h <;> rw [h]
  · change bitSign 1 = -bitSign 0
    simp [bitSign]
  · change bitSign 0 = -bitSign 1
    simp [bitSign]

theorem norm_bitSign (c : ZMod 2) : ‖bitSign c‖ = 1 := by
  unfold bitSign; split_ifs <;> simp

end Flip

/-! ## The symmetric and antisymmetric parts under a bit flip -/

section SymParts

/-- The part of the entry `Y x y` symmetric under flipping the bit `i` of both basis states. -/
noncomputable def symPart (i : ι) (Y : Op ι) (x y : ι → ZMod 2) : ℂ :=
  (Y x y + Y (flipAt i x) (flipAt i y)) / 2

/-- The part of the entry `Y x y` antisymmetric under flipping the bit `i` of both basis states. -/
noncomputable def antiPart (i : ι) (Y : Op ι) (x y : ι → ZMod 2) : ℂ :=
  (Y x y - Y (flipAt i x) (flipAt i y)) / 2

omit [Fintype ι] in
theorem symPart_flip (i : ι) (Y : Op ι) (x y : ι → ZMod 2) :
    symPart i Y (flipAt i x) (flipAt i y) = symPart i Y x y := by
  simp only [symPart, flipAt_flipAt]; ring

omit [Fintype ι] in
theorem antiPart_flip (i : ι) (Y : Op ι) (x y : ι → ZMod 2) :
    antiPart i Y (flipAt i x) (flipAt i y) = -antiPart i Y x y := by
  simp only [antiPart, flipAt_flipAt]; ring

omit [Fintype ι] in
/-- On the pairs of basis states agreeing at `i`, the twirl of `i` is the symmetric part. -/
theorem twirl_apply_eq_symPart (i : ι) (Y : Op ι) (x y : ι → ZMod 2) :
    twirl i Y x y = if x i = y i then symPart i Y x y else 0 := by
  rw [twirl_apply]
  split_ifs with h
  · simp only [avg, symPart]
    rw [sum_zmod2_from (x i), update_self_eq, h, update_self_eq]
    simp only [flipAt, ← h]
    ring
  · rfl

/-- **Parallelogram identity**: the Hilbert-Schmidt norm splits into the symmetric and
antisymmetric parts under the flip of bit `i`. -/
theorem hsNormSq_eq_sum_symPart (i : ι) (Y : Op ι) :
    hsNormSq Y = ∑ x, ∑ y, (Complex.normSq (symPart i Y x y) +
      Complex.normSq (antiPart i Y x y)) := by
  have hpt : ∀ x y, Complex.normSq (symPart i Y x y) + Complex.normSq (antiPart i Y x y) =
      (Complex.normSq (Y x y) + Complex.normSq (Y (flipAt i x) (flipAt i y))) / 2 := by
    intro x y
    simp only [symPart, antiPart, Complex.normSq_div, Complex.normSq_add, Complex.normSq_sub]
    norm_num [Complex.normSq_apply]
    ring
  simp only [hpt, ← sum_div, sum_add_distrib]
  have hflip : ∑ x, ∑ y, Complex.normSq (Y (flipAt i x) (flipAt i y)) = hsNormSq Y := by
    rw [hsNormSq]
    rw [← sum_flipAt i fun x => ∑ y, Complex.normSq (Y x y)]
    exact sum_congr rfl fun x _ => sum_flipAt i fun y => Complex.normSq (Y (flipAt i x) y)
  rw [hflip, hsNormSq]
  ring

/-- The norm of the twirl of `i` is the sum of the squared symmetric parts on the pairs of basis
states agreeing at `i`. -/
theorem hsNormSq_twirl_eq_sum (i : ι) (Y : Op ι) :
    hsNormSq (twirl i Y) = ∑ x, ∑ y,
      if x i = y i then Complex.normSq (symPart i Y x y) else 0 := by
  simp only [hsNormSq, twirl_apply_eq_symPart]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

end SymParts

/-! ## One-qubit maps -/

section QubitMap

/-- **A one-qubit map on the qubit `i` with parameter `β`**: a linear map that commutes with the
twirls of the other qubits, keeps the partial trace over `i` (`twirl i ∘ G = twirl i`), and
satisfies the inequality of Lemma 8 of Kempe, Regev, Unger and de Wolf,
`‖G Y‖² ≤ 2 (1 - β) ‖twirl_i Y‖² + β ‖Y‖²`, with `0 ≤ β ≤ 1`. -/
structure IsQubitMap (i : ι) (β : ℝ) (G : Op ι →ₗ[ℂ] Op ι) : Prop where
  map_twirl : ∀ j, j ≠ i → ∀ X, G (twirl j X) = twirl j (G X)
  twirl_map : ∀ X, twirl i (G X) = twirl i X
  nonneg : 0 ≤ β
  le_one : β ≤ 1
  hsNormSq_le : ∀ X, hsNormSq (G X) ≤ 2 * (1 - β) * hsNormSq (twirl i X) + β * hsNormSq X

namespace IsQubitMap

variable {i : ι} {β : ℝ} {G : Op ι →ₗ[ℂ] Op ι}

theorem trace_map (h : IsQubitMap i β G) (X : Op ι) : (G X).trace = X.trace := by
  rw [← trace_twirl i (G X), h.twirl_map, trace_twirl]

theorem map_twirlSet (h : IsQubitMap i β G) {S : Finset ι} (hS : i ∉ S) (X : Op ι) :
    G (twirlSet S X) = twirlSet S (G X) := by
  induction S using Finset.induction_on generalizing X with
  | empty => simp
  | insert j S hj ih =>
    have hji : j ≠ i := fun e => hS (e ▸ mem_insert_self j S)
    rw [twirlSet_insert hj, twirlSet_insert hj, ih (fun h' => hS (mem_insert_of_mem h')),
      h.map_twirl j hji]

theorem twirlSet_map_of_mem (h : IsQubitMap i β G) {S : Finset ι} (hS : i ∈ S) (X : Op ι) :
    twirlSet S (G X) = twirlSet S X := by
  rw [← insert_erase hS, twirlSet_insert (notMem_erase i S), twirlSet_insert (notMem_erase i S),
    h.twirl_map]

/-- A one-qubit map on a qubit outside `V` does not change the local norm on `V`. -/
theorem localNormSq_map_of_notMem (h : IsQubitMap i β G) {V : Finset ι} (hV : i ∉ V)
    (X : Op ι) : localNormSq V (G X) = localNormSq V X := by
  rw [localNormSq, localNormSq, h.twirlSet_map_of_mem (mem_compl.2 hV)]

/-- **Lemma 8 seen from a set of qubits**: for `i ∈ V`,
`L_V(G X) ≤ 2 (1 - β) L_{V \ {i}}(X) + β L_V(X)`. -/
theorem localNormSq_map_le (h : IsQubitMap i β G) {V : Finset ι} (hV : i ∈ V) (X : Op ι) :
    localNormSq V (G X) ≤
      2 * (1 - β) * localNormSq (V.erase i) X + β * localNormSq V X := by
  have hc : (V.erase i)ᶜ = insert i Vᶜ := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [localNormSq, localNormSq, localNormSq, ← h.map_twirlSet (fun h' => mem_compl.1 h' hV), hc,
    twirlSet_insert (fun h' => mem_compl.1 h' hV), ← twirl_twirlSet]
  exact h.hsNormSq_le _

/-- **Composition**: one-qubit maps on the same qubit compose, with `β = β₁ β₂`. -/
theorem comp {β₁ β₂ : ℝ} {G₁ G₂ : Op ι →ₗ[ℂ] Op ι} (h₁ : IsQubitMap i β₁ G₁)
    (h₂ : IsQubitMap i β₂ G₂) : IsQubitMap i (β₂ * β₁) (G₂ ∘ₗ G₁) where
  map_twirl j hj X := by
    simp only [LinearMap.comp_apply]
    rw [h₁.map_twirl j hj, h₂.map_twirl j hj]
  twirl_map X := by
    simp only [LinearMap.comp_apply]
    rw [h₂.twirl_map, h₁.twirl_map]
  nonneg := mul_nonneg h₂.nonneg h₁.nonneg
  le_one := by nlinarith [h₁.nonneg, h₂.nonneg, h₁.le_one, h₂.le_one]
  hsNormSq_le X := by
    simp only [LinearMap.comp_apply]
    have e1 := h₂.hsNormSq_le (G₁ X)
    have e2 := h₁.hsNormSq_le X
    rw [h₁.twirl_map] at e1
    have hb := h₂.nonneg
    nlinarith

end IsQubitMap

/-- **Convex combinations** of one-qubit maps on the same qubit are one-qubit maps, with the
average parameter. -/
theorem isQubitMap_sum {κ : Type} [Fintype κ] {i : ι} {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hw1 : ∑ k, w k = 1) {β : κ → ℝ} {G : κ → Op ι →ₗ[ℂ] Op ι}
    (hG : ∀ k, IsQubitMap i (β k) (G k)) :
    IsQubitMap i (∑ k, w k * β k) (∑ k, (w k : ℂ) • G k) where
  map_twirl j hj X := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact sum_congr rfl fun k _ => by rw [(hG k).map_twirl j hj]
  twirl_map X := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      (hG _).twirl_map, ← sum_smul]
    rw [← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]
  nonneg := sum_nonneg fun k _ => mul_nonneg (hw k) (hG k).nonneg
  le_one := by
    calc ∑ k, w k * β k ≤ ∑ k, w k * 1 :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hG k).le_one (hw k)
      _ = 1 := by simp [hw1]
  hsNormSq_le X := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    calc hsNormSq (∑ k, (w k : ℂ) • G k X) ≤ ∑ k, w k * hsNormSq (G k X) :=
          hsNormSq_sum_le hw hw1 _
      _ ≤ ∑ k, w k * (2 * (1 - β k) * hsNormSq (twirl i X) + β k * hsNormSq X) :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ((hG k).hsNormSq_le X) (hw k)
      _ = 2 * (1 - ∑ k, w k * β k) * hsNormSq (twirl i X) + (∑ k, w k * β k) * hsNormSq X := by
          have e : ∀ k, w k * (2 * (1 - β k) * hsNormSq (twirl i X) + β k * hsNormSq X) =
              2 * hsNormSq (twirl i X) * w k - 2 * hsNormSq (twirl i X) * (w k * β k) +
                hsNormSq X * (w k * β k) := fun k => by ring
          rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_sub_distrib, ← mul_sum,
            ← mul_sum, ← mul_sum, hw1]
          ring

/-- Conjugation by an operator, as a linear map. -/
noncomputable def conjMap (U : Op ι) : Op ι →ₗ[ℂ] Op ι where
  toFun X := U * X * Uᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

@[simp] theorem conjMap_apply (U X : Op ι) : conjMap U X = U * X * Uᴴ := rfl

/-- **One-qubit unitaries** are one-qubit maps with `β = 1`. -/
theorem isQubitMap_conj {i : ι} {U : Op ι} (hU : IsLocal {i} U) (hUu : Uᴴ * U = 1) :
    IsQubitMap i 1 (conjMap U) where
  map_twirl j hj X := by
    have h := twirlSet_conj_of_disjoint hU (T := {j}) (by simpa using hj) X
    simp only [twirlSet, toList_singleton, twirlList, LinearMap.comp_apply,
      LinearMap.id_apply] at h
    exact h.symm
  twirl_map X := by
    have h := twirlSet_conj_self hU hUu X
    simp only [twirlSet, toList_singleton, twirlList, LinearMap.comp_apply,
      LinearMap.id_apply] at h
    exact h
  nonneg := zero_le_one
  le_one := le_rfl
  hsNormSq_le X := by
    rw [conjMap_apply, hsNormSq_unitary_conj hUu]
    simp

/-- **Depolarizing noise** of strength `0 ≤ q ≤ 1` is a one-qubit map with `β = (1 - q) ^ 2`. -/
theorem isQubitMap_depolSite {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : ι) :
    IsQubitMap i ((1 - q) ^ 2) (depolSite q i) where
  map_twirl j _ X := (twirl_depolSite q j i X).symm
  twirl_map X := twirl_depolSite_self q i X
  nonneg := sq_nonneg _
  le_one := by nlinarith
  hsNormSq_le X := by
    rw [hsNormSq_depolSite_eq]
    have h1 : (1 - q) ^ 2 ≤ 1 := by nlinarith
    have := hsNormSq_nonneg (twirl i X)
    nlinarith

end QubitMap

/-! ## The maps `J` of Ruskai, Szarek and Werner -/

section RSW

/-- **The map `J` of Ruskai, Szarek and Werner** on the qubit `i`: in the Pauli basis of the
qubit, `I ↦ I + t Z`, `X ↦ λ₁ X`, `Y ↦ λ₂ Y` and `Z ↦ λ₁ λ₂ Z`. In the computational basis, on
the pairs of basis states agreeing at `i` the symmetric part under the flip of bit `i` is the
coefficient of `I` and the antisymmetric part that of `Z`; on the other pairs they are the
coefficients of `X` and `Y`. -/
noncomputable def rswCore (i : ι) (l₁ l₂ t : ℝ) : Op ι →ₗ[ℂ] Op ι where
  toFun Y := Matrix.of fun x y =>
    if x i = y i then symPart i Y x y + ((l₁ * l₂ : ℝ) : ℂ) * antiPart i Y x y +
        (t : ℂ) * bitSign (x i) * symPart i Y x y
    else (l₁ : ℂ) * symPart i Y x y + (l₂ : ℂ) * antiPart i Y x y
  map_add' Y Z := by
    ext x y
    simp only [Matrix.of_apply, Matrix.add_apply, symPart, antiPart]
    split_ifs <;> ring
  map_smul' c Y := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, symPart, antiPart,
      RingHom.id_apply]
    split_ifs <;> ring

omit [Fintype ι] in
theorem rswCore_apply (i : ι) (l₁ l₂ t : ℝ) (Y : Op ι) (x y : ι → ZMod 2) :
    rswCore i l₁ l₂ t Y x y =
      if x i = y i then symPart i Y x y + ((l₁ * l₂ : ℝ) : ℂ) * antiPart i Y x y +
        (t : ℂ) * bitSign (x i) * symPart i Y x y
      else (l₁ : ℂ) * symPart i Y x y + (l₂ : ℂ) * antiPart i Y x y := rfl

omit [Fintype ι] in
theorem flipAt_eq_iff (i : ι) (x y : ι → ZMod 2) : flipAt i x i = flipAt i y i ↔ x i = y i := by
  rw [flipAt_apply_self, flipAt_apply_self, add_left_inj]

omit [Fintype ι] in
theorem symPart_rswCore (i : ι) (l₁ l₂ t : ℝ) (Y : Op ι) (x y : ι → ZMod 2) :
    symPart i (rswCore i l₁ l₂ t Y) x y =
      if x i = y i then symPart i Y x y else (l₁ : ℂ) * symPart i Y x y := by
  change (rswCore i l₁ l₂ t Y x y + rswCore i l₁ l₂ t Y (flipAt i x) (flipAt i y)) / 2 = _
  rw [rswCore_apply, rswCore_apply]
  simp only [symPart_flip, antiPart_flip, flipAt_apply_self, bitSign_add_one, add_left_inj]
  split_ifs <;> ring

omit [Fintype ι] in
theorem antiPart_rswCore (i : ι) (l₁ l₂ t : ℝ) (Y : Op ι) (x y : ι → ZMod 2) :
    antiPart i (rswCore i l₁ l₂ t Y) x y =
      if x i = y i then ((l₁ * l₂ : ℝ) : ℂ) * antiPart i Y x y +
        (t : ℂ) * bitSign (x i) * symPart i Y x y
      else (l₂ : ℂ) * antiPart i Y x y := by
  change (rswCore i l₁ l₂ t Y x y - rswCore i l₁ l₂ t Y (flipAt i x) (flipAt i y)) / 2 = _
  rw [rswCore_apply, rswCore_apply]
  simp only [symPart_flip, antiPart_flip, flipAt_apply_self, bitSign_add_one, add_left_inj]
  split_ifs <;> ring

/-- The Cauchy-Schwarz step of the proof of Lemma 8: if `t ^ 2 ≤ (1 - p ^ 2) (1 - r ^ 2)` then
`(t S + p r A) ^ 2 ≤ (1 - p ^ 2) S ^ 2 + p ^ 2 A ^ 2`. -/
theorem sq_add_le_of_sq_le {p r u S A : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hu : 0 ≤ u) (hS : 0 ≤ S)
    (hA : 0 ≤ A) (hp1 : p ≤ 1) (hr1 : r ≤ 1) (hu2 : u ^ 2 ≤ (1 - p ^ 2) * (1 - r ^ 2)) :
    (u * S + p * r * A) ^ 2 ≤ (1 - p ^ 2) * S ^ 2 + p ^ 2 * A ^ 2 := by
  have hp2 : 0 ≤ 1 - p ^ 2 := by nlinarith
  have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  set X := (1 - p ^ 2) * r ^ 2 * S ^ 2 with hX
  set Y := p ^ 2 * (1 - r ^ 2) * A ^ 2 with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have key : 2 * u * p * r * S * A ≤ X + Y := by
    have h1 : (2 * u * p * r * S * A) ^ 2 ≤ (X + Y) ^ 2 := by
      have e1 : (2 * u * p * r * S * A) ^ 2 = 4 * u ^ 2 * (p ^ 2 * r ^ 2 * S ^ 2 * A ^ 2) := by
        ring
      have e2 : 4 * ((1 - p ^ 2) * (1 - r ^ 2)) * (p ^ 2 * r ^ 2 * S ^ 2 * A ^ 2) = 4 * X * Y := by
        rw [hX, hY]; ring
      have h3 : 0 ≤ p ^ 2 * r ^ 2 * S ^ 2 * A ^ 2 := by positivity
      calc (2 * u * p * r * S * A) ^ 2 = 4 * u ^ 2 * (p ^ 2 * r ^ 2 * S ^ 2 * A ^ 2) := e1
        _ ≤ 4 * ((1 - p ^ 2) * (1 - r ^ 2)) * (p ^ 2 * r ^ 2 * S ^ 2 * A ^ 2) := by gcongr
        _ = 4 * X * Y := e2
        _ ≤ (X + Y) ^ 2 := by nlinarith [sq_nonneg (X - Y)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
  have h4 : u ^ 2 * S ^ 2 ≤ (1 - p ^ 2) * (1 - r ^ 2) * S ^ 2 :=
    mul_le_mul_of_nonneg_right hu2 (sq_nonneg S)
  have e : (u * S + p * r * A) ^ 2 =
      u ^ 2 * S ^ 2 + 2 * u * p * r * S * A + p ^ 2 * r ^ 2 * A ^ 2 := by
    ring
  rw [e]
  have e2 : (1 - p ^ 2) * S ^ 2 + p ^ 2 * A ^ 2 =
      (1 - p ^ 2) * (1 - r ^ 2) * S ^ 2 + (X + Y) + p ^ 2 * r ^ 2 * A ^ 2 := by
    rw [hX, hY]; ring
  rw [e2]
  linarith

/-- The pointwise form of Lemma 8 for the map `J` on the pairs agreeing at `i`. -/
theorem normSq_add_le_aux {l₁ l₂ t : ℝ} (hl₁ : |l₁| ≤ 1) (hl₂ : |l₂| ≤ 1)
    (ht : t ^ 2 ≤ (1 - l₁ ^ 2) * (1 - l₂ ^ 2)) (σ s a : ℂ) (hσ : ‖σ‖ = 1) :
    Complex.normSq (((l₁ * l₂ : ℝ) : ℂ) * a + (t : ℂ) * σ * s) ≤
      (1 - max (l₁ ^ 2) (l₂ ^ 2)) * Complex.normSq s +
        max (l₁ ^ 2) (l₂ ^ 2) * Complex.normSq a := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have htri : ‖((l₁ * l₂ : ℝ) : ℂ) * a + (t : ℂ) * σ * s‖ ≤ |t| * ‖s‖ + |l₁| * |l₂| * ‖a‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_mul, hσ, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul]
    ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have ht' : |t| ^ 2 ≤ (1 - |l₁| ^ 2) * (1 - |l₂| ^ 2) := by rwa [sq_abs, sq_abs, sq_abs]
  rcases le_total (l₂ ^ 2) (l₁ ^ 2) with h | h
  · rw [max_eq_left h]
    have := sq_add_le_of_sq_le (abs_nonneg l₁) (abs_nonneg l₂) (abs_nonneg t) (norm_nonneg s)
      (norm_nonneg a) hl₁ hl₂ ht'
    rw [sq_abs] at this
    linarith
  · rw [max_eq_right h]
    have := sq_add_le_of_sq_le (abs_nonneg l₂) (abs_nonneg l₁) (abs_nonneg t) (norm_nonneg s)
      (norm_nonneg a) hl₂ hl₁ (by linarith)
    rw [sq_abs] at this
    have e : |l₂| * |l₁| * ‖a‖ = |l₁| * |l₂| * ‖a‖ := by ring
    rw [e] at this
    linarith

/-- **Lemma 8 for the maps `J`** (Kempe, Regev, Unger and de Wolf): for `|λ₁|, |λ₂| ≤ 1` and
`t ^ 2 ≤ (1 - λ₁ ^ 2) (1 - λ₂ ^ 2)`, `J` is a one-qubit map with `β = max λ₁² λ₂²`. -/
theorem isQubitMap_rswCore (i : ι) {l₁ l₂ t : ℝ} (hl₁ : |l₁| ≤ 1) (hl₂ : |l₂| ≤ 1)
    (ht : t ^ 2 ≤ (1 - l₁ ^ 2) * (1 - l₂ ^ 2)) :
    IsQubitMap i (max (l₁ ^ 2) (l₂ ^ 2)) (rswCore i l₁ l₂ t) where
  map_twirl j hj X := by
    have hji : i ≠ j := Ne.symm hj
    ext x y
    simp only [rswCore_apply, twirl_apply_eq_symPart, symPart, antiPart,
      flipAt_apply_of_ne hj, flipAt_apply_of_ne hji, flipAt_comm j i]
    split_ifs <;> ring
  twirl_map X := by
    ext x y
    rw [twirl_apply_eq_symPart, twirl_apply_eq_symPart, symPart_rswCore]
    split_ifs <;> rfl
  nonneg := le_max_of_le_left (sq_nonneg l₁)
  le_one := by
    have h1 : l₁ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg l₁]
    have h2 : l₂ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg l₂]
    exact max_le h1 h2
  hsNormSq_le X := by
    set β := max (l₁ ^ 2) (l₂ ^ 2)
    rw [hsNormSq_eq_sum_symPart i, hsNormSq_twirl_eq_sum, hsNormSq_eq_sum_symPart i X, mul_sum,
      mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [symPart_rswCore, antiPart_rswCore]
    have hs := Complex.normSq_nonneg (symPart i X x y)
    have ha := Complex.normSq_nonneg (antiPart i X x y)
    split_ifs with h
    · have := normSq_add_le_aux hl₁ hl₂ ht (bitSign (x i)) (symPart i X x y)
        (antiPart i X x y) (norm_bitSign _)
      nlinarith
    · rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal]
      have h1 : l₁ * l₁ ≤ β := by rw [← sq]; exact le_max_left _ _
      have h2 : l₂ * l₂ ≤ β := by rw [← sq]; exact le_max_right _ _
      nlinarith

/-- **The reset to `|0⟩` is a map `J`**: `J` with `λ₁ = λ₂ = 0` and `t = 1` replaces the qubit
`i` by `|0⟩`, `Y ↦ |0⟩⟨0| ⊗ Tr_i Y` (`cut i (twirl i Y)`), and it is a one-qubit map with
`β = 0`, the worst case of Lemma 8. -/
theorem rswCore_reset_apply (i : ι) (Y : Op ι) : rswCore i 0 0 1 Y = cut i (twirl i Y) := by
  ext x y
  rw [rswCore_apply, cut_apply, twirl_apply_eq_symPart]
  by_cases h : x i = y i
  · rcases Matrix.zmod_two_cases (x i) with hx | hx
    · have hy : y i = 0 := h ▸ hx
      simp [hx, hy, bitSign]
      ring
    · have hy : y i = 1 := h ▸ hx
      simp [hx, hy, bitSign]
  · simp [h]

theorem isQubitMap_reset (i : ι) : IsQubitMap i 0 (rswCore i 0 0 1) := by
  have h := isQubitMap_rswCore i (l₁ := 0) (l₂ := 0) (t := 1) (by simp) (by simp) (by norm_num)
  simpa using h

/-- **Amplitude damping** with damping probability `0 ≤ γ ≤ 1` (`λ₁ = λ₂ = √(1 - γ)`, `t = γ`) is
a one-qubit map with `β = 1 - γ`. -/
theorem isQubitMap_amplitudeDamping (i : ι) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsQubitMap i (1 - γ) (rswCore i (Real.sqrt (1 - γ)) (Real.sqrt (1 - γ)) γ) := by
  have hs : Real.sqrt (1 - γ) ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
  have habs : |Real.sqrt (1 - γ)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    linarith
  have h := isQubitMap_rswCore i habs habs (t := γ) (by rw [hs]; nlinarith)
  rwa [hs, max_self] at h

/-- **Lemma 8 for the Ruskai-Szarek-Werner hull**: every convex combination
`∑ₖ wₖ U₁ₖ ∘ Jₖ ∘ U₂ₖ` of maps `J` between one-qubit unitaries is a one-qubit map, with `β` the
average of `max λ₁ₖ² λ₂ₖ²`. By the theorem of Ruskai, Szarek and Werner (cited by Kempe, Regev,
Unger and de Wolf, not formalized here) every qubit channel has this form. -/
theorem isQubitMap_rswHull {κ : Type} [Fintype κ] (i : ι) {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hw1 : ∑ k, w k = 1) {U₁ U₂ : κ → Op ι} (hU₁ : ∀ k, IsLocal {i} (U₁ k))
    (hU₁u : ∀ k, (U₁ k)ᴴ * U₁ k = 1) (hU₂ : ∀ k, IsLocal {i} (U₂ k))
    (hU₂u : ∀ k, (U₂ k)ᴴ * U₂ k = 1) {l₁ l₂ t : κ → ℝ} (hl₁ : ∀ k, |l₁ k| ≤ 1)
    (hl₂ : ∀ k, |l₂ k| ≤ 1) (ht : ∀ k, t k ^ 2 ≤ (1 - l₁ k ^ 2) * (1 - l₂ k ^ 2)) :
    IsQubitMap i (∑ k, w k * max (l₁ k ^ 2) (l₂ k ^ 2))
      (∑ k, (w k : ℂ) • (conjMap (U₁ k) ∘ₗ rswCore i (l₁ k) (l₂ k) (t k) ∘ₗ conjMap (U₂ k))) := by
  refine isQubitMap_sum hw hw1 fun k => ?_
  have h := ((isQubitMap_conj (hU₂ k) (hU₂u k)).comp
    (isQubitMap_rswCore i (hl₁ k) (hl₂ k) (ht k))).comp (isQubitMap_conj (hU₁ k) (hU₁u k))
  rw [one_mul, mul_one] at h
  exact h

end RSW

/-! ## Noise and gates seen from a set of qubits -/

section Local

omit [Fintype ι] in
theorem depolSet_singleton (q : ℝ) (i : ι) (X : Op ι) : depolSet q {i} X = depolSite q i X := by
  simp [depolSet, depolList]

/-- Depolarizing a qubit outside `V` does not change the local norm on `V`. -/
theorem localNormSq_depolSite_of_notMem {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {i : ι}
    {V : Finset ι} (hi : i ∉ V) (X : Op ι) :
    localNormSq V (depolSite q i X) = localNormSq V X :=
  (isQubitMap_depolSite hq0 hq1 i).localNormSq_map_of_notMem hi X

/-- **Depolarizing a qubit of `V`** (Observation 4): with `μ = (1 - q) ^ 2`,
`L_V(N_i X) = μ L_V(X) + (1 - μ) L_{V \ {i}}(X)`. -/
theorem localNormSq_depolSite_of_mem (q : ℝ) {i : ι} {V : Finset ι} (hi : i ∈ V) (X : Op ι) :
    localNormSq V (depolSite q i X) =
      (1 - q) ^ 2 * localNormSq V X + (1 - (1 - q) ^ 2) * localNormSq (V.erase i) X := by
  have hc : (V.erase i)ᶜ = insert i Vᶜ := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hcomm : twirlSet Vᶜ (depolSite q i X) = depolSite q i (twirlSet Vᶜ X) := by
    rw [← depolSet_singleton, ← depolSet_singleton, twirlSet_depolSet]
  rw [localNormSq, localNormSq, localNormSq, hcomm, hsNormSq_depolSite_eq, hc,
    twirlSet_insert (fun h' => mem_compl.1 h' hi), twirl_twirlSet]

/-- **Noise on a subset `A` of `B`, seen from `B`**: with `μ = (1 - q) ^ 2`,
`L_B(N_A X) = ∑_{s ⊆ A} μ^|s| (1 - μ)^(|A| - |s|) L_{B \ (A \ s)}(X)`. -/
theorem localNormSq_depolSet_of_subset (q : ℝ) {A B : Finset ι} (hAB : A ⊆ B) (X : Op ι) :
    localNormSq B (depolSet q A X) = ∑ s ∈ A.powerset,
      ((1 - q) ^ 2) ^ s.card * (1 - (1 - q) ^ 2) ^ (A.card - s.card) *
        localNormSq (B \ (A \ s)) X := by
  rw [localNormSq, twirlSet_depolSet, hsNormSq_depolSet]
  refine sum_congr rfl fun s _ => ?_
  have hdisj : Disjoint (A \ s) Bᶜ :=
    disjoint_of_subset_left (sdiff_subset.trans hAB) disjoint_compl_right
  have hset : A \ s ∪ Bᶜ = (B \ (A \ s))ᶜ := by
    ext j
    simp only [mem_union, mem_sdiff, mem_compl]
    constructor
    · rintro (⟨hA, hs⟩ | hB) ⟨_, h⟩
      · exact h ⟨hA, hs⟩
      · exact hB ‹j ∈ B›
    · intro h
      by_cases hB : j ∈ B
      · left
        by_contra h'
        exact h ⟨hB, h'⟩
      · exact Or.inr hB
  rw [← twirlSet_union hdisj, hset, localNormSq]

/-- A unitary acting inside `B` does not change the local norm on `B`. -/
theorem localNormSq_conj_of_subset {A B : Finset ι} {U : Op ι} (hU : IsLocal A U)
    (hUu : Uᴴ * U = 1) (hAB : A ⊆ B) (Y : Op ι) :
    localNormSq B (U * Y * Uᴴ) = localNormSq B Y := by
  rw [localNormSq, localNormSq,
    twirlSet_conj_of_disjoint hU (disjoint_of_subset_right hAB disjoint_compl_left),
    hsNormSq_unitary_conj hUu]

/-- A noisy gate on `A` is invisible from a set `V` disjoint from `A`. -/
theorem localNormSq_noisyGate_of_disjoint (q : ℝ) {A V : Finset ι} {U : Op ι}
    (hU : IsLocal A U) (hUu : Uᴴ * U = 1) (hAV : Disjoint V A) (X : Op ι) :
    localNormSq V (U * depolSet q A X * Uᴴ) = localNormSq V X := by
  have hsub : A ⊆ Vᶜ := fun a ha => mem_compl.2 fun hv => disjoint_left.1 hAV hv ha
  rw [localNormSq, localNormSq, ← twirlSet_twirlSet_of_subset hsub, twirlSet_conj_self hU hUu,
    twirlSet_depolSet_self, twirlSet_twirlSet_of_subset hsub]

end Local

/-! ## The invariant with depths -/

section Depth

/-- **The invariant of Lemma 7 with depths**: `X` is traceless and, for every set `V` of qubits
whose depths `d v` are all at least `m`, `L_V(X) ≤ c 2^|V| θ^m`. In the normalization of the paper
(`c = 2 / 2 ^ n`) this is `∑_{S ∈ P^V} δ̂_V(S) ^ 2 ≤ 2 · 2 ^ |V| · θ ^ dist(V)`. -/
def DepthBound (c θ : ℝ) (d : ι → ℕ) (X : Op ι) : Prop :=
  X.trace = 0 ∧ ∀ (V : Finset ι) (m : ℕ), (∀ v ∈ V, m ≤ d v) →
    localNormSq V X ≤ c * 2 ^ V.card * θ ^ m

/-- A step `Φ` **preserves the invariant** from the depths `d` to the depths `d'`. -/
def Preserves (θ : ℝ) (d d' : ι → ℕ) (Φ : Op ι →ₗ[ℂ] Op ι) : Prop :=
  ∀ c, 0 ≤ c → ∀ X, DepthBound c θ d X → DepthBound c θ d' (Φ X)

theorem Preserves.comp {θ : ℝ} {d d' d'' : ι → ℕ} {Φ Ψ : Op ι →ₗ[ℂ] Op ι}
    (h₁ : Preserves θ d d' Φ) (h₂ : Preserves θ d' d'' Ψ) : Preserves θ d d'' (Ψ ∘ₗ Φ) :=
  fun c hc X hX => h₂ c hc _ (h₁ c hc X hX)

/-- The base case: the difference of two states satisfies the invariant at depth `0` with
`c = 2 / 2 ^ n` (purity at most one). -/
theorem depthBound_sub {θ : ℝ} (hθ0 : 0 ≤ θ) {ρ σ : Op ι} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) :
    DepthBound (2 / 2 ^ Fintype.card ι) θ (fun _ => 0) (ρ - σ) := by
  have htr : (ρ - σ).trace = 0 := by rw [trace_sub, hρ1, hσ1, sub_self]
  refine ⟨htr, fun V m hm => ?_⟩
  rcases V.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · rw [localNormSq_empty htr]; positivity
  have hm0 : m = 0 := Nat.le_zero.1 (hm v hv)
  subst hm0
  have hsplit : (2 : ℝ) ^ Fintype.card ι = 2 ^ Vᶜ.card * 2 ^ V.card := by
    rw [← pow_add, card_compl, Nat.sub_add_cancel (card_le_univ V)]
  calc localNormSq V (ρ - σ) ≤ localNormSq V ρ + localNormSq V σ := by
        unfold localNormSq
        rw [map_sub]
        exact hsNormSq_sub_le_add (posSemidef_twirlSet _ hρ) (posSemidef_twirlSet _ hσ)
    _ ≤ 1 / 2 ^ Vᶜ.card + 1 / 2 ^ Vᶜ.card :=
        add_le_add (localNormSq_le_of_state hρ hρ1 V) (localNormSq_le_of_state hσ hσ1 V)
    _ = 2 / 2 ^ Fintype.card ι * 2 ^ V.card * θ ^ 0 := by
        rw [hsplit, pow_zero]
        field_simp
        ring

theorem pow_pred_mul_le {θ : ℝ} (hθ1 : θ ≤ 1) (m : ℕ) :
    θ ^ (m - 1) * θ ≤ θ ^ m := by
  rcases m with _ | m
  · simpa using hθ1
  · rw [Nat.add_sub_cancel, ← pow_succ]

theorem pow_le_pow_pred {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (m : ℕ) : θ ^ m ≤ θ ^ (m - 1) :=
  pow_le_pow_of_le_one hθ0 hθ1 (Nat.sub_le m 1)

/-- **A noise-free one-qubit map preserves the invariant** without raising any depth (Lemma 8).
The depths may also be lowered. -/
theorem preserves_qubitMap {θ : ℝ} {i : ι} {β : ℝ} {G : Op ι →ₗ[ℂ] Op ι}
    (hG : IsQubitMap i β G) {d d' : ι → ℕ} (hd : ∀ v, d' v ≤ d v) : Preserves θ d d' G := by
  intro c hc X ⟨htr, hX⟩
  refine ⟨by rw [hG.trace_map, htr], fun V m hm => ?_⟩
  have hm' : ∀ v ∈ V, m ≤ d v := fun v hv => (hm v hv).trans (hd v)
  by_cases hi : i ∈ V
  · have h1 := hX (V.erase i) m fun v hv => hm' v (mem_of_mem_erase hv)
    have h2 := hX V m hm'
    have hcard : V.card = (V.erase i).card + 1 := (card_erase_add_one hi).symm
    have hb0 := hG.nonneg
    have hb1 := hG.le_one
    calc localNormSq V (G X)
        ≤ 2 * (1 - β) * localNormSq (V.erase i) X + β * localNormSq V X :=
          hG.localNormSq_map_le hi X
      _ ≤ 2 * (1 - β) * (c * 2 ^ (V.erase i).card * θ ^ m) + β * (c * 2 ^ V.card * θ ^ m) := by
          gcongr
      _ = c * 2 ^ V.card * θ ^ m := by rw [hcard, pow_succ]; ring
  · rw [hG.localNormSq_map_of_notMem hi]
    exact hX V m hm'

/-- **A noisy one-qubit map preserves the invariant** (Case 2 of Lemma 7): a one-qubit map on `i`
followed by depolarizing noise of strength `q₁` on `i` raises the depth of `i` by one, provided
`1 + (1 - q₁) ^ 2 ≤ 2 θ`. -/
theorem preserves_noisyQubitMap {θ : ℝ} (hθ1 : θ ≤ 1) {q₁ : ℝ} (hq0 : 0 ≤ q₁) (hq1 : q₁ ≤ 1)
    (hθ : 1 + (1 - q₁) ^ 2 ≤ 2 * θ) {i : ι} {β : ℝ} {G : Op ι →ₗ[ℂ] Op ι}
    (hG : IsQubitMap i β G) {d d' : ι → ℕ} (hd : ∀ v, v ≠ i → d' v ≤ d v)
    (hdi : d' i ≤ d i + 1) : Preserves θ d d' (depolSite q₁ i ∘ₗ G) := by
  intro c hc X ⟨htr, hX⟩
  set μ := (1 - q₁) ^ 2 with hμ
  have hμ0 : 0 ≤ μ := sq_nonneg _
  have hμ1 : μ ≤ 1 := by rw [hμ]; nlinarith
  have hθ0 : 0 ≤ θ := by linarith
  refine ⟨by
    rw [LinearMap.comp_apply, (isQubitMap_depolSite hq0 hq1 i).trace_map, hG.trace_map, htr],
    fun V m hm => ?_⟩
  simp only [LinearMap.comp_apply]
  by_cases hi : i ∈ V
  · have hS : ∀ v ∈ V.erase i, m ≤ d v := fun v hv =>
      (hm v (mem_of_mem_erase hv)).trans (hd v (ne_of_mem_erase hv))
    have hV : ∀ v ∈ V, m - 1 ≤ d v := by
      intro v hv
      by_cases hvi : v = i
      · subst hvi; have := hm v hv; omega
      · have := hm v hv; have := hd v hvi; omega
    have h1 := hX (V.erase i) m hS
    have h1' : localNormSq (V.erase i) X ≤ c * 2 ^ (V.erase i).card * θ ^ (m - 1) :=
      h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_pred hθ0 hθ1 m) (by positivity))
    have h2 := hX V (m - 1) hV
    have hcard : V.card = (V.erase i).card + 1 := (card_erase_add_one hi).symm
    have hb0 := hG.nonneg
    have hb1 := hG.le_one
    have hGe : localNormSq (V.erase i) (G X) = localNormSq (V.erase i) X :=
      hG.localNormSq_map_of_notMem (notMem_erase i V) X
    have hT : 0 ≤ c * 2 ^ (V.erase i).card * θ ^ (m - 1) := by positivity
    calc localNormSq V (depolSite q₁ i (G X))
        = μ * localNormSq V (G X) + (1 - μ) * localNormSq (V.erase i) (G X) :=
          localNormSq_depolSite_of_mem q₁ hi _
      _ ≤ μ * (2 * (1 - β) * localNormSq (V.erase i) X + β * localNormSq V X) +
            (1 - μ) * localNormSq (V.erase i) X := by
          rw [hGe]; gcongr; exact hG.localNormSq_map_le hi X
      _ ≤ μ * (2 * (1 - β) * (c * 2 ^ (V.erase i).card * θ ^ (m - 1)) +
            β * (c * 2 ^ V.card * θ ^ (m - 1))) +
            (1 - μ) * (c * 2 ^ (V.erase i).card * θ ^ (m - 1)) := by
          gcongr
      _ = (1 + μ) * (c * 2 ^ (V.erase i).card * θ ^ (m - 1)) := by rw [hcard, pow_succ]; ring
      _ ≤ (2 * θ) * (c * 2 ^ (V.erase i).card * θ ^ (m - 1)) := by gcongr
      _ = c * 2 ^ V.card * (θ ^ (m - 1) * θ) := by rw [hcard, pow_succ]; ring
      _ ≤ c * 2 ^ V.card * θ ^ m := by gcongr; exact pow_pred_mul_le hθ1 m
  · rw [localNormSq_depolSite_of_notMem hq0 hq1 hi, hG.localNormSq_map_of_notMem hi]
    exact hX V m fun v hv => (hm v hv).trans (hd v fun e => hi (e ▸ hv))

/-- The bound of Case 1 of Lemma 7 for a set `V` meeting the gate: after a unitary on `A`
preceded by depolarizing noise on `A`,
`L_V ≤ c θ^(m - 1) 2^|V \ A| (1 + μ)^|A|`, `μ = (1 - q) ^ 2`, when the qubits of `V` have new
depth at least `m`. -/
theorem localNormSq_noisyGate_le {c θ : ℝ} {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {A : Finset ι} {U : Op ι} (hU : IsLocal A U) (hUu : Uᴴ * U = 1)
    {d d' : ι → ℕ} (hd : ∀ v, v ∉ A → d' v ≤ d v) (hdA : ∀ v ∈ A, ∀ a ∈ A, d' v ≤ d a + 1)
    {X : Op ι} (hX : DepthBound c θ d X) {V : Finset ι} {a₀ : ι} (ha₀V : a₀ ∈ V)
    (ha₀A : a₀ ∈ A) {m : ℕ} (hm : ∀ v ∈ V, m ≤ d' v) :
    localNormSq V (U * depolSet q A X * Uᴴ) ≤
      c * θ ^ (m - 1) * 2 ^ (V \ A).card * (1 + (1 - q) ^ 2) ^ A.card := by
  set μ := (1 - q) ^ 2 with hμ
  have hμ0 : 0 ≤ μ := sq_nonneg _
  have hμ1 : μ ≤ 1 := by rw [hμ]; nlinarith
  have hAB : A ⊆ V ∪ A := subset_union_right
  have hterm : ∀ s ∈ A.powerset, localNormSq ((V ∪ A) \ (A \ s)) X ≤
      c * θ ^ (m - 1) * 2 ^ (V \ A).card * 2 ^ s.card := by
    intro s hs
    have hsA := mem_powerset.1 hs
    have hset : (V ∪ A) \ (A \ s) = V \ A ∪ s := by
      ext v
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hv | hv, h⟩
        · by_cases hvA : v ∈ A
          · exact Or.inr (by by_contra h'; exact h ⟨hvA, h'⟩)
          · exact Or.inl ⟨hv, hvA⟩
        · exact Or.inr (by by_contra h'; exact h ⟨hv, h'⟩)
      · rintro (⟨hv, hvA⟩ | hv)
        · exact ⟨Or.inl hv, fun h => hvA h.1⟩
        · exact ⟨Or.inr (hsA hv), fun h => h.2 hv⟩
    have hdisj : Disjoint (V \ A) s :=
      disjoint_of_subset_right hsA sdiff_disjoint
    rw [hset]
    have hdep : ∀ v ∈ V \ A ∪ s, m - 1 ≤ d v := by
      intro v hv
      rcases mem_union.1 hv with hv | hv
      · have := hm v (mem_sdiff.1 hv).1
        have := hd v (mem_sdiff.1 hv).2
        omega
      · have := hm a₀ ha₀V
        have := hdA a₀ ha₀A v (hsA hv)
        omega
    calc localNormSq (V \ A ∪ s) X ≤ c * 2 ^ (V \ A ∪ s).card * θ ^ (m - 1) :=
          hX.2 _ _ hdep
      _ = c * θ ^ (m - 1) * 2 ^ (V \ A).card * 2 ^ s.card := by
          rw [card_union_of_disjoint hdisj, pow_add]; ring
  calc localNormSq V (U * depolSet q A X * Uᴴ)
      ≤ localNormSq (V ∪ A) (U * depolSet q A X * Uᴴ) := localNormSq_mono subset_union_left _
    _ = localNormSq (V ∪ A) (depolSet q A X) := localNormSq_conj_of_subset hU hUu hAB _
    _ = ∑ s ∈ A.powerset, μ ^ s.card * (1 - μ) ^ (A.card - s.card) *
          localNormSq ((V ∪ A) \ (A \ s)) X := localNormSq_depolSet_of_subset q hAB X
    _ ≤ ∑ s ∈ A.powerset, μ ^ s.card * (1 - μ) ^ (A.card - s.card) *
          (c * θ ^ (m - 1) * 2 ^ (V \ A).card * 2 ^ s.card) :=
        sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hterm s hs)
          (mul_nonneg (pow_nonneg hμ0 _) (pow_nonneg (by linarith) _))
    _ = c * θ ^ (m - 1) * 2 ^ (V \ A).card * (1 + μ) ^ A.card := by
        rw [show 1 + μ = 2 * μ + (1 - μ) by ring, ← sum_pow_mul_eq_add_pow, mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [mul_pow]
        ring

/-- **A noisy gate preserves the invariant** (Case 1 of Lemma 7, for non-layered circuits): a
unitary `U` on a set `A` of at most `k` qubits, preceded by depolarizing noise of strength `q` on
the qubits of `A`, with `(1 + (1 - q) ^ 2) ^ k ≤ 2 θ` and `θ ≤ 1`. The depth of the qubits of
`A` becomes at most one more than the least depth on `A`; the other depths do not grow. -/
theorem preserves_noisyGate {θ : ℝ} (hθ1 : θ ≤ 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k : ℕ}
    (hθ : (1 + (1 - q) ^ 2) ^ k ≤ 2 * θ) {A : Finset ι} (hAk : A.card ≤ k) {U : Op ι}
    (hU : IsLocal A U) (hUu : Uᴴ * U = 1) {d d' : ι → ℕ} (hd : ∀ v, v ∉ A → d' v ≤ d v)
    (hdA : ∀ v ∈ A, ∀ a ∈ A, d' v ≤ d a + 1) :
    Preserves θ d d' (conjMap U ∘ₗ depolSet q A) := by
  intro c hc X hX
  have hμ1 : (1 - q) ^ 2 ≤ 1 := by nlinarith
  have h1μ : 1 ≤ 1 + (1 - q) ^ 2 := by nlinarith
  have hθ0 : 0 ≤ θ := by
    have : 0 < (1 + (1 - q) ^ 2) ^ k := by positivity
    linarith
  refine ⟨by
    rw [LinearMap.comp_apply, conjMap_apply, trace_unitary_conj hUu, trace_depolSet, hX.1],
    fun V m hm => ?_⟩
  simp only [LinearMap.comp_apply, conjMap_apply]
  by_cases hVA : Disjoint V A
  · rw [localNormSq_noisyGate_of_disjoint q hU hUu hVA]
    exact hX.2 V m fun v hv =>
      (hm v hv).trans (hd v fun hvA => disjoint_left.1 hVA hv hvA)
  · obtain ⟨a₀, ha₀V, ha₀A⟩ := not_disjoint_iff.1 hVA
    have hcard : (V \ A).card + 1 ≤ V.card := by
      have : V \ A ⊂ V := ⟨sdiff_subset, fun h => (mem_sdiff.1 (h ha₀V)).2 ha₀A⟩
      exact card_lt_card this
    calc localNormSq V (U * depolSet q A X * Uᴴ)
        ≤ c * θ ^ (m - 1) * 2 ^ (V \ A).card * (1 + (1 - q) ^ 2) ^ A.card :=
          localNormSq_noisyGate_le hq0 hq1 hU hUu hd hdA hX ha₀V ha₀A hm
      _ ≤ c * θ ^ (m - 1) * 2 ^ (V \ A).card * (1 + (1 - q) ^ 2) ^ k := by
          gcongr
      _ ≤ c * θ ^ (m - 1) * 2 ^ (V \ A).card * (2 * θ) := by gcongr
      _ = c * 2 ^ ((V \ A).card + 1) * (θ ^ (m - 1) * θ) := by rw [pow_succ]; ring
      _ ≤ c * 2 ^ V.card * θ ^ m := by
          gcongr
          · norm_num
          · exact pow_pred_mul_le hθ1 m

/-- **Probabilistic mixtures of steps preserve the invariant** (Observation 6), since the squared
norm is convex. -/
theorem preserves_sum {κ : Type} [Fintype κ] {θ : ℝ} {d d' : ι → ℕ} {w : κ → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) {Φ : κ → Op ι →ₗ[ℂ] Op ι}
    (hΦ : ∀ k, Preserves θ d d' (Φ k)) : Preserves θ d d' (∑ k, (w k : ℂ) • Φ k) := by
  intro c hc X hX
  have h := fun k => hΦ k c hc X hX
  refine ⟨?_, fun V m hm => ?_⟩
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, trace_sum, trace_smul, (h _).1,
      smul_zero, sum_const_zero]
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, localNormSq, map_sum, map_smul]
    calc hsNormSq (∑ k, (w k : ℂ) • twirlSet Vᶜ (Φ k X))
        ≤ ∑ k, w k * hsNormSq (twirlSet Vᶜ (Φ k X)) := hsNormSq_sum_le hw hw1 _
      _ ≤ ∑ k, w k * (c * 2 ^ V.card * θ ^ m) :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ((h k).2 V m hm) (hw k)
      _ = c * 2 ^ V.card * θ ^ m := by rw [← sum_mul, hw1, one_mul]

/-- **A level of the layered model preserves the invariant**: depolarizing noise of strength `q`
on every qubit followed by a unitary with norm light cone factor `k` (a layer of `k`-qubit gates,
`hasNormLightCone_layer`), with `(1 + (1 - q) ^ 2) ^ k ≤ 2 θ`, raises every depth to at most one
more than the least depth. -/
theorem preserves_noisyLayer {θ : ℝ} (hθ1 : θ ≤ 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k : ℕ}
    (hθ : (1 + (1 - q) ^ 2) ^ k ≤ 2 * θ) {W : Op ι} (hWu : Wᴴ * W = 1)
    (hW : HasNormLightCone k W) {d d' : ι → ℕ} (hd : ∀ v w, d' v ≤ d w + 1) :
    Preserves θ d d' (conjMap W ∘ₗ depolSet q univ) := by
  intro c hc X hX
  set μ := (1 - q) ^ 2 with hμ
  have hμ0 : 0 ≤ μ := sq_nonneg _
  have hμ1 : μ ≤ 1 := by rw [hμ]; nlinarith
  have hθ0 : 0 ≤ θ := by
    have : 0 < (1 + μ) ^ k := by positivity
    linarith
  refine ⟨by
    rw [LinearMap.comp_apply, conjMap_apply, trace_unitary_conj hWu, trace_depolSet, hX.1],
    fun V m hm => ?_⟩
  simp only [LinearMap.comp_apply, conjMap_apply]
  rcases V.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · rw [localNormSq_empty (by rw [trace_unitary_conj hWu, trace_depolSet, hX.1])]
    positivity
  obtain ⟨B, hVB, hBcard, hBW⟩ := hW V
  have hVcard : V.card ≠ 0 := (card_pos.2 ⟨v₀, hv₀⟩).ne'
  have hdep : ∀ a ∈ B.powerset, ∀ v ∈ a, m - 1 ≤ d v := by
    intro a _ v _
    have := hm v₀ hv₀
    have := hd v₀ v
    omega
  calc localNormSq V (W * depolSet q univ X * Wᴴ)
      ≤ localNormSq B (W * depolSet q univ X * Wᴴ) := localNormSq_mono hVB _
    _ = ∑ a ∈ B.powerset, μ ^ a.card * (1 - μ) ^ (B.card - a.card) * localNormSq a X := by
        rw [hBW, localNormSq_depolSet_univ]
    _ ≤ ∑ a ∈ B.powerset, μ ^ a.card * (1 - μ) ^ (B.card - a.card) *
          (c * 2 ^ a.card * θ ^ (m - 1)) :=
        sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hX.2 a _ (hdep a ha))
          (mul_nonneg (pow_nonneg hμ0 _) (pow_nonneg (by linarith) _))
    _ = c * θ ^ (m - 1) * (1 + μ) ^ B.card := by
        rw [show 1 + μ = 2 * μ + (1 - μ) by ring, ← sum_pow_mul_eq_add_pow, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_pow]
        ring
    _ ≤ c * θ ^ (m - 1) * ((1 + μ) ^ k) ^ V.card := by
        rw [← pow_mul]
        gcongr
        linarith
    _ ≤ c * θ ^ (m - 1) * (2 * θ) ^ V.card := by gcongr
    _ = c * 2 ^ V.card * θ ^ (m - 1) * θ ^ V.card := by rw [mul_pow]; ring
    _ ≤ c * 2 ^ V.card * θ ^ (m - 1) * θ := by
        gcongr
        exact pow_le_of_le_one hθ0 hθ1 hVcard
    _ ≤ c * 2 ^ V.card * θ ^ m := by
        rw [mul_assoc]
        gcongr
        exact pow_pred_mul_le hθ1 m

end Depth

/-! ## The `CNOT` gate -/

section CNOT

/-- The basis permutation of the `CNOT` with control `a` and target `b`. -/
def cnotPerm (a b : ι) (x : ι → ZMod 2) : ι → ZMod 2 := Function.update x b (x b + x a)

omit [Fintype ι] in
theorem cnotPerm_apply_of_ne {a b j : ι} (hj : j ≠ b) (x : ι → ZMod 2) :
    cnotPerm a b x j = x j := by
  simp [cnotPerm, Function.update_of_ne hj]

omit [Fintype ι] in
theorem cnotPerm_apply_target (a b : ι) (x : ι → ZMod 2) : cnotPerm a b x b = x b + x a := by
  simp [cnotPerm]

omit [Fintype ι] in
theorem cnotPerm_cnotPerm {a b : ι} (hab : a ≠ b) (x : ι → ZMod 2) :
    cnotPerm a b (cnotPerm a b x) = x := by
  have h : x b + x a + x a = x b := by
    rw [add_assoc, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
  simp [cnotPerm, Function.update_of_ne hab, h]

omit [Fintype ι] in
theorem cnotPerm_eq_iff {a b : ι} (hab : a ≠ b) (x y : ι → ZMod 2) :
    x = cnotPerm a b y ↔ y = cnotPerm a b x := by
  constructor
  · rintro rfl; exact (cnotPerm_cnotPerm hab y).symm
  · rintro rfl; exact (cnotPerm_cnotPerm hab x).symm

/-- **The `CNOT` gate** with control `a` and target `b`: the permutation matrix of `cnotPerm`. -/
noncomputable def cnotOp (a b : ι) : Op ι :=
  Matrix.of fun x y => if x = cnotPerm a b y then 1 else 0

theorem cnotOp_apply (a b : ι) (x y : ι → ZMod 2) :
    cnotOp a b x y = if x = cnotPerm a b y then 1 else 0 := rfl

theorem mul_cnotOp_conjTranspose_apply {a b : ι} (hab : a ≠ b) (M : Op ι) (x y : ι → ZMod 2) :
    (M * (cnotOp a b)ᴴ) x y = M x (cnotPerm a b y) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (cnotPerm a b y)]
  · rw [conjTranspose_apply, cnotOp_apply]
    simp [cnotPerm_cnotPerm hab]
  · intro w hw
    have h : ¬y = cnotPerm a b w := fun h => hw ((cnotPerm_eq_iff hab y w).1 h)
    rw [conjTranspose_apply, cnotOp_apply]
    simp [h]

theorem cnotOp_mul_apply {a b : ι} (hab : a ≠ b) (M : Op ι) (x y : ι → ZMod 2) :
    (cnotOp a b * M) x y = M (cnotPerm a b x) y := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (cnotPerm a b x)]
  · rw [cnotOp_apply]
    simp [cnotPerm_cnotPerm hab]
  · intro w hw
    have h : ¬x = cnotPerm a b w := fun h => hw ((cnotPerm_eq_iff hab x w).1 h)
    rw [cnotOp_apply]
    simp [h]

/-- Conjugation by the `CNOT` permutes the entries: `(C Y Cᴴ) x y = Y (π x) (π y)`. -/
theorem cnotOp_conj_apply {a b : ι} (hab : a ≠ b) (Y : Op ι) (x y : ι → ZMod 2) :
    (cnotOp a b * Y * (cnotOp a b)ᴴ) x y = Y (cnotPerm a b x) (cnotPerm a b y) := by
  rw [mul_cnotOp_conjTranspose_apply hab, cnotOp_mul_apply hab]

theorem cnotOp_unitary {a b : ι} (hab : a ≠ b) : (cnotOp a b)ᴴ * cnotOp a b = 1 := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_eq_single (cnotPerm a b x)]
  · rw [conjTranspose_apply, cnotOp_apply, cnotOp_apply, Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp
    · have h' : ¬cnotPerm a b x = cnotPerm a b y := fun e => h (by
        have := congrArg (cnotPerm a b) e
        rwa [cnotPerm_cnotPerm hab, cnotPerm_cnotPerm hab] at this)
      simp [h, h']
  · intro w hw
    rw [conjTranspose_apply, cnotOp_apply]
    simp [hw]

omit [Fintype ι] in
theorem update_zero_eq_iff {j : ι} {x z : ι → ZMod 2} (h : x j = z j) :
    Function.update x j 0 = Function.update z j 0 ↔ x = z := by
  constructor
  · intro e
    funext k
    by_cases hk : k = j
    · subst hk; exact h
    · simpa [Function.update_of_ne hk] using congrFun e k
  · rintro rfl; rfl

/-- The `CNOT` acts on its two qubits. -/
theorem isLocal_cnotOp (a b : ι) : IsLocal {a, b} (cnotOp a b) := by
  intro j hj
  have hja : j ≠ a := fun e => hj (by simp [e])
  have hjb : j ≠ b := fun e => hj (by simp [e])
  rw [twirl_eq_self_iff]
  intro x y
  have hperm : cnotPerm a b (Function.update y j 0) = Function.update (cnotPerm a b y) j 0 := by
    simp only [cnotPerm, Function.update_of_ne hjb.symm, Function.update_of_ne hja.symm]
    exact Function.update_comm hjb 0 _ y
  rw [cnotOp_apply, cnotOp_apply, hperm]
  by_cases hxy : x j = y j
  · have h' := update_zero_eq_iff (z := cnotPerm a b y)
      (hxy.trans (cnotPerm_apply_of_ne (a := a) hjb y).symm)
    simp [hxy, h']
  · have hne : x ≠ cnotPerm a b y := fun e => hxy (by rw [e, cnotPerm_apply_of_ne hjb])
    simp [hxy, hne]

omit [Fintype ι] in
theorem cnotPerm_update_target {a b : ι} (hab : a ≠ b) (x : ι → ZMod 2) (c : ZMod 2) :
    cnotPerm a b (Function.update x b c) = Function.update x b (c + x a) := by
  simp [cnotPerm, Function.update_of_ne hab]

omit [Fintype ι] in
theorem cnotPerm_update_control {a b : ι} (hab : a ≠ b) (x : ι → ZMod 2) (c : ZMod 2) :
    cnotPerm a b (Function.update x a c) =
      Function.update (Function.update x a c) b (x b + c) := by
  simp [cnotPerm, Function.update_of_ne hab.symm]

/-- **Pauli strings trivial on the control and nontrivial on the target stay nontrivial on the
target** (Kempe, Regev, Unger and de Wolf, Figure 3): if `Z` is fixed by the twirl of the control
`a` and killed by the twirl of the target `b`, so is the target part of `C Z Cᴴ`. -/
theorem twirl_target_cnot_conj_eq_zero {a b : ι} (hab : a ≠ b) {Z : Op ι}
    (ha : twirl a Z = Z) (hb : twirl b Z = 0) :
    twirl b (cnotOp a b * Z * (cnotOp a b)ᴴ) = 0 := by
  have ha' := (twirl_eq_self_iff a Z).1 ha
  ext x y
  rw [twirl_apply, Matrix.zero_apply]
  split_ifs with hxy
  · simp only [avg, cnotOp_conj_apply hab, cnotPerm_update_target hab]
    by_cases hxa : x a = y a
    · have h0 : avg b Z x y = 0 := by
        have := congrFun (congrFun hb x) y
        rw [twirl_apply] at this
        simpa [hxy] using this
      rw [hxa]
      have e : ∑ c, Z (Function.update x b (c + y a)) (Function.update y b (c + y a)) =
          ∑ c, Z (Function.update x b c) (Function.update y b c) :=
        Fintype.sum_equiv (Equiv.addRight (y a)) _ _ fun c => rfl
      rw [e]
      exact h0
    · rw [Finset.sum_eq_zero, mul_zero]
      intro c _
      rw [ha']
      simp [Function.update_of_ne hab, hxa]
  · rfl

/-- **Pauli strings nontrivial on the control and trivial on the target stay nontrivial on the
control**: if `Z` is fixed by the twirl of the target `b` and killed by the twirl of the control
`a`, so is the control part of `C Z Cᴴ`. -/
theorem twirl_control_cnot_conj_eq_zero {a b : ι} (hab : a ≠ b) {Z : Op ι}
    (hb : twirl b Z = Z) (ha : twirl a Z = 0) :
    twirl a (cnotOp a b * Z * (cnotOp a b)ᴴ) = 0 := by
  have hb' := (twirl_eq_self_iff b Z).1 hb
  ext x y
  rw [twirl_apply, Matrix.zero_apply]
  split_ifs with hxy
  · simp only [avg, cnotOp_conj_apply hab, cnotPerm_update_control hab]
    by_cases hxb : x b = y b
    · have h0 : avg a Z x y = 0 := by
        have := congrFun (congrFun ha x) y
        rw [twirl_apply] at this
        simpa [hxy] using this
      have e : ∀ c : ZMod 2, Z (Function.update (Function.update x a c) b (x b + c))
          (Function.update (Function.update y a c) b (y b + c)) =
          Z (Function.update x a c) (Function.update y a c) := by
        intro c
        rw [hb' (Function.update (Function.update x a c) b (x b + c)),
          hb' (Function.update x a c)]
        simp [Function.update_of_ne hab.symm, hxb]
      simp only [e]
      exact h0
    · rw [Finset.sum_eq_zero, mul_zero]
      intro c _
      rw [hb']
      simp [hxb]
  · rfl

omit [Fintype ι] in
/-- `twirl i ∘ twirlSet S = twirlSet (insert i S)` for `i ∉ S`. -/
theorem twirl_twirlSet_eq_insert {i : ι} {S : Finset ι} (hi : i ∉ S) (Y : Op ι) :
    twirl i (twirlSet S Y) = twirlSet (insert i S) Y := by
  rw [twirlSet_insert hi, twirl_twirlSet]

/-- **The bound for a two-qubit gate with one output qubit in `V`** (Section 4): let `C` be a
unitary on `{u, v}` that does not map Pauli strings trivial on `u` and nontrivial on `v` to
strings trivial on `v`. For `u ∈ V`, `v ∉ V`, after noise of strength `q` on both qubits,
`L_V ≤ μ² L_{V ∪ {v}} + μ (1 - μ) L_V + (1 - μ) L_{V \ {u}}`, `μ = (1 - q) ^ 2`. For a general
gate the term `μ (1 - μ) L_{(V \ {u}) ∪ {v}}` would appear in addition. -/
theorem localNormSq_oneIn_le {u v : ι} (huv : u ≠ v) {C : Op ι} (hC : IsLocal {u, v} C)
    (hCu : Cᴴ * C = 1)
    (hsec : ∀ Z : Op ι, twirl u Z = Z → twirl v Z = 0 → twirl v (C * Z * Cᴴ) = 0)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {V : Finset ι} (huV : u ∈ V) (hvV : v ∉ V) (X : Op ι) :
    localNormSq V (C * depolSite q u (depolSite q v X) * Cᴴ) ≤
      ((1 - q) ^ 2) ^ 2 * localNormSq (insert v V) X +
        (1 - q) ^ 2 * (1 - (1 - q) ^ 2) * localNormSq V X +
          (1 - (1 - q) ^ 2) * localNormSq (V.erase u) X := by
  set μ := (1 - q) ^ 2 with hμ
  have hμ0 : 0 ≤ μ := sq_nonneg _
  have hμ1 : μ ≤ 1 := by rw [hμ]; nlinarith
  set W := insert v V with hW
  set Y := depolSite q u (depolSite q v X) with hY
  set Z := twirlSet Wᶜ Y with hZ
  have hvW : v ∉ Wᶜ := by simp [hW]
  have huW : u ∉ Wᶜ := by simp [hW, huV]
  have hVc : Vᶜ = insert v Wᶜ := by
    ext j
    by_cases hj : j = v
    · subst hj; simp [hW, hvV]
    · simp [hW, hj]
  have hdisj : Disjoint Wᶜ {u, v} := by
    rw [disjoint_left]
    intro j hj hj'
    rcases mem_insert.1 hj' with rfl | h
    · exact huW hj
    · rw [mem_singleton] at h; subst h; exact hvW hj
  -- the local norm is the norm of the target part of `C Z Cᴴ`
  have hL : localNormSq V (C * Y * Cᴴ) = hsNormSq (twirl v (C * Z * Cᴴ)) := by
    rw [localNormSq, hVc, ← twirl_twirlSet_eq_insert hvW, hZ,
      twirlSet_conj_of_disjoint hC hdisj]
  set Z₁ := twirl u Z - twirl u (twirl v Z) with hZ₁
  have hZ₁u : twirl u Z₁ = Z₁ := by rw [hZ₁, map_sub, twirl_twirl, twirl_twirl]
  have hZ₁v : twirl v Z₁ = 0 := by
    rw [hZ₁, map_sub, twirl_comm v u, twirl_comm v u, twirl_twirl, sub_self]
  have hsplit : twirl v (C * Z * Cᴴ) = twirl v (C * (Z - Z₁) * Cᴴ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, map_sub, hsec Z₁ hZ₁u hZ₁v, sub_zero]
  have hnorm : hsNormSq (Z - Z₁) =
      hsNormSq (twirl u (twirl v Z)) + hsNormSq Z - hsNormSq (twirl u Z) := by
    have h1 := hsNormSq_eq_twirl_add u (Z - Z₁)
    have h2 := hsNormSq_eq_twirl_add u Z
    have e1 : twirl u (Z - Z₁) = twirl u (twirl v Z) := by
      rw [map_sub, hZ₁u, hZ₁]; abel
    have e2 : Z - Z₁ - twirl u (twirl v Z) = Z - twirl u Z := by
      rw [hZ₁]; abel
    rw [e1, e2] at h1
    linarith
  -- the three norms are local norms of the noisy operator
  have hWu : (W.erase u)ᶜ = insert u Wᶜ := by
    ext j
    by_cases hj : j = u
    · subst hj; simp
    · simp [hj]
  have hN1 : hsNormSq Z = localNormSq W Y := rfl
  have hN2 : hsNormSq (twirl u Z) = localNormSq (W.erase u) Y := by
    rw [localNormSq, hWu, ← twirl_twirlSet_eq_insert huW]
  have hWuv : ((W.erase u).erase v)ᶜ = insert v (W.erase u)ᶜ := by
    ext j
    by_cases hj : j = v
    · subst hj; simp
    · simp [hj]
  have hvWu : v ∉ (W.erase u)ᶜ := by simp [hW, huv.symm]
  have hc3 : ((W.erase u).erase v)ᶜ = insert v (insert u Wᶜ) := by rw [hWuv, hWu]
  have hv' : v ∉ insert u Wᶜ := by simp [huv.symm, hW]
  have hN3 : hsNormSq (twirl u (twirl v Z)) = localNormSq ((W.erase u).erase v) Y := by
    rw [twirl_comm u v, hZ, twirl_twirlSet_eq_insert huW, twirl_twirlSet_eq_insert hv',
      localNormSq, hc3]
  have hWuv' : (W.erase u).erase v = V.erase u := by
    ext j
    by_cases hj : j = v
    · subst hj; simp [hvV]
    · simp [hW, hj]
  have hWv : W.erase v = V := by
    rw [hW, erase_insert hvV]
  have hvWu' : v ∈ W.erase u := mem_erase.2 ⟨huv.symm, mem_insert_self v V⟩
  have huWu : u ∉ W.erase u := notMem_erase u W
  have huVu : u ∉ V.erase u := notMem_erase u V
  have hvVu : v ∉ V.erase u := fun h => hvV (mem_of_mem_erase h)
  -- the noise
  have eP : localNormSq W Y = μ * (μ * localNormSq W X + (1 - μ) * localNormSq V X) +
      (1 - μ) * (μ * localNormSq (W.erase u) X + (1 - μ) * localNormSq (V.erase u) X) := by
    rw [hY, localNormSq_depolSite_of_mem q (mem_insert_of_mem huV),
      localNormSq_depolSite_of_mem q (mem_insert_self v V), hWv,
      localNormSq_depolSite_of_mem q hvWu', hWuv']
  have eQ : localNormSq (W.erase u) Y =
      μ * localNormSq (W.erase u) X + (1 - μ) * localNormSq (V.erase u) X := by
    rw [hY, localNormSq_depolSite_of_notMem hq0 hq1 huWu,
      localNormSq_depolSite_of_mem q hvWu', hWuv']
  have eS : localNormSq ((W.erase u).erase v) Y = localNormSq (V.erase u) X := by
    rw [hWuv', hY, localNormSq_depolSite_of_notMem hq0 hq1 huVu,
      localNormSq_depolSite_of_notMem hq0 hq1 hvVu]
  have hSQ : localNormSq (V.erase u) X ≤ localNormSq (W.erase u) X :=
    localNormSq_mono (erase_subset_erase u (subset_insert v V)) X
  calc localNormSq V (C * Y * Cᴴ) = hsNormSq (twirl v (C * (Z - Z₁) * Cᴴ)) := by rw [hL, hsplit]
    _ ≤ hsNormSq (C * (Z - Z₁) * Cᴴ) := hsNormSq_twirl_le v _
    _ = hsNormSq (Z - Z₁) := hsNormSq_unitary_conj hCu _
    _ = localNormSq (V.erase u) X + localNormSq W Y - localNormSq (W.erase u) Y := by
        rw [hnorm, hN3, eS, hN1, hN2]
    _ ≤ μ ^ 2 * localNormSq W X + μ * (1 - μ) * localNormSq V X +
          (1 - μ) * localNormSq (V.erase u) X := by
        rw [eP, eQ]
        nlinarith [mul_le_mul_of_nonneg_left hSQ (sq_nonneg μ)]

/-- **A noisy `CNOT` preserves the invariant** (Section 4 of Kempe, Regev, Unger and de Wolf): a
`CNOT` on `a ≠ b` after depolarizing noise of strength `q` on both qubits, if
`(1 + μ) / 2 + μ² ≤ θ ≤ 1` with `μ = (1 - q) ^ 2`. The depths of `a` and `b` become at most one
more than the least of their depths. -/
theorem preserves_noisyCNOT {θ : ℝ} (hθ1 : θ ≤ 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ : (1 + (1 - q) ^ 2) / 2 + ((1 - q) ^ 2) ^ 2 ≤ θ) {a b : ι} (hab : a ≠ b)
    {d d' : ι → ℕ} (hd : ∀ v, v ∉ ({a, b} : Finset ι) → d' v ≤ d v)
    (hdA : ∀ v ∈ ({a, b} : Finset ι), ∀ w ∈ ({a, b} : Finset ι), d' v ≤ d w + 1) :
    Preserves θ d d' (conjMap (cnotOp a b) ∘ₗ depolSet q {a, b}) := by
  intro c hc X hX
  set μ := (1 - q) ^ 2 with hμ
  have hμ0 : 0 ≤ μ := sq_nonneg _
  have hμ1 : μ ≤ 1 := by rw [hμ]; nlinarith
  have hθ0 : 0 ≤ θ := by nlinarith
  have hC := isLocal_cnotOp a b
  have hCu := cnotOp_unitary hab
  refine ⟨by
    rw [LinearMap.comp_apply, conjMap_apply, trace_unitary_conj hCu, trace_depolSet, hX.1],
    fun V m hm => ?_⟩
  simp only [LinearMap.comp_apply, conjMap_apply]
  have hN : depolSet q {a, b} X = depolSite q b (depolSite q a X) := by
    rw [depolSet_insert q (by simpa using hab), depolSet_singleton]
  -- every qubit of `V ∪ {a, b}` has depth at least `m - 1` once `V` meets `{a, b}`
  have hdep : ∀ a₀ ∈ V, a₀ ∈ ({a, b} : Finset ι) → ∀ T ⊆ insert a (insert b V),
      ∀ v ∈ T, m - 1 ≤ d v := by
    intro a₀ ha₀V ha₀A T hT v hv
    by_cases hvA : v ∈ ({a, b} : Finset ι)
    · have := hm a₀ ha₀V; have := hdA a₀ ha₀A v hvA; omega
    · have hvV : v ∈ V := by
        rcases mem_insert.1 (hT hv) with h | h
        · exact absurd (by simp [h]) hvA
        rcases mem_insert.1 h with h | h
        · exact absurd (by simp [h]) hvA
        exact h
      have := hm v hvV; have := hd v hvA; omega
  have hfin : ∀ L : ℝ, L ≤ c * 2 ^ V.card * θ ^ (m - 1) * ((1 + μ) / 2 + μ ^ 2) →
      L ≤ c * 2 ^ V.card * θ ^ m := by
    intro L hL
    calc L ≤ c * 2 ^ V.card * θ ^ (m - 1) * ((1 + μ) / 2 + μ ^ 2) := hL
      _ ≤ c * 2 ^ V.card * θ ^ (m - 1) * θ := by gcongr
      _ = c * 2 ^ V.card * (θ ^ (m - 1) * θ) := by ring
      _ ≤ c * 2 ^ V.card * θ ^ m := by gcongr; exact pow_pred_mul_le hθ1 m
  by_cases haV : a ∈ V <;> by_cases hbV : b ∈ V
  · -- both qubits in `V`
    have hsub : ({a, b} : Finset ι) ⊆ V := by
      intro v hv
      rcases mem_insert.1 hv with rfl | h
      · exact haV
      · rw [mem_singleton] at h; subst h; exact hbV
    have hcard : (V \ {a, b}).card + 2 = V.card := by
      rw [card_sdiff_of_subset hsub, card_pair hab]
      have := card_le_card hsub
      rw [card_pair hab] at this
      omega
    refine hfin _ ((localNormSq_noisyGate_le hq0 hq1 hC hCu hd hdA hX haV
      (mem_insert_self a {b}) hm).trans ?_)
    rw [← hcard, pow_add]
    have hT : 0 ≤ c * θ ^ (m - 1) * 2 ^ (V \ {a, b}).card := by positivity
    have hsq : (1 + μ) ^ #{a, b} ≤ 2 ^ 2 * ((1 + μ) / 2 + μ ^ 2) := by
      rw [card_pair hab]; nlinarith
    calc c * θ ^ (m - 1) * 2 ^ (V \ {a, b}).card * (1 + μ) ^ #{a, b}
        ≤ c * θ ^ (m - 1) * 2 ^ (V \ {a, b}).card * (2 ^ 2 * ((1 + μ) / 2 + μ ^ 2)) := by
          gcongr
      _ = _ := by ring
  · -- the control in `V`, the target outside
    have h := localNormSq_oneIn_le hab hC hCu
      (fun Z hZa hZb => twirl_target_cnot_conj_eq_zero hab hZa hZb) hq0 hq1 haV hbV X
    rw [depolSite_comm] at h
    rw [hN]
    refine hfin _ (h.trans ?_)
    have hdep' := hdep a haV (mem_insert_self a {b})
    have hP := hX.2 (insert b V) (m - 1) (hdep' _ (subset_insert a _))
    have hR := hX.2 V (m - 1) (hdep' V ((subset_insert b V).trans (subset_insert a _)))
    have hS := hX.2 (V.erase a) (m - 1)
      (hdep' _ ((erase_subset a V).trans ((subset_insert b V).trans (subset_insert a _))))
    rw [card_insert_of_notMem hbV] at hP
    have hcard : V.card = (V.erase a).card + 1 := (card_erase_add_one haV).symm
    rw [hcard] at hP hR ⊢
    have hT : 0 ≤ c * 2 ^ (V.erase a).card * θ ^ (m - 1) := by positivity
    have e1 : c * 2 ^ ((V.erase a).card + 1 + 1) * θ ^ (m - 1) =
        4 * (c * 2 ^ (V.erase a).card * θ ^ (m - 1)) := by ring
    have e2 : c * 2 ^ ((V.erase a).card + 1) * θ ^ (m - 1) =
        2 * (c * 2 ^ (V.erase a).card * θ ^ (m - 1)) := by ring
    rw [e1] at hP
    rw [e2] at hR
    have h1μ : 0 ≤ 1 - μ := by linarith
    have hμμ : 0 ≤ μ * (1 - μ) := mul_nonneg hμ0 h1μ
    calc μ ^ 2 * localNormSq (insert b V) X + μ * (1 - μ) * localNormSq V X +
          (1 - μ) * localNormSq (V.erase a) X
        ≤ μ ^ 2 * (4 * (c * 2 ^ (V.erase a).card * θ ^ (m - 1))) +
          μ * (1 - μ) * (2 * (c * 2 ^ (V.erase a).card * θ ^ (m - 1))) +
          (1 - μ) * (c * 2 ^ (V.erase a).card * θ ^ (m - 1)) := by gcongr
      _ = _ := by ring
  · -- the target in `V`, the control outside
    have h := localNormSq_oneIn_le hab.symm (by rw [pair_comm]; exact hC) hCu
      (fun Z hZb hZa => twirl_control_cnot_conj_eq_zero hab hZb hZa) hq0 hq1 hbV haV X
    rw [hN]
    refine hfin _ (h.trans ?_)
    have hdep' := hdep b hbV (by simp)
    have hP := hX.2 (insert a V) (m - 1)
      (hdep' _ (insert_subset_insert a (subset_insert b V)))
    have hR := hX.2 V (m - 1) (hdep' V ((subset_insert b V).trans (subset_insert a _)))
    have hS := hX.2 (V.erase b) (m - 1)
      (hdep' _ ((erase_subset b V).trans ((subset_insert b V).trans (subset_insert a _))))
    rw [card_insert_of_notMem haV] at hP
    have hcard : V.card = (V.erase b).card + 1 := (card_erase_add_one hbV).symm
    rw [hcard] at hP hR ⊢
    have hT : 0 ≤ c * 2 ^ (V.erase b).card * θ ^ (m - 1) := by positivity
    have e1 : c * 2 ^ ((V.erase b).card + 1 + 1) * θ ^ (m - 1) =
        4 * (c * 2 ^ (V.erase b).card * θ ^ (m - 1)) := by ring
    have e2 : c * 2 ^ ((V.erase b).card + 1) * θ ^ (m - 1) =
        2 * (c * 2 ^ (V.erase b).card * θ ^ (m - 1)) := by ring
    rw [e1] at hP
    rw [e2] at hR
    have h1μ : 0 ≤ 1 - μ := by linarith
    have hμμ : 0 ≤ μ * (1 - μ) := mul_nonneg hμ0 h1μ
    calc μ ^ 2 * localNormSq (insert a V) X + μ * (1 - μ) * localNormSq V X +
          (1 - μ) * localNormSq (V.erase b) X
        ≤ μ ^ 2 * (4 * (c * 2 ^ (V.erase b).card * θ ^ (m - 1))) +
          μ * (1 - μ) * (2 * (c * 2 ^ (V.erase b).card * θ ^ (m - 1))) +
          (1 - μ) * (c * 2 ^ (V.erase b).card * θ ^ (m - 1)) := by gcongr
      _ = _ := by ring
  · -- neither qubit in `V`
    have hdisj : Disjoint V {a, b} := by
      rw [disjoint_left]
      intro v hv hv'
      rcases mem_insert.1 hv' with rfl | h
      · exact haV hv
      · rw [mem_singleton] at h; subst h; exact hbV hv
    rw [localNormSq_noisyGate_of_disjoint q hC hCu hdisj]
    exact hX.2 V m fun v hv => (hm v hv).trans (hd v fun h' => disjoint_left.1 hdisj hv h')

end CNOT

/-! ## Theorem 1 for circuits -/

section Circuits

/-- **From the invariant to tests** (Observation 5 and Cauchy-Schwarz): if `δ` satisfies the
invariant with `c = 2 / 2 ^ n` and the qubits of `S` have depth at least `m`, then every test `M`
on `S` has `(Tr (M δ)) ^ 2 ≤ 2 ^ (|S| + 1) θ ^ m`. -/
theorem sq_re_trace_le_of_depthBound {θ : ℝ} {d : ι → ℕ} {δ : Op ι}
    (hδ : DepthBound (2 / 2 ^ Fintype.card ι) θ d δ) {S : Finset ι} {M : Op ι}
    (hM : IsLocal S M) (hE : IsEffect M) {m : ℕ} (hm : ∀ v ∈ S, m ≤ d v) :
    ((M * δ).trace.re) ^ 2 ≤ 2 ^ (S.card + 1) * θ ^ m := by
  have hloc : (M * δ).trace = (M * twirlSet Sᶜ δ).trace := by
    rw [trace_mul_twirlSet, twirlSet_eq_self fun i hi => hM i (mem_compl.1 hi)]
  have hL := hδ.2 S m hm
  have hN := hsNormSq_le_of_isEffect hE
  have hpos : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  calc ((M * δ).trace.re) ^ 2 ≤ Complex.normSq (M * δ).trace := by
        rw [Complex.normSq_apply]
        nlinarith [sq_nonneg (M * δ).trace.im]
    _ ≤ hsNormSq M * localNormSq S δ := by rw [hloc]; exact normSq_trace_mul_le _ _
    _ ≤ 2 ^ Fintype.card ι * (2 / 2 ^ Fintype.card ι * 2 ^ S.card * θ ^ m) :=
        mul_le_mul hN hL (localNormSq_nonneg _ _) hpos.le
    _ = 2 ^ (S.card + 1) * θ ^ m := by
        field_simp
        ring

/-- Running a circuit given as a sequence of steps. -/
def runSteps (Φ : ℕ → Op ι →ₗ[ℂ] Op ι) (ρ : Op ι) : ℕ → Op ι
  | 0 => ρ
  | t + 1 => Φ t (runSteps Φ ρ t)

/-- **Theorem 1 of Kempe, Regev, Unger and de Wolf for arbitrary circuits.** Let every step `Φ t`
of a circuit preserve the invariant from the depths `D t` to `D (t + 1)`, starting from depth `0`.
For any two input states and every test `M` on output qubits `S` of depth at least `m` after `T`
steps, the probabilities of `M` differ by at most `√(2 ^ (|S| + 1) θ ^ m)`. -/
theorem sq_sub_le_of_preserves {θ : ℝ} (hθ0 : 0 ≤ θ) {Φ : ℕ → Op ι →ₗ[ℂ] Op ι}
    {D : ℕ → ι → ℕ} (hD0 : ∀ v, D 0 v = 0) (hΦ : ∀ t, Preserves θ (D t) (D (t + 1)) (Φ t))
    {ρ σ : Op ι} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ1 : σ.trace = 1) (T : ℕ) {S : Finset ι} {M : Op ι} (hM : IsLocal S M)
    (hE : IsEffect M) {m : ℕ} (hm : ∀ v ∈ S, m ≤ D T v) :
    (((M * runSteps Φ ρ T).trace).re - ((M * runSteps Φ σ T).trace).re) ^ 2 ≤
      2 ^ (S.card + 1) * θ ^ m := by
  have hb : ∀ t, DepthBound (2 / 2 ^ Fintype.card ι) θ (D t)
      (runSteps Φ ρ t - runSteps Φ σ t) := by
    intro t
    induction t with
    | zero =>
      have : D 0 = fun _ => 0 := funext hD0
      rw [this]
      exact depthBound_sub hθ0 hρ hσ hρ1 hσ1
    | succ t ih =>
      have e : runSteps Φ ρ (t + 1) - runSteps Φ σ (t + 1) =
          Φ t (runSteps Φ ρ t - runSteps Φ σ t) := by
        simp only [runSteps, map_sub]
      rw [e]
      exact hΦ t _ (by positivity) _ ih
  rw [← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub]
  exact sq_re_trace_le_of_depthBound (hb T) hM hE hm

/-- Composing a list of linear maps, the head first. -/
def compList : List (Op ι →ₗ[ℂ] Op ι) → Op ι →ₗ[ℂ] Op ι
  | [] => LinearMap.id
  | G :: L => compList L ∘ₗ G

/-- **Noise-free one-qubit maps change no depth**: a list of one-qubit maps (on any qubits)
preserves the invariant at fixed depths. -/
theorem preserves_compList {θ : ℝ} {d : ι → ℕ} :
    ∀ L : List (Op ι →ₗ[ℂ] Op ι), (∀ G ∈ L, ∃ i β, IsQubitMap i β G) →
      Preserves θ d d (compList L)
  | [], _ => fun _ _ _ hX => hX
  | G :: L, hL => by
    obtain ⟨i, β, hG⟩ := hL G (List.mem_cons_self ..)
    exact (preserves_qubitMap hG fun _ => le_rfl).comp
      (preserves_compList L fun G' hG' => hL G' (List.mem_cons_of_mem _ hG'))

/-- **Theorem 1 with arbitrary noise-free one-qubit gates** (the model of Kempe, Regev, Unger and
de Wolf with `ε₁ = 0`): at each level every qubit is depolarized with strength `q`, a layer
`W t` with norm light cone factor `k` acts (gates on at most `k` qubits,
`hasNormLightCone_layer`), and then any list `G t` of one-qubit maps (for instance channels of
the Ruskai-Szarek-Werner hull, resets, amplitude damping, unitaries). If
`(1 + (1 - q) ^ 2) ^ k ≤ 2 θ ≤ 2`, the squared bias of any test on `S` after `T` levels is at most
`2 ^ (|S| + 1) θ ^ T`. -/
theorem sq_sub_le_of_layers_qubitMaps {θ : ℝ} (hθ1 : θ ≤ 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {k : ℕ} (hθ : (1 + (1 - q) ^ 2) ^ k ≤ 2 * θ) {W : ℕ → Op ι} (hWu : ∀ t, (W t)ᴴ * W t = 1)
    (hW : ∀ t, HasNormLightCone k (W t)) {G : ℕ → List (Op ι →ₗ[ℂ] Op ι)}
    (hG : ∀ t, ∀ g ∈ G t, ∃ i β, IsQubitMap i β g) {ρ σ : Op ι} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) (T : ℕ) {S : Finset ι}
    {M : Op ι} (hM : IsLocal S M) (hE : IsEffect M) :
    (((M * runSteps (fun t => compList (G t) ∘ₗ conjMap (W t) ∘ₗ depolSet q univ) ρ T).trace).re -
      ((M * runSteps (fun t => compList (G t) ∘ₗ conjMap (W t) ∘ₗ depolSet q univ) σ
        T).trace).re) ^ 2 ≤ 2 ^ (S.card + 1) * θ ^ T := by
  have hθ0 : 0 ≤ θ := by
    have : 0 < (1 + (1 - q) ^ 2) ^ k := by positivity
    linarith
  refine sq_sub_le_of_preserves hθ0 (D := fun t _ => t) (fun _ => rfl) (fun t => ?_) hρ hσ hρ1
    hσ1 T hM hE fun _ _ => le_rfl
  have h1 := preserves_noisyLayer hθ1 hq0 hq1 hθ (hWu t) (hW t)
    (d := fun _ => t) (d' := fun _ => t + 1) fun _ _ => le_rfl
  have h2 := preserves_compList (θ := θ) (d := fun _ => t + 1) (G t) (hG t)
  exact h1.comp h2

/-! ### Circuits of gates -/

/-- **The gates of a non-layered circuit.** `unitary A U`: a unitary `U` on the qubits `A`,
after depolarizing noise on `A`; `cnot a b`: a `CNOT` after depolarizing noise on `a` and `b`;
`qubit i G`: a noise-free one-qubit map on `i`; `noisyQubit i G`: a one-qubit map on `i`
followed by depolarizing noise on `i`. -/
inductive Gate (ι : Type) where
  | unitary (A : Finset ι) (U : Op ι)
  | cnot (a b : ι)
  | qubit (i : ι) (G : Op ι →ₗ[ℂ] Op ι)
  | noisyQubit (i : ι) (G : Op ι →ₗ[ℂ] Op ι)

/-- The least depth on a set of qubits (`0` for the empty set). -/
noncomputable def minDepth (A : Finset ι) (d : ι → ℕ) : ℕ :=
  if h : A.Nonempty then A.inf' h d else 0

omit [Fintype ι] [DecidableEq ι] in
theorem minDepth_le {A : Finset ι} (d : ι → ℕ) {a : ι} (ha : a ∈ A) : minDepth A d ≤ d a := by
  have hA : A.Nonempty := ⟨a, ha⟩
  simp only [minDepth, hA, ↓reduceDIte]
  exact inf'_le d ha

namespace Gate

/-- The action of a gate, with noise of strength `q`. -/
noncomputable def map (q : ℝ) : Gate ι → Op ι →ₗ[ℂ] Op ι
  | unitary A U => conjMap U ∘ₗ depolSet q A
  | cnot a b => conjMap (cnotOp a b) ∘ₗ depolSet q {a, b}
  | qubit _ G => G
  | noisyQubit i G => depolSite q i ∘ₗ G

/-- The depths after a gate: a noisy gate sets the depth of its qubits to one more than their
least depth; a noise-free one-qubit map changes nothing. -/
noncomputable def depth : Gate ι → (ι → ℕ) → ι → ℕ
  | unitary A _, d => fun v => if v ∈ A then minDepth A d + 1 else d v
  | cnot a b, d => fun v => if v = a ∨ v = b then min (d a) (d b) + 1 else d v
  | qubit _ _, d => d
  | noisyQubit i _, d => Function.update d i (d i + 1)

/-- The gates allowed in circuits of `k`-qubit gates. -/
def Valid (k : ℕ) : Gate ι → Prop
  | unitary A U => A.card ≤ k ∧ IsLocal A U ∧ Uᴴ * U = 1
  | cnot a b => a ≠ b
  | qubit i G => ∃ β, IsQubitMap i β G
  | noisyQubit i G => ∃ β, IsQubitMap i β G

/-- **Every valid gate preserves the invariant** if `(1 + μ) ^ k ≤ 2 θ`,
`(1 + μ) / 2 + μ ^ 2 ≤ θ` and `θ ≤ 1`, `μ = (1 - q) ^ 2`. -/
theorem preserves {θ : ℝ} (hθ1 : θ ≤ 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k : ℕ}
    (hθk : (1 + (1 - q) ^ 2) ^ k ≤ 2 * θ)
    (hθc : (1 + (1 - q) ^ 2) / 2 + ((1 - q) ^ 2) ^ 2 ≤ θ) (d : ι → ℕ) :
    ∀ g : Gate ι, g.Valid k → Preserves θ d (g.depth d) (g.map q)
  | unitary A U, ⟨hAk, hU, hUu⟩ => by
    refine preserves_noisyGate hθ1 hq0 hq1 hθk hAk hU hUu (fun v hv => ?_) fun v hv a ha => ?_
    · simp [depth, hv]
    · simp only [depth, hv, ↓reduceIte]
      exact Nat.add_le_add_right (minDepth_le d ha) 1
  | cnot a b, hab => by
    refine preserves_noisyCNOT hθ1 hq0 hq1 hθc hab (fun v hv => ?_) fun v hv w hw => ?_
    · have : ¬(v = a ∨ v = b) := by simpa using hv
      simp [depth, this]
    · have hv' : v = a ∨ v = b := by simpa using hv
      simp only [depth, hv', ↓reduceIte]
      rcases (by simpa using hw : w = a ∨ w = b) with rfl | rfl
      · exact Nat.add_le_add_right (min_le_left _ _) 1
      · exact Nat.add_le_add_right (min_le_right _ _) 1
  | qubit i G, ⟨β, hG⟩ => preserves_qubitMap hG fun _ => le_rfl
  | noisyQubit i G, ⟨β, hG⟩ => by
    have hμ := sq_nonneg (1 - q)
    refine preserves_noisyQubitMap hθ1 hq0 hq1 (by nlinarith) hG (fun v hv => ?_) ?_
    · simp [depth, Function.update_of_ne hv]
    · simp [depth]

end Gate

/-- The linear map of a circuit (a list of gates, the head first). -/
noncomputable def circuitMap (q : ℝ) : List (Gate ι) → Op ι →ₗ[ℂ] Op ι
  | [] => LinearMap.id
  | g :: L => circuitMap q L ∘ₗ g.map q

/-- The depths after a circuit. -/
noncomputable def depthAfter : List (Gate ι) → (ι → ℕ) → ι → ℕ
  | [], d => d
  | g :: L, d => depthAfter L (g.depth d)

theorem preserves_circuitMap {θ : ℝ} (hθ1 : θ ≤ 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {k : ℕ} (hθk : (1 + (1 - q) ^ 2) ^ k ≤ 2 * θ)
    (hθc : (1 + (1 - q) ^ 2) / 2 + ((1 - q) ^ 2) ^ 2 ≤ θ) :
    ∀ (L : List (Gate ι)) (d : ι → ℕ), (∀ g ∈ L, g.Valid k) →
      Preserves θ d (depthAfter L d) (circuitMap q L)
  | [], _, _ => fun _ _ _ hX => hX
  | g :: L, d, hL =>
    (Gate.preserves hθ1 hq0 hq1 hθk hθc d g (hL g (List.mem_cons_self ..))).comp
      (preserves_circuitMap hθ1 hq0 hq1 hθk hθc L _
        fun g' hg' => hL g' (List.mem_cons_of_mem _ hg'))

/-- **Theorem 1 for non-layered circuits** of noisy `k`-qubit gates, noisy `CNOT`s, noise-free
and noisy one-qubit maps: if `(1 + μ) ^ k ≤ 2 θ`, `(1 + μ) / 2 + μ ^ 2 ≤ θ` and `θ ≤ 1`
(`μ = (1 - q) ^ 2`), then after the circuit `L` any test on output qubits `S` of depth at least
`m` has squared bias at most `2 ^ (|S| + 1) θ ^ m` between any two inputs. -/
theorem sq_sub_le_circuit {θ : ℝ} (hθ1 : θ ≤ 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k : ℕ}
    (hθk : (1 + (1 - q) ^ 2) ^ k ≤ 2 * θ)
    (hθc : (1 + (1 - q) ^ 2) / 2 + ((1 - q) ^ 2) ^ 2 ≤ θ) (L : List (Gate ι))
    (hL : ∀ g ∈ L, g.Valid k) {ρ σ : Op ι} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) {S : Finset ι} {M : Op ι} (hM : IsLocal S M)
    (hE : IsEffect M) {m : ℕ} (hm : ∀ v ∈ S, m ≤ depthAfter L (fun _ => 0) v) :
    (((M * circuitMap q L ρ).trace).re - ((M * circuitMap q L σ).trace).re) ^ 2 ≤
      2 ^ (S.card + 1) * θ ^ m := by
  have hθ0 : 0 ≤ θ := by nlinarith [sq_nonneg (1 - q)]
  have h := preserves_circuitMap hθ1 hq0 hq1 hθk hθc L (fun _ => 0) hL _ (by positivity) _
    (depthBound_sub hθ0 hρ hσ hρ1 hσ1)
  rw [← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub, ← map_sub]
  exact sq_re_trace_le_of_depthBound h hM hE hm

/-- For `k ≥ 2` the single condition `(1 + μ) ^ k < 2` (that is `q > 1 - √(2 ^ (1 / k) - 1)`,
`one_add_sq_pow_lt_two_iff`) gives `θ = (1 + μ) ^ k / 2 < 1` satisfying both conditions. -/
theorem exists_theta_noisyGate {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k : ℕ} (hk : 2 ≤ k)
    (hk2 : (1 + (1 - q) ^ 2) ^ k < 2) :
    ∃ θ : ℝ, θ < 1 ∧ (1 + (1 - q) ^ 2) ^ k ≤ 2 * θ ∧
      (1 + (1 - q) ^ 2) / 2 + ((1 - q) ^ 2) ^ 2 ≤ θ := by
  have hμ0 : 0 ≤ (1 - q) ^ 2 := sq_nonneg _
  have hμ1 : (1 - q) ^ 2 ≤ 1 := by nlinarith
  refine ⟨(1 + (1 - q) ^ 2) ^ k / 2, by linarith, by linarith, ?_⟩
  have h2 : (1 + (1 - q) ^ 2) ^ 2 ≤ (1 + (1 - q) ^ 2) ^ k :=
    pow_le_pow_right₀ (by linarith) hk
  nlinarith

/-- **The `CNOT` threshold**: for `μ = (1 - q) ^ 2 < 1 / 2`, `θ = (1 + μ) / 2 + μ ^ 2 < 1`
satisfies the conditions for gates on at most one qubit (`k = 1`) and `CNOT`s. -/
theorem exists_theta_cnot {q : ℝ} (hμ : (1 - q) ^ 2 < 1 / 2) :
    ∃ θ : ℝ, θ < 1 ∧ (1 + (1 - q) ^ 2) ^ 1 ≤ 2 * θ ∧
      (1 + (1 - q) ^ 2) / 2 + ((1 - q) ^ 2) ^ 2 ≤ θ := by
  have hμ0 : 0 ≤ (1 - q) ^ 2 := sq_nonneg _
  refine ⟨(1 + (1 - q) ^ 2) / 2 + ((1 - q) ^ 2) ^ 2, by nlinarith, by nlinarith, le_rfl⟩

/-- The condition `(1 - q) ^ 2 < 1 / 2` holds for `q > 1 - 1 / √2 ≈ 0.2929`. -/
theorem sq_one_sub_lt_half {q : ℝ} (hq : 1 - 1 / √2 < q) (hq1 : q ≤ 1) : (1 - q) ^ 2 < 1 / 2 := by
  have h0 : 0 ≤ 1 - q := by linarith
  have h1 : 1 - q < 1 / √2 := by linarith
  have h2 : (1 / √2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_pow]
  calc (1 - q) ^ 2 < (1 / √2) ^ 2 := pow_lt_pow_left₀ h1 h0 two_ne_zero
    _ = 1 / 2 := h2

/-- In particular every `q ≥ 0.293` works. -/
theorem sq_one_sub_lt_half_of_le {q : ℝ} (hq : 293 / 1000 ≤ q) (hq1 : q ≤ 1) :
    (1 - q) ^ 2 < 1 / 2 := by
  nlinarith

/-- **The `29.3%` bound of Kempe, Regev, Unger and de Wolf** (Section 4): in circuits whose only
multi-qubit gate is the `CNOT`, with arbitrary one-qubit maps (noise-free or followed by noise;
any convex combination of unitaries and maps `J`, `isQubitMap_rswHull`), and depolarizing noise
of strength `q > 1 - 1 / √2 ≈ 29.3%` on the inputs of every noisy gate, there is `θ < 1` such
that every test on output qubits of depth at least `m` has squared bias at most
`2 ^ (|S| + 1) θ ^ m` between any two inputs. -/
theorem cnot_threshold {q : ℝ} (hq : 1 - 1 / √2 < q) (hq1 : q ≤ 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ (L : List (Gate ι)), (∀ g ∈ L, g.Valid 1) →
      ∀ {ρ σ : Op ι}, ρ.PosSemidef → σ.PosSemidef → ρ.trace = 1 → σ.trace = 1 →
      ∀ {S : Finset ι} {M : Op ι}, IsLocal S M → IsEffect M →
      ∀ {m : ℕ}, (∀ v ∈ S, m ≤ depthAfter L (fun _ => 0) v) →
        (((M * circuitMap q L ρ).trace).re - ((M * circuitMap q L σ).trace).re) ^ 2 ≤
          2 ^ (S.card + 1) * θ ^ m := by
  have hq0 : 0 ≤ q := by
    have : 1 / √2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact Real.one_le_sqrt.2 (by norm_num)
    linarith
  obtain ⟨θ, hθ1, hθk, hθc⟩ := exists_theta_cnot (sq_one_sub_lt_half hq hq1)
  have hθ0 : 0 ≤ θ := by nlinarith [sq_nonneg (1 - q)]
  exact ⟨θ, hθ0, hθ1, fun L hL ρ σ hρ hσ hρ1 hσ1 S M hM hE m hm =>
    sq_sub_le_circuit hθ1.le hq0 hq1 hθk hθc L hL hρ hσ hρ1 hσ1 hM hE hm⟩

/-- **The general bound for non-layered circuits** of noisy gates on at most `k ≥ 2` qubits,
noisy `CNOT`s and arbitrary one-qubit maps: for `q > 1 - √(2 ^ (1 / k) - 1)` there is `θ < 1`
such that every test on output qubits of depth at least `m` has squared bias at most
`2 ^ (|S| + 1) θ ^ m`. -/
theorem noisyGate_threshold {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k : ℕ} (hk : 2 ≤ k)
    (hq : 1 - √(2 ^ ((k : ℝ)⁻¹) - 1) < q) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ (L : List (Gate ι)), (∀ g ∈ L, g.Valid k) →
      ∀ {ρ σ : Op ι}, ρ.PosSemidef → σ.PosSemidef → ρ.trace = 1 → σ.trace = 1 →
      ∀ {S : Finset ι} {M : Op ι}, IsLocal S M → IsEffect M →
      ∀ {m : ℕ}, (∀ v ∈ S, m ≤ depthAfter L (fun _ => 0) v) →
        (((M * circuitMap q L ρ).trace).re - ((M * circuitMap q L σ).trace).re) ^ 2 ≤
          2 ^ (S.card + 1) * θ ^ m := by
  have hk2 := (one_add_sq_pow_lt_two_iff hq1 (by omega : 0 < k)).2 hq
  obtain ⟨θ, hθ1, hθk, hθc⟩ := exists_theta_noisyGate hq0 hq1 hk hk2
  have hθ0 : 0 ≤ θ := by nlinarith [sq_nonneg (1 - q)]
  exact ⟨θ, hθ0, hθ1, fun L hL ρ σ hρ hσ hρ1 hσ1 S M hM hE m hm =>
    sq_sub_le_circuit hθ1.le hq0 hq1 hθk hθc L hL hρ hσ hρ1 hσ1 hM hE hm⟩

/-! ### Non-vacuity: a chain of `CNOT`s on two qubits -/

theorem depth_cnot_const (t : ℕ) :
    (Gate.cnot (0 : Fin 2) 1).depth (fun _ => t) = fun _ => t + 1 := by
  funext v
  have hv : v = 0 ∨ v = 1 := by fin_cases v <;> simp
  simp [Gate.depth, hv]

theorem depthAfter_replicate_cnot (T t : ℕ) :
    depthAfter (List.replicate T (Gate.cnot (0 : Fin 2) 1)) (fun _ => t) = fun _ => t + T := by
  induction T generalizing t with
  | zero => rfl
  | succ T ih =>
    rw [List.replicate_succ, depthAfter, depth_cnot_const, ih]
    funext v
    omega

/-- **A chain of `T` noisy `CNOT`s on two qubits forgets its input** for `q > 1 - 1 / √2`: every
two-qubit test has squared bias at most `8 θ ^ T` with `θ < 1`. -/
theorem cnot_chain_forgets {q : ℝ} (hq : 1 - 1 / √2 < q) (hq1 : q ≤ 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ (T : ℕ) {ρ σ : Op (Fin 2)}, ρ.PosSemidef → σ.PosSemidef →
      ρ.trace = 1 → σ.trace = 1 → ∀ {M : Op (Fin 2)}, IsEffect M →
        (((M * circuitMap q (List.replicate T (Gate.cnot 0 1)) ρ).trace).re -
          ((M * circuitMap q (List.replicate T (Gate.cnot 0 1)) σ).trace).re) ^ 2 ≤
            8 * θ ^ T := by
  obtain ⟨θ, hθ0, hθ1, h⟩ := cnot_threshold (ι := Fin 2) hq hq1
  refine ⟨θ, hθ0, hθ1, fun T ρ σ hρ hσ hρ1 hσ1 M hE => ?_⟩
  have hM : IsLocal (univ : Finset (Fin 2)) M := fun i hi => absurd (mem_univ i) hi
  have hval : ∀ g ∈ List.replicate T (Gate.cnot (0 : Fin 2) 1), g.Valid 1 := by
    intro g hg
    rw [List.eq_of_mem_replicate hg]
    exact (by decide : (0 : Fin 2) ≠ 1)
  refine le_of_le_of_eq (h _ hval hρ hσ hρ1 hσ1 hM hE (m := T) fun v _ => by
    simp [depthAfter_replicate_cnot]) ?_
  norm_num

end Circuits

end KRUW

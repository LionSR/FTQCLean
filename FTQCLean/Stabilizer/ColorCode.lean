/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Certificate
import FTQCLean.Codes.Quantum.Small
import FTQCLean.Codes.Quantum.TransversalCCZ
import FTQCLean.Stabilizer.HGP

/-!
# 2D and 3D Color Codes

Topological color codes are CSS codes defined on `D`-valent, `(D + 1)`-colorable lattices whose
stabilizer check matrices support exceptionally rich transversal gate groups:

1. **General 2D Color Codes (`ColorComplex2D`) and Automatic Transversal Full Clifford Group**:
   A 2D color complex on vertices `V` and faces `F` equips each face `f` with a qubit support
   `face f : Finset V` and a color `color f : Fin 3` such that distinct same-color faces are
   disjoint, every face has even size, and every pair of faces intersects in an even number of
   vertices. Its incidence matrix `checkMatrix` satisfies `checkMatrix * checkMatrixᵀ = 0`,
   producing a self-dual CSS code `toCSSCode` with automatic transversal `CNOT` and `H`.
   When every face has size divisible by `4` (`IsDoublyEvenFaces`), our **Doubly-Even Closure
   Lemma** proves that every codeword in `C_X` has Hamming weight divisible by `4`, yielding the
   full transversal Clifford group (`CNOT`, `H`, and uniform `S = R_{π/4}^{⊗ n}`) automatically.
   For bipartite 2D color codes whose faces are not doubly even (such as the `6.6.6` honeycomb
   lattice), we also construct the general **bipartite alternating phase gate**
   `Clifford.transversalAltS bip` (`S` on one sublattice and `S†` on the other) and prove that it
   preserves the stabilizer and code space whenever every face has balanced sublattice parity
   modulo `4`.

2. **Certified Triangular 2D Color Codes**:
   * `ColorCode2D.tri7` (`[[7, 1, 3]]`): 7 qubits, 3 weight-4 faces, equal on the nose to
     `Steane713.css`, doubly even with full transversal Clifford group (`CNOT`, `H`, `S`).
   * `ColorCode2D.tri17` (`[[17, 1, 5]]`, `4.8.8` lattice): 17 qubits, 8 faces (1 weight-8 octagon
     and 7 weight-4 squares), doubly even with exact parameters `n = 17, k = 1, d = 5`, full
     transversal Clifford group (`CNOT`, `H`, uniform `S^{⊗ 17}`), and exact logical `S` action
     `X̄ ↦ i X̄ Z̄` (since `17 ≡ 1 (mod 4)`).
   * `ColorCode2D.tri19` (`[[19, 1, 5]]`, `6.6.6` lattice): 19 qubits, 9 faces (3 weight-6
     hexagons and 6 weight-4 squares), self-dual (not doubly even) with exact parameters
     `n = 19, k = 1, d = 5`, transversal `CNOT` and `H`, and exact transversal logical `S` via the
     balanced 10/9 bipartite alternating `S / S†` gate.

3. **Periodic 2D Toric Honeycomb (`6.6.6`) Color Code Family (`ColorCode2D.hex666`)**:
   On a `3m × 3n` torus (`m ≥ 1, n ≥ 1`), `hex666 m n` defines an infinite family of self-dual
   `(6, 3)`-LDPC CSS codes on `18 m n` qubits with `9 m n` weight-6 hexagonal faces properly
   3-colored by `(a - b) mod 3`. Every qubit lies in 3 faces (one of each color), yielding exact
   color-sum identities and exact topological degeneracy `numLogical = 4` for all `m, n ≥ 1`,
   together with transversal `CNOT`, `H`, and bipartite alternating `S / S†`. At `m = n = 1`, we
   certify the exact `[[18, 4, 4]]` toric color code.

4. **General 3D Color Codes (`ColorComplex3D`) and Transversal Non-Clifford `T` / `CCZ`**:
   A 3D color complex specifies `X`-type 3-cells and `Z`-type 2-faces satisfying `8 ∣ |cell c|`,
   `4 ∣ |cell c₁ ∩ cell c₂|`, `2 ∣ |cell c₁ ∩ cell c₂ ∩ cell c₃|`, and `2 ∣ |cell c ∩ face f|`.
   Our **Triorthogonal Closure Theorem** proves purely by induction that every `x, y, z ∈ C_X`
   satisfies `8 ∣ wt(x)`, `4 ∣ wt(x * y)`, and `2 ∣ wt(x * y * z)`. Consequently, any `k = 1` 3D
   color code with even faces and odd `|V|` unconditionally satisfies the trilinear-form criterion
   `CSSCode.SatisfiesTrilinear` for 3-block transversal logical `CCZ`, and when `|V| ≡ 7 (mod 8)`
   supports transversal `T = R_{π/8}^{⊗ n}`. We instantiate:
   * `ColorCode3D.tetra15` (`[[15, 1, 3]]`, 4 weight-8 cells, 18 weight-4 faces): exact equality
     with `QRM15`, certifying transversal `T` and 3-block transversal logical `CCZ`.
   * `ColorCode3D.cube8` (`[[8, 3, 2]]`, 1 weight-8 cell, 6 weight-4 faces): exact equality with
     `quantumReedMuller_0_1_3`, certifying intra-block transversal logical `CCZ` via
     `Cube832.transversalAltT`.

Source: H. Bombin and M. A. Martin-Delgado, PRL 97, 180501 (2006) & PRL 98, 160502 (2007);
A. Kubica, B. Yoshida, and F. Pastawski, New J. Phys. 17, 083026 (2015); D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (draft of 7 May 2024), Chapter 19.

## Main definitions

* `ColorComplex2D`: general 2D color code incidence structure, check matrix, and self-dual CSS code.
* `PauliAut.transversalAltS`, `Clifford.transversalAltS`: bipartite alternating `S / S†` gate.
* `ColorCode2D.tri7`, `ColorCode2D.tri17`, `ColorCode2D.tri19`: certified `[[7, 1, 3]]`,
  `[[17, 1, 5]]` (4.8.8), and `[[19, 1, 5]]` (6.6.6) triangular color codes.
* `ColorCode2D.hex666`: periodic `6.6.6` toric honeycomb color code family on `18 m n` qubits.
* `ColorComplex3D`: general 3D color code incidence structure and CSS code.
* `ColorCode3D.tetra15`, `ColorCode3D.cube8`: the `[[15, 1, 3]]` 3D tetrahedral color code and
  the `[[8, 3, 2]]` 3D cube color code.

## Main statements

* `ColorComplex2D.checkMatrix_mul_transpose_eq_zero`, `ColorComplex2D.isDoublyEven`: CSS
  orthogonality and the Doubly-Even Closure Lemma.
* `ColorComplex2D.transversalCNOT_preserves_codeSpace`,
  `ColorComplex2D.transversalH_preserves_codeSpace`,
  `ColorComplex2D.transversalS_preserves_codeSpace`,
  `ColorComplex2D.transversalAltS_preserves_codeSpace`: automatic transversal Clifford group on
  2D color codes.
* `ColorCode2D.tri7_toCSSCode_eq_steane`, `ColorCode2D.tri17_distance`,
  `ColorCode2D.tri19_distance`: certified parameters and transversal gates for `[[7, 1, 3]]`,
  `[[17, 1, 5]]`, and `[[19, 1, 5]]`.
* `ColorCode2D.hex666_numLogical_eq_four`, `ColorCode2D.hex666_1_1_distance`: exact `(6, 3)`-LDPC
  parameters, `k = 4` for all `m, n ≥ 1`, and certified `[[18, 4, 4]]` toric color code.
* `ColorComplex3D.eight_dvd_hammingNorm_C_X`, `ColorComplex3D.four_dvd_hammingNorm_mul_C_X`,
  `ColorComplex3D.two_dvd_hammingNorm_triple_C_X`,
  `ColorComplex3D.satisfiesTrilinear_of_numLogical_eq_one`,
  `ColorComplex3D.map_codeSpace_transversalT_of_numLogical_eq_one`: Triorthogonal Closure Theorem
  and automatic transversal `T` / `CCZ` on 3D color codes.
* `ColorCode3D.tetra15_toCSSCode_eq_QRM15`, `ColorCode3D.cube8_toCSSCode_eq_quantumReedMuller`:
  exact 3D color code instantiations of `QRM15` (`[[15, 1, 3]]`) and `Cube832` (`[[8, 3, 2]]`).
-/

open Finset Matrix Module

/-! ### Auxiliary binary-vector, indicator, and bitmask-coset lemmas -/

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The binary indicator vector of a finite subset `s : Finset V`. -/
def colorIndicator (s : Finset V) : V → F2 :=
  fun v => if v ∈ s then 1 else 0

omit [Fintype V] in
@[simp] theorem colorIndicator_apply (s : Finset V) (v : V) :
    colorIndicator s v = if v ∈ s then 1 else 0 :=
  rfl

/-- The Hamming weight of a set indicator equals the cardinality of the set. -/
theorem hammingNorm_colorIndicator (s : Finset V) :
    hammingNorm (colorIndicator s) = s.card := by
  rw [hammingNorm]
  refine congrArg Finset.card (Finset.ext fun v => ?_)
  simp [colorIndicator]

omit [Fintype V] in
/-- Pointwise product of two set indicators is the indicator of their intersection. -/
theorem colorIndicator_mul (s t : Finset V) (v : V) :
    colorIndicator s v * colorIndicator t v = colorIndicator (s ∩ t) v := by
  by_cases hs : v ∈ s <;> by_cases ht : v ∈ t <;> simp [colorIndicator, hs, ht]

/-- Dot product of two set indicators equals the cardinality of their intersection modulo `2`. -/
theorem dotProduct_colorIndicator (s t : Finset V) :
    colorIndicator s ⬝ᵥ colorIndicator t = ((s ∩ t).card : F2) := by
  simp only [dotProduct]
  simp_rw [colorIndicator_mul]
  simp only [colorIndicator, Finset.sum_boole]
  have h : (Finset.univ.filter fun v : V => v ∈ s ∩ t) = s ∩ t := by
    ext v
    simp
  rw [h]

/-- Two set indicators are orthogonal over `F2` iff their intersection has even cardinality. -/
theorem dotProduct_colorIndicator_eq_zero_iff (s t : Finset V) :
    colorIndicator s ⬝ᵥ colorIndicator t = 0 ↔ 2 ∣ (s ∩ t).card := by
  rw [dotProduct_colorIndicator, ZMod.natCast_eq_zero_iff]

/-- Exact binary Hamming-weight addition law:
`|x + y| + 2 |x * y| = |x| + |y|`. -/
theorem hammingNorm_add_add_two_mul {ι : Type*} [Fintype ι] (x y : ι → F2) :
    hammingNorm (x + y) + 2 * hammingNorm (fun i => x i * y i) =
      hammingNorm x + hammingNorm y := by
  simp only [hammingNorm, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if x i + y i ≠ 0 then 1 else 0) + 2 * (if x i * y i ≠ 0 then 1 else 0) =
    (if x i ≠ 0 then 1 else 0) + (if y i ≠ 0 then 1 else 0)
  generalize x i = a
  generalize y i = b
  revert a b
  decide

/-- The binary dot product equals the Hamming weight of the entrywise product modulo `2`. -/
theorem dotProduct_eq_hammingNorm_mul {ι : Type*} [Fintype ι] (x y : ι → F2) :
    x ⬝ᵥ y = (hammingNorm (fun i => x i * y i) : F2) :=
  sum_zmod_two_eq_hammingNorm (fun i => x i * y i)

/-- **General Doubly-Even Closure Lemma**: if a weakly self-dual binary linear code `C` is spanned
by a set `S` of vectors each having Hamming weight divisible by `4`, then every vector in `C` has
Hamming weight divisible by `4`. -/
theorem four_dvd_hammingNorm_of_span {ι : Type*} [Fintype ι] {S : Set (ι → F2)}
    (hWSD : LinearCode.IsWeaklySelfDual (Submodule.span F2 S : LinearCode F2 ι))
    (hgen : ∀ g ∈ S, 4 ∣ hammingNorm g) :
    ∀ x ∈ Submodule.span F2 S, 4 ∣ hammingNorm x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem g hg => exact hgen g hg
  | zero => simp
  | add a b ha hb iha ihb =>
    have hdot : a ⬝ᵥ b = 0 := LinearCode.isWeaklySelfDual_iff.1 hWSD a ha b hb
    rw [dotProduct_eq_hammingNorm_mul, ZMod.natCast_eq_zero_iff] at hdot
    have hsum := hammingNorm_add_add_two_mul a b
    obtain ⟨k₁, hk₁⟩ := iha
    obtain ⟨k₂, hk₂⟩ := ihb
    obtain ⟨k₃, hk₃⟩ := hdot
    refine ⟨k₁ + k₂ - k₃, ?_⟩
    omega
  | smul c a _ iha =>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · simp
    · simpa using iha

/-! #### Verified bitmask minimum-weight checker for binary cosets -/

/-- Population count of the lowest `n` binary digits of a natural number `m`. -/
def popcountN : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, m => (if m % 2 = 1 then 1 else 0) + popcountN n (m / 2)

/-- `popcountN n` of the bitmask encoding of `v : Fin n → F2` equals `hammingNorm v`. -/
theorem popcountN_bitmask_enc : ∀ {n : ℕ} (v : Fin n → F2),
    popcountN n ((SyndromePacking.bitmask n).enc v) = hammingNorm v
  | 0, v => by
    have hv : v = 0 := funext fun i => Fin.elim0 i
    subst hv
    simp [popcountN, hammingNorm]
  | n + 1, v => by
    have henc : (SyndromePacking.bitmask (n + 1)).enc v =
        (v 0).val + 2 * (SyndromePacking.bitmask n).enc (fun i : Fin n => v i.succ) := by
      change (∑ i : Fin (n + 1), (v i).val * 2 ^ (i : ℕ)) =
        (v 0).val + 2 * ∑ i : Fin n, (v i.succ).val * 2 ^ (i : ℕ)
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, pow_succ']
      ring
    have hv0 : (v 0).val < 2 := ZMod.val_lt _
    have hmod : ((v 0).val + 2 * (SyndromePacking.bitmask n).enc (fun i => v i.succ)) % 2 =
        (v 0).val := by
      omega
    have hdiv : ((v 0).val + 2 * (SyndromePacking.bitmask n).enc (fun i => v i.succ)) / 2 =
        (SyndromePacking.bitmask n).enc (fun i => v i.succ) := by
      omega
    rw [henc, popcountN, hmod, hdiv, popcountN_bitmask_enc, hammingNorm_fin_succ]
    congr 1
    rcases F2.eq_zero_or_eq_one (v 0) with h | h <;> simp [h, show (1 : F2).val = 1 from rfl]

/-- Depth-first check verifying that every vector obtained by XORing `acc` with any subset of the
bitmasks in `rows` has `n`-bit popcount at least `d`. -/
def allCosetWeightGE (n d : ℕ) : List ℕ → ℕ → Bool
  | [], acc => decide (d ≤ popcountN n acc)
  | r :: rs, acc => allCosetWeightGE n d rs acc && allCosetWeightGE n d rs (Nat.xor acc r)

/-- Soundness and completeness of `allCosetWeightGE`: it returns `true` iff every linear
combination of `rows` added to `u` has Hamming weight at least `d`. -/
theorem allCosetWeightGE_eq_true_iff (n d : ℕ) (rows : List (Fin n → F2)) (u : Fin n → F2) :
    allCosetWeightGE n d (rows.map (SyndromePacking.bitmask n).enc)
        ((SyndromePacking.bitmask n).enc u) = true ↔
      ∀ c : Fin rows.length → F2,
        d ≤ hammingNorm (u + ∑ i : Fin rows.length, c i • rows.get i) := by
  induction rows generalizing u with
  | nil =>
    simp only [List.map_nil, allCosetWeightGE, decide_eq_true_eq, popcountN_bitmask_enc,
      List.length_nil]
    constructor
    · intro h c
      simpa using h
    · intro h
      simpa using h (fun i => Fin.elim0 i)
  | cons r rs ih =>
    simp only [List.map_cons, allCosetWeightGE, Bool.and_eq_true]
    have hxor : Nat.xor ((SyndromePacking.bitmask n).enc u)
        ((SyndromePacking.bitmask n).enc r) = (SyndromePacking.bitmask n).enc (u + r) :=
      (SyndromePacking.bitmask n).add_enc u r
    rw [hxor, ih u, ih (u + r)]
    constructor
    · rintro ⟨h0, h1⟩ c
      have hsum : ∑ i : Fin (r :: rs).length, c i • (r :: rs).get i =
          c 0 • r + ∑ i : Fin rs.length, c i.succ • rs.get i := by
        simpa [List.length_cons] using
          Fin.sum_univ_succ (fun i : Fin (rs.length + 1) => c i • (r :: rs).get i)
      rw [hsum]
      rcases F2.eq_zero_or_eq_one (c 0) with hc | hc
      · rw [hc, zero_smul, zero_add]
        exact h0 (fun i => c i.succ)
      · rw [hc, one_smul, ← add_assoc]
        exact h1 (fun i => c i.succ)
    · intro h
      refine ⟨fun c => ?_, fun c => ?_⟩
      · have h' := h (Fin.cons (α := fun _ => F2) 0 c)
        have hsum : ∑ i : Fin (r :: rs).length,
            (Fin.cons (α := fun _ => F2) 0 c) i • (r :: rs).get i =
            ∑ i : Fin rs.length, c i • rs.get i := by
          have hs := Fin.sum_univ_succ
            (fun i : Fin (rs.length + 1) =>
              (Fin.cons (α := fun _ => F2) 0 c) i • (r :: rs).get i)
          simpa [List.length_cons] using hs
        rw [hsum] at h'
        exact h'
      · have h' := h (Fin.cons (α := fun _ => F2) 1 c)
        have hsum : ∑ i : Fin (r :: rs).length,
            (Fin.cons (α := fun _ => F2) 1 c) i • (r :: rs).get i =
            r + ∑ i : Fin rs.length, c i • rs.get i := by
          have hs := Fin.sum_univ_succ
            (fun i : Fin (rs.length + 1) =>
              (Fin.cons (α := fun _ => F2) 1 c) i • (r :: rs).get i)
          simpa [List.length_cons] using hs
        rw [hsum, ← add_assoc] at h'
        exact h'

/-- Bitmask certificate for a lower bound on the minimum weight of the coset `u + ofGenerator H`. -/
theorem coset_hammingNorm_ge_of_allCosetWeightGE {r n d : ℕ} (H : Matrix (Fin r) (Fin n) F2)
    (u : Fin n → F2) {masks : List ℕ} {um : ℕ}
    (hmasks : masks = List.ofFn fun i : Fin r => (SyndromePacking.bitmask n).enc (H.row i))
    (hum : um = (SyndromePacking.bitmask n).enc u)
    (hcheck : allCosetWeightGE n d masks um = true) :
    ∀ y ∈ LinearCode.ofGenerator H, d ≤ hammingNorm (u + y) := by
  subst hmasks hum
  have hmap : (List.ofFn fun i : Fin r => (SyndromePacking.bitmask n).enc (H.row i)) =
      (List.ofFn fun i : Fin r => H.row i).map (SyndromePacking.bitmask n).enc := by
    rw [List.map_ofFn]
    rfl
  rw [hmap, allCosetWeightGE_eq_true_iff] at hcheck
  intro y hy
  rw [LinearCode.mem_ofGenerator] at hy
  obtain ⟨c, rfl⟩ := hy
  let e : Fin (List.ofFn fun i : Fin r => H.row i).length ≃ Fin r :=
    finCongr List.length_ofFn
  have hc := hcheck (c ∘ e)
  have hsum : ∑ i : Fin (List.ofFn fun i : Fin r => H.row i).length,
      (c ∘ e) i • (List.ofFn fun i : Fin r => H.row i).get i = c ᵥ* H := by
    have h1 : ∑ i : Fin (List.ofFn fun i : Fin r => H.row i).length,
        (c ∘ e) i • (List.ofFn fun i : Fin r => H.row i).get i =
        ∑ i : Fin r, c i • H.row i := by
      refine Equiv.sum_comp e (fun i : Fin r => c i • H.row i) |>.symm.trans ?_ |>.symm
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [e]
      rfl
    rw [h1]
    funext j
    simp [Matrix.vecMul, dotProduct, Matrix.row]
  rwa [hsum] at hc

end Helpers

/-! ### Part 1: General 2D Color Codes and Automatic Transversal Full Clifford Group -/

/-- A 2D color complex on qubit vertices `V` and plaquette faces `F`: a 3-face-colorable incidence
structure in which distinct same-color faces are disjoint, every face has even size, and every pair
of faces meets in an even number of vertices (Bombin & Martin-Delgado, PRL 97, 180501 (2006);
Gottesman, Chapter 19). -/
structure ColorComplex2D (V F : Type*) [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] where
  /-- The qubit support (set of vertices) of each plaquette face. -/
  face : F → Finset V
  /-- The 3-coloring of faces (red = 0, green = 1, blue = 2). -/
  color : F → Fin 3
  /-- Distinct faces of the same color are vertex-disjoint. -/
  disjoint_same_color : ∀ f₁ f₂, f₁ ≠ f₂ → color f₁ = color f₂ → Disjoint (face f₁) (face f₂)
  /-- Every face contains an even number of vertices. -/
  even_face : ∀ f, 2 ∣ (face f).card
  /-- Any two faces intersect in an even number of vertices. -/
  even_inter : ∀ f₁ f₂, 2 ∣ (face f₁ ∩ face f₂).card

namespace ColorComplex2D

variable {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]

/-- Every face of the 2D color complex has size divisible by `4` (as in `4.8.8` lattices). -/
def IsDoublyEvenFaces (K : ColorComplex2D V F) : Prop :=
  ∀ f : F, 4 ∣ (K.face f).card

/-- The face-vertex binary parity-check matrix `H_{f, v} = 1_{v ∈ face f}` of a 2D color code. -/
def checkMatrix (K : ColorComplex2D V F) : Matrix F V F2 :=
  Matrix.of fun f v => if v ∈ K.face f then 1 else 0

@[simp] theorem checkMatrix_apply (K : ColorComplex2D V F) (f : F) (v : V) :
    K.checkMatrix f v = if v ∈ K.face f then 1 else 0 :=
  rfl

/-- Row `f` of `K.checkMatrix` is the indicator vector of `K.face f`. -/
theorem checkMatrix_row (K : ColorComplex2D V F) (f : F) :
    K.checkMatrix.row f = colorIndicator (K.face f) :=
  rfl

/-- The Hamming weight of row `f` of `K.checkMatrix` is `(K.face f).card`. -/
theorem hammingNorm_checkMatrix_row (K : ColorComplex2D V F) (f : F) :
    hammingNorm (K.checkMatrix.row f) = (K.face f).card :=
  hammingNorm_colorIndicator (K.face f)

/-- The Hamming weight of column `v` of `K.checkMatrix` is the number of faces containing `v`. -/
theorem hammingNorm_checkMatrix_col (K : ColorComplex2D V F) (v : V) :
    hammingNorm (K.checkMatrix.col v) = (Finset.univ.filter fun f : F => v ∈ K.face f).card := by
  rw [hammingNorm]
  refine congrArg Finset.card (Finset.ext fun f => ?_)
  simp [Matrix.col, checkMatrix]

/-- **CSS orthogonality of 2D color codes**: `checkMatrix * checkMatrixᵀ = 0` over `F2`, because
every pair of faces intersects in an even number of vertices. -/
theorem checkMatrix_mul_transpose_eq_zero (K : ColorComplex2D V F) :
    K.checkMatrix * K.checkMatrixᵀ = 0 := by
  ext f₁ f₂
  change colorIndicator (K.face f₁) ⬝ᵥ colorIndicator (K.face f₂) = 0
  exact (dotProduct_colorIndicator_eq_zero_iff (K.face f₁) (K.face f₂)).2 (K.even_inter f₁ f₂)

/-- The self-dual CSS code defined by a 2D color complex, with `H_X = H_Z = checkMatrix`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/2d_color> -/
def toCSSCode (K : ColorComplex2D V F) : CSSCode V :=
  CSSCode.ofCheck K.checkMatrix K.checkMatrix K.checkMatrix_mul_transpose_eq_zero

/-- The stabilizer code associated to a 2D color complex. -/
def toStabCode (K : ColorComplex2D V F) : StabCode V :=
  K.toCSSCode.toStabCode

@[simp] theorem toCSSCode_C_X (K : ColorComplex2D V F) :
    K.toCSSCode.C_X = LinearCode.ofGenerator K.checkMatrix :=
  rfl

@[simp] theorem toCSSCode_C_Z (K : ColorComplex2D V F) :
    K.toCSSCode.C_Z = LinearCode.ofGenerator K.checkMatrix :=
  rfl

/-- Every 2D color code is a self-dual CSS code (`C_X = C_Z`). -/
theorem isSelfDual (K : ColorComplex2D V F) : K.toCSSCode.IsSelfDual :=
  rfl

/-- The all-ones vector lies in `C_X.dual = C_Z.dual`, because every face has even size. -/
theorem one_mem_dual_C_X (K : ColorComplex2D V F) : (1 : V → F2) ∈ K.toCSSCode.C_X.dual := by
  rw [toCSSCode_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  funext f
  change colorIndicator (K.face f) ⬝ᵥ (1 : V → F2) = 0
  have h1 : (1 : V → F2) = colorIndicator Finset.univ := by
    funext v; simp [colorIndicator]
  rw [h1, dotProduct_colorIndicator_eq_zero_iff, Finset.inter_univ]
  exact K.even_face f

/-- Every `X`-stabilizer vector of a 2D color code has even Hamming weight. -/
theorem even_hammingNorm_C_X (K : ColorComplex2D V F) {x : V → F2} (hx : x ∈ K.toCSSCode.C_X) :
    2 ∣ hammingNorm x := by
  have hdot : x ⬝ᵥ (1 : V → F2) = 0 := LinearCode.mem_dual.1 K.one_mem_dual_C_X x hx
  have hsum : ∑ v : V, x v = 0 := by simpa [dotProduct] using hdot
  rw [sum_zmod_two_eq_hammingNorm] at hsum
  exact (ZMod.natCast_eq_zero_iff _ _).1 hsum

/-- **Doubly-Even Closure Lemma for 2D Color Codes**: if every face of `K` has size divisible by
`4`, then every `X`-stabilizer codeword of `K.toCSSCode` has Hamming weight divisible by `4`. -/
theorem isDoublyEven (K : ColorComplex2D V F) (h4 : K.IsDoublyEvenFaces) :
    K.toCSSCode.IsDoublyEven := by
  have hWSD : K.toCSSCode.C_X.IsWeaklySelfDual := K.isSelfDual.isWeaklySelfDual_C_X
  refine four_dvd_hammingNorm_of_span hWSD ?_
  rintro _ ⟨f, rfl⟩
  rw [hammingNorm_checkMatrix_row]
  exact h4 f

/-! #### Automatic transversal Clifford group on 2D color codes -/

/-- Transversal `CNOT` preserves the two-block stabilizer of every 2D color code. -/
theorem transversalCNOT_preserves_stabilizer (K : ColorComplex2D V F) :
    K.toCSSCode.twoBlock.toStabCode.mapAut (PauliAut.transversalCNOT V) =
      K.toCSSCode.twoBlock.toStabCode :=
  K.toCSSCode.mapAut_transversalCNOT

/-- Transversal `CNOT` preserves the two-block code space of every 2D color code. -/
theorem transversalCNOT_preserves_codeSpace (K : ColorComplex2D V F) :
    K.toCSSCode.twoBlock.toStabCode.codeSpace.map (Clifford.transversalCNOT V).mulVecLin =
      K.toCSSCode.twoBlock.toStabCode.codeSpace :=
  K.toCSSCode.map_codeSpace_transversalCNOT

/-- Transversal Hadamard `H^{⊗ n}` preserves the stabilizer of every 2D color code. -/
theorem transversalH_preserves_stabilizer (K : ColorComplex2D V F) :
    K.toStabCode.mapAut (PauliAut.transversalH V) = K.toStabCode :=
  K.isSelfDual.mapAut_transversalH

/-- Transversal Hadamard `H^{⊗ n}` preserves the code space of every 2D color code. -/
theorem transversalH_preserves_codeSpace (K : ColorComplex2D V F) :
    K.toStabCode.codeSpace.map (Clifford.transversalH V).mulVecLin = K.toStabCode.codeSpace :=
  K.isSelfDual.map_codeSpace_transversalH

/-- Transversal phase gate `S^{⊗ n}` preserves the stabilizer of every doubly-even 2D color code. -/
theorem transversalS_preserves_stabilizer (K : ColorComplex2D V F) (h4 : K.IsDoublyEvenFaces) :
    K.toStabCode.mapAut (PauliAut.transversalS V) = K.toStabCode :=
  K.isSelfDual.mapAut_transversalS (K.isDoublyEven h4)

/-- Transversal phase gate `S^{⊗ n}` preserves the code space of every doubly-even 2D color code. -/
theorem transversalS_preserves_codeSpace (K : ColorComplex2D V F) (h4 : K.IsDoublyEvenFaces) :
    K.toStabCode.codeSpace.map (Clifford.transversalS V).mulVecLin = K.toStabCode.codeSpace :=
  K.isSelfDual.map_codeSpace_transversalS (K.isDoublyEven h4)

/-! #### Coset-distance characterization for odd-length `k = 1` 2D color codes -/

/-- For a 2D color code on an odd number of qubits with `k = 1` logical qubit, the all-ones vector
lies outside `C_X` and `C_Z.dual = C_X ⊔ span {1}`. -/
theorem C_Z_dual_eq_sup_one (K : ColorComplex2D V F) (hodd : Odd (Fintype.card V))
    (hk : K.toStabCode.numLogical = 1) :
    K.toCSSCode.C_Z.dual = K.toCSSCode.C_X ⊔ Submodule.span F2 {(1 : V → F2)} := by
  have h1mem : (1 : V → F2) ∈ K.toCSSCode.C_Z.dual := K.one_mem_dual_C_X
  have h1not : (1 : V → F2) ∉ K.toCSSCode.C_X := by
    intro hmem
    have heven := K.even_hammingNorm_C_X hmem
    have hw : hammingNorm (1 : V → F2) = Fintype.card V := by
      rw [hammingNorm]
      simp
    rw [hw] at heven
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨r, hr⟩ := heven
    omega
  have h1ne : (1 : V → F2) ≠ 0 := fun h0 => h1not (h0 ▸ K.toCSSCode.C_X.zero_mem)
  have hle : K.toCSSCode.C_X ⊔ Submodule.span F2 {(1 : V → F2)} ≤ K.toCSSCode.C_Z.dual :=
    sup_le K.toCSSCode.orth ((Submodule.span_singleton_le_iff_mem _ _).2 h1mem)
  have hinf : K.toCSSCode.C_X ⊓ Submodule.span F2 {(1 : V → F2)} = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv.2
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · simp
    · rw [one_smul] at hv
      exact absurd hv.1 h1not
  have hadd1 := K.toCSSCode.numLogical_toStabCode_add
  have hadd2 := LinearCode.finrank_dual_add_finrank K.toCSSCode.C_Z
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq K.toCSSCode.C_X
    (Submodule.span F2 {(1 : V → F2)})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton h1ne] at hsup
  have hk' : K.toCSSCode.toStabCode.numLogical = 1 := hk
  have hfr : Module.finrank F2 ↥(K.toCSSCode.C_X ⊔ Submodule.span F2 {(1 : V → F2)}) =
      Module.finrank F2 K.toCSSCode.C_Z.dual := by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm

/-- For an odd-length `k = 1` 2D color code, `XDistGE d` holds iff every vector in the single
nontrivial logical coset `1 + C_X` has Hamming weight at least `d`. -/
theorem xDistGE_iff_one_add (K : ColorComplex2D V F) (hodd : Odd (Fintype.card V))
    (hk : K.toStabCode.numLogical = 1) (d : ℕ) :
    K.toCSSCode.XDistGE d ↔ ∀ y ∈ K.toCSSCode.C_X, d ≤ hammingNorm (1 + y) := by
  rw [CSSCode.XDistGE, K.C_Z_dual_eq_sup_one hodd hk]
  constructor
  · intro h y hy
    by_contra hlt
    have hmem : 1 + y ∈ K.toCSSCode.C_X ⊔ Submodule.span F2 {(1 : V → F2)} :=
      Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
        (Submodule.mem_sup_left hy)
    have h1y : 1 + y ∈ K.toCSSCode.C_X := h (1 + y) hmem (not_le.1 hlt)
    have h1 : (1 : V → F2) ∈ K.toCSSCode.C_X := by
      have heq : (1 : V → F2) = (1 + y) - y := by abel
      rw [heq]
      exact K.toCSSCode.C_X.sub_mem h1y hy
    have heven := K.even_hammingNorm_C_X h1
    have hw : hammingNorm (1 : V → F2) = Fintype.card V := by rw [hammingNorm]; simp
    rw [hw] at heven
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨r, hr⟩ := heven
    omega
  · intro h x hx hlt
    rw [Submodule.mem_sup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · simpa using hy
    · exfalso
      have hge := h y hy
      rw [one_smul, add_comm] at hlt
      omega

end ColorComplex2D

/-! ### Bipartite alternating `S / S†` transversal Clifford gate -/

/-- The bipartite-signed Hamming weight of a binary vector `x : ι → F2` with respect to a vertex
bipartition `bip : ι → Bool`: `+1` for each `1`-bit on sublattice `false` (`A`) and `-1` for each
`1`-bit on sublattice `true` (`B`). -/
def bipSignedWeight {ι : Type*} [Fintype ι] (bip : ι → Bool) (x : ι → F2) : ℤ :=
  ∑ i : ι, if bip i then -((x i).val : ℤ) else ((x i).val : ℤ)

/-- Addition law modulo `4` for `bipSignedWeight`:
`bipSignedWeight bip (x + y) ≡ bipSignedWeight bip x + bipSignedWeight bip y + 2 (x · y) (mod 4)`.
Because `-2 ≡ +2 (mod 4)`, the cross-term matches the standard Pauli phase identically at every
site, regardless of the bipartition sign. -/
theorem bipSignedWeight_add_zmod4 {ι : Type*} [Fintype ι] (bip : ι → Bool) (x y : ι → F2) :
    (bipSignedWeight bip (x + y) : ZMod 4) =
      (bipSignedWeight bip x : ZMod 4) + (bipSignedWeight bip y : ZMod 4) +
        F2.toPhase (x ⬝ᵥ y) := by
  simp only [bipSignedWeight, Int.cast_sum, dotProduct, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases bip i
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
    change ((x i + y i).val : ZMod 4) =
      ((x i).val : ZMod 4) + ((y i).val : ZMod 4) + F2.toPhase (x i * y i)
    generalize x i = a; generalize y i = b; revert a b; decide
  · simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast]
    change -((x i + y i).val : ZMod 4) =
      -((x i).val : ZMod 4) + -((y i).val : ZMod 4) + F2.toPhase (x i * y i)
    generalize x i = a; generalize y i = b; revert a b; decide

namespace Pauli

variable {ι : Type*} [Fintype ι]

/-- Action of the bipartite alternating phase gate (`S` on `bip i = false`, `S†` on `bip i = true`)
on a Pauli operator in normal form. -/
def transversalAltSFun (bip : ι → Bool) (P : Pauli ι) : Pauli ι :=
  ⟨P.x, P.z + P.x, P.phase + (bipSignedWeight bip P.x : ZMod 4)⟩

/-- Inverse action of the bipartite alternating phase gate on a Pauli operator in normal form. -/
def transversalAltSInvFun (bip : ι → Bool) (P : Pauli ι) : Pauli ι :=
  ⟨P.x, P.z + P.x, P.phase - (bipSignedWeight bip P.x : ZMod 4)⟩

theorem transversalAltSInvFun_transversalAltSFun (bip : ι → Bool) (P : Pauli ι) :
    transversalAltSInvFun bip (transversalAltSFun bip P) = P := by
  ext1
  · rfl
  · simp [transversalAltSInvFun, transversalAltSFun, add_assoc, F2.vec_add_self]
  · simp [transversalAltSInvFun, transversalAltSFun]

theorem transversalAltSFun_transversalAltSInvFun (bip : ι → Bool) (P : Pauli ι) :
    transversalAltSFun bip (transversalAltSInvFun bip P) = P := by
  ext1
  · rfl
  · simp [transversalAltSInvFun, transversalAltSFun, add_assoc, F2.vec_add_self]
  · simp [transversalAltSInvFun, transversalAltSFun]

theorem transversalAltSFun_scalar (bip : ι → Bool) (k : ZMod 4) :
    transversalAltSFun bip (scalar k : Pauli ι) = scalar k := by
  ext1 <;> simp [transversalAltSFun, bipSignedWeight]

theorem transversalAltSFun_mul (bip : ι → Bool) (P Q : Pauli ι) :
    transversalAltSFun bip (P * Q) =
      transversalAltSFun bip P * transversalAltSFun bip Q := by
  ext1
  · rfl
  · change P.z + Q.z + (P.x + Q.x) = P.z + P.x + (Q.z + Q.x)
    abel
  · change P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) +
        (bipSignedWeight bip (P.x + Q.x) : ZMod 4) =
      P.phase + (bipSignedWeight bip P.x : ZMod 4) +
        (Q.phase + (bipSignedWeight bip Q.x : ZMod 4)) +
        F2.toPhase ((P.z + P.x) ⬝ᵥ Q.x)
    rw [bipSignedWeight_add_zmod4, add_dotProduct, map_add]
    abel

end Pauli

namespace PauliAut

open Pauli

variable {ι : Type*} [Fintype ι]

/-- The bipartite alternating phase gate (`S` on `bip i = false`, `S†` on `bip i = true`) as a
phase-fixing automorphism of the Pauli group. -/
def transversalAltS (bip : ι → Bool) : PauliAut ι :=
  mk { toFun := transversalAltSFun bip
       invFun := transversalAltSInvFun bip
       left_inv := transversalAltSInvFun_transversalAltSFun bip
       right_inv := transversalAltSFun_transversalAltSInvFun bip
       map_mul' := transversalAltSFun_mul bip }
    (transversalAltSFun_scalar bip)

@[simp] theorem transversalAltS_apply (bip : ι → Bool) (P : Pauli ι) :
    transversalAltS bip P = transversalAltSFun bip P :=
  rfl

@[simp] theorem inv_transversalAltS_apply (bip : ι → Bool) (P : Pauli ι) :
    (transversalAltS bip)⁻¹ P = transversalAltSInvFun bip P :=
  rfl

/-- `transversalAltS bip` maps `X^x` to `i^{bipSignedWeight bip x} X^x Z^x`. -/
theorem transversalAltS_ofX (bip : ι → Bool) (x : ι → F2) :
    transversalAltS bip (Pauli.ofX x) = ⟨x, x, (bipSignedWeight bip x : ZMod 4)⟩ := by
  ext1 <;> simp [transversalAltSFun]

/-- `transversalAltS bip` fixes every purely `Z`-type Pauli operator `Z^z`. -/
@[simp] theorem transversalAltS_ofZ (bip : ι → Bool) (z : ι → F2) :
    transversalAltS bip (Pauli.ofZ z) = Pauli.ofZ z := by
  ext1 <;> simp [transversalAltSFun, bipSignedWeight]

/-- When `(bipSignedWeight bip u : ZMod 4) = 1`, `transversalAltS bip` acts on `X^u` as exact
logical `S` (`X^u ↦ i X^u Z^u = Y^u`). -/
theorem transversalAltS_ofX_of_zmod4_eq_one (bip : ι → Bool) {u : ι → F2}
    (hu : (bipSignedWeight bip u : ZMod 4) = 1) :
    transversalAltS bip (Pauli.ofX u) = Pauli.scalar 1 * Pauli.ofX u * Pauli.ofZ u := by
  rw [transversalAltS_ofX]
  ext1
  · simp
  · simp
  · simp [hu]

section NoncommProd

variable [DecidableEq ι]

private theorem inv_phaseGate_apply (j : ι) (P : Pauli ι) :
    (phaseGate j)⁻¹ P = phaseInvFun j P :=
  rfl

private def siteAltS (bip : ι → Bool) (i : ι) : PauliAut ι :=
  if bip i then (phaseGate i)⁻¹ else phaseGate i

private theorem siteAltS_X (bip : ι → Bool) (j : ι) :
    siteAltS bip j (X j) = if bip j then -(Y j) else Y j := by
  unfold siteAltS
  cases bip j
  · simpa using phaseGate_X j
  · simp only [↓reduceIte, inv_phaseGate_apply]
    ext k
    · rfl
    · by_cases hk : k = j <;> simp [phaseInvFun, hk, GenPauli.X_def, Y]
    · simp only [phaseInvFun, GenPauli.X_x, Pi.single_eq_same, GenPauli.X_phase, zero_sub,
        GenPauli.neg_phase, Y_phase]
      decide

private theorem siteAltS_Z (bip : ι → Bool) (j : ι) : siteAltS bip j (Z j) = Z j := by
  unfold siteAltS
  cases bip j
  · simpa using phaseGate_Z j
  · simp only [↓reduceIte, inv_phaseGate_apply]
    ext k
    · rfl
    · by_cases hk : k = j <;> simp [phaseInvFun, hk, GenPauli.Z_def]
    · simp [phaseInvFun]

private theorem siteAltS_apply_of_eq_zero (bip : ι → Bool) (a : ι) {P : Pauli ι}
    (hx : P.x a = 0) : siteAltS bip a P = P := by
  unfold siteAltS
  cases bip a
  · exact phaseGate_apply_of_eq_zero a hx
  · simp only [↓reduceIte, inv_phaseGate_apply]
    ext k
    · rfl
    · by_cases hk : k = a <;> simp [phaseInvFun, hk, hx]
    · simp [phaseInvFun, hx]

private theorem pairwise_commute_siteAltS (bip : ι → Bool) :
    ((Finset.univ : Finset ι) : Set ι).Pairwise fun i j =>
      Commute (siteAltS bip i) (siteAltS bip j) := by
  intro i _ j _ hij
  refine ext fun P => ?_
  have hstep : ∀ (a : ι) (Q : Pauli ι),
      siteAltS bip a Q =
        ⟨Q.x, Function.update Q.z a (Q.z a + Q.x a),
          Q.phase + if bip a then -((Q.x a).val : ZMod 4) else ((Q.x a).val : ZMod 4)⟩ := by
    intro a Q
    unfold siteAltS
    cases bip a
    · simp only [Bool.false_eq_true, ↓reduceIte, phaseGate_apply]
      rfl
    · simp only [↓reduceIte, inv_phaseGate_apply, phaseInvFun, sub_eq_add_neg]
  ext k
  · simp [mul_apply, hstep]
  · simp only [mul_apply, hstep, Function.update_of_ne hij, Function.update_of_ne hij.symm]
    exact congrFun (Function.update_comm hij.symm (P.z j + P.x j) (P.z i + P.x i) P.z) k
  · simp only [mul_apply, hstep]
    abel

/-- `PauliAut.transversalAltS bip` equals the commuting product of `S_i` (`bip i = false`) and
`S_i†` (`bip i = true`) over all sites `i : ι`. -/
theorem transversalAltS_eq_noncommProd (bip : ι → Bool) :
    transversalAltS bip =
      Finset.univ.noncommProd (siteAltS bip) (pairwise_commute_siteAltS bip) := by
  have hX : ∀ (s : Finset ι) (hs) (j : ι),
      (s.noncommProd (siteAltS bip) hs) (X j) =
        if j ∈ s then (if bip j then -(Y j) else Y j) else X j := by
    intro s hs j
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, mul_apply, ih]
      by_cases hja : j = a
      · subst hja
        simp only [Finset.mem_insert, true_or, ↓reduceIte, ha]
        exact siteAltS_X bip j
      · simp only [Finset.mem_insert, hja, false_or]
        split_ifs
        · exact siteAltS_apply_of_eq_zero bip a (by simp [hja])
        · exact siteAltS_apply_of_eq_zero bip a (by simp [hja])
        · exact siteAltS_apply_of_eq_zero bip a (by simp [hja])
  have hZ : ∀ (s : Finset ι) (hs) (j : ι),
      (s.noncommProd (siteAltS bip) hs) (Z j) = Z j := by
    intro s hs j
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, mul_apply, ih]
      by_cases hja : j = a
      · subst hja; exact siteAltS_Z bip j
      · exact siteAltS_apply_of_eq_zero bip a (by simp)
  refine ext_gen (fun j => ?_) (fun j => ?_)
  · rw [hX, ite_eq_left (Finset.mem_univ j), GenPauli.X_def, transversalAltS_ofX]
    have hsw : bipSignedWeight bip (Pi.single j (1 : F2)) = if bip j then -1 else 1 := by
      unfold bipSignedWeight
      rw [Finset.sum_eq_single j]
      · simp [show (1 : F2).val = 1 from rfl]
      · intro i _ hij
        simp [hij]
      · intro habs
        exact absurd (Finset.mem_univ j) habs
    cases hb : bip j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      ext1
      · simp [Y]
      · simp [Y]
      · simp [hsw, hb, Y_phase]
    · simp only [↓reduceIte]
      ext1
      · simp [Y]
      · simp [Y]
      · simp only [hsw, hb, ↓reduceIte, Int.cast_neg, Int.cast_one, GenPauli.neg_phase, Y_phase]
        decide
  · rw [hZ, GenPauli.Z_def, transversalAltS_ofZ]

end NoncommProd

end PauliAut

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-block transversal alternating phase gate `⨂ i, (if bip i then S† else S)`, applying
`R_{π/4}` on sublattice `false` and `R_{-π/4}` on sublattice `true`. -/
noncomputable def transversalAltS (bip : ι → Bool) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.piKronecker fun i => Qubit.rot (if bip i then -(Real.pi / 4) else Real.pi / 4)

private theorem qubit_rot_mem_unitary (θ : ℝ) : Qubit.rot θ ∈ Matrix.unitaryGroup F2 ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Qubit.rot,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with a
  change star (Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I)) *
      Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I) = 1
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal, Complex.conj_I]

/-- `Clifford.transversalAltS bip` is unitary. -/
theorem transversalAltS_mem_unitaryGroup (bip : ι → Bool) :
    transversalAltS bip ∈ Matrix.unitaryGroup (ι → F2) ℂ :=
  FT.transversal1_mem_unitaryGroup fun _ => qubit_rot_mem_unitary _

/-- `Clifford.transversalAltS bip` is a single-block transversal unitary and preserves operator
weights exactly (zero error spread). -/
theorem opWeight_conj_transversalAltS (bip : ι → Bool)
    (E : Matrix (ι → F2) (ι → F2) ℂ) :
    Matrix.opWeight (transversalAltS bip * E * (transversalAltS bip)ᴴ) = Matrix.opWeight E :=
  FT.opWeight_conj_transversal1 (fun _ => qubit_rot_mem_unitary _) E

private theorem rot_neg_pi_div_four_mul_toMatrix (j : ι) (Q : Pauli ι) :
    rot (-(Real.pi / 4)) j * toMatrix Q =
      toMatrix ((PauliAut.phaseGate j)⁻¹ Q) * rot (-(Real.pi / 4)) j := by
  have h1 : rot (-(Real.pi / 4)) j * phaseGate j = 1 := by
    rw [phaseGate, rot_mul_rot, neg_add_cancel, rot_eq_diagonal]
    convert Matrix.diagonal_one with s
    simp
  have h2 : phaseGate j * rot (-(Real.pi / 4)) j = 1 := by
    rw [phaseGate, rot_mul_rot, add_neg_cancel, rot_eq_diagonal]
    convert Matrix.diagonal_one with s
    simp
  have hph := phaseGate_mul_toMatrix j ((PauliAut.phaseGate j)⁻¹ Q)
  simp only [PauliAut.apply_inv_apply] at hph
  calc rot (-(Real.pi / 4)) j * toMatrix Q
      = rot (-(Real.pi / 4)) j * (toMatrix Q * (phaseGate j * rot (-(Real.pi / 4)) j)) := by
        rw [h2, Matrix.mul_one]
    _ = rot (-(Real.pi / 4)) j * ((toMatrix Q * phaseGate j) * rot (-(Real.pi / 4)) j) := by
        simp only [Matrix.mul_assoc]
    _ = rot (-(Real.pi / 4)) j *
          ((phaseGate j * toMatrix ((PauliAut.phaseGate j)⁻¹ Q)) * rot (-(Real.pi / 4)) j) := by
        rw [hph]
    _ = (rot (-(Real.pi / 4)) j * phaseGate j) *
          toMatrix ((PauliAut.phaseGate j)⁻¹ Q) * rot (-(Real.pi / 4)) j := by
        simp only [Matrix.mul_assoc]
    _ = toMatrix ((PauliAut.phaseGate j)⁻¹ Q) * rot (-(Real.pi / 4)) j := by
        rw [h1, Matrix.one_mul]

private theorem piKron_eq_noncommProd_onSite' (U : ι → Matrix F2 F2 ℂ)
    (hcomm : ((Finset.univ : Finset ι) : Set ι).Pairwise fun i j =>
      Commute (Qubit.onSite i (U i)) (Qubit.onSite j (U j))) :
    Matrix.piKronecker U = Finset.univ.noncommProd (fun i => Qubit.onSite i (U i)) hcomm := by
  have hstep : ∀ (s : Finset ι)
      (hs : (s : Set ι).Pairwise fun i j =>
        Commute (Qubit.onSite i (U i)) (Qubit.onSite j (U j))),
      s.noncommProd (fun i => Qubit.onSite i (U i)) hs =
        Matrix.piKronecker fun i => if i ∈ s then U i else 1 := by
    intro s hs
    induction s using Finset.induction with
    | empty => simp [Matrix.piKronecker_one]
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, ih, Qubit.onSite_eq_piKronecker,
        Matrix.piKronecker_mul]
      congr 1
      funext i
      by_cases hia : i = a
      · subst hia; simp [ha]
      · simp [hia]
  rw [hstep]
  congr 1
  funext i
  simp

private theorem pairwise_commute_onSite' (U : ι → Matrix F2 F2 ℂ) :
    ((Finset.univ : Finset ι) : Set ι).Pairwise fun i j =>
      Commute (Qubit.onSite i (U i)) (Qubit.onSite j (U j)) := by
  intro i _ j _ hij
  change Qubit.onSite i (U i) * Qubit.onSite j (U j) = Qubit.onSite j (U j) * Qubit.onSite i (U i)
  exact Qubit.onSite_mul_comm hij _ _

/-- `Clifford.transversalAltS bip` conjugates every Pauli matrix according to
`PauliAut.transversalAltS bip`. -/
theorem transversalAltS_mul_toMatrix (bip : ι → Bool) (P : Pauli ι) :
    transversalAltS bip * toMatrix P =
      toMatrix (PauliAut.transversalAltS bip P) * transversalAltS bip := by
  let U : ι → Matrix F2 F2 ℂ := fun i =>
    Qubit.rot (if bip i then -(Real.pi / 4) else Real.pi / 4)
  rw [transversalAltS, piKron_eq_noncommProd_onSite' U (pairwise_commute_onSite' U),
    PauliAut.transversalAltS_eq_noncommProd]
  have hstep : ∀ (s : Finset ι) (hf) (hφ) (Q : Pauli ι),
      s.noncommProd (fun i => Qubit.onSite i (U i)) hf * toMatrix Q =
        toMatrix ((s.noncommProd (PauliAut.siteAltS bip) hφ) Q) *
          s.noncommProd (fun i => Qubit.onSite i (U i)) hf := by
    intro s hf hφ Q
    induction s using Finset.induction generalizing Q with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a _ _ ha,
        Finset.noncommProd_insert_of_notMem s a _ _ ha, PauliAut.mul_apply,
        Matrix.mul_assoc,
        ih (hf.mono (Finset.subset_insert a s)) (hφ.mono (Finset.subset_insert a s)) Q,
        ← Matrix.mul_assoc]
      have ha_mul : ∀ R : Pauli ι,
          Qubit.onSite a (U a) * toMatrix R =
            toMatrix (PauliAut.siteAltS bip a R) * Qubit.onSite a (U a) := by
        intro R
        dsimp only [U, PauliAut.siteAltS]
        cases bip a
        · simpa [phaseGate, rot] using phaseGate_mul_toMatrix a R
        · simpa [rot] using rot_neg_pi_div_four_mul_toMatrix a R
      rw [ha_mul, Matrix.mul_assoc]
  exact hstep Finset.univ _ _ P

/-- `Clifford.transversalAltS bip` belongs to the Clifford group. -/
theorem transversalAltS_mem_clifford (bip : ι → Bool) :
    (⟨transversalAltS bip, transversalAltS_mem_unitaryGroup bip⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι :=
  (exists_conjAut_eq_of_forall_mul_eq (transversalAltS_mem_unitaryGroup bip)
    (PauliAut.transversalAltS bip) (transversalAltS_mul_toMatrix bip)).1

end Clifford

namespace ColorComplex2D

variable {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]

/-- A vertex bipartition `bip : V → Bool` is balanced for `K` when every face has bipartite-signed
weight divisible by `4` (in particular, when every face has equal numbers of `false` and `true`
vertices). -/
def IsBalancedBipartition (K : ColorComplex2D V F) (bip : V → Bool) : Prop :=
  ∀ f : F, (4 : ℤ) ∣ bipSignedWeight bip (colorIndicator (K.face f))

/-- If every face of `K` contains equally many vertices on each side of `bip`, then `bip` is a
balanced bipartition (with signed weight `0` on every face). -/
theorem isBalancedBipartition_of_card_eq (K : ColorComplex2D V F) (bip : V → Bool)
    (h : ∀ f : F, ((K.face f).filter fun v => !bip v).card =
      ((K.face f).filter fun v => bip v).card) :
    K.IsBalancedBipartition bip := by
  intro f
  have hzero : bipSignedWeight bip (colorIndicator (K.face f)) = 0 := by
    unfold bipSignedWeight
    have hsplit : (∑ v : V,
        if bip v then -((colorIndicator (K.face f) v).val : ℤ)
        else ((colorIndicator (K.face f) v).val : ℤ)) =
        (((K.face f).filter fun v => !bip v).card : ℤ) -
          (((K.face f).filter fun v => bip v).card : ℤ) := by
      have h1 : (∑ v : V,
          if bip v then -((colorIndicator (K.face f) v).val : ℤ)
          else ((colorIndicator (K.face f) v).val : ℤ)) =
          (∑ v : V, if v ∈ K.face f ∧ !bip v then (1 : ℤ) else 0) -
            (∑ v : V, if v ∈ K.face f ∧ bip v then (1 : ℤ) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v ∈ K.face f <;> cases bip v <;>
          simp [colorIndicator, hv, show (1 : F2).val = 1 from rfl]
      rw [h1, Finset.sum_boole, Finset.sum_boole]
      congr 1
      · congr 2
        ext v; simp [and_comm]
      · congr 2
        ext v; simp [and_comm]
    rw [hsplit, h f, sub_self]
  rw [hzero]
  exact dvd_zero 4

/-- **Bipartite Closure Lemma**: if `bip` is a balanced bipartition of a 2D color complex `K`, then
every `X`-stabilizer vector `x ∈ K.toCSSCode.C_X` has `bipSignedWeight bip x ≡ 0 (mod 4)`. -/
theorem bipSignedWeight_zmod4_eq_zero_of_mem_C_X (K : ColorComplex2D V F) {bip : V → Bool}
    (hbip : K.IsBalancedBipartition bip) {x : V → F2} (hx : x ∈ K.toCSSCode.C_X) :
    (bipSignedWeight bip x : ZMod 4) = 0 := by
  have hWSD : K.toCSSCode.C_X.IsWeaklySelfDual := K.isSelfDual.isWeaklySelfDual_C_X
  induction hx using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨f, rfl⟩ := hg
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (hbip f)
  | zero =>
    simp [bipSignedWeight]
  | add a b ha hb iha ihb =>
    have hdot : a ⬝ᵥ b = 0 := LinearCode.isWeaklySelfDual_iff.1 hWSD a ha b hb
    rw [bipSignedWeight_add_zmod4, iha, ihb, hdot, F2.toPhase_zero, add_zero, add_zero]
  | smul c a _ iha =>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · simp [bipSignedWeight]
    · simpa using iha

/-- For any 2D color code with a balanced bipartition `bip`, the alternating transversal phase gate
`S / S†` preserves the stabilizer group. -/
theorem transversalAltS_preserves_stabilizer (K : ColorComplex2D V F) {bip : V → Bool}
    (hbip : K.IsBalancedBipartition bip) :
    K.toStabCode.mapAut (PauliAut.transversalAltS bip) = K.toStabCode := by
  ext P
  rw [StabCode.mem_mapAut, toStabCode, CSSCode.mem_toStabCode, CSSCode.mem_toStabCode,
    PauliAut.inv_transversalAltS_apply, Pauli.transversalAltSInvFun]
  dsimp only
  constructor
  · rintro ⟨hx, hzx, hp⟩
    have hxZ : P.x ∈ K.toCSSCode.C_Z := hx
    have h4 : (bipSignedWeight bip P.x : ZMod 4) = 0 :=
      K.bipSignedWeight_zmod4_eq_zero_of_mem_C_X hbip hx
    rw [h4, sub_zero] at hp
    refine ⟨hx, ?_, hp⟩
    have hz : P.z = (P.z + P.x) + P.x := by rw [add_assoc, F2.vec_add_self, add_zero]
    rw [hz]
    exact K.toCSSCode.C_Z.add_mem hzx hxZ
  · rintro ⟨hx, hz, hp⟩
    have hxZ : P.x ∈ K.toCSSCode.C_Z := hx
    have h4 : (bipSignedWeight bip P.x : ZMod 4) = 0 :=
      K.bipSignedWeight_zmod4_eq_zero_of_mem_C_X hbip hx
    exact ⟨hx, K.toCSSCode.C_Z.add_mem hz hxZ, by rw [hp, h4, sub_zero]⟩

/-- For any 2D color code with a balanced bipartition `bip`, the alternating transversal phase gate
`S / S†` preserves the Hilbert-space code space. -/
theorem transversalAltS_preserves_codeSpace (K : ColorComplex2D V F) {bip : V → Bool}
    (hbip : K.IsBalancedBipartition bip) :
    K.toStabCode.codeSpace.map (Clifford.transversalAltS bip).mulVecLin =
      K.toStabCode.codeSpace := by
  conv_lhs => rw [StabCode.codeSpace]
  rw [Pauli.map_fixedSpace_of_forall_mul_eq
    (Clifford.transversalAltS_mem_unitaryGroup bip)
    (PauliAut.transversalAltS bip)
    (Clifford.transversalAltS_mul_toMatrix bip)]
  change (K.toStabCode.mapAut (PauliAut.transversalAltS bip)).codeSpace = _
  rw [K.transversalAltS_preserves_stabilizer hbip]

end ColorComplex2D

/-! ### Part 2: Certified Triangular 2D Color Codes (`[[7,1,3]]`, `[[17,1,5]]`, `[[19,1,5]]`) -/

namespace ColorCode2D

/-! #### 2.1: The `[[7, 1, 3]]` triangular color code (equal to `Steane713`) -/

/-- The `[[7, 1, 3]]` triangular 2D color code on `Fin 7` with three weight-4 faces of colors
red (`0`), green (`1`), and blue (`2`), matching the rows of `Hamming743.checkMatrix`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/steane>
Error Correction Zoo: <https://errorcorrectionzoo.org/c/triangular_color> -/
def tri7 : ColorComplex2D (Fin 7) (Fin 3) where
  face := ![({0, 1, 2, 3} : Finset (Fin 7)), {0, 1, 4, 5}, {0, 2, 4, 6}]
  color := ![0, 1, 2]
  disjoint_same_color := by decide
  even_face := by decide
  even_inter := by decide

/-- Every face of `tri7` has weight `4` (divisible by `4`). -/
theorem tri7_isDoublyEvenFaces : tri7.IsDoublyEvenFaces := by
  unfold ColorComplex2D.IsDoublyEvenFaces
  decide

/-- The parity-check matrix of `tri7` equals `Hamming743.checkMatrix`. -/
theorem tri7_checkMatrix_eq : tri7.checkMatrix = Hamming743.checkMatrix := by
  decide

/-- The CSS code of `tri7` equals `Steane713.css`. -/
theorem tri7_toCSSCode_eq_steane : tri7.toCSSCode = Steane713.css := by
  apply CSSCode.ext
  · rw [ColorComplex2D.toCSSCode_C_X, tri7_checkMatrix_eq, Steane713.css,
      CSSCode.ofWeaklySelfDual_C_X, Hamming743.dual_code]
  · rw [ColorComplex2D.toCSSCode_C_Z, tri7_checkMatrix_eq, Steane713.css,
      CSSCode.ofWeaklySelfDual_C_Z, Hamming743.dual_code]

/-- The stabilizer code of `tri7` equals `Steane713.code`. -/
theorem tri7_toStabCode_eq_steane : tri7.toStabCode = Steane713.code :=
  congrArg CSSCode.toStabCode tri7_toCSSCode_eq_steane

/-- The Hilbert-space code space of `tri7` equals that of `Steane713`. -/
theorem tri7_codeSpace_eq_steane : tri7.toStabCode.codeSpace = Steane713.code.codeSpace :=
  congrArg StabCode.codeSpace tri7_toStabCode_eq_steane

theorem tri7_card : Fintype.card (Fin 7) = 7 := Fintype.card_fin 7

theorem tri7_numLogical : tri7.toStabCode.numLogical = 1 := by
  rw [tri7_toStabCode_eq_steane, Steane713.numLogical_code]

theorem tri7_xDistance : tri7.toCSSCode.xDistance = 3 := by
  rw [tri7_toCSSCode_eq_steane, Steane713.xDistance_eq]

theorem tri7_zDistance : tri7.toCSSCode.zDistance = 3 := by
  rw [tri7_toCSSCode_eq_steane, Steane713.zDistance_eq]

theorem tri7_distance : tri7.toStabCode.distance = 3 := by
  rw [tri7_toStabCode_eq_steane, Steane713.distance_code]

theorem tri7_isDoublyEven : tri7.toCSSCode.IsDoublyEven :=
  tri7.isDoublyEven tri7_isDoublyEvenFaces

theorem tri7_transversalCNOT :
    tri7.toCSSCode.twoBlock.toStabCode.codeSpace.map (Clifford.transversalCNOT (Fin 7)).mulVecLin =
      tri7.toCSSCode.twoBlock.toStabCode.codeSpace :=
  tri7.transversalCNOT_preserves_codeSpace

theorem tri7_transversalH :
    tri7.toStabCode.codeSpace.map (Clifford.transversalH (Fin 7)).mulVecLin =
      tri7.toStabCode.codeSpace :=
  tri7.transversalH_preserves_codeSpace

theorem tri7_transversalS :
    tri7.toStabCode.codeSpace.map (Clifford.transversalS (Fin 7)).mulVecLin =
      tri7.toStabCode.codeSpace :=
  tri7.transversalS_preserves_codeSpace tri7_isDoublyEvenFaces

/-! #### 2.2: The `[[17, 1, 5]]` `4.8.8` triangular color code -/

/-- The `[[17, 1, 5]]` `4.8.8` triangular 2D color code on `Fin 17` with `8` faces:
one central weight-8 Red octagon (`F0`) and seven weight-4 squares (`F1`–`F7`), properly
3-colored with 2 Red, 3 Green, and 3 Blue faces (Bombin & Martin-Delgado 2006; Landahl et al.
2011).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_17_1_5> -/
def tri17 : ColorComplex2D (Fin 17) (Fin 8) where
  face := ![
    ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 17)),
    {8, 9, 10, 11},
    {0, 7, 8, 9},
    {1, 2, 12, 13},
    {3, 4, 14, 15},
    {2, 3, 12, 14},
    {6, 7, 9, 10},
    {4, 5, 15, 16}
  ]
  color := ![0, 0, 1, 1, 1, 2, 2, 2]
  disjoint_same_color := by decide
  even_face := by decide
  even_inter := by decide

/-- Every face of `tri17` has weight `4` or `8` (divisible by `4`). -/
theorem tri17_isDoublyEvenFaces : tri17.IsDoublyEvenFaces := by
  unfold ColorComplex2D.IsDoublyEvenFaces
  decide

/-- The `[[17, 1, 5]]` `4.8.8` triangular color code is doubly even. -/
theorem tri17_isDoublyEven : tri17.toCSSCode.IsDoublyEven :=
  tri17.isDoublyEven tri17_isDoublyEvenFaces

/-- Sparse right inverse of `tri17.checkMatrix`, certifying full rank `8`. -/
def tri17RightInverse : Matrix (Fin 17) (Fin 8) F2 :=
  Matrix.of fun v f =>
    match v.val with
    | 0 => ![1, 0, 0, 0, 0, 0, 0, 0] f
    | 8 => ![1, 0, 1, 0, 0, 0, 0, 0] f
    | 10 => ![0, 0, 0, 0, 0, 0, 1, 0] f
    | 11 => ![1, 1, 1, 0, 0, 0, 1, 0] f
    | 12 => ![0, 0, 0, 0, 0, 1, 0, 0] f
    | 13 => ![0, 0, 0, 1, 0, 1, 0, 0] f
    | 15 => ![0, 0, 0, 0, 1, 0, 0, 0] f
    | 16 => ![0, 0, 0, 0, 1, 0, 0, 1] f
    | _ => 0

theorem tri17_checkMatrix_mul_rightInverse : tri17.checkMatrix * tri17RightInverse = 1 := by
  decide

theorem tri17_card : Fintype.card (Fin 17) = 17 := Fintype.card_fin 17

/-- `tri17.toCSSCode.C_X` has dimension `8`. -/
theorem tri17_finrank_C_X : Module.finrank F2 tri17.toCSSCode.C_X = 8 :=
  (LinearCode.finrank_ofGenerator_of_mul_eq_one tri17_checkMatrix_mul_rightInverse).trans
    (Fintype.card_fin 8)

/-- `tri17` has stabilizer rank `16`. -/
theorem tri17_rank : tri17.toStabCode.rank = 16 := by
  rw [ColorComplex2D.toStabCode, CSSCode.rank_toStabCode, ← tri17.isSelfDual, tri17_finrank_C_X]

/-- `tri17` encodes exactly `1` logical qubit. -/
theorem tri17_numLogical : tri17.toStabCode.numLogical = 1 := by
  have h := tri17.toCSSCode.numLogical_toStabCode_add
  rw [← tri17.isSelfDual, tri17_finrank_C_X, tri17_card] at h
  change tri17.toStabCode.numLogical + 8 + 8 = 17 at h
  omega

/-- A minimum-weight (weight-5) logical operator on the Red boundary `{12, 13, 14, 15, 16}` of
`tri17`. -/
def tri17LightWord : Fin 17 → F2 :=
  colorIndicator ({12, 13, 14, 15, 16} : Finset (Fin 17))

theorem tri17LightWord_mem_dual : tri17LightWord ∈ tri17.toCSSCode.C_Z.dual := by
  rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide

theorem tri17LightWord_notMem_C_X : tri17LightWord ∉ tri17.toCSSCode.C_X := by
  intro hmem
  have heven := tri17.even_hammingNorm_C_X hmem
  have hw : hammingNorm tri17LightWord = 5 := by decide
  rw [hw] at heven
  omega

private def tri17Masks : List ℕ :=
  List.ofFn fun i : Fin 8 => (SyndromePacking.bitmask 17).enc (tri17.checkMatrix.row i)

private theorem tri17_allCosetWeightGE :
    allCosetWeightGE 17 5 tri17Masks ((SyndromePacking.bitmask 17).enc 1) = true := by
  decide

/-- The `X`-distance of the `[[17, 1, 5]]` `4.8.8` triangular color code is `5`. -/
theorem tri17_xDistance : tri17.toCSSCode.xDistance = 5 := by
  refine le_antisymm ?_ ?_
  · have hle := iInf_le
      (fun x : {x : Fin 17 → F2 // x ∈ tri17.toCSSCode.C_Z.dual ∧ x ∉ tri17.toCSSCode.C_X} =>
        (hammingNorm x.val : ℕ∞))
      ⟨tri17LightWord, tri17LightWord_mem_dual, tri17LightWord_notMem_C_X⟩
    have h5 : hammingNorm tri17LightWord = 5 := by decide
    simpa [CSSCode.xDistance, h5] using hle
  · rw [show (5 : ℕ∞) = ((5 : ℕ) : ℕ∞) from rfl, CSSCode.le_xDistance_iff,
      tri17.xDistGE_iff_one_add (by decide) tri17_numLogical 5]
    exact coset_hammingNorm_ge_of_allCosetWeightGE tri17.checkMatrix 1 rfl rfl
      tri17_allCosetWeightGE

/-- The `Z`-distance of the `[[17, 1, 5]]` `4.8.8` triangular color code is `5`. -/
theorem tri17_zDistance : tri17.toCSSCode.zDistance = 5 := by
  rw [← tri17.isSelfDual.xDistance_eq_zDistance, tri17_xDistance]

/-- The quantum distance of the `[[17, 1, 5]]` `4.8.8` triangular color code is `5`. -/
theorem tri17_distance : tri17.toStabCode.distance = 5 := by
  rw [ColorComplex2D.toStabCode, tri17.isSelfDual.distance_toStabCode, tri17_xDistance]

/-- Transversal `CNOT` preserves the two-block code space of `tri17` (`[[17, 1, 5]]`). -/
theorem tri17_transversalCNOT :
    tri17.toCSSCode.twoBlock.toStabCode.codeSpace.map
        (Clifford.transversalCNOT (Fin 17)).mulVecLin =
      tri17.toCSSCode.twoBlock.toStabCode.codeSpace :=
  tri17.transversalCNOT_preserves_codeSpace

/-- Transversal Hadamard `H^{⊗ 17}` preserves the code space of `tri17` (`[[17, 1, 5]]`). -/
theorem tri17_transversalH :
    tri17.toStabCode.codeSpace.map (Clifford.transversalH (Fin 17)).mulVecLin =
      tri17.toStabCode.codeSpace :=
  tri17.transversalH_preserves_codeSpace

/-- Uniform transversal phase gate `S^{⊗ 17}` preserves the code space of `tri17`
(`[[17, 1, 5]]`). -/
theorem tri17_transversalS :
    tri17.toStabCode.codeSpace.map (Clifford.transversalS (Fin 17)).mulVecLin =
      tri17.toStabCode.codeSpace :=
  tri17.transversalS_preserves_codeSpace tri17_isDoublyEvenFaces

/-- On `tri17` (`[[17, 1, 5]]`), uniform transversal `S^{⊗ 17}` acts on `X̄ = X^{⊗ 17}` as exact
logical `S` (`X̄ ↦ i X̄ Z̄`), since `17 ≡ 1 (mod 4)`. -/
theorem tri17_transversalS_logicalX :
    PauliAut.transversalS (Fin 17) (Pauli.ofX 1) =
      Pauli.scalar 1 * Pauli.ofX 1 * Pauli.ofZ 1 :=
  PauliAut.transversalS_ofX_of_mod_four_eq_one (by decide)

/-! #### 2.3: The `[[19, 1, 5]]` `6.6.6` triangular color code -/

/-- The `[[19, 1, 5]]` `6.6.6` triangular 2D color code on `Fin 19` with `9` faces:
three central weight-6 hexagons (one of each color) and six boundary weight-4 squares (two of each
color), with 3-fold rotational symmetry around vertex `0` (Bombin & Martin-Delgado 2006).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/triangular_color> -/
def tri19 : ColorComplex2D (Fin 19) (Fin 9) where
  face := ![
    ({0, 1, 2, 4, 5, 6} : Finset (Fin 19)),
    {0, 2, 3, 7, 8, 9},
    {0, 1, 3, 10, 11, 12},
    {1, 4, 12, 13},
    {2, 6, 7, 14},
    {3, 9, 10, 15},
    {4, 5, 13, 16},
    {7, 8, 14, 17},
    {10, 11, 15, 18}
  ]
  color := ![0, 1, 2, 1, 2, 0, 2, 0, 1]
  disjoint_same_color := by decide
  even_face := by decide
  even_inter := by decide

/-- Unlike `4.8.8` color codes, the `6.6.6` `[[19, 1, 5]]` code is NOT doubly even (its hexagonal
plaquettes have weight `6 ≡ 2 (mod 4)`). -/
theorem tri19_not_isDoublyEven : ¬ tri19.toCSSCode.IsDoublyEven := by
  intro h
  have h0 : 4 ∣ hammingNorm (tri19.checkMatrix.row 0) :=
    h _ (LinearCode.row_mem_ofGenerator tri19.checkMatrix 0)
  have h6 : hammingNorm (tri19.checkMatrix.row 0) = 6 := by decide
  rw [h6] at h0
  omega

/-- Sparse right inverse of `tri19.checkMatrix`, certifying full rank `9`. -/
def tri19RightInverse : Matrix (Fin 19) (Fin 9) F2 :=
  Matrix.of fun v f =>
    match v.val with
    | 5 => ![1, 0, 0, 0, 0, 0, 0, 0, 0] f
    | 8 => ![0, 1, 0, 0, 0, 0, 0, 0, 0] f
    | 11 => ![0, 0, 1, 0, 0, 0, 0, 0, 0] f
    | 13 => ![0, 0, 0, 1, 0, 0, 0, 0, 0] f
    | 14 => ![0, 0, 0, 0, 1, 0, 0, 0, 0] f
    | 15 => ![0, 0, 0, 0, 0, 1, 0, 0, 0] f
    | 16 => ![1, 0, 0, 1, 0, 0, 1, 0, 0] f
    | 17 => ![0, 1, 0, 0, 1, 0, 0, 1, 0] f
    | 18 => ![0, 0, 1, 0, 0, 1, 0, 0, 1] f
    | _ => 0

theorem tri19_checkMatrix_mul_rightInverse : tri19.checkMatrix * tri19RightInverse = 1 := by
  decide

theorem tri19_card : Fintype.card (Fin 19) = 19 := Fintype.card_fin 19

/-- `tri19.toCSSCode.C_X` has dimension `9`. -/
theorem tri19_finrank_C_X : Module.finrank F2 tri19.toCSSCode.C_X = 9 :=
  (LinearCode.finrank_ofGenerator_of_mul_eq_one tri19_checkMatrix_mul_rightInverse).trans
    (Fintype.card_fin 9)

/-- `tri19` has stabilizer rank `18`. -/
theorem tri19_rank : tri19.toStabCode.rank = 18 := by
  rw [ColorComplex2D.toStabCode, CSSCode.rank_toStabCode, ← tri19.isSelfDual, tri19_finrank_C_X]

/-- `tri19` encodes exactly `1` logical qubit. -/
theorem tri19_numLogical : tri19.toStabCode.numLogical = 1 := by
  have h := tri19.toCSSCode.numLogical_toStabCode_add
  rw [← tri19.isSelfDual, tri19_finrank_C_X, tri19_card] at h
  change tri19.toStabCode.numLogical + 9 + 9 = 19 at h
  omega

/-- A minimum-weight (weight-5) logical operator `{8, 9, 15, 17, 18}` of `tri19`. -/
def tri19LightWord : Fin 19 → F2 :=
  colorIndicator ({8, 9, 15, 17, 18} : Finset (Fin 19))

theorem tri19LightWord_mem_dual : tri19LightWord ∈ tri19.toCSSCode.C_Z.dual := by
  rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide

theorem tri19LightWord_notMem_C_X : tri19LightWord ∉ tri19.toCSSCode.C_X := by
  intro hmem
  have heven := tri19.even_hammingNorm_C_X hmem
  have hw : hammingNorm tri19LightWord = 5 := by decide
  rw [hw] at heven
  omega

private def tri19Masks : List ℕ :=
  List.ofFn fun i : Fin 9 => (SyndromePacking.bitmask 19).enc (tri19.checkMatrix.row i)

private theorem tri19_allCosetWeightGE :
    allCosetWeightGE 19 5 tri19Masks ((SyndromePacking.bitmask 19).enc 1) = true := by
  decide

/-- The `X`-distance of the `[[19, 1, 5]]` `6.6.6` triangular color code is `5`. -/
theorem tri19_xDistance : tri19.toCSSCode.xDistance = 5 := by
  refine le_antisymm ?_ ?_
  · have hle := iInf_le
      (fun x : {x : Fin 19 → F2 // x ∈ tri19.toCSSCode.C_Z.dual ∧ x ∉ tri19.toCSSCode.C_X} =>
        (hammingNorm x.val : ℕ∞))
      ⟨tri19LightWord, tri19LightWord_mem_dual, tri19LightWord_notMem_C_X⟩
    have h5 : hammingNorm tri19LightWord = 5 := by decide
    simpa [CSSCode.xDistance, h5] using hle
  · rw [show (5 : ℕ∞) = ((5 : ℕ) : ℕ∞) from rfl, CSSCode.le_xDistance_iff,
      tri19.xDistGE_iff_one_add (by decide) tri19_numLogical 5]
    exact coset_hammingNorm_ge_of_allCosetWeightGE tri19.checkMatrix 1 rfl rfl
      tri19_allCosetWeightGE

/-- The `Z`-distance of the `[[19, 1, 5]]` `6.6.6` triangular color code is `5`. -/
theorem tri19_zDistance : tri19.toCSSCode.zDistance = 5 := by
  rw [← tri19.isSelfDual.xDistance_eq_zDistance, tri19_xDistance]

/-- The quantum distance of the `[[19, 1, 5]]` `6.6.6` triangular color code is `5`. -/
theorem tri19_distance : tri19.toStabCode.distance = 5 := by
  rw [ColorComplex2D.toStabCode, tri19.isSelfDual.distance_toStabCode, tri19_xDistance]

/-- Transversal `CNOT` preserves the two-block code space of `tri19` (`[[19, 1, 5]]`). -/
theorem tri19_transversalCNOT :
    tri19.toCSSCode.twoBlock.toStabCode.codeSpace.map
        (Clifford.transversalCNOT (Fin 19)).mulVecLin =
      tri19.toCSSCode.twoBlock.toStabCode.codeSpace :=
  tri19.transversalCNOT_preserves_codeSpace

/-- Transversal Hadamard `H^{⊗ 19}` preserves the code space of `tri19` (`[[19, 1, 5]]`). -/
theorem tri19_transversalH :
    tri19.toStabCode.codeSpace.map (Clifford.transversalH (Fin 19)).mulVecLin =
      tri19.toStabCode.codeSpace :=
  tri19.transversalH_preserves_codeSpace

/-- The canonical bipartite 2-coloring of the 19 vertices of `tri19`: 10 vertices on sublattice
`false` (`S`) and 9 vertices on sublattice `true` (`S†`). Every hexagon has 3+3 vertices and every
square has 2+2 vertices. -/
def tri19Bip : Fin 19 → Bool :=
  fun v => v ∈ ({1, 2, 3, 5, 8, 11, 13, 14, 15} : Finset (Fin 19))

/-- Every face of `tri19` has equal numbers of `false` and `true` vertices under `tri19Bip`. -/
theorem tri19_isBalancedBipartition : tri19.IsBalancedBipartition tri19Bip :=
  tri19.isBalancedBipartition_of_card_eq tri19Bip (by decide)

/-- The bipartite alternating phase gate (`S` on 10 vertices, `S†` on 9 vertices) preserves the
stabilizer of `tri19` (`[[19, 1, 5]]`). -/
theorem tri19_transversalAltS_stabilizer :
    tri19.toStabCode.mapAut (PauliAut.transversalAltS tri19Bip) = tri19.toStabCode :=
  tri19.transversalAltS_preserves_stabilizer tri19_isBalancedBipartition

/-- The bipartite alternating phase gate (`S` on 10 vertices, `S†` on 9 vertices) preserves the
code space of `tri19` (`[[19, 1, 5]]`). -/
theorem tri19_transversalAltS :
    tri19.toStabCode.codeSpace.map (Clifford.transversalAltS tri19Bip).mulVecLin =
      tri19.toStabCode.codeSpace :=
  tri19.transversalAltS_preserves_codeSpace tri19_isBalancedBipartition

/-- On `tri19` (`[[19, 1, 5]]`), the bipartite alternating `S / S†` gate acts on `X̄ = X^{⊗ 19}` as
exact logical `S` (`X̄ ↦ i X̄ Z̄`), since `10 - 9 = 1 ≡ 1 (mod 4)`. -/
theorem tri19_transversalAltS_logicalX :
    PauliAut.transversalAltS tri19Bip (Pauli.ofX 1) =
      Pauli.scalar 1 * Pauli.ofX 1 * Pauli.ofZ 1 :=
  PauliAut.transversalAltS_ofX_of_zmod4_eq_one tri19Bip (by decide)

end ColorCode2D

/-! ### Part 3: Periodic 2D Toric Honeycomb (`6.6.6`) Color Code Family -/

namespace ColorCode2D

/-- Qubit vertices of the `3m × 3n` periodic `6.6.6` toric honeycomb color code:
two vertices (`false` and `true`, forming the natural bipartition) per hexagonal unit cell,
giving `18 * m * n` physical qubits. -/
abbrev HexVert (m n : ℕ) : Type := ZMod (3 * m) × ZMod (3 * n) × Bool

/-- Hexagonal plaquette faces of the `3m × 3n` periodic `6.6.6` toric honeycomb color code:
`9 * m * n` weight-6 hexagons. -/
abbrev HexFace (m n : ℕ) : Type := ZMod (3 * m) × ZMod (3 * n)

/-- The canonical projection `ZMod (3 * k) →+* ZMod 3`. -/
def hexMod3 (k : ℕ) : ZMod (3 * k) →+* ZMod 3 :=
  ZMod.castHom (dvd_mul_right 3 k) (ZMod 3)

/-- Proper 3-coloring of the hexagonal faces `(a, b)` on the `3m × 3n` torus:
`color (a, b) = (a - b) mod 3`. -/
def hexColor (m n : ℕ) (p : HexFace m n) : Fin 3 :=
  hexMod3 m p.1 - hexMod3 n p.2

/-- The 6 qubit vertices around the hexagonal plaquette `p = (a, b)`:
3 vertices on sublattice `false` and 3 vertices on sublattice `true`. -/
def hexFace (m n : ℕ) (p : HexFace m n) : Finset (HexVert m n) :=
  {(p.1, p.2, false), (p.1 - 1, p.2, false), (p.1, p.2 - 1, false),
   (p.1 - 1, p.2 - 1, true), (p.1 - 1, p.2, true), (p.1, p.2 - 1, true)}

section HexArithmetic

private theorem zmod_one_ne_zero {k : ℕ} (hk : 3 ≤ k) : (1 : ZMod k) ≠ 0 := by
  have : NeZero k := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private theorem zmod_neg_one_ne_zero {k : ℕ} (hk : 3 ≤ k) : (-1 : ZMod k) ≠ 0 := by
  intro h
  exact zmod_one_ne_zero hk (neg_eq_zero.1 h)

private theorem zmod_two_ne_zero {k : ℕ} (hk : 3 ≤ k) : (2 : ZMod k) ≠ 0 := by
  have : NeZero k := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [show (2 : ZMod k) = ((2 : ℕ) : ZMod k) from rfl, ZMod.val_natCast, ZMod.val_zero,
    Nat.mod_eq_of_lt (by omega)] at hv
  omega

private theorem zmod_sub_one_ne_self {k : ℕ} (hk : 3 ≤ k) (a : ZMod k) : a - 1 ≠ a := by
  intro h
  have : (-1 : ZMod k) = 0 := by
    have h1 := congrArg (· - a) h
    simpa [sub_eq_add_neg, add_comm] using h1
  exact zmod_neg_one_ne_zero hk this

private theorem zmod_add_one_ne_self {k : ℕ} (hk : 3 ≤ k) (a : ZMod k) : a + 1 ≠ a := by
  intro h
  have : (1 : ZMod k) = 0 := by
    have h1 := congrArg (· - a) h
    simpa [add_comm] using h1
  exact zmod_one_ne_zero hk this

private theorem zmod_one_ne_neg_one {k : ℕ} (hk : 3 ≤ k) : (1 : ZMod k) ≠ -1 := by
  intro h
  have h2 : (2 : ZMod k) = 0 := by
    calc (2 : ZMod k) = 1 + 1 := by ring
      _ = 1 + (-1) := by rw [← h]
      _ = 0 := by ring
  exact zmod_two_ne_zero hk h2

private theorem hexFace_card_six {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (p : HexFace m n) :
    (hexFace m n p).card = 6 := by
  have hm3 : 3 ≤ 3 * m := by omega
  have hn3 : 3 ≤ 3 * n := by omega
  have ha : p.1 - 1 ≠ p.1 := zmod_sub_one_ne_self hm3 p.1
  have hb : p.2 - 1 ≠ p.2 := zmod_sub_one_ne_self hn3 p.2
  simp only [hexFace]
  rw [Finset.card_insert_of_notMem (by simp [ha.symm, hb.symm]),
    Finset.card_insert_of_notMem (by simp [ha, hb.symm]),
    Finset.card_insert_of_notMem (by simp [ha.symm, hb]),
    Finset.card_insert_of_notMem (by simp [ha, hb]),
    Finset.card_insert_of_notMem (by simp [ha, hb.symm]),
    Finset.card_singleton]

private theorem mem_hexFace_false_iff {m n : ℕ} (a : ZMod (3 * m)) (b : ZMod (3 * n))
    (x : ZMod (3 * m)) (y : ZMod (3 * n)) :
    (x, y, false) ∈ hexFace m n (a, b) ↔
      (a = x ∧ b = y) ∨ (a = x + 1 ∧ b = y) ∨ (a = x ∧ b = y + 1) := by
  simp only [hexFace, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Bool.false_eq_true, and_false, and_true, or_false]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inl ⟨eq_add_of_sub_eq h1.symm, h2.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, eq_add_of_sub_eq h2.symm⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨by ring, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, by ring⟩)

private theorem mem_hexFace_true_iff {m n : ℕ} (a : ZMod (3 * m)) (b : ZMod (3 * n))
    (x : ZMod (3 * m)) (y : ZMod (3 * n)) :
    (x, y, true) ∈ hexFace m n (a, b) ↔
      (a = x + 1 ∧ b = y + 1) ∨ (a = x + 1 ∧ b = y) ∨ (a = x ∧ b = y + 1) := by
  simp only [hexFace, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Bool.true_eq_false, and_false, and_true, false_or]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨eq_add_of_sub_eq h1.symm, eq_add_of_sub_eq h2.symm⟩
    · exact Or.inr (Or.inl ⟨eq_add_of_sub_eq h1.symm, h2.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, eq_add_of_sub_eq h2.symm⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨by ring, by ring⟩
    · exact Or.inr (Or.inl ⟨by ring, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, by ring⟩)

/-- Translation bijection on `HexVert m n`. -/
private def hexShift (m n : ℕ) (da : ZMod (3 * m)) (db : ZMod (3 * n)) :
    HexVert m n ≃ HexVert m n where
  toFun v := (v.1 + da, v.2.1 + db, v.2.2)
  invFun v := (v.1 - da, v.2.1 - db, v.2.2)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

private theorem hexFace_eq_map_shift (m n : ℕ) (p : HexFace m n) :
    hexFace m n p = (hexFace m n (0, 0)).map (hexShift m n p.1 p.2).toEmbedding := by
  rcases p with ⟨a, b⟩
  ext ⟨x, y, t⟩
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, hexShift, Equiv.coe_fn_mk]
  cases t
  · rw [mem_hexFace_false_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨(0, 0, false), by simp [hexFace], by simp [h1, h2]⟩
      · exact ⟨(-1, 0, false), by simp [hexFace], by simp [h1, h2]⟩
      · exact ⟨(0, -1, false), by simp [hexFace], by simp [h1, h2]⟩
    · rintro ⟨⟨x', y', t'⟩, hmem, heq⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hx, hy, rfl⟩ := heq
      rw [mem_hexFace_false_iff] at hmem
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by rw [← hx, ← h1, zero_add], by rw [← hy, ← h2, zero_add]⟩
      · right; left
        have hx' : x' = -1 := by have := congrArg (· - 1) h1; simpa using this.symm
        exact ⟨by rw [← hx, hx']; ring, by rw [← hy, ← h2, zero_add]⟩
      · right; right
        have hy' : y' = -1 := by have := congrArg (· - 1) h2; simpa using this.symm
        exact ⟨by rw [← hx, ← h1, zero_add], by rw [← hy, hy']; ring⟩
  · rw [mem_hexFace_true_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨(-1, -1, true), by simp [hexFace], by simp [h1, h2]⟩
      · exact ⟨(-1, 0, true), by simp [hexFace], by simp [h1, h2]⟩
      · exact ⟨(0, -1, true), by simp [hexFace], by simp [h1, h2]⟩
    · rintro ⟨⟨x', y', t'⟩, hmem, heq⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hx, hy, rfl⟩ := heq
      rw [mem_hexFace_true_iff] at hmem
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have hx' : x' = -1 := by have := congrArg (· - 1) h1; simpa using this.symm
        have hy' : y' = -1 := by have := congrArg (· - 1) h2; simpa using this.symm
        exact ⟨by rw [← hx, hx']; ring, by rw [← hy, hy']; ring⟩
      · right; left
        have hx' : x' = -1 := by have := congrArg (· - 1) h1; simpa using this.symm
        exact ⟨by rw [← hx, hx']; ring, by rw [← hy, ← h2, zero_add]⟩
      · right; right
        have hy' : y' = -1 := by have := congrArg (· - 1) h2; simpa using this.symm
        exact ⟨by rw [← hx, ← h1, zero_add], by rw [← hy, hy']; ring⟩

private theorem hexFace_inter_card_shift {m n : ℕ} (p₁ p₂ : HexFace m n) :
    (hexFace m n p₁ ∩ hexFace m n p₂).card =
      (hexFace m n (0, 0) ∩ hexFace m n (p₂.1 - p₁.1, p₂.2 - p₁.2)).card := by
  have hmap : hexFace m n p₁ ∩ hexFace m n p₂ =
      (hexFace m n (0, 0) ∩ hexFace m n (p₂.1 - p₁.1, p₂.2 - p₁.2)).map
        (hexShift m n p₁.1 p₁.2).toEmbedding := by
    rw [Finset.map_inter, ← hexFace_eq_map_shift,
      hexFace_eq_map_shift m n (p₂.1 - p₁.1, p₂.2 - p₁.2),
      hexFace_eq_map_shift m n p₂, Finset.map_map]
    congr 2
    ext v <;> simp [hexShift, add_assoc]
  rw [hmap, Finset.card_map]

/-- Exact classification of the intersection of the origin hexagon `(0, 0)` with hexagon
`(da, db)` on the `3m × 3n` torus: size `6` if `(0, 0)`, size `2` on the 6 neighboring lattice
shifts, and empty otherwise. -/
private theorem hexFace_origin_inter_cases {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (da : ZMod (3 * m)) (db : ZMod (3 * n)) :
    (da = 0 ∧ db = 0) ∨
    ((da = 1 ∧ db = 0) ∨ (da = -1 ∧ db = 0) ∨ (da = 0 ∧ db = 1) ∨
      (da = 0 ∧ db = -1) ∨ (da = 1 ∧ db = -1) ∨ (da = -1 ∧ db = 1)) ∧
        (hexFace m n (0, 0) ∩ hexFace m n (da, db)).card = 2 ∨
    hexFace m n (0, 0) ∩ hexFace m n (da, db) = ∅ := by
  have hm3 : 3 ≤ 3 * m := by omega
  have hn3 : 3 ≤ 3 * n := by omega
  have ha1 : (1 : ZMod (3 * m)) ≠ 0 := zmod_one_ne_zero hm3
  have ham1 : (-1 : ZMod (3 * m)) ≠ 0 := zmod_neg_one_ne_zero hm3
  have ha1m1 : (1 : ZMod (3 * m)) ≠ -1 := zmod_one_ne_neg_one hm3
  have hb1 : (1 : ZMod (3 * n)) ≠ 0 := zmod_one_ne_zero hn3
  have hbm1 : (-1 : ZMod (3 * n)) ≠ 0 := zmod_neg_one_ne_zero hn3
  have hb1m1 : (1 : ZMod (3 * n)) ≠ -1 := zmod_one_ne_neg_one hn3
  have h00f : (0, 0, false) ∈ hexFace m n (da, db) ↔
      (da = 0 ∧ db = 0) ∨ (da = 1 ∧ db = 0) ∨ (da = 0 ∧ db = 1) := by
    simpa using mem_hexFace_false_iff da db 0 0
  have hm0f : (-1, 0, false) ∈ hexFace m n (da, db) ↔
      (da = -1 ∧ db = 0) ∨ (da = 0 ∧ db = 0) ∨ (da = -1 ∧ db = 1) := by
    simpa [neg_add_cancel] using mem_hexFace_false_iff da db (-1) 0
  have h0mf : (0, -1, false) ∈ hexFace m n (da, db) ↔
      (da = 0 ∧ db = -1) ∨ (da = 1 ∧ db = -1) ∨ (da = 0 ∧ db = 0) := by
    simpa [neg_add_cancel] using mem_hexFace_false_iff da db 0 (-1)
  have hmmt : (-1, -1, true) ∈ hexFace m n (da, db) ↔
      (da = 0 ∧ db = 0) ∨ (da = 0 ∧ db = -1) ∨ (da = -1 ∧ db = 0) := by
    simpa [neg_add_cancel] using mem_hexFace_true_iff da db (-1) (-1)
  have hm0t : (-1, 0, true) ∈ hexFace m n (da, db) ↔
      (da = 0 ∧ db = 1) ∨ (da = 0 ∧ db = 0) ∨ (da = -1 ∧ db = 1) := by
    simpa [neg_add_cancel] using mem_hexFace_true_iff da db (-1) 0
  have h0mt : (0, -1, true) ∈ hexFace m n (da, db) ↔
      (da = 1 ∧ db = 0) ∨ (da = 1 ∧ db = -1) ∨ (da = 0 ∧ db = 0) := by
    simpa [neg_add_cancel] using mem_hexFace_true_iff da db 0 (-1)
  have hmem0 : ∀ v : HexVert m n, v ∈ hexFace m n (0, 0) ↔
      v = (0, 0, false) ∨ v = (-1, 0, false) ∨ v = (0, -1, false) ∨
      v = (-1, -1, true) ∨ v = (-1, 0, true) ∨ v = (0, -1, true) := by
    intro v
    simp [hexFace]
  by_cases h00 : da = 0 ∧ db = 0
  · exact Or.inl h00
  · by_cases h10 : da = 1 ∧ db = 0
    · obtain ⟨rfl, rfl⟩ := h10
      refine Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩)
      have heq : hexFace m n (0, 0) ∩ hexFace m n (1, 0) =
          ({(0, 0, false), (0, -1, true)} : Finset (HexVert m n)) := by
        ext v
        rw [Finset.mem_inter, hmem0]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hv⟩ <;>
            simp [h00f, hm0f, h0mf, hmmt, hm0t, h0mt, ha1, ha1m1, hbm1, hb1.symm, hbm1.symm]
              at hv ⊢
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, h00f.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), h0mt.2 (Or.inl ⟨rfl, rfl⟩)⟩
      rw [heq, Finset.card_pair (by simp)]
    · by_cases hm10 : da = -1 ∧ db = 0
      · obtain ⟨rfl, rfl⟩ := hm10
        refine Or.inr (Or.inl ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩)
        have heq : hexFace m n (0, 0) ∩ hexFace m n (-1, 0) =
            ({(-1, 0, false), (-1, -1, true)} : Finset (HexVert m n)) := by
          ext v
          rw [Finset.mem_inter, hmem0]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hv⟩ <;>
              simp [h00f, hm0f, h0mf, hmmt, hm0t, h0mt, ham1, ha1m1.symm, hbm1, hb1.symm, hbm1.symm]
                at hv ⊢
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hm0f.2 (Or.inl ⟨rfl, rfl⟩)⟩
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))),
                hmmt.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
        rw [heq, Finset.card_pair (by simp)]
      · by_cases h01 : da = 0 ∧ db = 1
        · obtain ⟨rfl, rfl⟩ := h01
          refine Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩)
          have heq : hexFace m n (0, 0) ∩ hexFace m n (0, 1) =
              ({(0, 0, false), (-1, 0, true)} : Finset (HexVert m n)) := by
            ext v
            rw [Finset.mem_inter, hmem0]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hv⟩ <;>
                simp [h00f, hm0f, h0mf, hmmt, hm0t, h0mt, ham1, ha1.symm, ham1.symm, hb1, hb1m1]
                  at hv ⊢
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, h00f.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
              · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hm0t.2 (Or.inl ⟨rfl, rfl⟩)⟩
          rw [heq, Finset.card_pair (by simp)]
        · by_cases h0m1 : da = 0 ∧ db = -1
          · obtain ⟨rfl, rfl⟩ := h0m1
            refine Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), ?_⟩)
            have heq : hexFace m n (0, 0) ∩ hexFace m n (0, -1) =
                ({(0, -1, false), (-1, -1, true)} : Finset (HexVert m n)) := by
              ext v
              rw [Finset.mem_inter, hmem0]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hv⟩ <;>
                  simp [h00f, hm0f, h0mf, hmmt, hm0t, h0mt, ham1, ha1.symm, ham1.symm,
                    hbm1, hb1m1.symm] at hv ⊢
              · simp only [Finset.mem_insert, Finset.mem_singleton]
                rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h0mf.2 (Or.inl ⟨rfl, rfl⟩)⟩
                · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))),
                    hmmt.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
            rw [heq, Finset.card_pair (by simp)]
          · by_cases h1m1 : da = 1 ∧ db = -1
            · obtain ⟨rfl, rfl⟩ := h1m1
              refine Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), ?_⟩)
              have heq : hexFace m n (0, 0) ∩ hexFace m n (1, -1) =
                  ({(0, -1, false), (0, -1, true)} : Finset (HexVert m n)) := by
                ext v
                rw [Finset.mem_inter, hmem0]
                constructor
                · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hv⟩ <;>
                    simp [h00f, hm0f, h0mf, hmmt, hm0t, h0mt, ha1, ha1m1, hbm1, hb1m1.symm] at hv ⊢
                · simp only [Finset.mem_insert, Finset.mem_singleton]
                  rintro (rfl | rfl)
                  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h0mf.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
                  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
                      h0mt.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
              rw [heq, Finset.card_pair (by simp)]
            · by_cases hm11 : da = -1 ∧ db = 1
              · obtain ⟨rfl, rfl⟩ := hm11
                refine Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))), ?_⟩)
                have heq : hexFace m n (0, 0) ∩ hexFace m n (-1, 1) =
                    ({(-1, 0, false), (-1, 0, true)} : Finset (HexVert m n)) := by
                  ext v
                  rw [Finset.mem_inter, hmem0]
                  constructor
                  · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hv⟩ <;>
                      simp [h00f, hm0f, h0mf, hmmt, hm0t, h0mt, ham1, ha1m1.symm, hb1, hb1m1]
                        at hv ⊢
                  · simp only [Finset.mem_insert, Finset.mem_singleton]
                    rintro (rfl | rfl)
                    · exact ⟨Or.inr (Or.inl rfl), hm0f.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
                    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
                        hm0t.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
                rw [heq, Finset.card_pair (by simp)]
              · refine Or.inr (Or.inr ?_)
                rw [Finset.eq_empty_iff_forall_notMem]
                intro v hv
                rw [Finset.mem_inter, hmem0] at hv
                rcases hv with ⟨rfl | rfl | rfl | rfl | rfl | rfl, hv⟩
                · exact (h00f.1 hv).elim h00 fun h => h.elim h10 h01
                · exact (hm0f.1 hv).elim hm10 fun h => h.elim h00 hm11
                · exact (h0mf.1 hv).elim h0m1 fun h => h.elim h1m1 h00
                · exact (hmmt.1 hv).elim h00 fun h => h.elim h0m1 hm10
                · exact (hm0t.1 hv).elim h01 fun h => h.elim h00 hm11
                · exact (h0mt.1 hv).elim h10 fun h => h.elim h1m1 h00

end HexArithmetic

/-- The periodic 2D `6.6.6` toric honeycomb color code family on a `3m × 3n` torus (`m, n ≥ 1`),
with `18 * m * n` physical qubits and `9 * m * n` weight-6 hexagonal faces properly 3-colored by
`(a - b) mod 3` (Bombin & Martin-Delgado 2006; Gottesman, Chapter 19).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/2d_color>
Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_18_4_4> -/
def hex666 (m n : ℕ) [NeZero m] [NeZero n] :
    ColorComplex2D (HexVert m n) (HexFace m n) where
  face := hexFace m n
  color := hexColor m n
  disjoint_same_color p₁ p₂ hne hcol := by
    have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero, hexFace_inter_card_shift]
    have hdiff : hexMod3 m (p₂.1 - p₁.1) - hexMod3 n (p₂.2 - p₁.2) = 0 := by
      have hc : (hexMod3 m p₁.1 - hexMod3 n p₁.2 : ZMod 3) =
          hexMod3 m p₂.1 - hexMod3 n p₂.2 := hcol
      rw [map_sub, map_sub]
      linear_combination -hc
    rcases hexFace_origin_inter_cases hm hn (p₂.1 - p₁.1) (p₂.2 - p₁.2) with
      ⟨h1, h2⟩ | ⟨hadj, _⟩ | hemp
    · exfalso
      apply hne
      ext
      · exact (sub_eq_zero.1 h1).symm
      · exact (sub_eq_zero.1 h2).symm
    · exfalso
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [h1, h2] at hdiff <;>
        simp only [map_zero, map_one, map_neg] at hdiff <;>
        exact absurd hdiff (by decide)
    · rw [hemp, Finset.card_empty]
  even_face p := by
    have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [hexFace_card_six hm hn p]
    exact ⟨3, rfl⟩
  even_inter p₁ p₂ := by
    have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [hexFace_inter_card_shift]
    rcases hexFace_origin_inter_cases hm hn (p₂.1 - p₁.1) (p₂.2 - p₁.2) with
      ⟨h1, h2⟩ | ⟨_, hcard⟩ | hemp
    · rw [h1, h2, Finset.inter_self, hexFace_card_six hm hn]
      exact ⟨3, rfl⟩
    · rw [hcard]
    · rw [hemp, Finset.card_empty]
      exact dvd_zero 2

/-- `hex666 m n` has exactly `18 * m * n` physical qubits. -/
theorem hex666_card_qubits (m n : ℕ) [NeZero m] [NeZero n] :
    Fintype.card (HexVert m n) = 18 * m * n := by
  simp only [HexVert, Fintype.card_prod, ZMod.card, Fintype.card_bool]
  ring

/-- `hex666 m n` has exactly `9 * m * n` hexagonal plaquettes. -/
theorem hex666_card_faces (m n : ℕ) [NeZero m] [NeZero n] :
    Fintype.card (HexFace m n) = 9 * m * n := by
  simp only [HexFace, Fintype.card_prod, ZMod.card]
  ring

/-- Every plaquette of `hex666 m n` has exact weight `6`. -/
theorem hex666_card_face (m n : ℕ) [NeZero m] [NeZero n] (p : HexFace m n) :
    ((hex666 m n).face p).card = 6 :=
  hexFace_card_six (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.pos_of_ne_zero (NeZero.ne n)) p

/-- Every check row of `hex666 m n` has exact Hamming weight `6`. -/
theorem hex666_hammingNorm_row (m n : ℕ) [NeZero m] [NeZero n] (p : HexFace m n) :
    hammingNorm ((hex666 m n).checkMatrix.row p) = 6 := by
  rw [ColorComplex2D.hammingNorm_checkMatrix_row, hex666_card_face]

/-- LDPC check-weight bound: every check of `hex666 m n` has weight at most `6`. -/
theorem hex666_rowWeightLe (m n : ℕ) [NeZero m] [NeZero n] :
    (hex666 m n).checkMatrix.RowWeightLe 6 :=
  fun p => (hex666_hammingNorm_row m n p).le

/-- The exact 3 hexagonal faces containing a qubit vertex `v` in `hex666 m n`. -/
theorem hex666_faces_containing (m n : ℕ) [NeZero m] [NeZero n] (v : HexVert m n) :
    (Finset.univ.filter fun p : HexFace m n => v ∈ (hex666 m n).face p) =
      if v.2.2 then {(v.1 + 1, v.2.1 + 1), (v.1 + 1, v.2.1), (v.1, v.2.1 + 1)}
      else {(v.1, v.2.1), (v.1 + 1, v.2.1), (v.1, v.2.1 + 1)} := by
  rcases v with ⟨x, y, t⟩
  ext ⟨a, b⟩
  rw [Finset.mem_filter]
  cases t
  · simp only [Finset.mem_univ, true_and, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, hex666]
    exact mem_hexFace_false_iff a b x y
  · simp only [Finset.mem_univ, true_and, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, hex666]
    exact mem_hexFace_true_iff a b x y

/-- Every qubit in `hex666 m n` participates in exact `3` checks (qubit degree `3`). -/
theorem hex666_hammingNorm_col (m n : ℕ) [NeZero m] [NeZero n] (v : HexVert m n) :
    hammingNorm ((hex666 m n).checkMatrix.col v) = 3 := by
  have hm3 : 3 ≤ 3 * m := by have := Nat.pos_of_ne_zero (NeZero.ne m); omega
  have hn3 : 3 ≤ 3 * n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
  have ha : v.1 + 1 ≠ v.1 := zmod_add_one_ne_self hm3 v.1
  have hb : v.2.1 + 1 ≠ v.2.1 := zmod_add_one_ne_self hn3 v.2.1
  rw [ColorComplex2D.hammingNorm_checkMatrix_col, hex666_faces_containing]
  cases v.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp [ha.symm, hb.symm]),
      Finset.card_insert_of_notMem (by simp [ha, hb.symm]),
      Finset.card_singleton]
  · simp only [↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp [ha, hb]),
      Finset.card_insert_of_notMem (by simp [ha, hb.symm]),
      Finset.card_singleton]

/-- LDPC qubit-degree bound: every qubit of `hex666 m n` participates in at most `3` checks, making
`hex666 m n` a self-dual `(6, 3)`-LDPC CSS code family. -/
theorem hex666_colWeightLe (m n : ℕ) [NeZero m] [NeZero n] :
    (hex666 m n).checkMatrix.ColWeightLe 3 :=
  fun v => (hex666_hammingNorm_col m n v).le

/-- The color-class indicator vector `colorVec c` on the faces of `hex666 m n`. -/
def hexColorVec (m n : ℕ) (c : Fin 3) : HexFace m n → F2 :=
  fun p => if hexColor m n p = c then 1 else 0

/-- **Color-sum identity for `hex666 m n`**: summing all face checks of any single color `c : Fin 3`
yields the all-ones vector `1` on all `18 * m * n` qubits (because every qubit touches exactly one
face of each color). -/
theorem hex666_colorVec_vecMul (m n : ℕ) [NeZero m] [NeZero n] (c : Fin 3) :
    hexColorVec m n c ᵥ* (hex666 m n).checkMatrix = 1 := by
  have hm3 : 3 ≤ 3 * m := by have := Nat.pos_of_ne_zero (NeZero.ne m); omega
  have hn3 : 3 ≤ 3 * n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
  funext ⟨x, y, t⟩
  simp only [Matrix.vecMul, dotProduct, Pi.one_apply, ColorComplex2D.checkMatrix_apply,
    mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hfilt := hex666_faces_containing m n (x, y, t)
  dsimp only at hfilt
  have hsum_eq : (∑ p ∈ Finset.univ.filter fun p : HexFace m n => (x, y, t) ∈ (hex666 m n).face p,
      hexColorVec m n c p) =
      hexColorVec m n c (if t then (x + 1, y + 1) else (x, y)) +
      hexColorVec m n c (x + 1, y) +
      hexColorVec m n c (x, y + 1) := by
    have ha : x + 1 ≠ x := zmod_add_one_ne_self hm3 x
    have hb : y + 1 ≠ y := zmod_add_one_ne_self hn3 y
    rw [hfilt]
    cases t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_insert (by simp [ha.symm, hb.symm]),
        Finset.sum_insert (by simp [ha, hb.symm]), Finset.sum_singleton, add_assoc]
    · simp only [↓reduceIte]
      rw [Finset.sum_insert (by simp [ha, hb]),
        Finset.sum_insert (by simp [ha, hb.symm]), Finset.sum_singleton, add_assoc]
  rw [hsum_eq]
  set c₀ : ZMod 3 := hexMod3 m x - hexMod3 n y
  have hc0 : (hexMod3 m (if t then x + 1 else x) - hexMod3 n (if t then y + 1 else y) : ZMod 3) =
      c₀ := by
    cases t
    · rfl
    · simp only [↓reduceIte, map_add, map_one, c₀]
      ring
  have hc1 : hexMod3 m (x + 1) - hexMod3 n y = c₀ + 1 := by
    simp only [map_add, map_one, c₀]
    ring
  have hc2 : hexMod3 m x - hexMod3 n (y + 1) = c₀ - 1 := by
    simp only [map_add, map_one, c₀]
    ring
  let d : ZMod 3 := c
  have hvec : ∀ (p : HexFace m n) (z : ZMod 3),
      hexMod3 m p.1 - hexMod3 n p.2 = z →
      hexColorVec m n c p = if z = d then 1 else 0 := by
    intro p z hz
    unfold hexColorVec hexColor
    rw [hz]
    rfl
  rw [hvec (if t then (x + 1, y + 1) else (x, y)) c₀ (by cases t <;> simpa using hc0),
    hvec (x + 1, y) (c₀ + 1) hc1,
    hvec (x, y + 1) (c₀ - 1) hc2]
  exact (by decide : ∀ a b : ZMod 3,
    (if a = b then (1 : F2) else 0) +
    (if a + 1 = b then 1 else 0) +
    (if a - 1 = b then 1 else 0) = 1) c₀ d

/-- Exact kernel characterization of `(hex666 m n).checkMatrixᵀ`: every linear dependency among the
`9 * m * n` hexagonal checks is a linear combination of the two independent color-sum dependencies
`colorVec 0 + colorVec 1` and `colorVec 0 + colorVec 2`. -/
theorem hex666_ker_transpose_eq_span (m n : ℕ) [NeZero m] [NeZero n] :
    LinearMap.ker (hex666 m n).checkMatrixᵀ.mulVecLin =
      Submodule.span F2
        {hexColorVec m n 0 + hexColorVec m n 1, hexColorVec m n 0 + hexColorVec m n 2} := by
  have hm3 : 3 ≤ 3 * m := by have := Nat.pos_of_ne_zero (NeZero.ne m); omega
  have hn3 : 3 ≤ 3 * n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
  have hmem01 : hexColorVec m n 0 + hexColorVec m n 1 ∈
      LinearMap.ker (hex666 m n).checkMatrixᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.add_vecMul,
      hex666_colorVec_vecMul, hex666_colorVec_vecMul, F2.vec_add_self]
  have hmem02 : hexColorVec m n 0 + hexColorVec m n 2 ∈
      LinearMap.ker (hex666 m n).checkMatrixᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.add_vecMul,
      hex666_colorVec_vecMul, hex666_colorVec_vecMul, F2.vec_add_self]
  refine le_antisymm ?_ (Submodule.span_le.2 (by rintro _ (rfl | rfl) <;> assumption))
  intro c hc
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hc
  have heval : ∀ (x : ZMod (3 * m)) (y : ZMod (3 * n)) (t : Bool),
      c (if t then (x + 1, y + 1) else (x, y)) + c (x + 1, y) + c (x, y + 1) = 0 := by
    intro x y t
    have hxy := congrFun hc (x, y, t)
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, ColorComplex2D.checkMatrix_apply,
      mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at hxy
    have hfilt := hex666_faces_containing m n (x, y, t)
    dsimp only at hfilt
    rw [hfilt] at hxy
    have ha : x + 1 ≠ x := zmod_add_one_ne_self hm3 x
    have hb : y + 1 ≠ y := zmod_add_one_ne_self hn3 y
    cases t
    · simp only [Bool.false_eq_true, ↓reduceIte] at hxy ⊢
      rw [Finset.sum_insert (by simp [ha.symm, hb.symm]),
        Finset.sum_insert (by simp [ha, hb.symm]), Finset.sum_singleton] at hxy
      simpa [add_assoc] using hxy
    · simp only [↓reduceIte] at hxy ⊢
      rw [Finset.sum_insert (by simp [ha, hb]),
        Finset.sum_insert (by simp [ha, hb.symm]), Finset.sum_singleton] at hxy
      simpa [add_assoc] using hxy
  have hdiag : ∀ x y, c (x + 1, y + 1) = c (x, y) := by
    intro x y
    have hF := heval x y false
    have hT := heval x y true
    simp only [Bool.false_eq_true, ↓reduceIte] at hF hT
    have hsum : c (x + 1, y + 1) + c (x, y) = 0 := by
      calc c (x + 1, y + 1) + c (x, y)
          = (c (x + 1, y + 1) + c (x + 1, y) + c (x, y + 1)) +
              (c (x, y) + c (x + 1, y) + c (x, y + 1)) := by
            have h2 : ∀ a : F2, a + a = 0 := CharTwo.add_self_eq_zero
            calc c (x + 1, y + 1) + c (x, y)
                = c (x + 1, y + 1) + c (x, y) + (c (x + 1, y) + c (x + 1, y)) +
                    (c (x, y + 1) + c (x, y + 1)) := by rw [h2, h2, add_zero, add_zero]
              _ = _ := by abel
        _ = 0 + 0 := by rw [hT, hF]
        _ = 0 := add_zero 0
    exact CharTwo.add_eq_zero.1 hsum
  have hstep : ∀ x y, c (x, y + 1) = c (x - 1, y) := by
    intro x y
    have h := hdiag (x - 1) y
    simpa [sub_add_cancel] using h
  have hrow : ∀ x y, c (x - 1, y) + c (x, y) + c (x + 1, y) = 0 := by
    intro x y
    have hF := heval x y false
    simp only [Bool.false_eq_true, ↓reduceIte] at hF
    rw [hstep x y] at hF
    simpa [add_comm, add_left_comm, add_assoc] using hF
  have hper3 : ∀ x, c (x + 3, 0) = c (x, 0) := by
    intro x
    have h1 := hrow (x + 1) 0
    have h2 := hrow (x + 2) 0
    have hadd : c (x, 0) + c (x + 3, 0) = 0 := by
      have ha1 : x + 1 - 1 = x := by ring
      have ha2 : x + 1 + 1 = x + 2 := by ring
      have ha3 : x + 2 - 1 = x + 1 := by ring
      have ha4 : x + 2 + 1 = x + 3 := by ring
      rw [ha1, ha2] at h1
      rw [ha3, ha4] at h2
      have hself : ∀ a : F2, a + a = 0 := CharTwo.add_self_eq_zero
      calc c (x, 0) + c (x + 3, 0)
          = (c (x, 0) + c (x + 1, 0) + c (x + 2, 0)) +
              (c (x + 1, 0) + c (x + 2, 0) + c (x + 3, 0)) := by
            calc c (x, 0) + c (x + 3, 0)
                = c (x, 0) + c (x + 3, 0) + (c (x + 1, 0) + c (x + 1, 0)) +
                    (c (x + 2, 0) + c (x + 2, 0)) := by rw [hself, hself, add_zero, add_zero]
              _ = _ := by abel
        _ = 0 + 0 := by rw [h1, h2]
        _ = 0 := add_zero 0
    exact (CharTwo.add_eq_zero.1 hadd).symm
  have hshift_y : ∀ (k : ℕ) (x : ZMod (3 * m)), c (x, (k : ZMod (3 * n))) = c (x - k, 0) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      push_cast
      rw [hstep, ih]
      congr 2
      ring
  have hmul3 : ∀ (q : ℕ) (x : ZMod (3 * m)), c (x + (3 * q : ℕ), 0) = c (x, 0) := by
    intro q
    induction q with
    | zero => intro x; simp
    | succ q ih =>
      intro x
      have heq : x + ((3 * (q + 1) : ℕ) : ZMod (3 * m)) = (x + (3 * q : ℕ)) + 3 := by
        push_cast; ring
      rw [heq, hper3, ih]
  have hcol_val : ∀ (k : ℕ),
      c ((k : ZMod (3 * m)), 0) =
        c (1, 0) * (if (k : ZMod 3) = 0 ∨ (k : ZMod 3) = 1 then 1 else 0) +
        c (2, 0) * (if (k : ZMod 3) = 0 ∨ (k : ZMod 3) = 2 then 1 else 0) := by
    intro k
    have hdiv : ((k : ℕ) : ZMod (3 * m)) =
        ((k % 3 : ℕ) : ZMod (3 * m)) + ((3 * (k / 3) : ℕ) : ZMod (3 * m)) := by
      rw [← Nat.cast_add]
      exact congrArg Nat.cast (by omega)
    have hmod3 : (k : ZMod 3) = ((k % 3 : ℕ) : ZMod 3) := by
      conv_lhs => rw [← Nat.div_add_mod k 3]
      push_cast
      rw [show (3 : ZMod 3) = 0 by decide, zero_mul, zero_add]
    rw [hdiv, hmul3, hmod3]
    have h012 : c (0, 0) = c (1, 0) + c (2, 0) := by
      have hr := hrow 1 0
      rw [show (1 : ZMod (3 * m)) - 1 = 0 by ring, show (1 : ZMod (3 * m)) + 1 = 2 by ring] at hr
      have hself : c (0, 0) + c (1, 0) + c (2, 0) = 0 := hr
      exact CharTwo.add_eq_zero.1 (by rwa [add_assoc] at hself)
    have hlt : k % 3 < 3 := Nat.mod_lt k (by omega)
    interval_cases (k % 3)
    · simp [h012]
    · simp [show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide]
    · simp [show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]
  have hc_eq : c =
      c (1, 0) • (hexColorVec m n 0 + hexColorVec m n 1) +
      c (2, 0) • (hexColorVec m n 0 + hexColorVec m n 2) := by
    funext ⟨a, b⟩
    have hb : b = (b.val : ZMod (3 * n)) := (ZMod.natCast_zmod_val b).symm
    conv_lhs => rw [hb]
    rw [hshift_y b.val a]
    set u : ZMod (3 * m) := a - (b.val : ZMod (3 * m))
    have hu : u = (u.val : ZMod (3 * m)) := (ZMod.natCast_zmod_val u).symm
    conv_lhs => rw [hu]
    rw [hcol_val u.val]
    have hcol_u : (u.val : ZMod 3) = hexMod3 m a - hexMod3 n b := by
      calc (u.val : ZMod 3) = hexMod3 m (u.val : ZMod (3 * m)) := (map_natCast (hexMod3 m) _).symm
        _ = hexMod3 m u := by rw [← hu]
        _ = hexMod3 m a - hexMod3 m (b.val : ZMod (3 * m)) := map_sub _ _ _
        _ = hexMod3 m a - (b.val : ZMod 3) := by rw [map_natCast]
        _ = hexMod3 m a - hexMod3 n (b.val : ZMod (3 * n)) := by rw [map_natCast]
        _ = hexMod3 m a - hexMod3 n b := by rw [← hb]
    rw [hcol_u]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hexColorVec, hexColor]
    have hcases : (hexMod3 m a - hexMod3 n b : ZMod 3) = 0 ∨
        (hexMod3 m a - hexMod3 n b : ZMod 3) = 1 ∨
        (hexMod3 m a - hexMod3 n b : ZMod 3) = 2 := by
      generalize (hexMod3 m a - hexMod3 n b : ZMod 3) = z
      revert z; decide
    rcases hcases with h0 | h1 | h2
    · simp [h0]
    · simp [h1, show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide]
    · simp [h2, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]
  rw [hc_eq]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- The two color-sum dependencies `colorVec 0 + colorVec 1` and `colorVec 0 + colorVec 2` are
linearly independent over `F2`, so `dim (ker Hᵀ) = 2`. -/
theorem hex666_finrank_ker_transpose (m n : ℕ) [NeZero m] [NeZero n] :
    Module.finrank F2 (LinearMap.ker (hex666 m n).checkMatrixᵀ.mulVecLin) = 2 := by
  rw [hex666_ker_transpose_eq_span]
  let d : Fin 2 → HexFace m n → F2 :=
    ![hexColorVec m n 0 + hexColorVec m n 1, hexColorVec m n 0 + hexColorVec m n 2]
  have hli : LinearIndependent F2 d := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 := congrFun hg ((1 : ZMod (3 * m)), (0 : ZMod (3 * n)))
    have h2 := congrFun hg ((0 : ZMod (3 * m)), (1 : ZMod (3 * n)))
    have hc1 : hexColor m n (1, 0) = 1 := by simp [hexColor, map_one, map_zero]
    have hc2 : hexColor m n (0, 1) = 2 := by
      simp only [hexColor, map_one, map_zero, zero_sub]
      decide
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      d, Matrix.cons_val_zero, Matrix.cons_val_one, hexColorVec, hc1, hc2,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      ↓reduceIte, zero_add, add_zero, mul_one, mul_zero] at h1 h2
    intro i
    fin_cases i
    · exact h1
    · exact h2
  have hrange : ({hexColorVec m n 0 + hexColorVec m n 1,
      hexColorVec m n 0 + hexColorVec m n 2} : Set (HexFace m n → F2)) = Set.range d := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two, d,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Exact dimension of `C_X` for the periodic `6.6.6` toric honeycomb code: `dim C_X = 9 m n - 2`
(stated without subtraction as `dim C_X + 2 = 9 * m * n`). -/
theorem hex666_finrank_C_X_add (m n : ℕ) [NeZero m] [NeZero n] :
    Module.finrank F2 (hex666 m n).toCSSCode.C_X + 2 = 9 * m * n := by
  have hrange : LinearMap.range (hex666 m n).checkMatrixᵀ.mulVecLin =
      (hex666 m n).toCSSCode.C_X := by
    ext x
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.mulVec_transpose,
      ColorComplex2D.toCSSCode_C_X, LinearCode.mem_ofGenerator]
  have hrn := LinearMap.finrank_range_add_finrank_ker (hex666 m n).checkMatrixᵀ.mulVecLin
  rw [hrange, hex666_finrank_ker_transpose, Module.finrank_fintype_fun_eq_card,
    hex666_card_faces] at hrn
  exact hrn

/-- **Exact topological degeneracy `k = 4` for the entire periodic `6.6.6` toric honeycomb family**:
for every `m ≥ 1` and `n ≥ 1`, `hex666 m n` encodes exactly `4` logical qubits. -/
theorem hex666_numLogical_eq_four (m n : ℕ) [NeZero m] [NeZero n] :
    (hex666 m n).toStabCode.numLogical = 4 := by
  have hadd := (hex666 m n).toCSSCode.numLogical_toStabCode_add
  have hcx := hex666_finrank_C_X_add m n
  have hq := hex666_card_qubits m n
  have h18 : 18 * m * n = 2 * (9 * m * n) := by ring
  rw [← (hex666 m n).isSelfDual, hq, h18] at hadd
  change (hex666 m n).toStabCode.numLogical + Module.finrank F2 (hex666 m n).toCSSCode.C_X +
    Module.finrank F2 (hex666 m n).toCSSCode.C_X = 2 * (9 * m * n) at hadd
  omega

/-- Topological lower bound `4 ≤ numLogical` for all `m, n ≥ 1`. -/
theorem hex666_numLogical_ge_four (m n : ℕ) [NeZero m] [NeZero n] :
    4 ≤ (hex666 m n).toStabCode.numLogical :=
  (hex666_numLogical_eq_four m n).ge

/-- Transversal `CNOT` preserves the two-block code space of `hex666 m n`. -/
theorem hex666_transversalCNOT (m n : ℕ) [NeZero m] [NeZero n] :
    (hex666 m n).toCSSCode.twoBlock.toStabCode.codeSpace.map
        (Clifford.transversalCNOT (HexVert m n)).mulVecLin =
      (hex666 m n).toCSSCode.twoBlock.toStabCode.codeSpace :=
  (hex666 m n).transversalCNOT_preserves_codeSpace

/-- Transversal Hadamard `H^{⊗ 18mn}` preserves the code space of `hex666 m n`. -/
theorem hex666_transversalH (m n : ℕ) [NeZero m] [NeZero n] :
    (hex666 m n).toStabCode.codeSpace.map (Clifford.transversalH (HexVert m n)).mulVecLin =
      (hex666 m n).toStabCode.codeSpace :=
  (hex666 m n).transversalH_preserves_codeSpace

/-- Every hexagon of `hex666 m n` contains 3 `false`-sublattice and 3 `true`-sublattice vertices,
so the natural sublattice bipartition `fun v => v.2.2` is balanced. -/
theorem hex666_isBalancedBipartition (m n : ℕ) [NeZero m] [NeZero n] :
    (hex666 m n).IsBalancedBipartition (fun v => v.2.2) := by
  have hm3 : 3 ≤ 3 * m := by have := Nat.pos_of_ne_zero (NeZero.ne m); omega
  have hn3 : 3 ≤ 3 * n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
  refine (hex666 m n).isBalancedBipartition_of_card_eq (fun v => v.2.2) fun p => ?_
  have ha : p.1 - 1 ≠ p.1 := zmod_sub_one_ne_self hm3 p.1
  have hb : p.2 - 1 ≠ p.2 := zmod_sub_one_ne_self hn3 p.2
  have hF : ((hex666 m n).face p).filter (fun v => !v.2.2) =
      {(p.1, p.2, false), (p.1 - 1, p.2, false), (p.1, p.2 - 1, false)} := by
    ext ⟨x, y, t⟩
    cases t <;> simp [hex666, hexFace]
  have hT : ((hex666 m n).face p).filter (fun v => v.2.2) =
      {(p.1 - 1, p.2 - 1, true), (p.1 - 1, p.2, true), (p.1, p.2 - 1, true)} := by
    ext ⟨x, y, t⟩
    cases t <;> simp [hex666, hexFace]
  rw [hF, hT,
    Finset.card_insert_of_notMem (by simp [ha.symm, hb.symm]),
    Finset.card_insert_of_notMem (by simp [ha, hb.symm]), Finset.card_singleton,
    Finset.card_insert_of_notMem (by simp [ha, hb]),
    Finset.card_insert_of_notMem (by simp [ha, hb.symm]), Finset.card_singleton]

/-- Bipartite alternating `S / S†` preserves the code space of `hex666 m n` for all `m, n ≥ 1`. -/
theorem hex666_transversalAltS (m n : ℕ) [NeZero m] [NeZero n] :
    (hex666 m n).toStabCode.codeSpace.map
        (Clifford.transversalAltS (fun v : HexVert m n => v.2.2)).mulVecLin =
      (hex666 m n).toStabCode.codeSpace :=
  (hex666 m n).transversalAltS_preserves_codeSpace (hex666_isBalancedBipartition m n)

/-! #### Certified `[[18, 4, 4]]` toric color code (`hex666 1 1`) -/

/-- Index bijection `Fin 9 ≃ HexFace 1 1` for bitmask distance certification of `hex666 1 1`. -/
private def hexFace11Equiv : Fin 9 ≃ HexFace 1 1 where
  toFun k := ((k.val / 3 : ℕ), (k.val % 3 : ℕ))
  invFun p := ⟨3 * p.1.val + p.2.val, by
    have h1 := p.1.val_lt; have h2 := p.2.val_lt; omega⟩
  left_inv k := by
    ext
    dsimp only
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  right_inv p := by
    have h1 := p.1.val_lt; have h2 := p.2.val_lt
    ext
    · dsimp only
      have : (3 * p.1.val + p.2.val) / 3 = p.1.val := by omega
      rw [this, ZMod.natCast_zmod_val]
    · dsimp only
      have : (3 * p.1.val + p.2.val) % 3 = p.2.val := by omega
      rw [this, ZMod.natCast_zmod_val]

/-- Index bijection `Fin 18 ≃ HexVert 1 1` for bitmask distance certification of `hex666 1 1`. -/
private def hexVert11Equiv : Fin 18 ≃ HexVert 1 1 where
  toFun k := (((k.val / 6 : ℕ) : ZMod 3), (((k.val / 2) % 3 : ℕ) : ZMod 3), k.val % 2 = 1)
  invFun v := ⟨6 * v.1.val + 2 * v.2.1.val + if v.2.2 then 1 else 0, by
    have h1 := v.1.val_lt; have h2 := v.2.1.val_lt; cases v.2.2 <;> simp <;> omega⟩
  left_inv k := by
    ext
    dsimp only
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    by_cases h : k.val % 2 = 1 <;> simp [h] <;> omega
  right_inv v := by
    have h1 := v.1.val_lt; have h2 := v.2.1.val_lt
    cases hb : v.2.2
    · ext
      · dsimp only; simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero]
        have : (6 * v.1.val + 2 * v.2.1.val) / 6 = v.1.val := by omega
        rw [this, ZMod.natCast_zmod_val]
      · dsimp only; simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero]
        have : (6 * v.1.val + 2 * v.2.1.val) / 2 % 3 = v.2.1.val := by omega
        rw [this, ZMod.natCast_zmod_val]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero, decide_eq_false_iff_not]
        omega
    · ext
      · dsimp only; simp only [hb, ↓reduceIte]
        have : (6 * v.1.val + 2 * v.2.1.val + 1) / 6 = v.1.val := by omega
        rw [this, ZMod.natCast_zmod_val]
      · dsimp only; simp only [hb, ↓reduceIte]
        have : (6 * v.1.val + 2 * v.2.1.val + 1) / 2 % 3 = v.2.1.val := by omega
        rw [this, ZMod.natCast_zmod_val]
      · simp only [hb, ↓reduceIte, decide_eq_true_eq]
        omega

private def hex11CheckFin : Matrix (Fin 9) (Fin 18) F2 :=
  Matrix.of fun i j => (hex666 1 1).checkMatrix (hexFace11Equiv i) (hexVert11Equiv j)

private def hex11Cols : List ℕ :=
  List.ofFn fun j : Fin 18 => (SyndromePacking.bitmask 9).enc (hex11CheckFin.col j)

private theorem hex11_lowWeightCheck :
    lowWeightCheck (fun s a c => (SyndromePacking.bitmask 9).add s
        ((SyndromePacking.bitmask 9).smul a c))
      (fun s => !(SyndromePacking.bitmask 9).isZero s)
      [(1 : F2)] hex11Cols 3 ((SyndromePacking.bitmask 9).enc 0) false = true := by
  decide

/-- A weight-4 logical operator of `hex666 1 1` (`[[18, 4, 4]]`). -/
def hex11LightWord : HexVert 1 1 → F2 :=
  colorIndicator ({(0, 0, false), (0, 0, true), (0, 1, true), (0, 2, false)} :
    Finset (HexVert 1 1))

/-- A weight-4 dual logical operator anticommuting with `hex11LightWord`, certifying that
`hex11LightWord ∉ C_X`. -/
def hex11DualWitness : HexVert 1 1 → F2 :=
  colorIndicator ({(0, 0, false), (0, 1, false), (1, 0, false), (2, 2, true)} :
    Finset (HexVert 1 1))

theorem hex11LightWord_mem_dual : hex11LightWord ∈ (hex666 1 1).toCSSCode.C_Z.dual := by
  rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide

theorem hex11DualWitness_mem_dual : hex11DualWitness ∈ (hex666 1 1).toCSSCode.C_X.dual := by
  rw [ColorComplex2D.toCSSCode_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide

theorem hex11LightWord_notMem_C_X : hex11LightWord ∉ (hex666 1 1).toCSSCode.C_X := by
  intro hmem
  have h0 : hex11LightWord ⬝ᵥ hex11DualWitness = 0 :=
    LinearCode.mem_dual.1 hex11DualWitness_mem_dual hex11LightWord hmem
  have h1 : hex11LightWord ⬝ᵥ hex11DualWitness = 1 := by decide
  rw [h1] at h0
  exact one_ne_zero h0

/-- The `[[18, 4, 4]]` toric honeycomb color code `hex666 1 1` has `18` physical qubits. -/
theorem hex666_1_1_card : Fintype.card (HexVert 1 1) = 18 :=
  hex666_card_qubits 1 1

/-- The `[[18, 4, 4]]` toric honeycomb color code `hex666 1 1` encodes `4` logical qubits. -/
theorem hex666_1_1_numLogical : (hex666 1 1).toStabCode.numLogical = 4 :=
  hex666_numLogical_eq_four 1 1

/-- The `X`-distance of the `[[18, 4, 4]]` toric color code `hex666 1 1` is `4`. -/
theorem hex666_1_1_xDistance : (hex666 1 1).toCSSCode.xDistance = 4 := by
  refine le_antisymm ?_ ?_
  · have hle := iInf_le
      (fun x : {x : HexVert 1 1 → F2 //
        x ∈ (hex666 1 1).toCSSCode.C_Z.dual ∧ x ∉ (hex666 1 1).toCSSCode.C_X} =>
        (hammingNorm x.val : ℕ∞))
      ⟨hex11LightWord, hex11LightWord_mem_dual, hex11LightWord_notMem_C_X⟩
    have h4 : hammingNorm hex11LightWord = 4 := by decide
    simpa [CSSCode.xDistance, h4] using hle
  · have hmin : ((4 : ℕ) : ℕ∞) ≤
        ClassicalCode.minDist (LinearCode.ofCheck hex11CheckFin : Set (Fin 18 → F2)) :=
      LinearCode.natCast_le_minDist_ofCheck_of_lowWeightCheck hex11CheckFin
        (SyndromePacking.bitmask 9) (by decide) rfl hex11_lowWeightCheck
    rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, CSSCode.le_xDistance_iff,
      ColorComplex2D.toCSSCode, CSSCode.xDistGE_ofCheck_iff]
    intro x hx hw
    by_cases hx0 : x = 0
    · rw [hx0]
      exact (LinearCode.ofGenerator (hex666 1 1).checkMatrix).zero_mem
    · exfalso
      have hx' : hex11CheckFin *ᵥ (x ∘ hexVert11Equiv) = 0 := by
        funext i
        have hi := congrFun hx (hexFace11Equiv i)
        simpa [Matrix.mulVec, dotProduct, hex11CheckFin] using
          (Equiv.sum_comp hexVert11Equiv
            (fun v => (hex666 1 1).checkMatrix (hexFace11Equiv i) v * x v)).trans hi
      have hne : x ∘ hexVert11Equiv ≠ 0 := fun h0 =>
        hx0 (funext fun v => by simpa using congrFun h0 (hexVert11Equiv.symm v))
      have hge := LinearCode.minDist_le_hammingNorm (LinearCode.ofCheck hex11CheckFin)
        (LinearCode.mem_ofCheck.2 hx') hne
      have hge4 : (4 : ℕ) ≤ hammingNorm (x ∘ hexVert11Equiv) := Nat.cast_le.1 (hmin.trans hge)
      rw [hammingNorm_comp_equiv] at hge4
      omega

/-- The `Z`-distance of the `[[18, 4, 4]]` toric color code `hex666 1 1` is `4`. -/
theorem hex666_1_1_zDistance : (hex666 1 1).toCSSCode.zDistance = 4 := by
  rw [← (hex666 1 1).isSelfDual.xDistance_eq_zDistance, hex666_1_1_xDistance]

/-- The quantum distance of the `[[18, 4, 4]]` toric color code `hex666 1 1` is `4`. -/
theorem hex666_1_1_distance : (hex666 1 1).toStabCode.distance = 4 := by
  rw [ColorComplex2D.toStabCode, (hex666 1 1).isSelfDual.distance_toStabCode, hex666_1_1_xDistance]

end ColorCode2D

/-! ### Part 4: General 3D Color Codes, Triorthogonal Closure, and Transversal `T` / `CCZ` -/

/-- A 3D color complex on qubit vertices `V`, `X`-type 3-cells `C`, and `Z`-type 2-faces `F`:
every 3-cell has size divisible by `8`, every pair of 3-cells intersects in a multiple of `4`
vertices, every triple of 3-cells intersects in an even number of vertices, and every 3-cell
intersects every 2-face in an even number of vertices (Bombin & Martin-Delgado, PRL 98, 160502
(2007); Kubica, Yoshida, and Pastawski, New J. Phys. 17, 083026 (2015)). -/
structure ColorComplex3D (V C F : Type*) [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [Fintype F] [DecidableEq F] where
  /-- The qubit support of each `X`-type 3-cell. -/
  cell : C → Finset V
  /-- The qubit support of each `Z`-type 2-face. -/
  face : F → Finset V
  /-- The 4-coloring of 3-cells. -/
  cellColor : C → Fin 4
  /-- Every 3-cell contains a multiple of `8` vertices. -/
  eight_dvd_cell : ∀ c, 8 ∣ (cell c).card
  /-- Any two 3-cells intersect in a multiple of `4` vertices. -/
  four_dvd_cell_inter : ∀ c₁ c₂, 4 ∣ (cell c₁ ∩ cell c₂).card
  /-- Any three 3-cells intersect in an even number of vertices. -/
  two_dvd_cell_triple : ∀ c₁ c₂ c₃, 2 ∣ (cell c₁ ∩ cell c₂ ∩ cell c₃).card
  /-- Every 3-cell and 2-face intersect in an even number of vertices. -/
  even_cell_face_inter : ∀ c f, 2 ∣ (cell c ∩ face f).card

namespace ColorComplex3D

variable {V C F : Type*} [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype F] [DecidableEq F]

/-- The `X`-check matrix of a 3D color code, whose rows are the 3-cell indicators. -/
def checkMatrixX (K : ColorComplex3D V C F) : Matrix C V F2 :=
  Matrix.of fun c v => if v ∈ K.cell c then 1 else 0

/-- The `Z`-check matrix of a 3D color code, whose rows are the 2-face indicators. -/
def checkMatrixZ (K : ColorComplex3D V C F) : Matrix F V F2 :=
  Matrix.of fun f v => if v ∈ K.face f then 1 else 0

theorem checkMatrixX_row (K : ColorComplex3D V C F) (c : C) :
    K.checkMatrixX.row c = colorIndicator (K.cell c) :=
  rfl

theorem checkMatrixZ_row (K : ColorComplex3D V C F) (f : F) :
    K.checkMatrixZ.row f = colorIndicator (K.face f) :=
  rfl

/-- **CSS orthogonality of 3D color codes**: `checkMatrixX * checkMatrixZᵀ = 0` over `F2`. -/
theorem checkMatrixX_mul_transpose_Z_eq_zero (K : ColorComplex3D V C F) :
    K.checkMatrixX * K.checkMatrixZᵀ = 0 := by
  ext c f
  change colorIndicator (K.cell c) ⬝ᵥ colorIndicator (K.face f) = 0
  exact (dotProduct_colorIndicator_eq_zero_iff (K.cell c) (K.face f)).2
    (K.even_cell_face_inter c f)

/-- The CSS code associated to a 3D color complex (`C_X` from 3-cells, `C_Z` from 2-faces).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/3d_color> -/
def toCSSCode (K : ColorComplex3D V C F) : CSSCode V :=
  CSSCode.ofCheck K.checkMatrixX K.checkMatrixZ K.checkMatrixX_mul_transpose_Z_eq_zero

/-- The stabilizer code associated to a 3D color complex. -/
def toStabCode (K : ColorComplex3D V C F) : StabCode V :=
  K.toCSSCode.toStabCode

@[simp] theorem toCSSCode_C_X (K : ColorComplex3D V C F) :
    K.toCSSCode.C_X = LinearCode.ofGenerator K.checkMatrixX :=
  rfl

@[simp] theorem toCSSCode_C_Z (K : ColorComplex3D V C F) :
    K.toCSSCode.C_Z = LinearCode.ofGenerator K.checkMatrixZ :=
  rfl

/-! #### Triorthogonal Closure Theorem for general 3D color codes -/

/-- **Triple-overlap parity closure**: for any three `X`-stabilizer codewords `x, y, z ∈ C_X` of a
3D color code, `trilinearForm x y z = 0`. -/
theorem trilinearForm_eq_zero_C_X (K : ColorComplex3D V C F)
    {x y z : V → F2} (hx : x ∈ K.toCSSCode.C_X) (hy : y ∈ K.toCSSCode.C_X)
    (hz : z ∈ K.toCSSCode.C_X) : trilinearForm x y z = 0 := by
  induction hx using Submodule.span_induction with
  | mem gx hgx =>
    obtain ⟨c₁, rfl⟩ := hgx
    induction hy using Submodule.span_induction with
    | mem gy hgy =>
      obtain ⟨c₂, rfl⟩ := hgy
      induction hz using Submodule.span_induction with
      | mem gz hgz =>
        obtain ⟨c₃, rfl⟩ := hgz
        rw [checkMatrixX_row, checkMatrixX_row, checkMatrixX_row, trilinearForm_eq_hammingNorm]
        have hmul : (fun v => colorIndicator (K.cell c₁) v * colorIndicator (K.cell c₂) v *
            colorIndicator (K.cell c₃) v) =
            colorIndicator (K.cell c₁ ∩ K.cell c₂ ∩ K.cell c₃) := by
          funext v
          rw [colorIndicator_mul, colorIndicator_mul]
        rw [hmul, hammingNorm_colorIndicator, ZMod.natCast_eq_zero_iff]
        exact K.two_dvd_cell_triple c₁ c₂ c₃
      | zero => exact trilinearForm_zero_right _ _
      | add a b _ _ iha ihb => rw [trilinearForm_add_right, iha, ihb, add_zero]
      | smul r a _ iha => rw [trilinearForm_smul_right, iha, mul_zero]
    | zero => exact trilinearForm_zero_mid _ _
    | add a b _ _ iha ihb => rw [trilinearForm_add_mid, iha, ihb, add_zero]
    | smul r a _ iha => rw [trilinearForm_smul_mid, iha, mul_zero]
  | zero => exact trilinearForm_zero_left _ _
  | add a b _ _ iha ihb => rw [trilinearForm_add_left, iha, ihb, add_zero]
  | smul r a _ iha => rw [trilinearForm_smul_left, iha, mul_zero]

/-- **Triorthogonality (triple overlap)**: the entrywise product of any three `X`-stabilizers of a
3D color code has even Hamming weight. -/
theorem two_dvd_hammingNorm_triple_C_X (K : ColorComplex3D V C F)
    {x y z : V → F2} (hx : x ∈ K.toCSSCode.C_X) (hy : y ∈ K.toCSSCode.C_X)
    (hz : z ∈ K.toCSSCode.C_X) :
    2 ∣ hammingNorm (fun v => x v * y v * z v) := by
  have h := K.trilinearForm_eq_zero_C_X hx hy hz
  rw [trilinearForm_eq_hammingNorm, ZMod.natCast_eq_zero_iff] at h
  exact h

private theorem f2_mul_self (a : F2) : a * a = a := by
  revert a; decide

/-- **Triorthogonality (pairwise overlap)**: the entrywise product of any two `X`-stabilizers of a
3D color code has Hamming weight divisible by `4`. -/
theorem four_dvd_hammingNorm_mul_C_X (K : ColorComplex3D V C F)
    {x y : V → F2} (hx : x ∈ K.toCSSCode.C_X) (hy : y ∈ K.toCSSCode.C_X) :
    4 ∣ hammingNorm (fun v => x v * y v) := by
  have hgen : ∀ (c : C), ∀ w ∈ K.toCSSCode.C_X,
      4 ∣ hammingNorm (fun v => K.checkMatrixX.row c v * w v) := by
    intro c w hw
    induction hw using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨c', rfl⟩ := hg
      have hmul : (fun v => K.checkMatrixX.row c v * K.checkMatrixX.row c' v) =
          colorIndicator (K.cell c ∩ K.cell c') := by
        funext v
        exact colorIndicator_mul (K.cell c) (K.cell c') v
      rw [hmul, hammingNorm_colorIndicator]
      exact K.four_dvd_cell_inter c c'
    | zero => simp [hammingNorm]
    | add a b ha hb iha ihb =>
      have hadd : (fun v => K.checkMatrixX.row c v * (a + b) v) =
          (fun v => K.checkMatrixX.row c v * a v) + (fun v => K.checkMatrixX.row c v * b v) := by
        funext v; simp [mul_add]
      have hprod : (fun v => (K.checkMatrixX.row c v * a v) * (K.checkMatrixX.row c v * b v)) =
          (fun v => K.checkMatrixX.row c v * a v * b v) := by
        funext v
        calc K.checkMatrixX.row c v * a v * (K.checkMatrixX.row c v * b v)
            = (K.checkMatrixX.row c v * K.checkMatrixX.row c v) * a v * b v := by ring
          _ = K.checkMatrixX.row c v * a v * b v := by rw [f2_mul_self]
      have hsum := hammingNorm_add_add_two_mul (fun v => K.checkMatrixX.row c v * a v)
        (fun v => K.checkMatrixX.row c v * b v)
      rw [← hadd, hprod] at hsum
      have h3 := K.two_dvd_hammingNorm_triple_C_X
        (LinearCode.row_mem_ofGenerator K.checkMatrixX c) ha hb
      obtain ⟨k₁, hk₁⟩ := iha
      obtain ⟨k₂, hk₂⟩ := ihb
      obtain ⟨k₃, hk₃⟩ := h3
      exact ⟨k₁ + k₂ - k₃, by omega⟩
    | smul r a _ iha =>
      rcases F2.eq_zero_or_eq_one r with rfl | rfl
      · simp [hammingNorm]
      · simpa using iha
  induction hx using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨c, rfl⟩ := hg
    exact hgen c y hy
  | zero => simp [hammingNorm]
  | add a b ha hb iha ihb =>
    have hadd : (fun v => (a + b) v * y v) = (fun v => a v * y v) + (fun v => b v * y v) := by
      funext v; simp [add_mul]
    have hprod : (fun v => (a v * y v) * (b v * y v)) = (fun v => a v * b v * y v) := by
      funext v
      calc a v * y v * (b v * y v) = a v * b v * (y v * y v) := by ring
        _ = a v * b v * y v := by rw [f2_mul_self]
    have hsum := hammingNorm_add_add_two_mul (fun v => a v * y v) (fun v => b v * y v)
    rw [← hadd, hprod] at hsum
    have h3 := K.two_dvd_hammingNorm_triple_C_X ha hb hy
    obtain ⟨k₁, hk₁⟩ := iha
    obtain ⟨k₂, hk₂⟩ := ihb
    obtain ⟨k₃, hk₃⟩ := h3
    exact ⟨k₁ + k₂ - k₃, by omega⟩
  | smul r a _ iha =>
    rcases F2.eq_zero_or_eq_one r with rfl | rfl
    · simp [hammingNorm]
    · simpa using iha

/-- **Triorthogonality (single weight)**: every `X`-stabilizer codeword of a 3D color code has
Hamming weight divisible by `8`. -/
theorem eight_dvd_hammingNorm_C_X (K : ColorComplex3D V C F)
    {x : V → F2} (hx : x ∈ K.toCSSCode.C_X) : 8 ∣ hammingNorm x := by
  induction hx using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨c, rfl⟩ := hg
    rw [checkMatrixX_row, hammingNorm_colorIndicator]
    exact K.eight_dvd_cell c
  | zero => simp
  | add a b ha hb iha ihb =>
    have hsum := hammingNorm_add_add_two_mul a b
    have h4 := K.four_dvd_hammingNorm_mul_C_X ha hb
    obtain ⟨k₁, hk₁⟩ := iha
    obtain ⟨k₂, hk₂⟩ := ihb
    obtain ⟨k₃, hk₃⟩ := h4
    exact ⟨k₁ + k₂ - k₃, by omega⟩
  | smul r a _ iha =>
    rcases F2.eq_zero_or_eq_one r with rfl | rfl
    · simp
    · simpa using iha

/-- Every 3D color code is doubly even (`4 ∣ hammingNorm x` for all `x ∈ C_X`). -/
theorem isDoublyEven (K : ColorComplex3D V C F) : K.toCSSCode.IsDoublyEven :=
  fun _ hx => dvd_trans (by norm_num : (4 : ℕ) ∣ 8) (K.eight_dvd_hammingNorm_C_X hx)

/-! #### Automatic transversal `CCZ` and `T` on 3D color codes -/

/-- General reduction of the 3-block trilinear-form criterion `CSSCode.SatisfiesTrilinear` to the
3-cell generators of a 3D color complex. -/
theorem satisfiesTrilinear_of_cell (K : ColorComplex3D V C F)
    (h : ∀ c : C, ∀ v ∈ K.toCSSCode.C_Z.dual, ∀ w ∈ K.toCSSCode.C_Z.dual,
      trilinearForm (colorIndicator (K.cell c)) v w = 0) :
    CSSCode.SatisfiesTrilinear K.toCSSCode K.toCSSCode K.toCSSCode := by
  have h1 : ∀ x ∈ K.toCSSCode.C_X, ∀ v ∈ K.toCSSCode.C_Z.dual, ∀ w ∈ K.toCSSCode.C_Z.dual,
      trilinearForm x v w = 0 := by
    intro x hx v hv w hw
    induction hx using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨c, rfl⟩ := hg
      exact h c v hv w hw
    | zero => exact trilinearForm_zero_left _ _
    | add a b _ _ iha ihb => rw [trilinearForm_add_left, iha, ihb, add_zero]
    | smul r a _ iha => rw [trilinearForm_smul_left, iha, mul_zero]
  refine ⟨h1, fun u hu y hy w hw => ?_, fun u hu v hv z hz => ?_⟩
  · rw [trilinearForm_comm_left]; exact h1 y hy u hu w hw
  · rw [trilinearForm_comm_outer]; exact h1 z hz v hv u hu

/-- If every 2-face of a 3D color complex has even size, then the all-ones vector lies in
`C_Z.dual`. -/
theorem one_mem_dual_C_Z (K : ColorComplex3D V C F) (hface : ∀ f, 2 ∣ (K.face f).card) :
    (1 : V → F2) ∈ K.toCSSCode.C_Z.dual := by
  rw [toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  funext f
  change colorIndicator (K.face f) ⬝ᵥ (1 : V → F2) = 0
  have h1 : (1 : V → F2) = colorIndicator Finset.univ := by funext v; simp [colorIndicator]
  rw [h1, dotProduct_colorIndicator_eq_zero_iff, Finset.inter_univ]
  exact hface f

/-- For any `k = 1` 3D color code with even-weight faces on an odd number of qubits,
`C_Z.dual = C_X ⊔ span {1}`. -/
theorem C_Z_dual_eq_sup_one (K : ColorComplex3D V C F) (hface : ∀ f, 2 ∣ (K.face f).card)
    (hodd : Odd (Fintype.card V)) (hk : K.toStabCode.numLogical = 1) :
    K.toCSSCode.C_Z.dual = K.toCSSCode.C_X ⊔ Submodule.span F2 {(1 : V → F2)} := by
  have h1mem : (1 : V → F2) ∈ K.toCSSCode.C_Z.dual := K.one_mem_dual_C_Z hface
  have h1not : (1 : V → F2) ∉ K.toCSSCode.C_X := by
    intro hmem
    have h8 := K.eight_dvd_hammingNorm_C_X hmem
    have hw : hammingNorm (1 : V → F2) = Fintype.card V := by rw [hammingNorm]; simp
    rw [hw] at h8
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨r, hr⟩ := h8
    omega
  have h1ne : (1 : V → F2) ≠ 0 := fun h0 => h1not (h0 ▸ K.toCSSCode.C_X.zero_mem)
  have hle : K.toCSSCode.C_X ⊔ Submodule.span F2 {(1 : V → F2)} ≤ K.toCSSCode.C_Z.dual :=
    sup_le K.toCSSCode.orth ((Submodule.span_singleton_le_iff_mem _ _).2 h1mem)
  have hinf : K.toCSSCode.C_X ⊓ Submodule.span F2 {(1 : V → F2)} = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv.2
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · simp
    · rw [one_smul] at hv
      exact absurd hv.1 h1not
  have hadd1 := K.toCSSCode.numLogical_toStabCode_add
  have hadd2 := LinearCode.finrank_dual_add_finrank K.toCSSCode.C_Z
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq K.toCSSCode.C_X
    (Submodule.span F2 {(1 : V → F2)})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton h1ne] at hsup
  have hk' : K.toCSSCode.toStabCode.numLogical = 1 := hk
  have hfr : Module.finrank F2 ↥(K.toCSSCode.C_X ⊔ Submodule.span F2 {(1 : V → F2)}) =
      Module.finrank F2 K.toCSSCode.C_Z.dual := by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm

/-- **Automatic trilinear-form criterion for `k = 1` 3D color codes**: every `k = 1` 3D color code
with even-weight faces on an odd number of qubits unconditionally satisfies
`CSSCode.SatisfiesTrilinear` for 3-block transversal logical `CCZ`. -/
theorem satisfiesTrilinear_of_numLogical_eq_one (K : ColorComplex3D V C F)
    (hface : ∀ f, 2 ∣ (K.face f).card) (hodd : Odd (Fintype.card V))
    (hk : K.toStabCode.numLogical = 1) :
    CSSCode.SatisfiesTrilinear K.toCSSCode K.toCSSCode K.toCSSCode := by
  have hsup := K.C_Z_dual_eq_sup_one hface hodd hk
  have h11 : ∀ x ∈ K.toCSSCode.C_X, trilinearForm x 1 1 = 0 := by
    intro x hx
    have h : trilinearForm x 1 1 = (hammingNorm x : F2) := by
      rw [trilinearForm_eq_hammingNorm]; congr 2; funext v; simp
    rw [h, ZMod.natCast_eq_zero_iff]
    exact dvd_trans (by norm_num : (2 : ℕ) ∣ 8) (K.eight_dvd_hammingNorm_C_X hx)
  have hxy1 : ∀ x ∈ K.toCSSCode.C_X, ∀ y ∈ K.toCSSCode.C_X, trilinearForm x y 1 = 0 := by
    intro x hx y hy
    have h : trilinearForm x y 1 = (hammingNorm (fun v => x v * y v) : F2) := by
      rw [trilinearForm_eq_hammingNorm]; congr 2; funext v; simp
    rw [h, ZMod.natCast_eq_zero_iff]
    exact dvd_trans (by norm_num : (2 : ℕ) ∣ 4) (K.four_dvd_hammingNorm_mul_C_X hx hy)
  refine K.satisfiesTrilinear_of_cell fun c v hv w hw => ?_
  have hc : colorIndicator (K.cell c) ∈ K.toCSSCode.C_X :=
    LinearCode.row_mem_ofGenerator K.checkMatrixX c
  rw [hsup, Submodule.mem_sup] at hv hw
  obtain ⟨y, hy, zy, hzy, rfl⟩ := hv
  obtain ⟨z, hz, zz, hzz, rfl⟩ := hw
  obtain ⟨ay, rfl⟩ := Submodule.mem_span_singleton.1 hzy
  obtain ⟨az, rfl⟩ := Submodule.mem_span_singleton.1 hzz
  rcases F2.eq_zero_or_eq_one ay with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one az with rfl | rfl
  · simp only [zero_smul, add_zero]
    exact K.trilinearForm_eq_zero_C_X hc hy hz
  · simp only [zero_smul, one_smul, add_zero, trilinearForm_add_right,
      K.trilinearForm_eq_zero_C_X hc hy hz, hxy1 _ hc _ hy]
  · simp only [zero_smul, one_smul, add_zero, trilinearForm_add_mid,
      K.trilinearForm_eq_zero_C_X hc hy hz, trilinearForm_comm_right _ 1 z, hxy1 _ hc _ hz]
  · simp only [one_smul, trilinearForm_add_mid, trilinearForm_add_right,
      K.trilinearForm_eq_zero_C_X hc hy hz, hxy1 _ hc _ hy,
      trilinearForm_comm_right _ 1 z, hxy1 _ hc _ hz, h11 _ hc, add_zero]

/-- 3-block transversal `CCZ` preserves the three-block code space of any odd-length `k = 1` 3D
color code with even-weight faces. -/
theorem map_codeSpace_transversalCCZ_of_numLogical_eq_one (K : ColorComplex3D V C F)
    (hface : ∀ f, 2 ∣ (K.face f).card) (hodd : Odd (Fintype.card V))
    (hk : K.toStabCode.numLogical = 1) :
    (CSSCode.threeBlock K.toCSSCode K.toCSSCode K.toCSSCode).toStabCode.codeSpace.map
        (Clifford.transversalCCZ V).mulVecLin =
      (CSSCode.threeBlock K.toCSSCode K.toCSSCode K.toCSSCode).toStabCode.codeSpace :=
  (K.satisfiesTrilinear_of_numLogical_eq_one hface hodd hk).map_codeSpace_transversalCCZ

/-- **Automatic transversal `T = R_{π/8}^{⊗ n}` gate on `k = 1` 3D color codes**: when every face
has even size, `|V| ≡ 7 (mod 8)`, and `numLogical = 1`, transversal `T` preserves the code space
and implements logical `T†` on `|0̄⟩ = cosetState 0` and `|1̄⟩ = cosetState 1`. -/
theorem map_codeSpace_transversalT_of_numLogical_eq_one (K : ColorComplex3D V C F)
    (hface : ∀ f, 2 ∣ (K.face f).card) (hmod : Fintype.card V % 8 = 7)
    (hk : K.toStabCode.numLogical = 1) :
    K.toStabCode.codeSpace.map (Clifford.transversalT V).mulVecLin = K.toStabCode.codeSpace := by
  refine CSSCode.map_codeSpace_transversalT_of_numLogical_eq_one K.toCSSCode 1 hk
    (K.one_mem_dual_C_Z hface)
    (fun x hx => Nat.mod_eq_zero_of_dvd (K.eight_dvd_hammingNorm_C_X hx))
    fun x hx => ?_
  have hsum := hammingNorm_one_add_add_hammingNorm x
  obtain ⟨q, hq⟩ := K.eight_dvd_hammingNorm_C_X hx
  omega

end ColorComplex3D

/-! #### Concrete 3D Color Codes: `tetra15` (`[[15, 1, 3]]`) and `cube8` (`[[8, 3, 2]]`) -/

namespace ColorCode3D

/-- The 15 qubit vertices of the 3D tetrahedral color code: the nonzero points of `F₂⁴`. -/
abbrev Tetra15Vert : Type := {x : Fin 4 → ZMod 2 // x ≠ 0}

/-- The 18 geometric weight-4 2-faces of the 15-qubit 3D tetrahedron:
6 shared interior faces `(i, j, 1)` (`i < j`) and 12 boundary faces `(i, j, 0)` (`i ≠ j`). -/
abbrev Tetra15Face : Type := {p : Fin 4 × Fin 4 × F2 // p.1 ≠ p.2.1 ∧ (p.2.2 = 1 → p.1 < p.2.1)}

/-- The `[[15, 1, 3]]` 3D tetrahedral color code (`tetra15`): 15 qubits, 4 weight-8 3-cells
(hyperplanes `x_c = 1`), and 18 weight-4 2-faces (`x_i = 1 ∧ x_j = b`), yielding the exact
punctured quantum Reed-Muller code `QRM15` (Bombin & Martin-Delgado, PRL 98, 160502 (2007);
Kubica, Yoshida, and Pastawski, 2015).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_15_1_3> -/
def tetra15 : ColorComplex3D Tetra15Vert (Fin 4) Tetra15Face where
  cell c := Finset.univ.filter fun v : Tetra15Vert => v.val c = 1
  face f := Finset.univ.filter fun v : Tetra15Vert =>
    v.val f.val.1 = 1 ∧ v.val f.val.2.1 = f.val.2.2
  cellColor c := c
  eight_dvd_cell := by decide
  four_dvd_cell_inter := by decide
  two_dvd_cell_triple := by decide
  even_cell_face_inter := by decide

/-- `tetra15` has `15` physical qubits. -/
theorem tetra15_card_qubits : Fintype.card Tetra15Vert = 15 :=
  QRM15.card

/-- `tetra15` has `18` geometric weight-4 2-faces. -/
theorem tetra15_card_faces : Fintype.card Tetra15Face = 18 := by
  decide

/-- Every 3-cell of `tetra15` has exact weight `8`. -/
theorem tetra15_card_cell (c : Fin 4) : (tetra15.cell c).card = 8 := by
  revert c; decide

/-- Every 2-face of `tetra15` has exact weight `4`. -/
theorem tetra15_card_face (f : Tetra15Face) : (tetra15.face f).card = 4 := by
  revert f; decide

/-- The `[[15, 1, 3]]` 3D tetrahedral color code `tetra15.toCSSCode` coincides identically with
the punctured quantum Reed-Muller code `QRM15`. -/
theorem tetra15_toCSSCode_eq_QRM15 : tetra15.toCSSCode = QRM15 := by
  have hcell_row : ∀ c : Fin 4, tetra15.checkMatrixX.row c = puncturedMonomial {c} := by
    intro c
    funext v
    simp only [ColorComplex3D.checkMatrixX_row, colorIndicator_apply, tetra15, Finset.mem_filter,
      Finset.mem_univ, true_and, puncturedMonomial_singleton]
    rcases F2.eq_zero_or_eq_one (v.val c) with h | h <;> simp [h]
  have hface_row_one : ∀ (i j : Fin 4) (hij : i < j),
      tetra15.checkMatrixZ.row ⟨(i, j, 1), ⟨ne_of_lt hij, fun _ => hij⟩⟩ =
        puncturedMonomial {i, j} := by
    intro i j hij
    funext v
    simp only [ColorComplex3D.checkMatrixZ_row, colorIndicator_apply, tetra15, Finset.mem_filter,
      Finset.mem_univ, true_and, puncturedMonomial_apply,
      Finset.prod_pair (ne_of_lt hij)]
    rcases F2.eq_zero_or_eq_one (v.val i) with hi | hi <;>
      rcases F2.eq_zero_or_eq_one (v.val j) with hj | hj <;> simp [hi, hj]
  have hface_row_zero : ∀ (i j : Fin 4) (hij : i ≠ j),
      tetra15.checkMatrixZ.row ⟨(i, j, 0), ⟨hij, fun (h : (0 : F2) = 1) => absurd h (by decide)⟩⟩ =
        puncturedMonomial {i} + puncturedMonomial {i, j} := by
    intro i j hij
    funext v
    simp only [ColorComplex3D.checkMatrixZ_row, colorIndicator_apply, tetra15, Finset.mem_filter,
      Finset.mem_univ, true_and, Pi.add_apply, puncturedMonomial_singleton,
      puncturedMonomial_apply, Finset.prod_pair hij]
    rcases F2.eq_zero_or_eq_one (v.val i) with hi | hi <;>
      rcases F2.eq_zero_or_eq_one (v.val j) with hj | hj <;>
      simp [hi, hj, CharTwo.add_self_eq_zero]
  apply CSSCode.ext
  · rw [ColorComplex3D.toCSSCode_C_X, LinearCode.ofGenerator, QRM15,
      puncturedQuantumReedMuller_C_X, puncturedReedMullerEven]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨{c}, by simp, (hcell_row c).symm⟩
    · rintro ⟨S, ⟨h1, h2⟩, rfl⟩
      obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 (le_antisymm h2 h1)
      exact ⟨c, hcell_row c⟩
  · rw [ColorComplex3D.toCSSCode_C_Z, LinearCode.ofGenerator, QRM15,
      puncturedQuantumReedMuller_C_Z, puncturedReedMullerEven]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨⟨⟨i, j, b⟩, hij, hlt⟩, rfl⟩
      rcases F2.eq_zero_or_eq_one b with rfl | rfl
      · rw [hface_row_zero i j hij]
        exact Submodule.add_mem _
          (Submodule.subset_span ⟨{i}, by simp, rfl⟩)
          (Submodule.subset_span ⟨{i, j}, by simp [Finset.card_pair hij], rfl⟩)
      · rw [hface_row_one i j (hlt rfl)]
        exact Submodule.subset_span ⟨{i, j}, by simp [Finset.card_pair hij], rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨S, ⟨h1, h2⟩, rfl⟩
      have hcard : #S = 1 ∨ #S = 2 := by omega
      rcases hcard with hS1 | hS2
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hS1
        obtain ⟨j, hij⟩ : ∃ j : Fin 4, i ≠ j := by
          fin_cases i
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
        have hpair : puncturedMonomial {i, j} ∈
            Submodule.span F2 (Set.range tetra15.checkMatrixZ.row) := by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · rw [← hface_row_one i j hlt]
            exact Submodule.subset_span ⟨_, rfl⟩
          · rw [Finset.pair_comm, ← hface_row_one j i hgt]
            exact Submodule.subset_span ⟨_, rfl⟩
        have hsum : puncturedMonomial {i} + puncturedMonomial {i, j} ∈
            Submodule.span F2 (Set.range tetra15.checkMatrixZ.row) := by
          rw [← hface_row_zero i j hij]
          exact Submodule.subset_span ⟨_, rfl⟩
        have heq : puncturedMonomial {i} =
            (puncturedMonomial {i} + puncturedMonomial {i, j}) + puncturedMonomial {i, j} := by
          rw [add_assoc, F2.vec_add_self, add_zero]
        rw [heq]
        exact Submodule.add_mem _ hsum hpair
      · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hS2
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [← hface_row_one i j hlt]
          exact Submodule.subset_span ⟨_, rfl⟩
        · rw [Finset.pair_comm, ← hface_row_one j i hgt]
          exact Submodule.subset_span ⟨_, rfl⟩

theorem tetra15_numLogical : tetra15.toStabCode.numLogical = 1 := by
  rw [ColorComplex3D.toStabCode, tetra15_toCSSCode_eq_QRM15, QRM15.numLogical_eq]

theorem tetra15_xDistance : tetra15.toCSSCode.xDistance = 7 := by
  rw [tetra15_toCSSCode_eq_QRM15, QRM15.xDistance_eq]

theorem tetra15_zDistance : tetra15.toCSSCode.zDistance = 3 := by
  rw [tetra15_toCSSCode_eq_QRM15, QRM15.zDistance_eq]

theorem tetra15_distance : tetra15.toStabCode.distance = 3 := by
  rw [ColorComplex3D.toStabCode, tetra15_toCSSCode_eq_QRM15, QRM15.distance_eq]

/-- Transversal `T = R_{π/8}^{⊗ 15}` preserves the code space of `tetra15` (derived directly from
the general `ColorComplex3D` theorem). -/
theorem tetra15_map_codeSpace_transversalT :
    tetra15.toStabCode.codeSpace.map (Clifford.transversalT Tetra15Vert).mulVecLin =
      tetra15.toStabCode.codeSpace :=
  tetra15.map_codeSpace_transversalT_of_numLogical_eq_one
    (fun f => by rw [tetra15_card_face f]; exact ⟨2, rfl⟩)
    (by rw [tetra15_card_qubits])
    tetra15_numLogical

/-- Three copies of `tetra15` satisfy the trilinear-form criterion for transversal `CCZ` (derived
directly from the general `ColorComplex3D` theorem). -/
theorem tetra15_satisfiesTrilinear :
    CSSCode.SatisfiesTrilinear tetra15.toCSSCode tetra15.toCSSCode tetra15.toCSSCode :=
  tetra15.satisfiesTrilinear_of_numLogical_eq_one
    (fun f => by rw [tetra15_card_face f]; exact ⟨2, rfl⟩)
    (by rw [tetra15_card_qubits]; exact ⟨7, rfl⟩)
    tetra15_numLogical

/-- 3-block transversal `CCZ` preserves the three-block code space of `tetra15`. -/
theorem tetra15_map_codeSpace_transversalCCZ :
    (CSSCode.threeBlock tetra15.toCSSCode tetra15.toCSSCode
        tetra15.toCSSCode).toStabCode.codeSpace.map
        (Clifford.transversalCCZ Tetra15Vert).mulVecLin =
      (CSSCode.threeBlock tetra15.toCSSCode tetra15.toCSSCode
        tetra15.toCSSCode).toStabCode.codeSpace :=
  tetra15_satisfiesTrilinear.map_codeSpace_transversalCCZ

/-- On the 8 logical basis states `|a, b, c⟩` of three `tetra15` blocks, transversal `CCZ` acts
with exact eigenvalue `(-1)^(a b c)`. -/
theorem tetra15_transversalCCZ_logical (a b c : F2) :
    Clifford.transversalCCZ Tetra15Vert *ᵥ
        (CSSCode.threeBlock tetra15.toCSSCode tetra15.toCSSCode tetra15.toCSSCode).cosetState
          (pack3 (a • (1 : Tetra15Vert → F2)) (b • 1) (c • 1)) =
      (-1 : ℂ) ^ (a.val * b.val * c.val) •
        (CSSCode.threeBlock tetra15.toCSSCode tetra15.toCSSCode tetra15.toCSSCode).cosetState
          (pack3 (a • (1 : Tetra15Vert → F2)) (b • 1) (c • 1)) := by
  rw [tetra15_toCSSCode_eq_QRM15]
  exact QRM15.transversalCCZ_logical a b c

/-! #### The `[[8, 3, 2]]` 3D cube color code (`cube8 = quantumReedMuller_0_1_3`) -/

/-- The `[[8, 3, 2]]` 3D cube color code (`cube8`): 8 vertices `Fin 3 → ZMod 2`, 1 weight-8
3-cube cell, and 6 weight-4 2-faces (`x_k = b`), coinciding with `quantumReedMuller_0_1_3` and
supporting intra-block transversal logical `CCZ` via alternating `T / T†` (Bluvstein et al.,
Nature 2023/2025).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_8_3_2> -/
def cube8 : ColorComplex3D (Fin 3 → ZMod 2) (Fin 1) (Fin 3 × F2) where
  cell _ := Finset.univ
  face f := Finset.univ.filter fun v : Fin 3 → ZMod 2 => v f.1 = f.2
  cellColor _ := 0
  eight_dvd_cell := by decide
  four_dvd_cell_inter := by decide
  two_dvd_cell_triple := by decide
  even_cell_face_inter := by decide

/-- `cube8` has `8` physical qubits. -/
theorem cube8_card_qubits : Fintype.card (Fin 3 → ZMod 2) = 8 :=
  card_quantumReedMuller_0_1_3

/-- The single 3-cell of `cube8` has exact weight `8`. -/
theorem cube8_card_cell (c : Fin 1) : (cube8.cell c).card = 8 := by
  revert c; decide

/-- Every 2-face of `cube8` has exact weight `4`. -/
theorem cube8_card_face (f : Fin 3 × F2) : (cube8.face f).card = 4 := by
  revert f; decide

/-- The `[[8, 3, 2]]` 3D cube color code `cube8.toCSSCode` coincides identically with
`quantumReedMuller_0_1_3`. -/
theorem cube8_toCSSCode_eq_quantumReedMuller : cube8.toCSSCode = quantumReedMuller_0_1_3 := by
  have hcell : cube8.checkMatrixX.row 0 = (1 : (Fin 3 → ZMod 2) → F2) := by
    funext v
    change (if v ∈ cube8.cell 0 then (1 : F2) else 0) = 1
    simp [cube8]
  have hface1 : ∀ k : Fin 3, cube8.checkMatrixZ.row (k, 1) = reedMullerMonomial {k} := by
    intro k
    funext v
    simp only [ColorComplex3D.checkMatrixZ_row, colorIndicator_apply, cube8, Finset.mem_filter,
      Finset.mem_univ, true_and, reedMullerMonomial_apply, Finset.prod_singleton]
    rcases F2.eq_zero_or_eq_one (v k) with h | h <;> simp [h]
  have hface0 : ∀ k : Fin 3,
      cube8.checkMatrixZ.row (k, 0) = (1 : (Fin 3 → ZMod 2) → F2) + reedMullerMonomial {k} := by
    intro k
    funext v
    simp only [ColorComplex3D.checkMatrixZ_row, colorIndicator_apply, cube8, Finset.mem_filter,
      Finset.mem_univ, true_and, Pi.add_apply, Pi.one_apply, reedMullerMonomial_apply,
      Finset.prod_singleton]
    rcases F2.eq_zero_or_eq_one (v k) with h | h <;> simp [h, CharTwo.add_self_eq_zero]
  apply CSSCode.ext
  · rw [ColorComplex3D.toCSSCode_C_X, LinearCode.ofGenerator, quantumReedMuller_C_X, reedMuller]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      exact ⟨∅, by simp, by rw [reedMullerMonomial_empty]; exact hcell.symm⟩
    · rintro ⟨S, hS, rfl⟩
      have hS0 : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
      subst hS0
      exact ⟨0, by rw [hcell, reedMullerMonomial_empty]⟩
  · rw [ColorComplex3D.toCSSCode_C_Z, LinearCode.ofGenerator, quantumReedMuller_C_Z, reedMuller]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨⟨k, b⟩, rfl⟩
      rcases F2.eq_zero_or_eq_one b with rfl | rfl
      · rw [hface0 k]
        exact Submodule.add_mem _
          (by rw [← reedMullerMonomial_empty]; exact Submodule.subset_span ⟨∅, by simp, rfl⟩)
          (Submodule.subset_span ⟨{k}, by simp, rfl⟩)
      · rw [hface1 k]
        exact Submodule.subset_span ⟨{k}, by simp, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨S, hS, rfl⟩
      simp only [Set.mem_ofPred_eq] at hS
      by_cases h0 : #S = 0
      · rw [Finset.card_eq_zero.1 h0, reedMullerMonomial_empty]
        have h1 : (1 : (Fin 3 → ZMod 2) → F2) =
            cube8.checkMatrixZ.row (0, 0) + cube8.checkMatrixZ.row (0, 1) := by
          rw [hface0 0, hface1 0, add_assoc, F2.vec_add_self, add_zero]
        rw [h1]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨(0, 0), rfl⟩)
          (Submodule.subset_span ⟨(0, 1), rfl⟩)
      · obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 (by omega : #S = 1)
        rw [← hface1 k]
        exact Submodule.subset_span ⟨(k, 1), rfl⟩

theorem cube8_numLogical : cube8.toStabCode.numLogical = 3 := by
  rw [ColorComplex3D.toStabCode, cube8_toCSSCode_eq_quantumReedMuller,
    numLogical_quantumReedMuller_0_1_3]

theorem cube8_xDistance : cube8.toCSSCode.xDistance = 4 := by
  rw [cube8_toCSSCode_eq_quantumReedMuller, xDistance_quantumReedMuller_0_1_3]

theorem cube8_zDistance : cube8.toCSSCode.zDistance = 2 := by
  rw [cube8_toCSSCode_eq_quantumReedMuller, zDistance_quantumReedMuller_0_1_3]

theorem cube8_distance : cube8.toStabCode.distance = 2 := by
  rw [ColorComplex3D.toStabCode, cube8_toCSSCode_eq_quantumReedMuller,
    distance_quantumReedMuller_0_1_3]

/-- Intra-block transversal alternating `T / T†` (`Cube832.transversalAltT`) preserves the code
space of the `[[8, 3, 2]]` 3D cube color code `cube8`. -/
theorem cube8_map_codeSpace_transversalAltT :
    cube8.toStabCode.codeSpace.map Cube832.transversalAltT.mulVecLin =
      cube8.toStabCode.codeSpace := by
  rw [ColorComplex3D.toStabCode, cube8_toCSSCode_eq_quantumReedMuller]
  exact Cube832.map_codeSpace_transversalAltT

/-- Intra-block transversal alternating `T / T†` acts on the 8 logical basis states of `cube8` as
exact logical `CCZ` with eigenvalue `(-1)^(a₀ a₁ a₂)` and zero global phase. -/
theorem cube8_transversalAltT_logicalBasis (a : Fin 3 → F2) :
    Cube832.transversalAltT *ᵥ cube8.toCSSCode.cosetState (Cube832.linWord a) =
      (-1 : ℂ) ^ ((a 0).val * (a 1).val * (a 2).val) •
        cube8.toCSSCode.cosetState (Cube832.linWord a) := by
  rw [cube8_toCSSCode_eq_quantumReedMuller]
  exact Cube832.transversalAltT_mulVec_logicalBasis a

end ColorCode3D

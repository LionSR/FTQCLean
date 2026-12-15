/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.EncGateState
import FTQCLean.Clifford.HierarchyLevels
import FTQCLean.FT.HGPSingleShotTeleportCSS

/-!
# Encoded gate-teleportation ancillas of a CSS code

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–449) teleports a logical gate `U` built
from Hadamard and phase gates through the ancilla `(1 ⊗ Ū) |Φ̄⟩` on two code blocks, with `|Φ̄⟩`
the encoded Bell pairs. This file prepares that ancilla for a CSS code `C` on qubits `Q`, on the
pair register `Q ⊕ Q`.

The preparation `cssPairState C gs` is the two-network circuit `encGateState` of
`FTQCLean/FT/Tower/EncGateState.lean`: `|+⟩` on the pivots of `C_Z^⊥` on both blocks, the
logical gates `bellGates` preparing the logical Bell pairs, the logical gates `gs` moved to the
second block, the network of `cssPrepBasis C`, which prepares the logical `X` operators and the
pivots of `C_X`, and then the network of `cssStabBasis C`, which spreads the latter over `C_X`.

* `NetSplit.netIso_apply`: when two pivot bases split the pivots (`NetSplit`), the encoding
  isometry of the two networks is the CSS encoding `|a⟩ ↦ ∑_{s ∈ W} |X̄^a + s⟩`, normalized.
* `card_cssLogPiv`: the logical pivots `cssLogPiv C` are as many as the logical qubits of `C`.
* `gateRho_bellGates`, `gateRho_bellGates_append`: the logical state is `U |Φ⟩⟨Φ| U†`.
* `cssPairState_prepares`, `cssPairRho_eq`: the circuit prepares the encoding of that state.
* `cssPairState_isTowerPrep`: the circuit is a tower preparation.
* `cssPairRho_nil`, `cssPairRho_nil_hgp`: without logical gates the state is the CSS state of the
  encoded Bell pairs, for `hgp H H` the ancilla code of the identity gate.
* `netRho_pair_mem_stateStab_x`, `netRho_pair_mem_stateStab_z`: the `X` and `Z` stabilizers of
  the code on either block fix the encoding by the two networks of the pair of any logical
  matrix, such as the state `cssPairRho`.
* `netRho_pair_ppCoef_ne_zero`: the encoding by the two networks of the pair of any logical
  matrix, such as the state `cssPairRho`, has phase-point coefficients vanishing unless both
  halves of `x` lie in `C_Z^⊥` and both halves of `z` in `C_X^⊥`.
-/

open Matrix Finset FTQCLean.Semantics CircuitMemory

namespace FTQCLean.Tower

open CSSBell EncGate

/-! ### CSS states from their entries -/

open scoped Classical in
/-- **A matrix of trace `1`, constant on the pairs of words of a code and `0` elsewhere, is the
CSS state of the code.** -/
theorem cssRho_eq_of_apply {Q : Type} [Fintype Q] [DecidableEq Q] {M : Matrix (Q → F2) (Q → F2) ℂ}
    {B : LinearCode F2 Q} (c : ℂ) (hM : ∀ u v, M u v = if u ∈ B ∧ v ∈ B then c else 0)
    (htr : trace M = 1) : M = CSSInput.cssRho B := by
  have hc : (Nat.card B : ℂ) * c = 1 := by
    rw [← htr, CSSInput.natCard_code_eq_sum, Finset.sum_mul]
    unfold trace
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [diag_apply, hM, and_self]
    split_ifs <;> simp
  have hc' : c = (Nat.card B : ℂ)⁻¹ := eq_inv_of_mul_eq_one_right hc
  ext u v
  rw [hM, CSSInput.cssRho_apply, hc']

/-! ### Two networks splitting the pivots -/

section Split

variable {R : Type} [Fintype R] [DecidableEq R] {V W : LinearCode F2 R}

/-- **Pivot bases splitting the logical and the stabilizer pivots**: the pivots of `D` are the
logical pivots `I` and the pivots of `D₀`, disjoint, and the basis vector of `D` at a pivot of
`D₀` is `δ_q`. The words of `V` are then the sums `X̄^a + t` of a logical `X` operator
`X̄^a = ∑_{p ∈ I} a_p g_p` and a word `t` supported on the pivots of `D₀`, which the network of
`D₀` sends to `X̄^a + s` with `s ∈ W` (`NetSplit.encX_mem_iff`). -/
structure NetSplit (D : PivotBasis V) (D₀ : PivotBasis W) (I : Finset R) : Prop where
  sub : I ⊆ D.piv
  piv0 : D₀.piv ⊆ D.piv
  vec0 : ∀ q ∈ D₀.piv, D.vec q = Pi.single q 1
  disj : ∀ p ∈ I, p ∉ D₀.piv
  cover : ∀ p ∈ D.piv, p ∉ I → p ∈ D₀.piv

/-- **The logical `X` operator** `X̄^a = ∑_{p ∈ I} a_p g_p` of a vector `a` on the logical
pivots. -/
def logX (D : PivotBasis V) (I : Finset R) (a : I → F2) : R → F2 :=
  ∑ p : I, a p • D.vec p

theorem logX_mem (D : PivotBasis V) {I : Finset R} (hI : I ⊆ D.piv) (a : I → F2) :
    logX D I a ∈ V :=
  V.sum_mem fun p _ => V.smul_mem _ (D.vec_mem p (hI p.property))

/-- On the pivots, `X̄^a` is `a` on `I` and `0` elsewhere. -/
theorem logX_apply_of_mem (D : PivotBasis V) {I : Finset R} (hI : I ⊆ D.piv) (a : I → F2)
    {q : R} (hq : q ∈ D.piv) : logX D I a q = CSSInput.extIn I a q := by
  simp only [logX, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, CSSInput.extIn]
  rw [sum_congr rfl fun p _ => by rw [D.vec_piv p (hI p.property) q hq]]
  split_ifs with h
  · rw [sum_eq_single ⟨q, h⟩ (fun p _ hp => by
      rw [ite_eq_right_iff.2 fun e => absurd (Subtype.ext e).symm hp, mul_zero])
      (by simp)]
    simp
  · exact sum_eq_zero fun p _ => by
      rw [ite_eq_right_iff.2 fun e : q = (p : R) => absurd (e ▸ p.property) h, mul_zero]

theorem logX_restrict (D : PivotBasis V) {I : Finset R} (hI : I ⊆ D.piv) (a : I → F2) :
    (fun p : I => logX D I a p) = a := by
  funext p
  rw [logX_apply_of_mem D hI a (hI p.property)]
  simp [CSSInput.extIn, p.property]

/-- The network of a pivot basis fixes the words vanishing on its pivots. -/
theorem encX_eq_self (D₀ : PivotBasis W) {x : R → F2} (hx : ∀ q ∈ D₀.piv, x q = 0) :
    D₀.encX x = x := by
  funext j
  simp only [PivotBasis.encX]
  rw [sum_eq_zero fun p _ => ?_, add_zero]
  split_ifs with h
  · exact hx p h.1
  · rfl

namespace NetSplit

variable {D : PivotBasis V} {D₀ : PivotBasis W} {I : Finset R} (h : NetSplit D D₀ I)
include h

theorem logX_apply_piv0 (a : I → F2) {q : R} (hq : q ∈ D₀.piv) : logX D I a q = 0 := by
  rw [logX_apply_of_mem D h.sub a (h.piv0 hq)]
  simp only [CSSInput.extIn, dite_eq_right_iff]
  exact fun hI => absurd hq (h.disj q hI)

theorem encX_logX (a : I → F2) : D₀.encX (logX D I a) = logX D I a :=
  encX_eq_self D₀ fun _ hq => h.logX_apply_piv0 a hq

/-- The network of `D₀` sends a word `s ∈ W` to its restriction to the pivots of `D₀`, the
combination of the basis vectors `δ_q` of `D`. -/
theorem encX_eq_sum {s : R → F2} (hs : s ∈ W) :
    D₀.encX s = ∑ q ∈ D₀.piv, s q • D.vec q := by
  rw [D₀.encX_of_mem hs]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_congr rfl fun q hq => by rw [h.vec0 q hq]]
  simp [Pi.single_apply]

theorem encX_mem_of_mem {s : R → F2} (hs : s ∈ W) : D₀.encX s ∈ V := by
  rw [h.encX_eq_sum hs]
  exact V.sum_mem fun q hq => V.smul_mem _ (D.vec_mem q (h.piv0 hq))

theorem encX_apply_of_mem {s : R → F2} (hs : s ∈ W) {p : R} (hp : p ∈ I) : D₀.encX s p = 0 := by
  rw [D₀.encX_of_mem hs]
  simp [h.disj p hp]

/-- **The words prepared by the two networks** (Gottesman, `arXiv:1310.2984v3`, Section 6,
lines 441–449): the network of `D₀` sends `u` to a word of `V` equal to `a` on the logical pivots
exactly when `u + X̄^a ∈ W`, that is when `u` lies in the coset `X̄^a + W`. -/
theorem encX_mem_iff (u : R → F2) (a : I → F2) :
    (D₀.encX u ∈ V ∧ (fun p : I => D₀.encX u p) = a) ↔ u + logX D I a ∈ W := by
  constructor
  · rintro ⟨hy, ha⟩
    set y := D₀.encX u
    set t := ∑ p ∈ D.piv \ I, y p • D.vec p
    have hya : y = logX D I a + t := by
      conv_lhs => rw [D.eq_sum y hy]
      rw [← sum_sdiff h.sub, add_comm, logX, ← sum_coe_sort I]
      congr 1
      exact sum_congr rfl fun p _ => by rw [← congrFun ha p]
    have ht : ∀ j ∉ D₀.piv, t j = 0 := by
      intro j hj
      simp only [t, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine sum_eq_zero fun p hp => ?_
      obtain ⟨hpD, hpI⟩ := mem_sdiff.1 hp
      have hp0 := h.cover p hpD hpI
      rw [h.vec0 p hp0, Pi.single_apply, ite_eq_right_iff.2 fun e : j = p => absurd (e ▸ hp0) hj,
        mul_zero]
    have hu : u = D₀.encX y := (CSSStateVec.encX_encX D₀ u).symm
    have e : u + logX D I a = D₀.encX t := by
      rw [hu, hya, SingleShotBlocks.BlockCSS.encX_add, h.encX_logX, add_comm (logX D I a),
        add_assoc, F2.vec_add_self, add_zero]
    rw [e]
    exact D₀.encX_mem ht
  · intro hs
    have hu : u = (u + logX D I a) + logX D I a := by
      rw [add_assoc, F2.vec_add_self, add_zero]
    rw [hu, SingleShotBlocks.BlockCSS.encX_add, h.encX_logX]
    refine ⟨V.add_mem (h.encX_mem_of_mem hs) (logX_mem D h.sub a), funext fun p => ?_⟩
    rw [Pi.add_apply, h.encX_apply_of_mem hs p.property, zero_add,
      ← congrFun (logX_restrict D h.sub a) p]

open scoped Classical in
/-- **The encoding isometry of the two networks is the CSS encoding** (Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 441–449): `netIso D₀ V I` sends `|a⟩` to the normalized
superposition `∑_{s ∈ W} |X̄^a + s⟩`. -/
theorem netIso_apply (u : R → F2) (a : I → F2) :
    netIso D₀ V I u a = if u + logX D I a ∈ W then
      ((Real.sqrt ((2 : ℝ) ^ #I / Nat.card V) : ℝ) : ℂ) else 0 := by
  rw [netIso, of_apply, CSSInput.encIso_apply]
  exact if_congr (h.encX_mem_iff u a) rfl rfl

end NetSplit

/-- **The encoding of a CSS state on the logical pivots is a CSS state**: if `B` is the set of
words `u` whose image `D₀.encX u` lies in `V` with logical coordinates in `K`, then
`netRho D₀ V I (cssRho K) = cssRho B`. -/
theorem netRho_cssRho (D₀ : PivotBasis W) {D : PivotBasis V} {I : Finset R} (hI : I ⊆ D.piv)
    (K : LinearCode F2 I) {B : LinearCode F2 R}
    (hB : ∀ u, u ∈ B ↔ D₀.encX u ∈ V ∧ (fun p : I => D₀.encX u p) ∈ K) :
    netRho D₀ V I (CSSInput.cssRho K) = CSSInput.cssRho B := by
  refine cssRho_eq_of_apply ((2 : ℂ) ^ #I / Nat.card V * (Nat.card K : ℂ)⁻¹)
    (fun u v => ?_) ?_
  · classical
    rw [netRho_apply, CSSInput.encRho_apply, CSSInput.cssRho_apply, hB, hB]
    by_cases hu : D₀.encX u ∈ V <;> by_cases hv : D₀.encX v ∈ V <;> simp [hu, hv]
  · rw [trace_netRho D₀ V I hI, EncGateState.trace_cssRho]


namespace NetSplit

open CSSTower

variable {D : PivotBasis V} {D₀ : PivotBasis W} {I : Finset R} (h : NetSplit D D₀ I)
include h

/-- **The words of `W` stabilize the encoded state from the left**: the entries of
`netRho D₀ V I σ` depend on the row only through its coset of `W`. -/
theorem netRho_add_left (σ : Matrix (I → F2) (I → F2) ℂ) {s : R → F2} (hs : s ∈ W)
    (u v : R → F2) : netRho D₀ V I σ (u + s) v = netRho D₀ V I σ u v := by
  classical
  have hm : D₀.encX u + D₀.encX s ∈ V ↔ D₀.encX u ∈ V :=
    ⟨fun h' => by simpa [add_assoc, F2.vec_add_self] using V.add_mem h' (h.encX_mem_of_mem hs),
      fun h' => V.add_mem h' (h.encX_mem_of_mem hs)⟩
  have hr : (fun p : I => (D₀.encX u + D₀.encX s) p) = fun p : I => D₀.encX u p :=
    funext fun p => by rw [Pi.add_apply, h.encX_apply_of_mem hs p.property, add_zero]
  rw [netRho_apply, netRho_apply, SingleShotBlocks.BlockCSS.encX_add, CSSInput.encRho_apply,
    CSSInput.encRho_apply]
  simp only [hm, hr]

/-- **The words of `W` stabilize the encoded state from the right.** -/
theorem netRho_add_right (σ : Matrix (I → F2) (I → F2) ℂ) {s : R → F2} (hs : s ∈ W)
    (u v : R → F2) : netRho D₀ V I σ u (v + s) = netRho D₀ V I σ u v := by
  classical
  have hm : D₀.encX v + D₀.encX s ∈ V ↔ D₀.encX v ∈ V :=
    ⟨fun h' => by simpa [add_assoc, F2.vec_add_self] using V.add_mem h' (h.encX_mem_of_mem hs),
      fun h' => V.add_mem h' (h.encX_mem_of_mem hs)⟩
  have hr : (fun p : I => (D₀.encX v + D₀.encX s) p) = fun p : I => D₀.encX v p :=
    funext fun p => by rw [Pi.add_apply, h.encX_apply_of_mem hs p.property, add_zero]
  rw [netRho_apply, netRho_apply, SingleShotBlocks.BlockCSS.encX_add, CSSInput.encRho_apply,
    CSSInput.encRho_apply]
  simp only [hm, hr]

/-- **The `X` stabilizers fix the encoded state** (Gottesman, `arXiv:1310.2984v3`, Section 6,
lines 441–449): `X^s ρ X^s = ρ` for `s ∈ W` and every logical matrix `σ`. -/
theorem pmat_conj_netRho (σ : Matrix (I → F2) (I → F2) ℂ) {s : R → F2} (hs : s ∈ W) :
    pmat s 0 * netRho D₀ V I σ * (pmat s 0)ᴴ = netRho D₀ V I σ := by
  ext u v
  rw [mul_pmat_conjTranspose_apply, pmat_mul_apply, h.netRho_add_left σ hs,
    h.netRho_add_right σ hs]
  simp

/-- **The phase-point coefficients of the encoded state** (Gottesman, `arXiv:1310.2984v3`,
Section 6, lines 441–449): a point `(x, z)` with a nonzero coefficient has `D₀.encX x ∈ V`, and
`z` commutes with the `X` stabilizers, `z ∈ W^⊥`. -/
theorem ppCoef_ne_zero (σ : Matrix (I → F2) (I → F2) ℂ) {x z : R → Bool}
    (hc : CSSInput.ppCoef (netRho D₀ V I σ) x z ≠ 0) :
    D₀.encX (toF x) ∈ V ∧ toF z ∈ W.dual := by
  classical
  constructor
  · by_contra hx
    apply hc
    unfold CSSInput.ppCoef
    rw [sum_eq_zero fun u _ => ?_, mul_zero]
    simp [netRho_apply, CSSInput.encRho_apply, hx]
  · refine LinearCode.mem_dual.2 fun s hs => ?_
    by_contra hzs
    have h1 : s ⬝ᵥ toF z = 1 := (F2.eq_zero_or_eq_one _).resolve_left hzs
    apply hc
    set S := ∑ u, netRho D₀ V I σ u (toF x) * sg (toF z ⬝ᵥ (u + toF x)) with hS
    have e : S = -S := by
      conv_lhs => rw [hS, ← Equiv.sum_comp (Equiv.addRight s)]
      rw [hS, ← Finset.sum_neg_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [Equiv.coe_addRight, h.netRho_add_left σ hs,
        show u + s + toF x = (u + toF x) + s by abel, dotProduct_add, sg_add,
        dotProduct_comm (toF z) s, h1, sg_one]
      ring
    have hS0 : S = 0 := by linear_combination e / 2
    unfold CSSInput.ppCoef
    rw [← hS, hS0, mul_zero]

end NetSplit

open CSSTower in
/-- **The `Z` operators orthogonal to the prepared words fix the encoded state**: if `z ⬝ u = 0`
for every `u` with `D₀.encX u ∈ V`, then `Z^z ρ Z^z = ρ`. -/
theorem pmat_zero_conj_netRho (D₀ : PivotBasis W) (V : LinearCode F2 R) (I : Finset R)
    (σ : Matrix (I → F2) (I → F2) ℂ) {z : R → F2} (hz : ∀ u, D₀.encX u ∈ V → z ⬝ᵥ u = 0) :
    pmat 0 z * netRho D₀ V I σ * (pmat 0 z)ᴴ = netRho D₀ V I σ := by
  classical
  ext u v
  rw [mul_pmat_conjTranspose_apply, pmat_mul_apply]
  simp only [add_zero]
  by_cases huv : D₀.encX u ∈ V ∧ D₀.encX v ∈ V
  · rw [hz u huv.1, hz v huv.2, sg_zero]
    ring
  · have e : netRho D₀ V I σ u v = 0 := by
      simp [netRho_apply, CSSInput.encRho_apply, huv]
    rw [e]
    ring

end Split

/-! ### Pivot bases with prescribed pivots -/

namespace PivotBasis

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The pivot basis of the span of vectors** that are `δ_p` on a set `P` of pivots. -/
def ofVecs (P : Finset Q) (vec : Q → Q → F2)
    (hpiv : ∀ p ∈ P, ∀ p' ∈ P, vec p p' = if p' = p then 1 else 0) :
    PivotBasis (Submodule.span F2 (vec '' P)) where
  piv := P
  vec := vec
  vec_mem p hp := Submodule.subset_span ⟨p, hp, rfl⟩
  vec_piv := hpiv
  eq_sum v hv := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      rw [sum_eq_single p (fun p' hp' hne => by simp [hpiv p hp p' hp', hne])
        (fun h => absurd hp h)]
      simp [hpiv p hp p hp]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, add_smul, sum_add_distrib]
      rw [← hx, ← hy]
    | smul a x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
      rw [← Finset.smul_sum, ← hx]

/-- **The pivot basis of a code on two blocks**, the code of the pairs of words of `V`: the
pivots of `D` on each block. -/
def pair {V : LinearCode F2 Q} (D : PivotBasis V) :
    PivotBasis (V.comap fstBlock ⊓ V.comap sndBlock) where
  piv := D.piv.disjSum D.piv
  vec := Sum.elim (fun p => Sum.elim (D.vec p) 0) (fun p => Sum.elim 0 (D.vec p))
  vec_mem := by
    rintro (p | p) hp <;> simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hp <;>
      refine ⟨?_, ?_⟩ <;>
      simp only [Sum.elim_inl, Sum.elim_inr] <;>
      first
      | exact D.vec_mem p hp
      | exact V.zero_mem
  vec_piv := by
    rintro (p | p) hp (p' | p') hp' <;>
      simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hp hp' <;>
      simp [D.vec_piv p hp p' hp']
  eq_sum v hv := by
    have h1 := D.eq_sum _ (Submodule.mem_inf.1 hv).1
    have h2 := D.eq_sum _ (Submodule.mem_inf.1 hv).2
    funext j
    rw [Finset.sum_apply, sum_disjSum]
    rcases j with j | j
    · have := congrFun h1 j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fstBlock_apply] at this
      simp [this]
    · have := congrFun h2 j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sndBlock_apply] at this
      simp [this]

/-- **The network of a pivot basis on two blocks acts block by block.** -/
theorem pair_encX {V : LinearCode F2 Q} (D : PivotBasis V) (u : Q ⊕ Q → F2) :
    D.pair.encX u = Sum.elim (D.encX (fstBlock u)) (D.encX (sndBlock u)) := by
  funext j
  rcases j with j | j <;>
    simp [PivotBasis.encX, pair, Fintype.sum_sum_type]

/-- **A pivot basis with pivots in a set `T`** exists if no nonzero word of the code vanishes on
`T`: take a largest subset `P ⊆ T` on which the code restricts onto all functions; a word of the
code vanishing on `P` is zero, since otherwise `P` could be enlarged by a coordinate of `T` where
it does not vanish. -/
theorem exists_piv_subset (V : LinearCode F2 Q) (T : Finset Q)
    (hT : ∀ v ∈ V, (∀ q ∈ T, v q = 0) → v = 0) : ∃ D : PivotBasis V, D.piv ⊆ T := by
  classical
  set S := T.powerset.filter fun P => ∀ t : Q → F2, ∃ w ∈ V, ∀ p ∈ P, w p = t p with hS
  have hempty : ∅ ∈ S := by
    simp only [hS, mem_filter, empty_mem_powerset, notMem_empty, IsEmpty.forall_iff,
      implies_true, and_true, true_and]
    exact fun _ => ⟨0, V.zero_mem⟩
  obtain ⟨P, hPS, hmax⟩ := S.exists_max_image Finset.card ⟨∅, hempty⟩
  have hPT : P ⊆ T := mem_powerset.1 (mem_filter.1 hPS).1
  have hsurj : ∀ t : Q → F2, ∃ w ∈ V, ∀ p ∈ P, w p = t p := (mem_filter.1 hPS).2
  have hinj : ∀ v ∈ V, (∀ p ∈ P, v p = 0) → v = 0 := by
    intro v hv hvP
    by_contra hne
    obtain ⟨q, hqT, hq⟩ : ∃ q ∈ T, v q ≠ 0 := by
      by_contra! h
      exact hne (hT v hv h)
    have hqP : q ∉ P := fun h => hq (hvP q h)
    have hq1 : v q = 1 := (F2.eq_zero_or_eq_one _).resolve_left hq
    have hins : insert q P ∈ S := by
      refine mem_filter.2 ⟨mem_powerset.2 (insert_subset hqT hPT), fun t => ?_⟩
      obtain ⟨w, hw, hwP⟩ := hsurj t
      refine ⟨w + (t q - w q) • v, V.add_mem hw (V.smul_mem _ hv), fun p hp => ?_⟩
      rcases mem_insert.1 hp with rfl | hp
      · simp [hq1]
      · simp [hvP p hp, hwP p hp]
    have := hmax _ hins
    rw [card_insert_of_notMem hqP] at this
    omega
  choose g hgV hgP using hsurj
  refine ⟨⟨P, fun p => g (Pi.single p 1), fun p _ => hgV _, fun p _ p' hp' => ?_,
    fun v hv => ?_⟩, hPT⟩
  · rw [hgP _ p' hp', Pi.single_apply]
  · have hmem : v - ∑ p ∈ P, v p • g (Pi.single p 1) ∈ V :=
      V.sub_mem hv (V.sum_mem fun p _ => V.smul_mem _ (hgV _))
    have h0 := hinj _ hmem fun p' hp' => by
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_congr rfl fun p _ => by rw [hgP _ p' hp', Pi.single_apply]]
      simp [hp']
    exact sub_eq_zero.1 h0

end PivotBasis

/-! ### Logical Bell pairs -/

section Bell

/-- **Clifford circuits compose in order**: the matrix of `C ++ C'` runs `C` first. -/
theorem circMatrix_append {ι : Type} [Fintype ι] [DecidableEq ι] (C C' : CliffordCircuit ι) :
    CliffordCircuit.toMatrix (C ++ C') =
      CliffordCircuit.toMatrix C' * CliffordCircuit.toMatrix C := by
  induction C with
  | nil => simp [CliffordCircuit.toMatrix]
  | cons g C ih =>
    rw [List.cons_append, CliffordCircuit.toMatrix, CliffordCircuit.toMatrix, ih, Matrix.mul_assoc]

/-- **A Hadamard gate removes a free coordinate** of a flat vector, scaling it by `√2`. -/
theorem hadamard_mulVec_flatVec_of_mem {R : Type} [Fintype R] [DecidableEq R] {S : Finset R}
    {a : R} (ha : a ∈ S) (κ : ℂ) :
    Clifford.hadamard a *ᵥ CSSStateVec.flatVec S κ =
      CSSStateVec.flatVec (S.erase a) ((Real.sqrt 2 : ℝ) * κ) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have e := CSSStateVec.hadamard_mulVec_flatVec (Finset.notMem_erase a S)
    ((Real.sqrt 2 : ℝ) * κ)
  rw [Finset.insert_erase ha, inv_mul_cancel_left₀ h2] at e
  rw [← e, Matrix.mulVec_mulVec, Clifford.hadamard_mul_self, Matrix.one_mulVec]

variable {Q : Type}

/-- **The logical register of a pair of blocks**: a set `L` of logical qubits on each block. -/
abbrev pairReg (L : Finset Q) : Finset (Q ⊕ Q) := L.disjSum L

/-- The logical qubit `p` of the first block. -/
def logFst {L : Finset Q} (p : L) : pairReg L := ⟨Sum.inl p, Finset.inl_mem_disjSum.2 p.property⟩

/-- The logical qubit `p` of the second block. -/
def logSnd {L : Finset Q} (p : L) : pairReg L := ⟨Sum.inr p, Finset.inr_mem_disjSum.2 p.property⟩

theorem logSnd_injective (L : Finset Q) : Function.Injective (logSnd (L := L)) :=
  fun _ _ h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))

theorem logFst_ne_logSnd {L : Finset Q} (p p' : L) : logFst p ≠ logSnd p' := fun h =>
  Sum.inl_ne_inr (congrArg Subtype.val h)

variable [DecidableEq Q]

/-- **The code of the logical Bell pairs**: the words that agree on the two blocks. -/
def bellLogCode (L : Finset Q) : LinearCode F2 (pairReg L) where
  carrier := {a | ∀ p, a (logFst p) = a (logSnd p)}
  add_mem' ha hb p := by simp [ha p, hb p]
  zero_mem' _ := rfl
  smul_mem' c a ha p := by simp [ha p]

/-- **The logical gates preparing Bell pairs from `|+…+⟩`**: a Hadamard gate on every logical
qubit of the second block, then a CNOT from each logical qubit of the first block to its partner
on the second. -/
noncomputable def bellGates (L : Finset Q) : List (EncGate (pairReg L)) :=
  (univ : Finset L).toList.map (fun p => EncGate.H (logSnd p)) ++
    (univ : Finset L).toList.map fun p => EncGate.CX (logFst p) (logSnd p) (logFst_ne_logSnd p p)

omit [DecidableEq Q] in
theorem toMatrix_cons_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (g : CliffordGate ι)
    (C : CliffordCircuit ι) (v : (ι → F2) → ℂ) :
    CliffordCircuit.toMatrix (g :: C) *ᵥ v =
      CliffordCircuit.toMatrix C *ᵥ (g.toMatrix *ᵥ v) := by
  rw [CliffordCircuit.toMatrix, ← Matrix.mulVec_mulVec]

/-- The Hadamard stage of `bellGates`: each Hadamard gate removes its qubit from a flat vector. -/
theorem hStage_mulVec {L : Finset Q} (l : List L) (hl : l.Nodup) (S : Finset (pairReg L))
    (κ : ℂ) (hS : ∀ p ∈ l, logSnd p ∈ S) : ∃ κ' : ℂ,
    CliffordCircuit.toMatrix ((l.map fun p => EncGate.H (logSnd p)).map toCliff) *ᵥ
        CSSStateVec.flatVec S κ =
      CSSStateVec.flatVec (S.filter fun q => ∀ p ∈ l, q ≠ logSnd p) κ' := by
  induction l generalizing S κ with
  | nil => exact ⟨κ, by simp [CliffordCircuit.toMatrix]⟩
  | cons p l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨κ', hκ'⟩ := ih hl.2 (S.erase (logSnd p)) ((Real.sqrt 2 : ℝ) * κ) fun p' hp' =>
      Finset.mem_erase.2 ⟨fun e => hl.1 (by rwa [logSnd_injective L e] at hp'),
        hS p' (List.mem_cons_of_mem _ hp')⟩
    refine ⟨κ', ?_⟩
    rw [List.map_cons, List.map_cons, toMatrix_cons_mulVec]
    simp only [toCliff, CliffordGate.toMatrix]
    rw [hadamard_mulVec_flatVec_of_mem (hS p List.mem_cons_self), hκ']
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_erase, List.forall_mem_cons]
    tauto

/-- The CNOT stage of `bellGates`: each CNOT ties a logical qubit of the second block to its
partner on the first. -/
theorem cxStage_mulVec {L : Finset Q} (l : List L) (hl : l.Nodup) (T : Finset L)
    (hT : ∀ p ∈ l, p ∉ T) (κ : ℂ) :
    CliffordCircuit.toMatrix ((l.map fun p =>
        EncGate.CX (logFst p) (logSnd p) (logFst_ne_logSnd p p)).map toCliff) *ᵥ
        (fun a => if ∀ p, a (logSnd p) = if p ∈ T then a (logFst p) else 0 then κ else 0) =
      fun a => if ∀ p, a (logSnd p) = if p ∈ T ∨ p ∈ l then a (logFst p) else 0 then κ
        else 0 := by
  have key : ∀ x y : F2, x + y = 0 ↔ x = y := by decide
  induction l generalizing T with
  | nil => simp [CliffordCircuit.toMatrix]
  | cons p l ih =>
    rw [List.nodup_cons] at hl
    have hpT : p ∉ T := hT p List.mem_cons_self
    rw [List.map_cons, List.map_cons, toMatrix_cons_mulVec]
    simp only [toCliff, CliffordGate.toMatrix]
    have hstep : Clifford.cnot (logFst p) (logSnd p) *ᵥ
        (fun a => if ∀ p, a (logSnd p) = if p ∈ T then a (logFst p) else 0 then κ else 0) =
        fun a => if ∀ p', a (logSnd p') = if p' ∈ insert p T then a (logFst p') else 0 then κ
          else 0 := by
      funext a
      rw [CSSStateVec.cnot_mulVec_apply (logFst_ne_logSnd p p)]
      congr 1
      refine propext (forall_congr' fun p' => ?_)
      rw [Function.update_of_ne (logFst_ne_logSnd p' p)]
      by_cases hp : p' = p
      · subst hp
        simp [hpT, key]
      · rw [Function.update_of_ne (fun e => hp (logSnd_injective L e))]
        simp [hp]
    rw [hstep, ih hl.2 (insert p T) fun p' hp' => by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun e => hl.1 (e ▸ hp'), hT p' (List.mem_cons_of_mem _ hp')⟩]
    have hmem : ∀ p', (p' ∈ insert p T ∨ p' ∈ l) ↔ (p' ∈ T ∨ p' ∈ p :: l) := fun p' => by
      simp only [Finset.mem_insert, List.mem_cons]
      tauto
    simp only [hmem]

/-- **The logical Bell vector**: the gates `bellGates L` send `|+…+⟩` to a multiple of the
indicator of the logical Bell code. -/
theorem exists_bellGates_mulVec (L : Finset Q) : ∃ κ : ℂ,
    CliffordCircuit.toMatrix ((bellGates L).map toCliff) *ᵥ (fun _ => 1) =
      fun a => if ∀ p, a (logFst p) = a (logSnd p) then κ else 0 := by
  have h1 : (fun _ : pairReg L → F2 => (1 : ℂ)) = CSSStateVec.flatVec univ 1 := by
    funext a
    simp [CSSStateVec.flatVec]
  obtain ⟨κ, hκ⟩ := hStage_mulVec (univ : Finset L).toList (Finset.nodup_toList _) univ 1
    fun p _ => mem_univ _
  refine ⟨κ, ?_⟩
  have hflat : CSSStateVec.flatVec (univ.filter fun q => ∀ p ∈ (univ : Finset L).toList,
      q ≠ logSnd p) κ = fun a =>
        if ∀ p, a (logSnd p) = if p ∈ (∅ : Finset L) then a (logFst p) else 0 then κ else 0 := by
    funext a
    simp only [CSSStateVec.flatVec, Finset.notMem_empty]
    congr 1
    refine propext ⟨fun h p => ?_, fun h q hq => ?_⟩
    · simpa using h (logSnd p) fun hq =>
        (Finset.mem_filter.1 hq).2 p (Finset.mem_toList.2 (mem_univ p)) rfl
    · obtain ⟨p, -, rfl⟩ : ∃ p ∈ (univ : Finset L).toList, q = logSnd p := by
        by_contra hne
        push Not at hne
        exact hq (Finset.mem_filter.2 ⟨mem_univ _, hne⟩)
      simpa using h p
  rw [bellGates, List.map_append, circMatrix_append, ← Matrix.mulVec_mulVec, h1, hκ, hflat,
    cxStage_mulVec _ (Finset.nodup_toList _) ∅ (fun p _ => Finset.notMem_empty p)]
  have e : ∀ a : pairReg L → F2, (∀ p, a (logSnd p) =
      if p ∈ (∅ : Finset L) ∨ p ∈ (univ : Finset L).toList then a (logFst p) else 0) ↔
      ∀ p, a (logFst p) = a (logSnd p) := fun a => by simp [eq_comm]
  simp only [e]

/-- The entries of the logical stabilizer state `gateRho gs`: the outer product of `U |+…+⟩`. -/
theorem gateRho_apply {I : Finset Q} (gs : List (EncGate I)) (a b : I → F2) :
    gateRho gs a b = (Nat.card (⊤ : LinearCode F2 I) : ℂ)⁻¹ *
      ((CliffordCircuit.toMatrix (gs.map toCliff) *ᵥ fun _ => 1) a *
        star ((CliffordCircuit.toMatrix (gs.map toCliff) *ᵥ fun _ => 1) b)) := by
  have hc : CSSInput.cssRho (⊤ : LinearCode F2 I) = (Nat.card (⊤ : LinearCode F2 I) : ℂ)⁻¹ •
      vecMulVec (fun _ : I → F2 => (1 : ℂ)) (star fun _ => 1) := by
    rw [EncGateState.vecMulVec_ones_eq_cssRho, smul_smul,
      inv_mul_cancel₀ (CSSInput.natCard_code_ne_zero _), one_smul]
  rw [gateRho, hc, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul,
    ← star_mulVec, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  rfl

/-- **The logical Bell state** (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 441–449): the
gates `bellGates L` prepare the CSS state of the logical Bell code, `|Φ⟩ = 2^{-|L|/2}
∑_a |a⟩ |a⟩`. -/
theorem gateRho_bellGates (L : Finset Q) :
    gateRho (bellGates L) = CSSInput.cssRho (bellLogCode L) := by
  obtain ⟨κ, hκ⟩ := exists_bellGates_mulVec L
  refine cssRho_eq_of_apply ((Nat.card (⊤ : LinearCode F2 (pairReg L)) : ℂ)⁻¹ * (κ * star κ))
    (fun a b => ?_) (EncGateState.trace_gateRho _)
  classical
  have hκ' : (CliffordCircuit.toMatrix ((bellGates L).map toCliff) *ᵥ fun _ => 1) =
      fun a => if a ∈ bellLogCode L then κ else 0 := by
    rw [hκ]
    funext c
    exact if_congr Iff.rfl rfl rfl
  rw [gateRho_apply, hκ']
  by_cases ha : a ∈ bellLogCode L <;> by_cases hb : b ∈ bellLogCode L <;> simp [ha, hb]

/-- **The logical state of Bell pairs followed by logical gates**: `U |Φ⟩⟨Φ| U†`, with `U` the
matrix of the gates `gs`. -/
theorem gateRho_bellGates_append (L : Finset Q) (gs : List (EncGate (pairReg L))) :
    gateRho (bellGates L ++ gs) = CliffordCircuit.toMatrix (gs.map toCliff) *
      CSSInput.cssRho (bellLogCode L) * (CliffordCircuit.toMatrix (gs.map toCliff))ᴴ := by
  rw [← gateRho_bellGates, gateRho, gateRho, List.map_append, circMatrix_append,
    conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Bell

/-- **Two networks splitting the pivots, on two blocks**: the pivot bases `D.pair` and `D₀.pair`
split the pivots of the pair register `I ⊔ I` as `D` and `D₀` split those of `I`. -/
theorem NetSplit.pair {Q : Type} [Fintype Q] [DecidableEq Q] {V W : LinearCode F2 Q}
    {D : PivotBasis V} {D₀ : PivotBasis W} {I : Finset Q} (h : NetSplit D D₀ I) :
    NetSplit D.pair D₀.pair (I.disjSum I) where
  sub := by
    rintro (q | q) hq <;>
      simp only [PivotBasis.pair, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hq ⊢ <;>
      exact h.sub hq
  piv0 := by
    rintro (q | q) hq <;>
      simp only [PivotBasis.pair, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hq ⊢ <;>
      exact h.piv0 hq
  vec0 := by
    rintro (q | q) hq <;>
      simp only [PivotBasis.pair, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hq <;>
      funext j <;> rcases j with j | j <;> simp [PivotBasis.pair, Pi.single_apply, h.vec0 q hq]
  disj := by
    rintro (p | p) hp <;>
      simp only [PivotBasis.pair, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hp ⊢ <;>
      exact h.disj p hp
  cover := by
    rintro (p | p) hp hpI <;>
      simp only [PivotBasis.pair, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hp hpI ⊢ <;>
      exact h.cover p hp hpI

/-! ### The encoding networks of a CSS code -/

section CSSNet

variable {Q : Type} [Fintype Q] [DecidableEq Q] (C : CSSCode Q)

omit [Fintype Q] [DecidableEq Q] in
theorem add_add_cancel_F2 (x y : Q → F2) : x + y + y = x :=
  funext fun q => (by decide : ∀ a b : F2, a + b + b = a) (x q) (y q)

/-- **The pivot basis of the `X` logical code `C_Z^⊥`** of a CSS code. -/
noncomputable def cssDualBasis : PivotBasis C.C_Z.dual := (PivotBasis.nonempty _).some

theorem exists_cssStabBasis : ∃ D : PivotBasis C.C_X, D.piv ⊆ (cssDualBasis C).piv :=
  PivotBasis.exists_piv_subset _ _ fun v hv h0 => by
    rw [(cssDualBasis C).eq_sum v (C.orth hv)]
    exact Finset.sum_eq_zero fun p hp => by rw [h0 p hp, zero_smul]

/-- **The pivot basis of the `X` stabilizers** of a CSS code, with pivots among those of
`cssDualBasis C`. -/
noncomputable def cssStabBasis : PivotBasis C.C_X := (exists_cssStabBasis C).choose

/-- **The logical pivots** of a CSS code: the pivots of `C_Z^⊥` that are not pivots of `C_X`; the
vectors of `cssDualBasis C` at these pivots are logical `X` operators. -/
noncomputable def cssLogPiv : Finset Q := (cssDualBasis C).piv \ (cssStabBasis C).piv

/-- **The logical pivots are as many as the logical qubits**: the pivots of `C_X` lie among those
of `C_Z^⊥`, so `#cssLogPiv = dim C_Z^⊥ − dim C_X = n − dim C_Z − dim C_X = k`. -/
theorem card_cssLogPiv : #(cssLogPiv C) = C.toStabCode.numLogical := by
  have h1 := C.numLogical_toStabCode_add
  have h2 := LinearCode.finrank_dual_add_finrank C.C_Z
  have hsub : (cssStabBasis C).piv ⊆ (cssDualBasis C).piv := (exists_cssStabBasis C).choose_spec
  rw [cssLogPiv, card_sdiff_of_subset hsub, PivotBasis.card_piv (cssDualBasis C)]
  have h3 := PivotBasis.card_piv (cssStabBasis C)
  omega

/-- The vectors of the first network: `δ_p` at a pivot of `C_X`, the vector of
`cssDualBasis C` at a logical pivot. -/
noncomputable def cssPrepVec (p : Q) : Q → F2 :=
  if p ∈ (cssStabBasis C).piv then Pi.single p 1 else (cssDualBasis C).vec p

/-- **The code of the first network**: the span of `cssPrepVec C` at the pivots of `C_Z^⊥`. -/
noncomputable def cssPrepCode : LinearCode F2 Q :=
  Submodule.span F2 (cssPrepVec C '' (cssDualBasis C).piv)

/-- The pivot basis of `cssPrepCode C`, with the pivots of `C_Z^⊥`. -/
noncomputable def cssPrepBasis : PivotBasis (cssPrepCode C) :=
  PivotBasis.ofVecs _ _ fun p hp p' hp' => by
    by_cases h : p ∈ (cssStabBasis C).piv
    · simp only [cssPrepVec, h, ↓reduceIte, Pi.single_apply]
    · simp only [cssPrepVec, h, ↓reduceIte]
      exact (cssDualBasis C).vec_piv p hp p' hp'

/-- **The two networks of a CSS code split its pivots**: `cssPrepBasis C` prepares the logical
`X` operators and the pivots of `C_X`, and `cssStabBasis C` then spreads the latter over `C_X`. -/
theorem netSplit_css : NetSplit (cssPrepBasis C) (cssStabBasis C) (cssLogPiv C) where
  sub := sdiff_subset
  piv0 := (exists_cssStabBasis C).choose_spec
  vec0 q hq := by simp only [cssPrepBasis, PivotBasis.ofVecs, cssPrepVec, hq, ↓reduceIte]
  disj _ hp := (mem_sdiff.1 hp).2
  cover p hp hpI := by
    by_contra h
    exact hpI (mem_sdiff.2 ⟨hp, h⟩)

theorem logX_mem_dual (a : cssLogPiv C → F2) :
    logX (cssPrepBasis C) (cssLogPiv C) a ∈ C.C_Z.dual := by
  unfold logX
  refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
  have hp := mem_sdiff.1 p.property
  simp only [cssPrepBasis, PivotBasis.ofVecs, cssPrepVec, hp.2, ↓reduceIte]
  exact (cssDualBasis C).vec_mem _ hp.1

/-- **Every word of `C_Z^⊥` is a logical `X` operator times an `X` stabilizer.** -/
theorem exists_logX_add_mem {w : Q → F2} (hw : w ∈ C.C_Z.dual) :
    ∃ a, w + logX (cssPrepBasis C) (cssLogPiv C) a ∈ C.C_X := by
  set D₀ := cssStabBasis C
  set s : Q → F2 := ∑ q ∈ D₀.piv, w q • D₀.vec q with hs_def
  have hs : s ∈ C.C_X := Submodule.sum_mem _ fun q hq => Submodule.smul_mem _ _ (D₀.vec_mem q hq)
  have hw1 : ∀ q ∈ D₀.piv, (w + s) q = 0 := by
    intro q hq
    simp only [hs_def, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_congr rfl fun q' hq' => by rw [D₀.vec_piv q' hq' q hq, mul_ite, mul_one, mul_zero],
      sum_ite_eq]
    simp only [hq, ↓reduceIte]
    exact (by decide : ∀ x : F2, x + x = 0) _
  refine ⟨fun p => (w + s) p, ?_⟩
  set a : cssLogPiv C → F2 := fun p => (w + s) p
  have h2 : w + s + logX (cssPrepBasis C) (cssLogPiv C) a = 0 := by
    have hmem : w + s + logX (cssPrepBasis C) (cssLogPiv C) a ∈ C.C_Z.dual :=
      add_mem (add_mem hw (C.orth hs)) (logX_mem_dual C a)
    rw [(cssDualBasis C).eq_sum _ hmem]
    refine sum_eq_zero fun q hq => ?_
    have : (w + s + logX (cssPrepBasis C) (cssLogPiv C) a) q = 0 := by
      rw [Pi.add_apply, logX_apply_of_mem _ (netSplit_css C).sub a hq]
      by_cases hqI : q ∈ cssLogPiv C
      · simp only [CSSInput.extIn, hqI, ↓reduceDIte, a]
        exact (by decide : ∀ x : F2, x + x = 0) _
      · simp [CSSInput.extIn, hqI, hw1 q ((netSplit_css C).cover q hq hqI)]
    rw [this, zero_smul]
  have e : w + logX (cssPrepBasis C) (cssLogPiv C) a = s := by
    funext q
    exact (by decide : ∀ x y z : F2, x + y + z = 0 → x + z = y) _ _ _ (congrFun h2 q)
  rw [e]
  exact hs

/-- **The first network prepares exactly `C_Z^⊥`**: after the second network, a word is
prepared if and only if it lies in `C_Z^⊥`. -/
theorem encX_mem_cssPrepCode_iff (u : Q → F2) :
    (cssStabBasis C).encX u ∈ cssPrepCode C ↔ u ∈ C.C_Z.dual := by
  constructor
  · intro hu
    have h1 := ((netSplit_css C).encX_mem_iff u _).1 ⟨hu, rfl⟩
    have h2 := add_mem (C.orth h1) (logX_mem_dual C fun p => (cssStabBasis C).encX u p)
    rwa [add_add_cancel_F2] at h2
  · intro hu
    obtain ⟨a, ha⟩ := exists_logX_add_mem C hu
    exact (((netSplit_css C).encX_mem_iff u a).2 ha).1

/-- **Two words of `C_Z^⊥` have the same logical part if and only if they differ by an `X`
stabilizer.** -/
theorem encX_eq_on_cssLogPiv_iff {c d : Q → F2} (hc : c ∈ C.C_Z.dual) (hd : d ∈ C.C_Z.dual) :
    (∀ p ∈ cssLogPiv C, (cssStabBasis C).encX c p = (cssStabBasis C).encX d p) ↔
      c + d ∈ C.C_X := by
  have e := (netSplit_css C).encX_mem_iff (c + d) 0
  have hL0 : logX (cssPrepBasis C) (cssLogPiv C) 0 = 0 := by simp [logX]
  rw [hL0, add_zero] at e
  rw [← e, encX_mem_cssPrepCode_iff C, SingleShotBlocks.BlockCSS.encX_add]
  simp only [add_mem hc hd, true_and, funext_iff, Pi.add_apply, Pi.zero_apply, Subtype.forall]
  exact forall₂_congr fun p _ =>
    ((by decide : ∀ x y : F2, x + y = 0 ↔ x = y) _ _).symm

/-- **The `X` part of the encoded Bell pairs of a CSS code**: the words `(c, d)` with
`c ∈ C_Z^⊥` and `c + d ∈ C_X`. -/
def bellXCode : LinearCode F2 (Q ⊕ Q) :=
  C.C_Z.dual.comap fstBlock ⊓ C.C_X.comap (sndBlock + fstBlock)

/-- **A logical gate on the second block** of the pair register. -/
def EncGate.toSnd {L : Finset Q} : EncGate L → EncGate (pairReg L)
  | .H p => .H (logSnd p)
  | .S p => .S (logSnd p)
  | .CX c t h => .CX (logSnd c) (logSnd t) fun e => h (logSnd_injective L e)

/-- **The preparation of an encoded gate-teleportation ancilla of a CSS code** (Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 441–449): on two blocks, `|+⟩` on the pivots, the logical
gates `bellGates` preparing logical Bell pairs, the logical gates `gs` on the second block, then
the networks of `cssPrepBasis C` and `cssStabBasis C` on each block. -/
noncomputable def cssPairState (gs : List (EncGate (cssLogPiv C))) : OutCirc Unit (Q ⊕ Q) :=
  encGateState (cssPrepBasis C).pair (cssStabBasis C).pair
    (bellGates (cssLogPiv C) ++ gs.map EncGate.toSnd)

/-- **The encoded ancilla state** `(1 ⊗ U) |Φ⟩`: the two-network encoding of the logical state
`gateRho (bellGates ++ gs)`. -/
noncomputable def cssPairRho (gs : List (EncGate (cssLogPiv C))) :
    Matrix (Q ⊕ Q → F2) (Q ⊕ Q → F2) ℂ :=
  netRho (cssStabBasis C).pair ((cssPrepCode C).comap fstBlock ⊓ (cssPrepCode C).comap sndBlock)
    (pairReg (cssLogPiv C)) (gateRho (bellGates (cssLogPiv C) ++ gs.map EncGate.toSnd))

theorem netSplit_cssPair :
    NetSplit (cssPrepBasis C).pair (cssStabBasis C).pair (pairReg (cssLogPiv C)) :=
  (netSplit_css C).pair

/-- **The logical state of the ancilla** is `U |Φ⟩⟨Φ| U†` on the pair register, with `|Φ⟩` the
logical Bell pairs and `U` the gates `gs` on the second block. -/
theorem cssPairRho_eq (gs : List (EncGate (cssLogPiv C))) :
    cssPairRho C gs = netRho (cssStabBasis C).pair
      ((cssPrepCode C).comap fstBlock ⊓ (cssPrepCode C).comap sndBlock) (pairReg (cssLogPiv C))
      (CliffordCircuit.toMatrix ((gs.map EncGate.toSnd).map toCliff) *
        CSSInput.cssRho (bellLogCode (cssLogPiv C)) *
        (CliffordCircuit.toMatrix ((gs.map EncGate.toSnd).map toCliff))ᴴ) := by
  rw [cssPairRho, gateRho_bellGates_append]

/-- **The ancilla preparation prepares the encoded ancilla state** (Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 441–449). -/
theorem cssPairState_prepares (gs : List (EncGate (cssLogPiv C))) :
    (cssPairState C gs).Prepares 0 (cssPairRho C gs) :=
  encGateState_prepares _ _ _ (netSplit_cssPair C).sub

/-- **The ancilla preparation is a tower preparation** when the logical gates, `2|L|` for the
Bell pairs and those of `gs`, number at most the qubits `2 |Q|`. -/
theorem cssPairState_isTowerPrep (gs : List (EncGate (cssLogPiv C)))
    (hgs : 2 * #(cssLogPiv C) + gs.length ≤ 2 * Fintype.card Q) :
    (cssPairState C gs).IsTowerPrep := by
  refine encGateState_isTowerPrep _ _ _ ?_
  simp only [bellGates, List.length_append, List.length_map, Finset.length_toList, card_univ,
    Fintype.card_coe, Fintype.card_sum]
  omega

omit [Fintype Q] [DecidableEq Q] in
theorem fstBlock_sumElim (f g : Q → F2) : fstBlock (Sum.elim f g) = f := rfl

omit [Fintype Q] [DecidableEq Q] in
theorem sndBlock_sumElim (f g : Q → F2) : sndBlock (Sum.elim f g) = g := rfl

/-- **Without logical gates the ancilla is the CSS state of the encoded Bell pairs** of the
code. -/
theorem cssPairRho_nil : cssPairRho C [] = CSSInput.cssRho (bellXCode C) := by
  rw [cssPairRho, List.map_nil, List.append_nil, gateRho_bellGates]
  refine netRho_cssRho _ (netSplit_cssPair C).sub _ fun u => ?_
  rw [PivotBasis.pair_encX]
  simp only [bellXCode, Submodule.mem_inf, Submodule.mem_comap, fstBlock_sumElim,
    sndBlock_sumElim, encX_mem_cssPrepCode_iff, LinearMap.add_apply]
  constructor
  · rintro ⟨h1, h2⟩
    have h2' : sndBlock u ∈ C.C_Z.dual := by
      have := add_mem (C.orth h2) h1
      rwa [add_add_cancel_F2] at this
    refine ⟨⟨h1, h2'⟩, fun p => (encX_eq_on_cssLogPiv_iff C h1 h2').2 ?_ p p.property⟩
    rw [add_comm]
    exact h2
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_⟩
    rw [add_comm]
    exact (encX_eq_on_cssLogPiv_iff C h1 h2).1 fun p hp => h3 ⟨p, hp⟩

/-- **The `X` stabilizers of the code on either block fix every matrix encoded by the two
networks of the pair** (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 441–449), whatever the
logical matrix `σ`, for instance the logical state of the ancilla `cssPairRho`. -/
theorem netRho_pair_mem_stateStab_x
    (σ : Matrix (pairReg (cssLogPiv C) → F2) (pairReg (cssLogPiv C) → F2) ℂ) {s : Q ⊕ Q → F2}
    (h1 : fstBlock s ∈ C.C_X) (h2 : sndBlock s ∈ C.C_X) :
    Symp.mk s 0 ∈ stateStab (netRho (cssStabBasis C).pair
      ((cssPrepCode C).comap fstBlock ⊓ (cssPrepCode C).comap sndBlock)
      (pairReg (cssLogPiv C)) σ) :=
  ⟨⟨s, 0, 0⟩, rfl, (netSplit_cssPair C).pmat_conj_netRho _ (Submodule.mem_inf.2 ⟨h1, h2⟩)⟩

omit [DecidableEq Q] in
theorem dotProduct_eq_blocks (u v : Q ⊕ Q → F2) :
    u ⬝ᵥ v = fstBlock u ⬝ᵥ fstBlock v + sndBlock u ⬝ᵥ sndBlock v := by
  simp [dotProduct, Fintype.sum_sum_type, fstBlock_apply, sndBlock_apply]

/-- **The `Z` stabilizers of the code on either block fix every matrix encoded by the two
networks of the pair** (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 441–449), whatever the
logical matrix `σ`. -/
theorem netRho_pair_mem_stateStab_z
    (σ : Matrix (pairReg (cssLogPiv C) → F2) (pairReg (cssLogPiv C) → F2) ℂ) {z : Q ⊕ Q → F2}
    (h1 : fstBlock z ∈ C.C_Z) (h2 : sndBlock z ∈ C.C_Z) :
    Symp.mk 0 z ∈ stateStab (netRho (cssStabBasis C).pair
      ((cssPrepCode C).comap fstBlock ⊓ (cssPrepCode C).comap sndBlock)
      (pairReg (cssLogPiv C)) σ) := by
  refine ⟨⟨0, z, 0⟩, rfl, pmat_zero_conj_netRho _ _ _ _ fun u hu => ?_⟩
  rw [PivotBasis.pair_encX] at hu
  simp only [Submodule.mem_inf, Submodule.mem_comap, fstBlock_sumElim, sndBlock_sumElim,
    encX_mem_cssPrepCode_iff] at hu
  rw [dotProduct_eq_blocks, LinearCode.mem_dual.1 hu.1 _ h1, LinearCode.mem_dual.1 hu.2 _ h2,
    add_zero]

open CSSTower in
/-- **The phase-point coefficients of a matrix encoded by the two networks of the pair are
supported on syndrome-free halves** (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 441–449):
whatever the logical matrix `σ`, for instance the logical state of the ancilla `cssPairRho`, at a
point `(x, z)` with a nonzero coefficient both halves of `x` lie in `C_Z^⊥` and both halves of
`z` in `C_X^⊥` (`NetSplit.ppCoef_ne_zero`). -/
theorem netRho_pair_ppCoef_ne_zero
    (σ : Matrix (pairReg (cssLogPiv C) → F2) (pairReg (cssLogPiv C) → F2) ℂ)
    {x z : Q ⊕ Q → Bool}
    (hc : CSSInput.ppCoef (netRho (cssStabBasis C).pair
      ((cssPrepCode C).comap fstBlock ⊓ (cssPrepCode C).comap sndBlock)
      (pairReg (cssLogPiv C)) σ) x z ≠ 0) :
    (fstBlock (toF x) ∈ C.C_Z.dual ∧ sndBlock (toF x) ∈ C.C_Z.dual) ∧
      fstBlock (toF z) ∈ C.C_X.dual ∧ sndBlock (toF z) ∈ C.C_X.dual := by
  obtain ⟨hx, hz⟩ := (netSplit_cssPair C).ppCoef_ne_zero _ hc
  rw [PivotBasis.pair_encX] at hx
  simp only [Submodule.mem_inf, Submodule.mem_comap, fstBlock_sumElim, sndBlock_sumElim,
    encX_mem_cssPrepCode_iff] at hx
  refine ⟨hx, LinearCode.mem_dual.2 fun s hs => ?_, LinearCode.mem_dual.2 fun s hs => ?_⟩
  · have h := LinearCode.mem_dual.1 hz (Sum.elim s 0) (Submodule.mem_inf.2
      ⟨by rw [Submodule.mem_comap, fstBlock_sumElim]; exact hs,
        by rw [Submodule.mem_comap, sndBlock_sumElim]; exact C.C_X.zero_mem⟩)
    rwa [dotProduct_eq_blocks, fstBlock_sumElim, sndBlock_sumElim, zero_dotProduct,
      add_zero] at h
  · have h := LinearCode.mem_dual.1 hz (Sum.elim 0 s) (Submodule.mem_inf.2
      ⟨by rw [Submodule.mem_comap, fstBlock_sumElim]; exact C.C_X.zero_mem,
        by rw [Submodule.mem_comap, sndBlock_sumElim]; exact hs⟩)
    rwa [dotProduct_eq_blocks, fstBlock_sumElim, sndBlock_sumElim, zero_dotProduct,
      zero_add] at h

end CSSNet

open SingleShotCSS in
/-- **The identity ancilla of `hgp H H`** (Gottesman, `arXiv:1310.2984v3`, Section 6, lines
441–449): without logical gates the prepared state is the CSS state of the ancilla code of the
identity gate. -/
theorem cssPairRho_nil_hgp {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (H : Matrix κ ι F2) :
    cssPairRho (hgpEngineCode H) [] = CSSInput.cssRho (HGPCSSGate.identity H).anc := by
  rw [cssPairRho_nil]
  congr 1
  exact (dual_graphStab_id (hgpEngineCode H) (hgpHZ_mulVec_eq_zero_iff_mem_dual H)).symm

end FTQCLean.Tower

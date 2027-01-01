/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.FoldSigned
import FTQCLean.FT.Transversal.CliffordPower
import FTQCLean.Stabilizer.CSSLogical

/-!
# Exact signed logical actions of the symmetric HGP fold gadgets (H-SWAP, CZ-S, transversal CNOT)

Xu et al., arXiv:2407.18490v1, Fig. `fig:Clifford_circuits`(a)–(b), Table `tab:HGP_gadgets`, and
eq. `(HGP_canonical_logicals)`: on a symmetric hypergraph product code `CSSCode.hgp H H`,
`FT/ConstantOverhead/HGP/FoldSigned.lean` proved that the physical Clifford circuits for transversal
`CNOT`, fold-transversal H-SWAP (`H` on every qubit followed by swaps `q ↔ τ q`), and
fold-transversal CZ-S (`S` on the `n × n` diagonal, `S†` on the `r × r` diagonal, `CZ` on every pair
`{q, τ q}`) preserve the signed stabilizer group (`HGPFold.hgpFoldCode_hstab`), leaving the signs of
the logical action open (`docs/paper-gaps/xu24_hgp_clifford_generation.tex`, Section 5).

This module closes Section 5's logical-sign restriction completely. On any `B` blocks of
`CSSCode.hgp H H` with a common information set `I` for `ker H`, the canonical logical basis
`X̄_{b,(i,j)}`, `Z̄_{b,(i,j)}` lifts to an injective group homomorphism of signed Pauli groups
`HGPFold.hgpLogicalEmbed : Pauli (Fin B × (I × I)) →* Pauli (Fin B × ((n × n) ⊕ (r × r)))`
preserving all phases `{±1, ±i}` and commutation (`X̄_{b,q} ⬝ᵥ Z̄_{b,q'} = δ_{q,q'}`).

Every physical layer `L : AFT.JLayer B` acts on the embedded signed logical Pauli group with
**exact `+1` logical signs and zero residual Pauli corrections**:

* **Transversal `CNOT` (`c → t`):** `X̄_{c,q} ↦ X̄_{c,q} X̄_{t,q}`,
  `Z̄_{t,q} ↦ Z̄_{c,q} Z̄_{t,q}`, fixing `X̄_{t,q}` and `Z̄_{c,q}` (all with phase `+1`).
* **Fold-transversal H-SWAP on block `b`:** `X̄_{b,q} ↦ Z̄_{b,q.swap}`,
  `Z̄_{b,q} ↦ X̄_{b,q.swap}`, and `Ȳ_{b,q} ↦ -Ȳ_{b,q.swap}` (exact signs, matching
  `H Y H = -Y`).
* **Fold-transversal CZ-S on block `b`:** `Z̄_{b,q} ↦ Z̄_{b,q}`; for off-diagonal logical qubits
  `q.1 ≠ q.2`, `X̄_{b,q} ↦ X̄_{b,q} Z̄_{b,q.swap}` (exact `+1` sign, because `X̄_{b,q}` is
  supported on row `q.1` of the `n × n` sublattice, hitting zero `r × r` sites, zero off-diagonal
  pairs `{p, τ p}`, and zero diagonal sites since `infoVec hI q.2 q.1 = 0`); for diagonal logical
  qubits `q = (i, i)`, `X̄_{b,(i,i)} ↦ Ȳ_{b,(i,i)}` and `Ȳ_{b,(i,i)} ↦ -X̄_{b,(i,i)}`
  (logical `S`, because `X̄_{b,(i,i)}` meets the `n × n` diagonal at the single site `(i, i)` with
  `S`).

By `Pauli.hom_ext`, physical conjugation commutes with `hgpLogicalEmbed` on **every** signed
logical Pauli operator `P` and every sequence `ls : List (AFT.JLayer B)` of layers
(`HGPFold.apply_layerGates_hgpLogicalEmbed`, `HGPFold.apply_layers_hgpLogicalEmbed`).

## Main definitions

* `HGPFold.hgpLogicalEmbed`: injective `MonoidHom` from signed logical Paulis
  `Pauli (Fin B × (I × I))` into physical Paulis `Pauli (Fin B × ((n × n) ⊕ (r × r)))`.
* `HGPFold.logicalFoldCode`: the logical `AFT.FoldCode` on `I × I` with `S` on every diagonal
  qubit `(i, i)` and `CZ` on every off-diagonal pair `{(i, j), (j, i)}`.

## Main statements

* `HGPFold.hgpLogicalEmbed_injective`: injectivity of the signed logical embedding.
* `HGPFold.apply_cnotLayerGates_logicalX`, `apply_cnotLayerGates_logicalZ`: exact signed
  transversal `CNOT` on canonical logicals.
* `HGPFold.apply_foldHGates_logicalX`, `apply_foldHGates_logicalZ`,
  `apply_foldHGates_logicalY`: exact signed H-SWAP on canonical logicals.
* `HGPFold.apply_foldSGatesB_logicalZ`, `apply_foldSGatesB_logicalX_diag`,
  `apply_foldSGatesB_logicalX_offDiag`, `apply_foldSGatesB_logicalY_diag`: exact signed CZ-S on
  canonical logicals.
* `HGPFold.apply_layerGates_hgpLogicalEmbed`, `HGPFold.apply_layers_hgpLogicalEmbed`: exact
  signed physical-to-logical intertwining for every layer and every sequence of layers.
* `HGPFold.hgpLayer_encoder`, `HGPFold.hgpLayers_encoder`: exact Hilbert-space unitary code-space
  intertwining `U * E = E * V` on `B` blocks of `CSSCode.hgp H H` (for any full-row-rank `H`),
  with zero Pauli frame and `Clifford.conjAut V` equal to the exact logical fold circuit.

Source: Q. Xu, H. Zhou, G. Zheng, D. Bluvstein, J. P. Bonilla Ataides, M. D. Lukin, L. Jiang,
arXiv:2407.18490v1, Fig. `fig:Clifford_circuits`(a)–(b), Table `tab:HGP_gadgets`,
eq. `(HGP_canonical_logicals)`.
-/

open Matrix Finset Pauli

namespace HGPFold

open AFT

section SignedLogicalEmbedding

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq n]
variable {H : Matrix r n F2} {I : Finset n}

/-- **Signed embedding of logical Paulis into `B` blocks of `CSSCode.hgp H H`** using the canonical
logical basis `hgpCanonicalX` / `hgpCanonicalZ` (arXiv:2407.18490, eq. `(HGP_canonical_logicals)`):
preserves the exact phase `i ^ phase` and all signed Pauli products. -/
noncomputable def hgpLogicalEmbed (hI : (LinearCode.ofCheck H).IsInfoSet I) (B : ℕ) :
    Pauli (Fin B × (I × I)) →* Pauli (Fin B × ((n × n) ⊕ (r × r))) where
  toFun P :=
    ⟨fun p => ∑ q : I × I, P.x (p.1, q) * hgpCanonicalX hI hI q p.2,
     fun p => ∑ q : I × I, P.z (p.1, q) * hgpCanonicalZ hI hI q p.2,
     P.phase⟩
  map_one' := by
    ext1
    · funext p; simp [GenPauli.one_x]
    · funext p; simp [GenPauli.one_z]
    · rfl
  map_mul' P Q := by
    ext1
    · funext p
      simp only [GenPauli.mul_x, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    · funext p
      simp only [GenPauli.mul_z, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    · simp only [GenPauli.mul_phase]
      congr 2
      symm
      change (∑ p : Fin B × ((n × n) ⊕ (r × r)),
          (∑ q₁ : I × I, P.z (p.1, q₁) * hgpCanonicalZ hI hI q₁ p.2) *
          (∑ q₂ : I × I, Q.x (p.1, q₂) * hgpCanonicalX hI hI q₂ p.2)) =
        ∑ x : Fin B × (I × I), P.z x * Q.x x
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hswap : ∑ s : (n × n) ⊕ (r × r),
            (∑ q₁ : I × I, P.z (b, q₁) * hgpCanonicalZ hI hI q₁ s) *
            (∑ q₂ : I × I, Q.x (b, q₂) * hgpCanonicalX hI hI q₂ s) =
          ∑ q₁ : I × I, ∑ q₂ : I × I, P.z (b, q₁) * Q.x (b, q₂) *
            (hgpCanonicalX hI hI q₂ ⬝ᵥ hgpCanonicalZ hI hI q₁) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hswap]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      simp_rw [hgp_canonical_dotProduct]
      rw [Finset.sum_eq_single q₁]
      · simp
      · intro q₂ _ hne
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ q₁) h

/-- The image of a scalar `i^k` under `hgpLogicalEmbed` is `scalar k`. -/
@[simp] theorem hgpLogicalEmbed_scalar (hI : (LinearCode.ofCheck H).IsInfoSet I) (B : ℕ)
    (k : ZMod 4) : hgpLogicalEmbed hI B (GenPauli.scalar k) = GenPauli.scalar k := by
  ext1
  · funext p; simp [hgpLogicalEmbed]
  · funext p; simp [hgpLogicalEmbed]
  · rfl

/-- The image of logical `X_{b, q}` under `hgpLogicalEmbed`. -/
theorem hgpLogicalEmbed_X (hI : (LinearCode.ofCheck H).IsInfoSet I) {B : ℕ} (b : Fin B)
    (q : I × I) :
    hgpLogicalEmbed hI B (GenPauli.X (b, q)) =
      ⟨fun p => if p.1 = b then hgpCanonicalX hI hI q p.2 else 0, 0, 0⟩ := by
  ext1
  · funext ⟨b', s⟩
    simp only [hgpLogicalEmbed, MonoidHom.coe_mk, OneHom.coe_mk, GenPauli.X_x, Pi.single_apply,
      Prod.mk.injEq]
    by_cases hb : b' = b
    · subst hb
      simp only [true_and, ite_true]
      rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ q) h
    · simp [hb]
  · funext p; simp [hgpLogicalEmbed, GenPauli.X_z]
  · rfl

/-- The image of logical `Z_{b, q}` under `hgpLogicalEmbed`. -/
theorem hgpLogicalEmbed_Z (hI : (LinearCode.ofCheck H).IsInfoSet I) {B : ℕ} (b : Fin B)
    (q : I × I) :
    hgpLogicalEmbed hI B (GenPauli.Z (b, q)) =
      ⟨0, fun p => if p.1 = b then hgpCanonicalZ hI hI q p.2 else 0, 0⟩ := by
  ext1
  · funext p; simp [hgpLogicalEmbed, GenPauli.Z_x]
  · funext ⟨b', s⟩
    simp only [hgpLogicalEmbed, MonoidHom.coe_mk, OneHom.coe_mk, GenPauli.Z_z, Pi.single_apply,
      Prod.mk.injEq]
    by_cases hb : b' = b
    · subst hb
      simp only [true_and, ite_true]
      rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ q) h
    · simp [hb]
  · rfl

/-- **The signed logical embedding is injective**: distinct signed logical Pauli operators map to
distinct physical Pauli operators. -/
theorem hgpLogicalEmbed_injective (hI : (LinearCode.ofCheck H).IsInfoSet I) (B : ℕ) :
    Function.Injective (hgpLogicalEmbed hI B) := by
  intro P Q hPQ
  ext1
  · funext ⟨b, q⟩
    have hx := fun s => congrFun (congrArg GenPauli.x hPQ) (b, s)
    have hdot : (∑ s, (hgpLogicalEmbed hI B P).x (b, s) * hgpCanonicalZ hI hI q s) =
        ∑ s, (hgpLogicalEmbed hI B Q).x (b, s) * hgpCanonicalZ hI hI q s :=
      Finset.sum_congr rfl fun s _ => by rw [hx s]
    have heval : ∀ R : Pauli (Fin B × (I × I)),
        ∑ s, (hgpLogicalEmbed hI B R).x (b, s) * hgpCanonicalZ hI hI q s =
          R.x (b, q) := fun R => by
      simp only [hgpLogicalEmbed, MonoidHom.coe_mk, OneHom.coe_mk, Finset.sum_mul]
      rw [Finset.sum_comm]
      have h1 : ∀ q' : I × I, ∑ s, R.x (b, q') * hgpCanonicalX hI hI q' s *
          hgpCanonicalZ hI hI q s = R.x (b, q') * (hgpCanonicalX hI hI q' ⬝ᵥ
            hgpCanonicalZ hI hI q) := fun q' => by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      simp_rw [h1, hgp_canonical_dotProduct]
      rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ q) h
    rwa [heval P, heval Q] at hdot
  · funext ⟨b, q⟩
    have hz := fun s => congrFun (congrArg GenPauli.z hPQ) (b, s)
    have hdot : (∑ s, (hgpLogicalEmbed hI B P).z (b, s) * hgpCanonicalX hI hI q s) =
        ∑ s, (hgpLogicalEmbed hI B Q).z (b, s) * hgpCanonicalX hI hI q s :=
      Finset.sum_congr rfl fun s _ => by rw [hz s]
    have heval : ∀ R : Pauli (Fin B × (I × I)),
        ∑ s, (hgpLogicalEmbed hI B R).z (b, s) * hgpCanonicalX hI hI q s =
          R.z (b, q) := fun R => by
      simp only [hgpLogicalEmbed, MonoidHom.coe_mk, OneHom.coe_mk, Finset.sum_mul]
      rw [Finset.sum_comm]
      have h1 : ∀ q' : I × I, ∑ s, R.z (b, q') * hgpCanonicalZ hI hI q' s *
          hgpCanonicalX hI hI q s = R.z (b, q') * (hgpCanonicalX hI hI q ⬝ᵥ
            hgpCanonicalZ hI hI q') := fun q' => by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      simp_rw [h1, hgp_canonical_dotProduct]
      rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ q) h
    rwa [heval P, heval Q] at hdot
  · exact congrArg (fun R => R.phase) hPQ

end SignedLogicalEmbedding

/-! ### Exact logical-side actions of `logicalFoldCode` -/

section LogicalFoldCode

variable {n : Type*} [DecidableEq n] [LinearOrder n]

/-- The canonical logical `FoldCode` on logical qubits `I × I`: transpose fold `Equiv.prodComm`,
`S` on every diagonal logical qubit `(i, i)` (`sgn = true`), and `CZ` on every off-diagonal pair
`{(i, j), (j, i)}` (`i < j`). -/
def logicalFoldCode (I : Finset n) : AFT.FoldCode (I × I) Empty Empty where
  H := Matrix.of fun e => Empty.elim e
  σ := Equiv.prodComm I I
  hσ := fun _ => rfl
  zLog := Matrix.of fun e => Empty.elim e
  piv := Empty.elim
  hpiv := fun e => Empty.elim e
  lo p := decide (p.1.val < p.2.val)
  hlo := by
    rintro ⟨a, b⟩ h
    have hab : a.val ≠ b.val := fun e => h (Prod.ext (Subtype.ext e.symm) (Subtype.ext e))
    change decide (b.val < a.val) = !decide (a.val < b.val)
    rcases lt_or_gt_of_ne hab with h' | h'
    · simp [h', not_lt.2 h'.le]
    · simp [h', not_lt.2 h'.le]
  sgn _ := true

end LogicalFoldCode

/-! ### Exact signed logical actions of transversal CNOT, H-SWAP, and CZ-S -/

section ExactSignedActions

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n]
  [LinearOrder r] [LinearOrder n]
variable {H : Matrix r n F2} {I : Finset n} {Lg : Type*}
  (zLog : Matrix Lg ((n × n) ⊕ (r × r)) F2)
  (piv : n × r → (n × n) ⊕ (r × r)) (hpiv : ∀ j, hgpHZ H H j (piv j) = 1)
variable {B : ℕ}

private theorem cnotPairs_disj {ι' : Type*} [Fintype ι'] {B : ℕ} {c t : Fin B} (hct : c ≠ t)
    (a : (Fin B × ι') × (Fin B × ι'))
    (ha : a ∈ ((univ : Finset ι').toList.map fun s => ((c, s), (t, s))))
    (a' : (Fin B × ι') × (Fin B × ι'))
    (ha' : a' ∈ ((univ : Finset ι').toList.map fun s => ((c, s), (t, s)))) : a.1 ≠ a'.2 := by
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at ha ha'
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨s', rfl⟩ := ha'
  simp [hct]

omit [LinearOrder r] [LinearOrder n] in
/-- **Exact signed transversal `CNOT` on canonical logical `X`** (phase `+1`). -/
theorem apply_cnotLayerGates_logicalX (hI : (LinearCode.ofCheck H).IsInfoSet I)
    {c t : Fin B} (hct : c ≠ t) (b : Fin B) (q : I × I) :
    CliffordCircuit.apply (AFT.FoldCode.cnotLayerGates (ι := (n × n) ⊕ (r × r)) c t)
        (hgpLogicalEmbed hI B (GenPauli.X (b, q))) =
      hgpLogicalEmbed hI B (CliffordCircuit.apply (AFT.FoldCode.cnotLayerGates (ι := I × I) c t)
        (GenPauli.X (b, q))) := by
  rw [AFT.FoldCode.cnotLayerGates, AFT.FoldCode.cnotLayerGates,
    LOp.apply_cnotGates _ (cnotPairs_disj hct), LOp.apply_cnotGates _ (cnotPairs_disj hct)]
  ext1
  · funext ⟨b', s⟩
    simp only [hgpLogicalEmbed, MonoidHom.coe_mk, OneHom.coe_mk, List.map_map, Function.comp_def,
      Finset.sum_map_toList, GenPauli.X_x, Pi.single_apply]
    simp_rw [AFT.FoldCode.sum_ite_blk univ t]
    simp only [Finset.mem_univ, and_true, Prod.mk.injEq]
    by_cases hbt : b' = t
    · subst hbt
      simp only [ite_true]
      simp_rw [add_mul, Finset.sum_add_distrib]
    · simp only [hbt, ite_false, add_zero]
  · funext p
    simp [hgpLogicalEmbed, GenPauli.X_z, AFT.FoldCode.sum_ite_blk]
  · rfl

omit [LinearOrder r] [LinearOrder n] in
/-- **Exact signed transversal `CNOT` on canonical logical `Z`** (phase `+1`). -/
theorem apply_cnotLayerGates_logicalZ (hI : (LinearCode.ofCheck H).IsInfoSet I)
    {c t : Fin B} (hct : c ≠ t) (b : Fin B) (q : I × I) :
    CliffordCircuit.apply (AFT.FoldCode.cnotLayerGates (ι := (n × n) ⊕ (r × r)) c t)
        (hgpLogicalEmbed hI B (GenPauli.Z (b, q))) =
      hgpLogicalEmbed hI B (CliffordCircuit.apply (AFT.FoldCode.cnotLayerGates (ι := I × I) c t)
        (GenPauli.Z (b, q))) := by
  rw [AFT.FoldCode.cnotLayerGates, AFT.FoldCode.cnotLayerGates,
    LOp.apply_cnotGates _ (cnotPairs_disj hct), LOp.apply_cnotGates _ (cnotPairs_disj hct)]
  ext1
  · funext p
    simp [hgpLogicalEmbed, GenPauli.Z_x, AFT.FoldCode.sum_ite_blk]
  · funext ⟨b', s⟩
    simp only [hgpLogicalEmbed, MonoidHom.coe_mk, OneHom.coe_mk, List.map_map, Function.comp_def,
      Finset.sum_map_toList, GenPauli.Z_z, Pi.single_apply]
    simp_rw [AFT.FoldCode.sum_ite_blk univ c]
    simp only [Finset.mem_univ, and_true, Prod.mk.injEq]
    by_cases hbc : b' = c
    · subst hbc
      simp only [ite_true]
      simp_rw [add_mul, Finset.sum_add_distrib]
    · simp only [hbc, ite_false, add_zero]
  · rfl

/-- **Exact signed fold-transversal H-SWAP on canonical logical `X`**:
`X̄_{b', q} ↦ Z̄_{b, q.swap}` if `b' = b` (exact `+1` sign) and `X̄_{b', q}` otherwise. -/
theorem apply_foldHGates_logicalX (hI : (LinearCode.ofCheck H).IsInfoSet I) (b b' : Fin B)
    (q : I × I) :
    CliffordCircuit.apply ((hgpFoldCode H zLog piv hpiv).foldHGates b)
        (hgpLogicalEmbed hI B (GenPauli.X (b', q))) =
      if b' = b then hgpLogicalEmbed hI B (GenPauli.Z (b, q.swap))
      else hgpLogicalEmbed hI B (GenPauli.X (b', q)) := by
  rw [AFT.FoldCode.foldHGates, LOp.apply_append, AFT.FoldCode.apply_swapGates,
    LOp.apply_hadGates _ ((Finset.nodup_toList _).map fun _ _ h => congrArg Prod.snd h)]
  have hmem : ∀ p : Fin B × ((n × n) ⊕ (r × r)),
      p ∈ (univ : Finset ((n × n) ⊕ (r × r))).toList.map (fun s => (b, s)) ↔ p.1 = b :=
    fun p => by
      constructor
      · intro hp; obtain ⟨s, -, rfl⟩ := List.mem_map.1 hp; rfl
      · intro hp; exact List.mem_map.2 ⟨p.2, by simp, by rw [← hp]⟩
  rw [hgpLogicalEmbed_X]
  by_cases hbb : b' = b
  · subst hbb
    simp only [ite_true]
    rw [hgpLogicalEmbed_Z]
    ext1
    · funext ⟨c, s⟩
      by_cases hc : c = b' <;> simp [hc, hmem]
    · funext ⟨c, s⟩
      by_cases hc : c = b'
      · subst hc
        simp only [ite_true, hmem, hgpFoldCode]
        exact congrFun (hgpCanonicalX_comp_transpose hI q) s
      · simp [hc, hmem]
    · simp only [zero_add]
      exact List.sum_eq_zero fun a ha => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
        simp
  · simp only [hbb, ite_false]
    ext1
    · funext ⟨c, s⟩
      by_cases hc : c = b
      · subst hc; simp [hmem, Ne.symm hbb]
      · simp [hc, hmem]
    · funext ⟨c, s⟩
      by_cases hc : c = b
      · subst hc; simp [hmem, Ne.symm hbb]
      · simp [hc, hmem]
    · simp only [zero_add]
      exact List.sum_eq_zero fun a ha => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
        simp

/-- **Exact signed fold-transversal H-SWAP on canonical logical `Z`**:
`Z̄_{b', q} ↦ X̄_{b, q.swap}` if `b' = b` (exact `+1` sign) and `Z̄_{b', q}` otherwise. -/
theorem apply_foldHGates_logicalZ (hI : (LinearCode.ofCheck H).IsInfoSet I) (b b' : Fin B)
    (q : I × I) :
    CliffordCircuit.apply ((hgpFoldCode H zLog piv hpiv).foldHGates b)
        (hgpLogicalEmbed hI B (GenPauli.Z (b', q))) =
      if b' = b then hgpLogicalEmbed hI B (GenPauli.X (b, q.swap))
      else hgpLogicalEmbed hI B (GenPauli.Z (b', q)) := by
  rw [AFT.FoldCode.foldHGates, LOp.apply_append, AFT.FoldCode.apply_swapGates,
    LOp.apply_hadGates _ ((Finset.nodup_toList _).map fun _ _ h => congrArg Prod.snd h)]
  have hmem : ∀ p : Fin B × ((n × n) ⊕ (r × r)),
      p ∈ (univ : Finset ((n × n) ⊕ (r × r))).toList.map (fun s => (b, s)) ↔ p.1 = b :=
    fun p => by
      constructor
      · intro hp; obtain ⟨s, -, rfl⟩ := List.mem_map.1 hp; rfl
      · intro hp; exact List.mem_map.2 ⟨p.2, by simp, by rw [← hp]⟩
  rw [hgpLogicalEmbed_Z]
  by_cases hbb : b' = b
  · subst hbb
    simp only [ite_true]
    rw [hgpLogicalEmbed_X]
    ext1
    · funext ⟨c, s⟩
      by_cases hc : c = b'
      · subst hc
        simp only [ite_true, hmem, hgpFoldCode]
        exact congrFun (hgpCanonicalZ_comp_transpose hI q) s
      · simp [hc, hmem]
    · funext ⟨c, s⟩
      by_cases hc : c = b' <;> simp [hc, hmem]
    · simp only [zero_add]
      exact List.sum_eq_zero fun a ha => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
        simp
  · simp only [hbb, ite_false]
    ext1
    · funext ⟨c, s⟩
      by_cases hc : c = b
      · subst hc; simp [hmem, Ne.symm hbb]
      · simp [hc, hmem]
    · funext ⟨c, s⟩
      by_cases hc : c = b
      · subst hc; simp [hmem, Ne.symm hbb]
      · simp [hc, hmem]
    · simp only [zero_add]
      exact List.sum_eq_zero fun a ha => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
        simp

/-- **Exact signed fold-transversal H-SWAP on canonical logical `Y`**:
`Ȳ_{b', q} ↦ -Ȳ_{b, q.swap}` if `b' = b` (exact `-1` sign, matching `H Y H = -Y`). -/
theorem apply_foldHGates_logicalY (hI : (LinearCode.ofCheck H).IsInfoSet I) (b b' : Fin B)
    (q : I × I) :
    CliffordCircuit.apply ((hgpFoldCode H zLog piv hpiv).foldHGates b)
        (hgpLogicalEmbed hI B (Pauli.Y (b', q))) =
      if b' = b then -(hgpLogicalEmbed hI B (Pauli.Y (b, q.swap)))
      else hgpLogicalEmbed hI B (Pauli.Y (b', q)) := by
  have hY : ∀ (c : Fin B) (q' : I × I),
      Pauli.Y (c, q') = GenPauli.scalar 1 * GenPauli.X (c, q') * GenPauli.Z (c, q') := by
    intro c q'
    ext1
    · funext x; simp [Pauli.Y]
    · funext x; simp [Pauli.Y]
    · simp [Pauli.Y]
  rw [hY b' q, map_mul, map_mul, hgpLogicalEmbed_scalar,
    JointCircuit.apply_mul, JointCircuit.apply_mul,
    ← CliffordCircuit.toPauliAut_apply, PauliAut.apply_scalar,
    apply_foldHGates_logicalX, apply_foldHGates_logicalZ]
  by_cases hbb : b' = b
  · subst hbb
    simp only [ite_true]
    rw [← hgpLogicalEmbed_scalar hI B 1, ← map_mul, ← map_mul]
    have hcomm : GenPauli.scalar (1 : ZMod 4) * GenPauli.Z (b', q.swap) * GenPauli.X (b', q.swap) =
        -(Pauli.Y (b', q.swap)) := by
      ext1
      · funext x; simp [Pauli.Y]
      · funext x; simp [Pauli.Y]
      · simp [Pauli.Y, GenPauli.mul_phase, F2.toPhase_one]
    rw [hcomm]
    ext1
    · funext p; rfl
    · funext p; rfl
    · rfl
  · simp [hbb]

/-- **Exact signed fold-transversal CZ-S on canonical logical `Z`**: fixes every `Z̄_{b', q}`
with phase `+1`. -/
theorem apply_foldSGatesB_logicalZ (hI : (LinearCode.ofCheck H).IsInfoSet I) (b b' : Fin B)
    (q : I × I) :
    CliffordCircuit.apply ((hgpFoldCode H zLog piv hpiv).foldSGatesB b)
        (hgpLogicalEmbed hI B (GenPauli.Z (b', q))) =
      hgpLogicalEmbed hI B (GenPauli.Z (b', q)) := by
  have hdiag := (hgpFoldCode H zLog piv hpiv).isDiag_foldSGatesB b
  obtain ⟨hx, hz⟩ := apply_diagGates _ hdiag (hgpLogicalEmbed hI B (GenPauli.Z (b', q)))
  have hph := apply_diagGates_phase _ hdiag (hgpLogicalEmbed hI B (GenPauli.Z (b', q)))
  rw [hgpLogicalEmbed_Z] at hx hz hph ⊢
  ext1
  · exact hx
  · rw [hz]
    funext p
    simp [(hgpFoldCode H zLog piv hpiv).sum_diagZ_foldSGatesB]
  · rw [hph, (hgpFoldCode H zLog piv hpiv).sum_diagPh_foldSGatesB]
    simp

omit [Fintype r] [DecidableEq r] [LinearOrder r] [LinearOrder n] in
/-- A canonical `X`-logical `X̄_{i,j}` never contains an off-diagonal pair `{s, τ s}`. -/
private theorem hgpCanonicalX_mul_transpose (hI : (LinearCode.ofCheck H).IsInfoSet I) (q : I × I)
    (s : (n × n) ⊕ (r × r)) (hs : transpose r n s ≠ s) :
    hgpCanonicalX hI hI q s * hgpCanonicalX hI hI q (transpose r n s) = 0 := by
  rcases s with ⟨a, c⟩ | ⟨a, c⟩
  · have hac : a ≠ c := fun e => hs (by subst e; rfl)
    simp only [hgpCanonicalX, hgpLogicalX, transpose_inl]
    by_cases h : a = q.1.val
    · subst h; simp [Ne.symm hac]
    · simp [h]
  · simp [hgpCanonicalX, hgpLogicalX]

omit [Fintype r] [DecidableEq r] [LinearOrder r] [LinearOrder n] in
/-- On the diagonal of the `n × n` sublattice, `X̄_{i,j}` hits only `(i, i)`, with value
`δ_{i,j}`. -/
private theorem sum_val_hgpCanonicalX_inl_diag (hI : (LinearCode.ofCheck H).IsInfoSet I)
    (q : I × I) :
    ∑ a : n, ((hgpCanonicalX hI hI q (Sum.inl (a, a))).val : ZMod 4) =
      if q.1 = q.2 then 1 else 0 := by
  rw [Finset.sum_eq_single q.1.val]
  · simp only [hgpCanonicalX, hgpLogicalX, Sum.elim_inl, ite_true]
    rw [LinearCode.infoVec_apply hI q.2 q.1]
    by_cases h : q.1 = q.2
    · simp [h]; rfl
    · simp [h]
  · intro a _ ha
    simp [hgpCanonicalX, hgpLogicalX, ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact signed fold-transversal CZ-S on canonical logical `X`**:
* on another block `b' ≠ b`, fixes `X̄_{b', q}` with `+1`;
* on an off-diagonal logical qubit `q.1 ≠ q.2` of block `b`,
  `X̄_{b, q} ↦ X̄_{b, q} Z̄_{b, q.swap}` (exact `+1` sign);
* on a diagonal logical qubit `q.1 = q.2` of block `b`, `X̄_{b, q} ↦ Ȳ_{b, q}` (exact `+1`
  sign, logical `S` rather than `S†`). -/
theorem apply_foldSGatesB_logicalX (hI : (LinearCode.ofCheck H).IsInfoSet I) (b b' : Fin B)
    (q : I × I) :
    CliffordCircuit.apply ((hgpFoldCode H zLog piv hpiv).foldSGatesB b)
        (hgpLogicalEmbed hI B (GenPauli.X (b', q))) =
      if b' = b then
        if q.1 = q.2 then hgpLogicalEmbed hI B (Pauli.Y (b, q))
        else hgpLogicalEmbed hI B (GenPauli.X (b, q) * GenPauli.Z (b, q.swap))
      else hgpLogicalEmbed hI B (GenPauli.X (b', q)) := by
  set Q := hgpFoldCode H zLog piv hpiv
  have hdiag := Q.isDiag_foldSGatesB b
  obtain ⟨hx, hz⟩ := apply_diagGates _ hdiag (hgpLogicalEmbed hI B (GenPauli.X (b', q)))
  have hph := apply_diagGates_phase _ hdiag (hgpLogicalEmbed hI B (GenPauli.X (b', q)))
  have hz' : (CliffordCircuit.apply (Q.foldSGatesB b)
      (hgpLogicalEmbed hI B (GenPauli.X (b', q)))).z =
      fun p => if p.1 = b ∧ b' = b then hgpCanonicalZ hI hI q.swap p.2 else 0 := by
    rw [hz, hgpLogicalEmbed_X]
    funext ⟨c, s⟩
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, Q.sum_diagZ_foldSGatesB]
    by_cases hc : c = b
    · subst hc
      by_cases hbb : b' = c
      · subst hbb
        simp only [ite_true, and_self, Q, hgpFoldCode]
        exact congrFun (hgpCanonicalX_comp_transpose hI q) s
      · simp [Ne.symm hbb, hbb]
    · simp [hc]
  have hph' : (CliffordCircuit.apply (Q.foldSGatesB b)
      (hgpLogicalEmbed hI B (GenPauli.X (b', q)))).phase =
      if b' = b ∧ q.1 = q.2 then 1 else 0 := by
    rw [hph, hgpLogicalEmbed_X, Q.sum_diagPh_foldSGatesB]
    simp only [zero_add]
    by_cases hbb : b' = b
    · subst hbb
      have hfix : Q.fixedPts = univ.filter fun s => transpose r n s = s := rfl
      have hneg : ∑ s ∈ Q.fixedNeg, ((hgpCanonicalX hI hI q s).val : ZMod 4) = 0 := by
        have hfn : Q.fixedNeg = (univ.filter fun s => transpose r n s = s).filter
            fun s => Sum.elim (fun _ => true) (fun _ => false) s = false := by
          rw [Finset.filter_filter]; rfl
        rw [hfn, Finset.sum_filter, sum_fixed_transpose]
        simp [hgpCanonicalX, hgpLogicalX]
      have hpair : ∑ s ∈ Q.reps,
          F2.toPhase (hgpCanonicalX hI hI q s * hgpCanonicalX hI hI q (Q.σ s)) = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hne : transpose r n s ≠ s := (Q.mem_reps.1 hs).1
        change F2.toPhase (hgpCanonicalX hI hI q s *
          hgpCanonicalX hI hI q (transpose r n s)) = 0
        rw [hgpCanonicalX_mul_transpose hI q s hne, map_zero]
      have h1 : ∑ s ∈ Q.fixedPts,
          ((if b' = b' then hgpCanonicalX hI hI q s else 0).val : ZMod 4) =
          if q.1 = q.2 then 1 else 0 := by
        simp only [ite_true, hfix, sum_fixed_transpose]
        rw [sum_val_hgpCanonicalX_inl_diag hI q]
        have hr0 : ∑ c : r, ((hgpCanonicalX hI hI q (Sum.inr (c, c))).val : ZMod 4) = 0 := by
          simp [hgpCanonicalX, hgpLogicalX]
        rw [hr0, add_zero]
      have h2 : ∑ s ∈ Q.fixedNeg,
          ((if b' = b' then hgpCanonicalX hI hI q s else 0).val : ZMod 4) = 0 := by
        simpa using hneg
      have h3 : ∑ s ∈ Q.reps,
          F2.toPhase ((if b' = b' then hgpCanonicalX hI hI q s else 0) *
            (if b' = b' then hgpCanonicalX hI hI q (Q.σ s) else 0)) = 0 := by
        simpa using hpair
      rw [h1, h2, h3]
      by_cases hq : q.1 = q.2 <;> simp [hq]
    · have h1 : ∑ s ∈ Q.fixedPts,
          ((if b = b' then hgpCanonicalX hI hI q s else 0).val : ZMod 4) = 0 := by
        simp [Ne.symm hbb]
      have h2 : ∑ s ∈ Q.fixedNeg,
          ((if b = b' then hgpCanonicalX hI hI q s else 0).val : ZMod 4) = 0 := by
        simp [Ne.symm hbb]
      have h3 : ∑ s ∈ Q.reps,
          F2.toPhase ((if b = b' then hgpCanonicalX hI hI q s else 0) *
            (if b = b' then hgpCanonicalX hI hI q (Q.σ s) else 0)) = 0 := by
        simp [Ne.symm hbb]
      rw [h1, h2, h3]
      simp [hbb]
  by_cases hbb : b' = b
  · subst hbb
    simp only [ite_true, true_and] at hz' hph' ⊢
    by_cases hq : q.1 = q.2
    · have hswap : q.swap = q := Prod.ext hq.symm hq
      simp only [hq, ite_true]
      have hY : hgpLogicalEmbed hI B (Pauli.Y (b', q)) =
          ⟨fun p => if p.1 = b' then hgpCanonicalX hI hI q p.2 else 0,
           fun p => if p.1 = b' then hgpCanonicalZ hI hI q p.2 else 0, 1⟩ := by
        have hYeq : Pauli.Y (b', q) =
            GenPauli.scalar 1 * GenPauli.X (b', q) * GenPauli.Z (b', q) := by
          ext1 <;> [funext x; funext x; skip] <;> simp [Pauli.Y]
        rw [hYeq, map_mul, map_mul, hgpLogicalEmbed_scalar, hgpLogicalEmbed_X, hgpLogicalEmbed_Z]
        ext1
        · funext p; simp
        · funext p; simp
        · simp [GenPauli.mul_phase]
      rw [hY]
      ext1
      · rw [hx, hgpLogicalEmbed_X]
      · rw [hz', hswap]; simp only [and_true]
      · simp [hph', hq]
    · simp only [hq, ite_false]
      ext1
      · rw [hx, map_mul, hgpLogicalEmbed_X, hgpLogicalEmbed_Z]; funext p; simp
      · rw [hz', map_mul, hgpLogicalEmbed_X, hgpLogicalEmbed_Z]; funext p; simp
      · rw [hph', map_mul, hgpLogicalEmbed_X, hgpLogicalEmbed_Z]
        simp [hq, GenPauli.mul_phase]
  · simp only [hbb, ite_false, and_false, false_and] at hz' hph' ⊢
    ext1
    · exact hx
    · rw [hz', hgpLogicalEmbed_X]; rfl
    · rw [hph', hgpLogicalEmbed_X]

/-- Exact signed CZ-S on a diagonal canonical logical `X`: `X̄_{b,(i,i)} ↦ Ȳ_{b,(i,i)}`. -/
theorem apply_foldSGatesB_logicalX_diag (hI : (LinearCode.ofCheck H).IsInfoSet I) (b : Fin B)
    (i : I) :
    CliffordCircuit.apply ((hgpFoldCode H zLog piv hpiv).foldSGatesB b)
        (hgpLogicalEmbed hI B (GenPauli.X (b, (i, i)))) =
      hgpLogicalEmbed hI B (Pauli.Y (b, (i, i))) := by
  simpa using apply_foldSGatesB_logicalX zLog piv hpiv hI b b (i, i)

/-- Exact signed CZ-S on an off-diagonal canonical logical `X`:
`X̄_{b,(i,j)} ↦ X̄_{b,(i,j)} Z̄_{b,(j,i)}` (exact `+1` sign) for `i ≠ j`. -/
theorem apply_foldSGatesB_logicalX_offDiag (hI : (LinearCode.ofCheck H).IsInfoSet I) (b : Fin B)
    {i j : I} (hij : i ≠ j) :
    CliffordCircuit.apply ((hgpFoldCode H zLog piv hpiv).foldSGatesB b)
        (hgpLogicalEmbed hI B (GenPauli.X (b, (i, j)))) =
      hgpLogicalEmbed hI B (GenPauli.X (b, (i, j)) * GenPauli.Z (b, (j, i))) := by
  simpa [hij] using apply_foldSGatesB_logicalX zLog piv hpiv hI b b (i, j)

/-- Exact signed CZ-S on a diagonal canonical logical `Y`: `Ȳ_{b,(i,i)} ↦ -X̄_{b,(i,i)}`
(matching `S Y S† = -X`). -/
theorem apply_foldSGatesB_logicalY_diag (hI : (LinearCode.ofCheck H).IsInfoSet I) (b : Fin B)
    (i : I) :
    CliffordCircuit.apply ((hgpFoldCode H zLog piv hpiv).foldSGatesB b)
        (hgpLogicalEmbed hI B (Pauli.Y (b, (i, i)))) =
      -(hgpLogicalEmbed hI B (GenPauli.X (b, (i, i)))) := by
  have hYeq : Pauli.Y (b, (i, i)) =
      GenPauli.scalar 1 * GenPauli.X (b, (i, i)) * GenPauli.Z (b, (i, i)) := by
    ext1 <;> [funext x; funext x; skip] <;> simp [Pauli.Y]
  rw [hYeq, map_mul, map_mul, hgpLogicalEmbed_scalar,
    JointCircuit.apply_mul, JointCircuit.apply_mul,
    ← CliffordCircuit.toPauliAut_apply, PauliAut.apply_scalar,
    apply_foldSGatesB_logicalX_diag, apply_foldSGatesB_logicalZ,
    ← hgpLogicalEmbed_scalar hI B 1, ← map_mul, ← map_mul]
  have hYZ : GenPauli.scalar (1 : ZMod 4) * Pauli.Y (b, (i, i)) * GenPauli.Z (b, (i, i)) =
      -(GenPauli.X (b, (i, i))) := by
    ext1
    · funext x; simp [Pauli.Y]
    · funext x; simp [Pauli.Y, CharTwo.add_self_eq_zero]
    · simp only [Pauli.Y, GenPauli.mul_phase, GenPauli.scalar_phase, GenPauli.scalar_z,
        GenPauli.Z_phase, GenPauli.Z_x, GenPauli.neg_phase, GenPauli.X_phase,
        zero_dotProduct, dotProduct_zero, map_zero, add_zero]
      decide
  rw [hYZ]
  ext1
  · funext p; rfl
  · funext p; rfl
  · rfl

/-! ### Exact logical-side actions of `logicalFoldCode` and full intertwining theorem -/

omit [Fintype n] in
/-- The logical `foldHGates` acts on logical `X_{b', q}` by `Z_{b, q.swap}` on block `b`. -/
theorem apply_logical_foldHGates_X (b b' : Fin B) (q : I × I) :
    CliffordCircuit.apply ((logicalFoldCode I).foldHGates b) (GenPauli.X (b', q)) =
      if b' = b then GenPauli.Z (b, q.swap) else GenPauli.X (b', q) := by
  rw [AFT.FoldCode.foldHGates, LOp.apply_append, AFT.FoldCode.apply_swapGates,
    LOp.apply_hadGates _ ((Finset.nodup_toList _).map fun _ _ h => congrArg Prod.snd h)]
  have hmem : ∀ p : Fin B × (I × I),
      p ∈ (univ : Finset (I × I)).toList.map (fun s => (b, s)) ↔ p.1 = b := fun p => by
    constructor
    · intro hp; obtain ⟨s, -, rfl⟩ := List.mem_map.1 hp; rfl
    · intro hp; exact List.mem_map.2 ⟨p.2, by simp, by rw [← hp]⟩
  by_cases hbb : b' = b
  · subst hbb
    simp only [ite_true]
    ext1
    · funext ⟨c, s⟩
      by_cases hc : c = b' <;> simp [hc, hmem]
    · funext ⟨c, s⟩
      by_cases hc : c = b'
      · subst hc
        simp only [ite_true, hmem, logicalFoldCode, GenPauli.X_x, GenPauli.Z_z, Pi.single_apply,
          Prod.mk.injEq, true_and]
        have : s.swap = q ↔ s = q.swap := by
          rcases s with ⟨s₁, s₂⟩; rcases q with ⟨q₁, q₂⟩
          simp [Prod.swap, and_comm]
        simp [this]
      · simp [hc, hmem]
    · simp only [GenPauli.X_phase, zero_add, GenPauli.Z_phase]
      exact List.sum_eq_zero fun a ha => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
        simp
  · simp only [hbb, ite_false]
    ext1
    · funext ⟨c, s⟩
      by_cases hc : c = b
      · subst hc; simp [hmem, Ne.symm hbb]
      · simp [hc, hmem]
    · funext ⟨c, s⟩
      by_cases hc : c = b
      · subst hc; simp [hmem, Ne.symm hbb]
      · simp [hc, hmem]
    · simp only [GenPauli.X_phase, zero_add]
      exact List.sum_eq_zero fun a ha => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
        simp

omit [Fintype n] in
/-- The logical `foldHGates` acts on logical `Z_{b', q}` by `X_{b, q.swap}` on block `b`. -/
theorem apply_logical_foldHGates_Z (b b' : Fin B) (q : I × I) :
    CliffordCircuit.apply ((logicalFoldCode I).foldHGates b) (GenPauli.Z (b', q)) =
      if b' = b then GenPauli.X (b, q.swap) else GenPauli.Z (b', q) := by
  rw [AFT.FoldCode.foldHGates, LOp.apply_append, AFT.FoldCode.apply_swapGates,
    LOp.apply_hadGates _ ((Finset.nodup_toList _).map fun _ _ h => congrArg Prod.snd h)]
  have hmem : ∀ p : Fin B × (I × I),
      p ∈ (univ : Finset (I × I)).toList.map (fun s => (b, s)) ↔ p.1 = b := fun p => by
    constructor
    · intro hp; obtain ⟨s, -, rfl⟩ := List.mem_map.1 hp; rfl
    · intro hp; exact List.mem_map.2 ⟨p.2, by simp, by rw [← hp]⟩
  by_cases hbb : b' = b
  · subst hbb
    simp only [ite_true]
    ext1
    · funext ⟨c, s⟩
      by_cases hc : c = b'
      · subst hc
        simp only [ite_true, hmem, logicalFoldCode, GenPauli.Z_z, GenPauli.X_x, Pi.single_apply,
          Prod.mk.injEq, true_and]
        have : s.swap = q ↔ s = q.swap := by
          rcases s with ⟨s₁, s₂⟩; rcases q with ⟨q₁, q₂⟩
          simp [Prod.swap, and_comm]
        simp [this]
      · simp [hc, hmem]
    · funext ⟨c, s⟩
      by_cases hc : c = b' <;> simp [hc, hmem]
    · simp only [GenPauli.Z_phase, zero_add, GenPauli.X_phase]
      exact List.sum_eq_zero fun a ha => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
        simp
  · simp only [hbb, ite_false]
    ext1
    · funext ⟨c, s⟩
      by_cases hc : c = b
      · subst hc; simp [hmem, Ne.symm hbb]
      · simp [hc, hmem]
    · funext ⟨c, s⟩
      by_cases hc : c = b
      · subst hc; simp [hmem, Ne.symm hbb]
      · simp [hc, hmem]
    · simp only [GenPauli.Z_phase, zero_add]
      exact List.sum_eq_zero fun a ha => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
        simp

omit [Fintype n] in
/-- The logical `foldSGatesB` fixes every logical `Z_{b', q}`. -/
theorem apply_logical_foldSGatesB_Z (b b' : Fin B) (q : I × I) :
    CliffordCircuit.apply ((logicalFoldCode I).foldSGatesB b) (GenPauli.Z (b', q)) =
      GenPauli.Z (b', q) := by
  have hdiag := (logicalFoldCode I).isDiag_foldSGatesB b
  obtain ⟨hx, hz⟩ := apply_diagGates _ hdiag (GenPauli.Z (b', q))
  have hph := apply_diagGates_phase _ hdiag (GenPauli.Z (b', q))
  ext1
  · exact hx
  · rw [hz]
    funext p
    simp [(logicalFoldCode I).sum_diagZ_foldSGatesB]
  · rw [hph, (logicalFoldCode I).sum_diagPh_foldSGatesB]
    simp

omit [Fintype n] in
/-- The logical `foldSGatesB` sends logical `X_{b, q}` to `Y_{b, q}` on the diagonal (`q.1 = q.2`)
and to `X_{b, q} * Z_{b, q.swap}` off the diagonal (`q.1 ≠ q.2`). -/
theorem apply_logical_foldSGatesB_X (b b' : Fin B) (q : I × I) :
    CliffordCircuit.apply ((logicalFoldCode I).foldSGatesB b) (GenPauli.X (b', q)) =
      if b' = b then
        if q.1 = q.2 then Pauli.Y (b, q)
        else GenPauli.X (b, q) * GenPauli.Z (b, q.swap)
      else GenPauli.X (b', q) := by
  set Q := logicalFoldCode I
  have hdiag := Q.isDiag_foldSGatesB b
  obtain ⟨hx, hz⟩ := apply_diagGates _ hdiag (GenPauli.X (b', q))
  have hph := apply_diagGates_phase _ hdiag (GenPauli.X (b', q))
  have hz' : (CliffordCircuit.apply (Q.foldSGatesB b) (GenPauli.X (b', q))).z =
      fun p => if b' = b ∧ p = (b, q.swap) then 1 else 0 := by
    rw [hz]
    funext ⟨c, s⟩
    simp only [Pi.add_apply, GenPauli.X_z, Pi.zero_apply, zero_add, Q.sum_diagZ_foldSGatesB,
      GenPauli.X_x, Pi.single_apply, Prod.mk.injEq]
    by_cases hc : c = b
    · subst hc
      by_cases hbb : b' = c
      · subst hbb
        simp only [ite_true, true_and, Q, logicalFoldCode]
        have : s.swap = q ↔ s = q.swap := by
          rcases s with ⟨s₁, s₂⟩; rcases q with ⟨q₁, q₂⟩
          simp [Prod.swap, and_comm]
        simp [this]
      · simp [Ne.symm hbb, hbb]
    · simp [hc]
  have hph' : (CliffordCircuit.apply (Q.foldSGatesB b) (GenPauli.X (b', q))).phase =
      if b' = b ∧ q.1 = q.2 then 1 else 0 := by
    rw [hph, Q.sum_diagPh_foldSGatesB]
    simp only [GenPauli.X_phase, zero_add]
    have hfn : Q.fixedNeg = ∅ := by
      ext s; simp [Q, AFT.FoldCode.fixedNeg, logicalFoldCode]
    have hpair : ∑ s ∈ Q.reps,
        F2.toPhase ((GenPauli.X (b', q) : Pauli (Fin B × (I × I))).x (b, s) *
          (GenPauli.X (b', q) : Pauli (Fin B × (I × I))).x (b, Q.σ s)) = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      have hne : s.swap ≠ s := (Q.mem_reps.1 hs).1
      simp only [GenPauli.X_x, Pi.single_apply, Prod.mk.injEq, Q, logicalFoldCode]
      by_cases h1 : b = b' ∧ s = q
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hne]
      · simp [h1]
    rw [hfn, Finset.sum_empty, mul_zero, add_zero, hpair, add_zero]
    by_cases hbb : b' = b
    · subst hbb
      by_cases hq : q.1 = q.2
      · have hqfix : q ∈ Q.fixedPts := by
          simp only [Q, AFT.FoldCode.fixedPts, Finset.mem_filter, Finset.mem_univ, true_and,
            logicalFoldCode]
          exact Prod.ext hq.symm hq
        rw [Finset.sum_eq_single q]
        · simp [hq]; rfl
        · intro s _ hne; simp [hne]
        · intro h; exact absurd hqfix h
      · have hqnot : q ∉ Q.fixedPts := by
          simp only [Q, AFT.FoldCode.fixedPts, Finset.mem_filter, Finset.mem_univ, true_and,
            logicalFoldCode]
          intro he
          exact hq (congrArg Prod.fst he).symm
        have hzero : ∑ s ∈ Q.fixedPts,
            (((GenPauli.X (b', q) : Pauli (Fin B × (I × I))).x (b', s)).val : ZMod 4) = 0 :=
          Finset.sum_eq_zero fun s hs => by
            have hne : s ≠ q := fun he => hqnot (he ▸ hs)
            simp [hne]
        rw [hzero]
        simp [hq]
    · have hzero : ∑ s ∈ Q.fixedPts,
          (((GenPauli.X (b', q) : Pauli (Fin B × (I × I))).x (b, s)).val : ZMod 4) = 0 :=
        Finset.sum_eq_zero fun s _ => by simp [Ne.symm hbb]
      rw [hzero]
      simp [hbb]
  by_cases hbb : b' = b
  · subst hbb
    simp only [ite_true, true_and] at hz' hph' ⊢
    by_cases hq : q.1 = q.2
    · have hswap : q.swap = q := Prod.ext hq.symm hq
      simp only [hq, ite_true]
      ext1
      · exact hx
      · rw [hz', hswap]
        funext p; simp [Pauli.Y, Pi.single_apply]
      · simp [hph', hq, Pauli.Y]
    · simp only [hq, ite_false]
      ext1
      · rw [hx]; funext p; simp
      · rw [hz']; funext p; simp [Pi.single_apply]
      · simp [hph', hq, GenPauli.mul_phase]
  · simp only [hbb, ite_false, false_and] at hz' hph' ⊢
    ext1
    · exact hx
    · exact hz'
    · exact hph'

/-- **Exact signed physical-to-logical intertwining for every layer** (arXiv:2407.18490,
Fig. `fig:Clifford_circuits`(a)–(b), Table `tab:HGP_gadgets`): for every layer `L` (transversal
`CNOT`, fold-transversal H-SWAP, or fold-transversal CZ-S) and EVERY signed logical Pauli operator
`P : Pauli (Fin B × (I × I))`, physical conjugation by
`(hgpFoldCode H zLog piv hpiv).layerGates L` equals the embedded image of the exact signed
logical conjugation by `(logicalFoldCode I).layerGates L` — with zero residual logical Pauli
corrections. -/
theorem apply_layerGates_hgpLogicalEmbed (hI : (LinearCode.ofCheck H).IsInfoSet I)
    (L : AFT.JLayer B) (P : Pauli (Fin B × (I × I))) :
    CliffordCircuit.apply ((hgpFoldCode H zLog piv hpiv).layerGates L)
        (hgpLogicalEmbed hI B P) =
      hgpLogicalEmbed hI B (CliffordCircuit.apply ((logicalFoldCode I).layerGates L) P) := by
  let physHom :
      Pauli (Fin B × ((n × n) ⊕ (r × r))) →* Pauli (Fin B × ((n × n) ⊕ (r × r))) :=
    MonoidHom.mk' (CliffordCircuit.apply ((hgpFoldCode H zLog piv hpiv).layerGates L))
      (JointCircuit.apply_mul _)
  let logHom : Pauli (Fin B × (I × I)) →* Pauli (Fin B × (I × I)) :=
    MonoidHom.mk' (CliffordCircuit.apply ((logicalFoldCode I).layerGates L))
      (JointCircuit.apply_mul _)
  let f : Pauli (Fin B × (I × I)) →* Pauli (Fin B × ((n × n) ⊕ (r × r))) :=
    physHom.comp (hgpLogicalEmbed hI B)
  let g : Pauli (Fin B × (I × I)) →* Pauli (Fin B × ((n × n) ⊕ (r × r))) :=
    (hgpLogicalEmbed hI B).comp logHom
  suffices hfg : f = g from DFunLike.congr_fun hfg P
  refine Pauli.hom_ext ?_ ?_ ?_
  · change CliffordCircuit.apply ((hgpFoldCode H zLog piv hpiv).layerGates L)
        (hgpLogicalEmbed hI B (GenPauli.scalar 1)) =
      hgpLogicalEmbed hI B
        (CliffordCircuit.apply ((logicalFoldCode I).layerGates L) (GenPauli.scalar 1))
    rw [hgpLogicalEmbed_scalar, ← CliffordCircuit.toPauliAut_apply,
      ← CliffordCircuit.toPauliAut_apply, PauliAut.apply_scalar, PauliAut.apply_scalar,
      hgpLogicalEmbed_scalar]
  · rintro ⟨b', q⟩
    change CliffordCircuit.apply ((hgpFoldCode H zLog piv hpiv).layerGates L)
        (hgpLogicalEmbed hI B (GenPauli.X (b', q))) =
      hgpLogicalEmbed hI B
        (CliffordCircuit.apply ((logicalFoldCode I).layerGates L) (GenPauli.X (b', q)))
    cases L with
    | cnot c t hct =>
      exact apply_cnotLayerGates_logicalX hI hct b' q
    | foldH b =>
      rw [AFT.FoldCode.layerGates, AFT.FoldCode.layerGates,
        apply_foldHGates_logicalX, apply_logical_foldHGates_X]
      split_ifs <;> rfl
    | foldS b =>
      rw [AFT.FoldCode.layerGates, AFT.FoldCode.layerGates,
        apply_foldSGatesB_logicalX, apply_logical_foldSGatesB_X]
      split_ifs <;> rfl
  · rintro ⟨b', q⟩
    change CliffordCircuit.apply ((hgpFoldCode H zLog piv hpiv).layerGates L)
        (hgpLogicalEmbed hI B (GenPauli.Z (b', q))) =
      hgpLogicalEmbed hI B
        (CliffordCircuit.apply ((logicalFoldCode I).layerGates L) (GenPauli.Z (b', q)))
    cases L with
    | cnot c t hct =>
      exact apply_cnotLayerGates_logicalZ hI hct b' q
    | foldH b =>
      rw [AFT.FoldCode.layerGates, AFT.FoldCode.layerGates,
        apply_foldHGates_logicalZ, apply_logical_foldHGates_Z]
      split_ifs <;> rfl
    | foldS b =>
      rw [AFT.FoldCode.layerGates, AFT.FoldCode.layerGates,
        apply_foldSGatesB_logicalZ, apply_logical_foldSGatesB_Z]

/-- **Exact signed physical-to-logical intertwining for any sequence of layers**
(`transversal CNOT`, `H-SWAP`, and `CZ-S` on `B` blocks of `CSSCode.hgp H H`): every sequence of
physical layers preserves the signed stabilizer group (`HGPFold.hgpFoldCode_hstab`) and acts on
every signed logical Pauli operator by the exact signed sequence of logical layers. -/
theorem apply_layers_hgpLogicalEmbed (hI : (LinearCode.ofCheck H).IsInfoSet I)
    (ls : List (AFT.JLayer B)) (P : Pauli (Fin B × (I × I))) :
    CliffordCircuit.apply (ls.flatMap (hgpFoldCode H zLog piv hpiv).layerGates)
        (hgpLogicalEmbed hI B P) =
      hgpLogicalEmbed hI B
        (CliffordCircuit.apply (ls.flatMap (logicalFoldCode I).layerGates) P) := by
  induction ls generalizing P with
  | nil => rfl
  | cons L ls ih =>
    simp only [List.flatMap_cons, LOp.apply_append]
    rw [apply_layerGates_hgpLogicalEmbed zLog piv hpiv hI L P, ih]

end ExactSignedActions

/-! ### Hilbert-space code-space unitary intertwining `U E = E V` on `B` HGP blocks -/

section HilbertCodeSpace

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n]
  [LinearOrder r] [LinearOrder n]
variable {H : Matrix r n F2} {I : Finset n} {Lg : Type*}
  (zLog : Matrix Lg ((n × n) ⊕ (r × r)) F2)
  (piv : n × r → (n × n) ⊕ (r × r)) (hpiv : ∀ j, hgpHZ H H j (piv j) = 1)
variable (B : ℕ)

/-- The stabilizer code of `B` blocks of `CSSCode.hgp H H`. -/
abbrev hgpStab (H : Matrix r n F2) (B : ℕ) : StabCode (Fin B × ((n × n) ⊕ (r × r))) :=
  (CSSCode.hgp H H).toStabCode.blockPower (Fin B)

/-- The empty-layer joint circuit of `hgpFoldCode`, used for its products of checks. -/
noncomputable abbrev hgpC0 (H : Matrix r n F2)
    (piv : n × r → (n × n) ⊕ (r × r)) (hpiv : ∀ j, hgpHZ H H j (piv j) = 1) (B : ℕ) :
    AFT.JointCircuit B ((n × n) ⊕ (r × r)) (n × r) Empty :=
  (hgpFoldCode H (Matrix.of Empty.elim) piv hpiv).circuit ([] : List (AFT.JLayer B))
    (fun _ => false) (fun _ => false)

omit [LinearOrder r] [LinearOrder n] in
private theorem hgp_mul_apply_eq_vecMul (K : Matrix (Fin B × Bool) (n × r) F2)
    (v : Fin B × Bool) (q : (n × n) ⊕ (r × r)) :
    (K * hgpHZ H H) v q = (K v ᵥ* hgpHZ H H) q := by
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- **The stabilizer group of `B` blocks of `CSSCode.hgp H H`** equals the set of check products
of `hgpC0`. -/
theorem mem_hgpStab_iff (P : Pauli (Fin B × ((n × n) ⊕ (r × r)))) :
    P ∈ hgpStab H B ↔ ∃ K, P = (hgpC0 H piv hpiv B).checkOp K := by
  rw [CSSCode.mem_blockPower_iff]
  have hZ : ∀ z, z ∈ (CSSCode.hgp H H).C_Z ↔ ∃ c, c ᵥ* hgpHZ H H = z := fun z => by
    simp [CSSCode.hgp, LinearCode.mem_ofGenerator]
  have hX : ∀ x, x ∈ (CSSCode.hgp H H).C_X ↔ ∃ c, c ᵥ* hgpHZ H H = x ∘ transpose r n :=
    fun x => by
      rw [← comp_transpose_mem_C_Z_iff, hZ]
  constructor
  · rintro ⟨hx, hz, hp⟩
    choose cx hcx using fun b => (hX _).1 (hx b)
    choose cz hcz using fun b => (hZ _).1 (hz b)
    obtain ⟨K, hK⟩ : ∃ K : Matrix (Fin B × Bool) (n × r) F2,
        ∀ b, K (b, true) = cx b ∧ K (b, false) = cz b :=
      ⟨Matrix.of fun v => if v.2 then cx v.1 else cz v.1, fun b => ⟨rfl, rfl⟩⟩
    refine ⟨K, ?_⟩
    ext1
    · funext p
      change P.x p = (K * hgpHZ H H) (p.1, true) (transpose r n p.2)
      rw [hgp_mul_apply_eq_vecMul, (hK p.1).1, hcx p.1]
      simp
    · funext p
      change P.z p = (K * hgpHZ H H) (p.1, false) p.2
      rw [hgp_mul_apply_eq_vecMul, (hK p.1).2, hcz p.1]
    · exact hp
  · rintro ⟨K, rfl⟩
    refine ⟨fun b => (hX _).2 ⟨K (b, true), ?_⟩,
      fun b => (hZ _).2 ⟨K (b, false), ?_⟩, rfl⟩
    · funext q
      change _ = (K * hgpHZ H H) (b, true) (transpose r n (transpose r n q))
      rw [hgp_mul_apply_eq_vecMul, transpose_transpose]
    · funext q
      exact (hgp_mul_apply_eq_vecMul B K _ q).symm

/-- **Every fold/CNOT layer preserves the signed stabilizer group of `B` HGP blocks.** -/
theorem apply_hgpLayer_mem (L : AFT.JLayer B) {P : Pauli (Fin B × ((n × n) ⊕ (r × r)))}
    (hP : P ∈ hgpStab H B) :
    CliffordCircuit.apply ((hgpFoldCode H zLog piv hpiv).layerGates L) P ∈ hgpStab H B := by
  obtain ⟨K, rfl⟩ := (mem_hgpStab_iff piv hpiv B P).1 hP
  change CliffordCircuit.apply
      ((hgpFoldCode H (Matrix.of Empty.elim) piv hpiv).layerGates L) _ ∈ _
  rw [(hgpC0 H piv hpiv B).apply_checkOp_of_unit_phase
    (fun j j' => hgpHZ_isFoldCSS H j j') _ L.lay
    ((hgpFoldCode H (Matrix.of Empty.elim) piv hpiv).hlay_layer L) (AFT.JLayer.lay_mul_self L)
    (fun v j => AFT.FoldCode.phase_apply_unit
      (hgpFoldCode_signOK H (Matrix.of Empty.elim) piv hpiv) L v j) K]
  exact (mem_hgpStab_iff piv hpiv B _).2 ⟨_, rfl⟩

/-- Every fold/CNOT layer maps the stabilizer group of `B` HGP blocks onto itself. -/
theorem mapAut_hgpLayer (L : AFT.JLayer B) :
    (hgpStab H B).mapAut
        (CliffordCircuit.toPauliAut ((hgpFoldCode H zLog piv hpiv).layerGates L)) =
      hgpStab H B :=
  StabCode.mapAut_eq_of_forall_apply_mem fun P hP => by
    rw [CliffordCircuit.toPauliAut_apply]
    exact apply_hgpLayer_mem zLog piv hpiv B L hP

/-- Every sequence of fold/CNOT layers maps the stabilizer group of `B` HGP blocks onto itself. -/
theorem mapAut_hgpLayers (ls : List (AFT.JLayer B)) :
    (hgpStab H B).mapAut
        (CliffordCircuit.toPauliAut (ls.flatMap (hgpFoldCode H zLog piv hpiv).layerGates)) =
      hgpStab H B := by
  refine StabCode.mapAut_eq_of_forall_apply_mem fun P hP => ?_
  rw [CliffordCircuit.toPauliAut_apply]
  induction ls generalizing P with
  | nil => exact hP
  | cons L ls ih =>
    simp only [List.flatMap_cons, LOp.apply_append]
    exact ih _ (apply_hgpLayer_mem zLog piv hpiv B L hP)

/-- **The physical Clifford unitary of a layer on `B` symmetric HGP blocks.** -/
noncomputable def hgpLayerU (L : AFT.JLayer B) : Clifford (Fin B × ((n × n) ⊕ (r × r))) :=
  ⟨⟨CliffordCircuit.toMatrix ((hgpFoldCode H zLog piv hpiv).layerGates L),
      CliffordCircuit.toMatrix_mem_unitaryGroup _⟩,
    (Clifford.exists_conjAut_eq_of_forall_mul_eq (CliffordCircuit.toMatrix_mem_unitaryGroup _)
      (CliffordCircuit.toPauliAut ((hgpFoldCode H zLog piv hpiv).layerGates L)) fun P => by
        rw [CliffordCircuit.toPauliAut_apply]
        exact CliffordCircuit.toMatrix_mul_toMatrix _ P).1⟩

theorem conjAut_hgpLayerU (L : AFT.JLayer B) :
    Clifford.conjAut (hgpLayerU zLog piv hpiv B L) =
      CliffordCircuit.toPauliAut ((hgpFoldCode H zLog piv hpiv).layerGates L) :=
  (Clifford.exists_conjAut_eq_of_forall_mul_eq (CliffordCircuit.toMatrix_mem_unitaryGroup _)
    (CliffordCircuit.toPauliAut ((hgpFoldCode H zLog piv hpiv).layerGates L)) fun P => by
      rw [CliffordCircuit.toPauliAut_apply]
      exact CliffordCircuit.toMatrix_mul_toMatrix _ P).2

/-- **The physical Clifford unitary of a sequence of layers on `B` symmetric HGP blocks.** -/
noncomputable def hgpLayersU (ls : List (AFT.JLayer B)) :
    Clifford (Fin B × ((n × n) ⊕ (r × r))) :=
  ⟨⟨CliffordCircuit.toMatrix (ls.flatMap (hgpFoldCode H zLog piv hpiv).layerGates),
      CliffordCircuit.toMatrix_mem_unitaryGroup _⟩,
    (Clifford.exists_conjAut_eq_of_forall_mul_eq (CliffordCircuit.toMatrix_mem_unitaryGroup _)
      (CliffordCircuit.toPauliAut (ls.flatMap (hgpFoldCode H zLog piv hpiv).layerGates)) fun P => by
        rw [CliffordCircuit.toPauliAut_apply]
        exact CliffordCircuit.toMatrix_mul_toMatrix _ P).1⟩

theorem conjAut_hgpLayersU (ls : List (AFT.JLayer B)) :
    Clifford.conjAut (hgpLayersU zLog piv hpiv B ls) =
      CliffordCircuit.toPauliAut (ls.flatMap (hgpFoldCode H zLog piv hpiv).layerGates) :=
  (Clifford.exists_conjAut_eq_of_forall_mul_eq (CliffordCircuit.toMatrix_mem_unitaryGroup _)
    (CliffordCircuit.toPauliAut (ls.flatMap (hgpFoldCode H zLog piv hpiv).layerGates)) fun P => by
      rw [CliffordCircuit.toPauliAut_apply]
      exact CliffordCircuit.toMatrix_mul_toMatrix _ P).2

omit [DecidableEq r] [LinearOrder r] [LinearOrder n] in
/-- **The canonical logical frame of `CSSCode.hgp H H`** (for full-row-rank `H` and common
information set `I` for `ker H`, arXiv:2407.18490, eq. `(HGP_canonical_logicals)`). -/
noncomputable def hgpFrame (hI : (LinearCode.ofCheck H).IsInfoSet I)
    (hfull : Module.finrank F2 (LinearCode.ofCheck Hᵀ) = 0) :
    (CSSCode.hgp H H).toStabCode.LogicalFrame (I × I) :=
  (CSSCode.hgp H H).logicalFrameOfVectors (hgpCanonicalX hI hI) (hgpCanonicalZ hI hI)
    (hgpCanonicalX_mem hI hI) (hgpCanonicalZ_mem hI hI)
    (fun q => by rw [dotProduct_comm, hgp_canonical_dotProduct]; simp)
    (fun q q' h => by rw [dotProduct_comm, hgp_canonical_dotProduct]; simp [Ne.symm h])
    (card_canonical_eq_numLogical_hgp hI hI (Or.inl hfull))

omit [DecidableEq r] [LinearOrder r] [LinearOrder n] in
/-- **The canonical logical frame of `B` blocks of `CSSCode.hgp H H`.** -/
noncomputable def hgpBlockFrame (hI : (LinearCode.ofCheck H).IsInfoSet I)
    (hfull : Module.finrank F2 (LinearCode.ofCheck Hᵀ) = 0) (B : ℕ) :
    (hgpStab H B).LogicalFrame (Fin B × (I × I)) :=
  (hgpFrame hI hfull).blockPower (Fin B)

omit [LinearOrder r] [LinearOrder n] in
/-- The `LogicalFrame.toHom` of `hgpBlockFrame` coincides identically with `hgpLogicalEmbed`. -/
theorem hgpBlockFrame_toHom_eq (hI : (LinearCode.ofCheck H).IsInfoSet I)
    (hfull : Module.finrank F2 (LinearCode.ofCheck Hᵀ) = 0) (B : ℕ) :
    (hgpBlockFrame hI hfull B).toHom = hgpLogicalEmbed hI B := by
  refine Pauli.hom_ext ?_ ?_ ?_
  · rw [StabCode.LogicalFrame.toHom_scalar, hgpLogicalEmbed_scalar]
  · rintro ⟨b, q⟩
    rw [StabCode.LogicalFrame.toHom_X, hgpLogicalEmbed_X]
    ext1
    · funext ⟨b', s⟩
      change (embedBlock b (Pauli.ofX (hgpCanonicalX hI hI q))).x (b', s) = _
      by_cases hb : b' = b
      · subst hb; simp [embedBlock]
      · simp [embedBlock, hb]
    · funext ⟨b', s⟩
      change (embedBlock b (Pauli.ofX (hgpCanonicalX hI hI q))).z (b', s) = 0
      by_cases hb : b' = b <;> simp [embedBlock, hb]
    · rfl
  · rintro ⟨b, q⟩
    rw [StabCode.LogicalFrame.toHom_Z, hgpLogicalEmbed_Z]
    ext1
    · funext ⟨b', s⟩
      change (embedBlock b (Pauli.ofZ (hgpCanonicalZ hI hI q))).x (b', s) = 0
      by_cases hb : b' = b <;> simp [embedBlock, hb]
    · funext ⟨b', s⟩
      change (embedBlock b (Pauli.ofZ (hgpCanonicalZ hI hI q))).z (b', s) = _
      by_cases hb : b' = b
      · subst hb; simp [embedBlock]
      · simp [embedBlock, hb]
    · rfl

/-- **Hilbert-space code-space unitary intertwining for every layer on `B` symmetric HGP blocks**
(arXiv:2407.18490v1, Fig. `fig:Clifford_circuits`(a)–(b), Table `tab:HGP_gadgets`): for every
full-row-rank symmetric HGP code `CSSCode.hgp H H`, every encoder `E = encoderMatrix z` of the
canonical logical frame on `B` blocks, and every layer `L : AFT.JLayer B` (transversal `CNOT`,
fold-transversal H-SWAP, or fold-transversal CZ-S), the physical Clifford unitary `U` of `L`
satisfies **`U E = E V`** for a logical Clifford unitary `V` whose Pauli action equals the exact
logical fold layer `(logicalFoldCode I).layerGates L` — with zero Pauli frame and up to a global
phase. -/
theorem hgpLayer_encoder (hI : (LinearCode.ofCheck H).IsInfoSet I)
    (hfull : Module.finrank F2 (LinearCode.ofCheck Hᵀ) = 0)
    (z : (hgpBlockFrame hI hfull B).ZeroState) (L : AFT.JLayer B) :
    ∃ V : Clifford (Fin B × (I × I)),
      Clifford.conjAut V = CliffordCircuit.toPauliAut ((logicalFoldCode I).layerGates L) ∧
      ((hgpLayerU zLog piv hpiv B L :
          Matrix.unitaryGroup (Fin B × ((n × n) ⊕ (r × r)) → F2) ℂ) :
          Matrix (Fin B × ((n × n) ⊕ (r × r)) → F2)
            (Fin B × ((n × n) ⊕ (r × r)) → F2) ℂ) *
          (hgpBlockFrame hI hfull B).encoderMatrix z =
        (hgpBlockFrame hI hfull B).encoderMatrix z *
          ((V : Matrix.unitaryGroup (Fin B × (I × I) → F2) ℂ) :
            Matrix (Fin B × (I × I) → F2) (Fin B × (I × I) → F2) ℂ) := by
  have hstab : (hgpStab H B).mapAut (Clifford.conjAut (hgpLayerU zLog piv hpiv B L)) =
      hgpStab H B := by
    rw [conjAut_hgpLayerU]
    exact mapAut_hgpLayer zLog piv hpiv B L
  obtain ⟨V, hV, hUE⟩ := (hgpBlockFrame hI hfull B).exists_clifford_mul_encoderMatrix z
    (hgpLayerU zLog piv hpiv B L) hstab
  refine ⟨V, hV.trans ((hgpBlockFrame hI hfull B).autLogical_ext _ (fun j => ?_) (fun j => ?_)),
    hUE⟩
  · rw [conjAut_hgpLayerU, CliffordCircuit.toPauliAut_apply, CliffordCircuit.toPauliAut_apply,
      ← StabCode.LogicalFrame.toHom_X, hgpBlockFrame_toHom_eq,
      apply_layerGates_hgpLogicalEmbed, inv_mul_cancel]
    exact one_mem _
  · rw [conjAut_hgpLayerU, CliffordCircuit.toPauliAut_apply, CliffordCircuit.toPauliAut_apply,
      ← StabCode.LogicalFrame.toHom_Z, hgpBlockFrame_toHom_eq,
      apply_layerGates_hgpLogicalEmbed, inv_mul_cancel]
    exact one_mem _

/-- **Hilbert-space code-space unitary intertwining for any sequence of layers on `B` symmetric
HGP blocks**: `U_ls E = E V_ls`, where `V_ls` acts on logical Paulis as the exact sequence of
logical fold/CNOT layers. -/
theorem hgpLayers_encoder (hI : (LinearCode.ofCheck H).IsInfoSet I)
    (hfull : Module.finrank F2 (LinearCode.ofCheck Hᵀ) = 0)
    (z : (hgpBlockFrame hI hfull B).ZeroState) (ls : List (AFT.JLayer B)) :
    ∃ V : Clifford (Fin B × (I × I)),
      Clifford.conjAut V =
        CliffordCircuit.toPauliAut (ls.flatMap (logicalFoldCode I).layerGates) ∧
      ((hgpLayersU zLog piv hpiv B ls :
          Matrix.unitaryGroup (Fin B × ((n × n) ⊕ (r × r)) → F2) ℂ) :
          Matrix (Fin B × ((n × n) ⊕ (r × r)) → F2)
            (Fin B × ((n × n) ⊕ (r × r)) → F2) ℂ) *
          (hgpBlockFrame hI hfull B).encoderMatrix z =
        (hgpBlockFrame hI hfull B).encoderMatrix z *
          ((V : Matrix.unitaryGroup (Fin B × (I × I) → F2) ℂ) :
            Matrix (Fin B × (I × I) → F2) (Fin B × (I × I) → F2) ℂ) := by
  have hstab : (hgpStab H B).mapAut (Clifford.conjAut (hgpLayersU zLog piv hpiv B ls)) =
      hgpStab H B := by
    rw [conjAut_hgpLayersU]
    exact mapAut_hgpLayers zLog piv hpiv B ls
  obtain ⟨V, hV, hUE⟩ := (hgpBlockFrame hI hfull B).exists_clifford_mul_encoderMatrix z
    (hgpLayersU zLog piv hpiv B ls) hstab
  refine ⟨V, hV.trans ((hgpBlockFrame hI hfull B).autLogical_ext _ (fun j => ?_) (fun j => ?_)),
    hUE⟩
  · rw [conjAut_hgpLayersU, CliffordCircuit.toPauliAut_apply, CliffordCircuit.toPauliAut_apply,
      ← StabCode.LogicalFrame.toHom_X, hgpBlockFrame_toHom_eq,
      apply_layers_hgpLogicalEmbed, inv_mul_cancel]
    exact one_mem _
  · rw [conjAut_hgpLayersU, CliffordCircuit.toPauliAut_apply, CliffordCircuit.toPauliAut_apply,
      ← StabCode.LogicalFrame.toHom_Z, hgpBlockFrame_toHom_eq,
      apply_layers_hgpLogicalEmbed, inv_mul_cancel]
    exact one_mem _

end HilbertCodeSpace

end HGPFold

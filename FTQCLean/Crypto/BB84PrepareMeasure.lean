/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.BB84EndToEnd
import FTQCLean.FT.HierarchyTeleportation

/-!
# BB84 as a prepare-and-measure protocol

`FTQCLean.Crypto.BB84EndToEnd` proves the security of the **entanglement-based** BB84 protocol
(`BB84.bb84_keyDistance`): Alice and Bob share `3 N` pairs prepared by Eve, test some of them,
run the one-way CSS hashing protocol with Pauli corrections, decode, and measure their key
qubits. This file proves the two reductions by which Shor and Preskill turn that protocol into the
**prepare-and-measure** BB84 protocol, in which Alice only sends single qubits in random BB84
states and both parties measure immediately and post-process classically.

**Source replacement** (`BB84.aliceMeasure_map_onSecond_map_phiPlus`). If Alice prepares the
maximally entangled state of `n` pairs, sends Bob's halves through **any** attack of Eve (a Kraus
map `Att` from the transmitted qubits to Bob's qubits and Eve's system) and measures her halves
in the BB84 bases `β` (computational basis where `β i = false`, Hadamard basis where
`β i = true`), the joint state of her outcome, Bob's qubits and Eve's system is exactly
`∑_a 2^{-n} |a⟩⟨a| ⊗ Att(|a_β⟩⟨a_β|)`: the state produced when Alice draws a uniformly random
string `a` and sends the BB84 state `|a_β⟩ = ⊗_i |(a_i)_{β_i}⟩` (`BB84.bbState`). The equality
holds as operators, so it persists under every later operation of Bob and Eve (Bob's measurement
in the same bases gives the same joint distribution of Alice's bits and Bob's outcomes,
conditioned on the same states of Eve). Alice's measurement is a measurement
(`BB84.isTP_aliceMeasure`), the BB84 states of fixed bases being an orthonormal basis
(`BB84.sum_bbState_mul`, `BB84.sum_mul_bbState`).

**The Shor-Preskill commutation** (`BB84.trace_diagonal_mul_hashingOutput`,
`BB84.sum_hashingOutput_apply_self_eq`, `BB84.keyPairs_hashingOutput_apply_self`). The CSS
hashing protocol of `BB84.finalKeyState` measures the bilateral `X` and `Z` checks of the random
CSS code, Bob applies the Pauli correction of the decoding table, and both apply the decoding
circuit `|a⟩ ↦ |M a⟩` and measure. We prove that the **computational-basis statistics** of the
result (the final keys, together with the `R_Z` part of Alice's decoded string, which is her
announced syndrome `H_Z a`) are exactly those of the classical protocol run on the raw `Z`
outcomes `(a, b)`: Alice announces `H_Z a`, Bob replaces `b` by
`b + dec(H_Z a + H_Z b)` (`BB84.bobCorrect`, typical-set decoding), and both hash their strings
to `(M ·)|_{key}` (`BB84.keyBits`). The phase-error part of the protocol (the `X` checks and the
phase corrections) drops out. The proof writes the syndrome projectors in the Bell basis
(`BB84.syndromeProj_eq_sum`, a projector: `BB84.syndromeProj_mul_self`), shows that diagonal
projectors invariant under the `X`-check shifts commute with them
(`BB84.commute_diagonal_syndromeProj`), that Bob's correction shifts diagonals
(`BB84.conjTranspose_corr_mul_diagonal_mul_corr`) and that the Bell states with a fixed bit-flip
label sum to a computational-basis projector (`BB84.sum_vecMulVec_pauliBell_mk`). The identities
hold for **every** operator `ρ` of the key pairs, hence blockwise for every state of the key
pairs and Eve's system: Eve's view of the classical protocol is her view of the quantum one.

Restrictions. The commutation is proved for the key-generation part (after the test); the test
itself (Alice and Bob measure the test pairs locally in their bases and compare, instead of the
bilateral `Z ⊗ Z` and `X ⊗ X` measurements of `BB84.postTest`) and the assembly of the two
reductions with `BB84.bb84_keyDistance` into one prepare-and-measure security theorem (which also
needs Eve's system after the attack to be compared with a purification of the final key state)
are not formalized here. The prepare-and-measure protocol uses the `Z` checks only; privacy
amplification is the linear hash `x ↦ (M x)|_{key}` of the random CSS code.

Sources:
* P. W. Shor, J. Preskill, *Simple proof of security of the BB84 quantum key distribution
  protocol*, Phys. Rev. Lett. 85 (2000), arXiv:quant-ph/0003004, Sections 4-5.
* C. H. Bennett, G. Brassard, N. D. Mermin, *Quantum cryptography without Bell's theorem*,
  Phys. Rev. Lett. 68 (1992) (source replacement).
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 21.1
  (title only).

## Main definitions

* `BB84.siteAmp`, `BB84.bbState`: the BB84 states.
* `BB84.onSecond`, `BB84.aliceMeasure`: Eve's attack on Bob's half, Alice's measurement.
* `BB84.keyBits`, `BB84.bobCorrect`: privacy amplification and error correction of the classical
  protocol.

## Main statements

* `BB84.aliceMeasure_map_onSecond_map_phiPlus`: source replacement, for every attack.
* `BB84.trace_diagonal_mul_hashingOutput`: the commutation, for general check families.
* `BB84.sum_hashingOutput_apply_self_eq`: the commutation for BB84, with Alice's announced
  syndrome.
* `BB84.keyPairs_hashingOutput_apply_self`: the key distribution of the quantum protocol is
  that of the classical one.
-/

open Matrix Finset BellPair
open scoped Kronecker

namespace BB84

/-! ### BB84 states -/

section States

/-- The amplitude `⟨v|u_x⟩` of the one-qubit BB84 state with bit `u` in the basis `x`: the
computational basis (`x = false`, `|u⟩`) or the Hadamard basis (`x = true`,
`(|0⟩ + (-1)^u |1⟩) / √2`). All amplitudes are real. -/
noncomputable def siteAmp (x : Bool) (u v : F2) : ℂ :=
  if x then (invSqrtTwo : ℂ) * (-1) ^ (u * v).val else if u = v then 1 else 0

theorem invSqrtTwo_mul_self_add : (invSqrtTwo : ℂ) * invSqrtTwo + invSqrtTwo * invSqrtTwo = 1 := by
  rw [← Complex.ofReal_mul, invSqrtTwo, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

theorem sum_F2_eq (f : F2 → ℂ) : ∑ v, f v = f 0 + f 1 := Fin.sum_univ_two f

theorem star_siteAmp (x : Bool) (u v : F2) : star (siteAmp x u v) = siteAmp x u v := by
  rcases x with _ | _ <;> rcases F2.eq_zero_or_eq_one u with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one v with rfl | rfl <;>
    simp [siteAmp, ZMod.val_one, invSqrtTwo]

/-- The one-qubit BB84 states of a basis are orthonormal. -/
theorem sum_siteAmp_mul (x : Bool) (u u' : F2) :
    ∑ v, siteAmp x u v * siteAmp x u' v = if u = u' then 1 else 0 := by
  rw [sum_F2_eq]
  rcases x with _ | _ <;> rcases F2.eq_zero_or_eq_one u with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one u' with rfl | rfl <;>
    simp [siteAmp, ZMod.val_one, invSqrtTwo_mul_self_add]

/-- The one-qubit BB84 states of a basis are complete. -/
theorem sum_mul_siteAmp (x : Bool) (v v' : F2) :
    ∑ u, siteAmp x u v * siteAmp x u v' = if v = v' then 1 else 0 := by
  rw [sum_F2_eq]
  rcases x with _ | _ <;> rcases F2.eq_zero_or_eq_one v with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one v' with rfl | rfl <;>
    simp [siteAmp, ZMod.val_one, invSqrtTwo_mul_self_add]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The BB84 state** `|a_β⟩ = ⊗_i |(a_i)_{β_i}⟩` with bits `a` in the bases `β`: Alice encodes
the bit `a_i` in the computational basis if `β_i = false` and in the Hadamard basis if
`β_i = true`. -/
noncomputable def bbState (β : ι → Bool) (a : ι → F2) : (ι → F2) → ℂ :=
  fun v => ∏ i, siteAmp (β i) (a i) (v i)

omit [DecidableEq ι] in
theorem star_bbState (β : ι → Bool) (a : ι → F2) : star (bbState β a) = bbState β a := by
  funext v
  simp only [Pi.star_apply, bbState, star_prod, star_siteAmp]

/-- **The BB84 states of the bases `β` are an orthonormal basis.** -/
theorem sum_bbState_mul (β : ι → Bool) (a a' : ι → F2) :
    ∑ v, bbState β a v * bbState β a' v = if a = a' then 1 else 0 := by
  simp only [bbState, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i v => siteAmp (β i) (a i) v * siteAmp (β i) (a' i) v)]
  simp only [sum_siteAmp_mul]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff]

/-- **The BB84 states of the bases `β` are complete.** -/
theorem sum_mul_bbState (β : ι → Bool) (v v' : ι → F2) :
    ∑ a, bbState β a v * bbState β a v' = if v = v' then 1 else 0 := by
  simp only [bbState, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i u => siteAmp (β i) u (v i) * siteAmp (β i) u (v' i))]
  simp only [sum_mul_siteAmp]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff]

end States

/-! ### Source replacement -/

section SourceReplacement

/-- A Kraus map applied to a pure state: `K(|v⟩⟨v|) = ∑_j |K_j v⟩⟨K_j v|`. -/
theorem krausMap_vecMulVec {α β : Type} [Fintype α] (K : KrausFamily α β) (v : α → ℂ) :
    K.map (vecMulVec v (star v)) = ∑ j, vecMulVec (K.op j *ᵥ v) (star (K.op j *ᵥ v)) := by
  rw [KrausFamily.map_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- The projector onto a product vector is the Kronecker product of the projectors. -/
theorem vecMulVec_prodVec {P Q : Type} (x : P → ℂ) (y : Q → ℂ) :
    vecMulVec (prodVec x y) (star (prodVec x y)) =
      vecMulVec x (star x) ⊗ₖ vecMulVec y (star y) := by
  ext p q
  simp only [vecMulVec_apply, prodVec, Pi.star_apply, star_mul', kroneckerMap_apply]
  ring

/-- **Eve's attack on Bob's half**: the Kraus map `K` acts on the second factor, the identity on
the first. -/
def onSecond {A B C : Type} [Fintype A] [DecidableEq A] (K : KrausFamily B C) :
    KrausFamily (A × B) (A × C) :=
  ⟨K.Index, fun j => (1 : Matrix A A ℂ) ⊗ₖ K.op j⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Alice measures her half in the BB84 bases `β`** and records the outcome `a` in her register
as `|a⟩`: the Kraus operators `|a⟩⟨a_β| ⊗ 1`. The BB84 states being real, `⟨a_β|` is the row
vector of the amplitudes of `|a_β⟩`. -/
noncomputable def aliceMeasure (β : ι → Bool) (Q : Type) [Fintype Q] [DecidableEq Q] :
    KrausFamily ((ι → F2) × Q) ((ι → F2) × Q) :=
  ⟨ι → F2, fun a => vecMulVec (Pi.single a 1) (bbState β a) ⊗ₖ (1 : Matrix Q Q ℂ)⟩

/-- Alice's measurement in the BB84 bases is a measurement (trace preserving). -/
theorem isTP_aliceMeasure (β : ι → Bool) (Q : Type) [Fintype Q] [DecidableEq Q] :
    (aliceMeasure β Q).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change ∑ a : ι → F2, (vecMulVec (Pi.single a 1) (bbState β a) ⊗ₖ (1 : Matrix Q Q ℂ))ᴴ *
    (vecMulVec (Pi.single a 1) (bbState β a) ⊗ₖ (1 : Matrix Q Q ℂ)) = 1
  ext ⟨v, q⟩ ⟨v', q'⟩
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, mul_one,
    Matrix.sum_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  have h : ∀ a : ι → F2, ((vecMulVec (Pi.single a (1 : ℂ)) (bbState β a))ᴴ *
      vecMulVec (Pi.single a 1) (bbState β a)) v v' = bbState β a v * bbState β a v' := by
    intro a
    simp only [Matrix.mul_apply, conjTranspose_apply, vecMulVec_apply, star_mul', Pi.single_apply,
      apply_ite star, star_one, star_zero]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    have hs := congrFun (star_bbState β a) v
    simp only [Pi.star_apply] at hs
    simp only [↓reduceIte, one_mul, hs]
  simp only [h, ← Finset.sum_mul, sum_mul_bbState]
  by_cases hv : v = v' <;> by_cases hq : q = q' <;> simp [hv, hq]

/-- Alice's measurement after Eve's attack on the maximally entangled state, as a vector:
`(|a⟩⟨a_β| ⊗ 1)(1 ⊗ K)|Φ⁺⟩ = |a⟩ ⊗ d^{-1/2} K |a_β⟩`. -/
theorem aliceMeasure_op_mulVec_onSecond {C : Type} [Fintype C] [DecidableEq C]
    (β : ι → Bool) (K : Matrix C (ι → F2) ℂ) (a : ι → F2) :
    (vecMulVec (Pi.single a 1) (bbState β a) ⊗ₖ (1 : Matrix C C ℂ)) *ᵥ
        (((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ K) *ᵥ phiPlus (ι → F2)) =
      prodVec (Pi.single a 1) (amp (ι → F2) • (K *ᵥ bbState β a)) := by
  have h1 : ((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ K) *ᵥ phiPlus (ι → F2) =
      fun p => amp (ι → F2) * K p.2 p.1 := by
    funext ⟨u, c⟩
    simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, phiPlus,
      Fintype.sum_prod_type,
      ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    ring
  rw [h1]
  funext ⟨x, c⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, vecMulVec_apply, Matrix.one_apply,
    Fintype.sum_prod_type, prodVec, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

/-- **Source replacement** (Bennett-Brassard-Mermin 1992; Shor-Preskill 2000, Section 4). Let
Alice prepare the maximally entangled state of `n` pairs, send Bob's halves through **any**
attack of Eve (a Kraus map `Att` from the transmitted qubits to Bob's qubits and Eve's system
`E`), and measure her halves in the BB84 bases `β`. The joint state of Alice's outcome, Bob's
qubits and Eve's system is exactly the state of the prepare-and-measure protocol in which Alice
draws a uniformly random string `a`, sends the BB84 state `|a_β⟩` and Eve attacks it:
`∑_a 2^{-n} |a⟩⟨a| ⊗ Att(|a_β⟩⟨a_β|)`. -/
theorem aliceMeasure_map_onSecond_map_phiPlus {C : Type} [Fintype C] [DecidableEq C]
    (β : ι → Bool) (Att : KrausFamily (ι → F2) C) :
    (aliceMeasure β C).map ((onSecond Att).map
        (vecMulVec (phiPlus (ι → F2)) (star (phiPlus (ι → F2))))) =
      ∑ a, vecMulVec (Pi.single a 1) (Pi.single a 1) ⊗ₖ
        ((Fintype.card (ι → F2) : ℂ)⁻¹ •
          Att.map (vecMulVec (bbState β a) (star (bbState β a)))) := by
  rw [krausMap_vecMulVec, map_sum]
  simp only [krausMap_vecMulVec]
  change ∑ j : Att.Index, ∑ a : ι → F2, vecMulVec
      ((vecMulVec (Pi.single a 1) (bbState β a) ⊗ₖ (1 : Matrix C C ℂ)) *ᵥ
        (((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ Att.op j) *ᵥ phiPlus (ι → F2)))
      (star ((vecMulVec (Pi.single a 1) (bbState β a) ⊗ₖ (1 : Matrix C C ℂ)) *ᵥ
        (((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ Att.op j) *ᵥ phiPlus (ι → F2)))) = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [aliceMeasure_op_mulVec_onSecond, vecMulVec_prodVec]
  have hs : star (Pi.single a (1 : ℂ) : (ι → F2) → ℂ) = Pi.single a 1 := by
    funext x
    simp [Pi.single_apply, apply_ite star]
  rw [hs, ← amp_mul_amp]
  ext p q
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', BellPair.star_amp,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end SourceReplacement

/-! ### The syndrome projectors of the hashing protocol -/

section Projectors

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem add_add_self_F2 (a x : ι → F2) : a + x + x = a := by
  funext i
  exact (by decide : ∀ u v : F2, u + v + v = u) (a i) (x i)

theorem eq_add_of_toMatrix_ne_zero {P : Pauli ι} {t s : ι → F2} (h : Pauli.toMatrix P t s ≠ 0) :
    t = s + P.x := by
  rw [Pauli.toMatrix_apply] at h
  by_contra h'
  exact h (ite_eq_right_iff.2 fun h'' => absurd h'' h')

/-- A diagonal operator commutes with a bilateral Pauli operator `σ̄_u ⊗ σ_u` when its diagonal
is invariant under the joint shift `(a, b) ↦ (a + x_u, b + x_u)`. -/
theorem commute_diagonal_bilateralOp (u : Symp ι F2) {g : (ι → F2) × (ι → F2) → ℂ}
    (hg : ∀ p : (ι → F2) × (ι → F2), g (p.1 + Symp.x u, p.2 + Symp.x u) = g p) :
    Commute (diagonal g) ((Pauli.hermBasis ι).bilateralOp u) := by
  change diagonal g * _ = _ * diagonal g
  ext p q
  rw [diagonal_mul, mul_diagonal, HermitianErrorBasis.bilateralOp, kroneckerMap_apply,
    transpose_apply, Pauli.hermBasis_op]
  by_cases h1 : Pauli.toMatrix (Pauli.herm u) q.1 p.1 = 0
  · simp [h1]
  by_cases h2 : Pauli.toMatrix (Pauli.herm u) p.2 q.2 = 0
  · simp [h2]
  have e1 := eq_add_of_toMatrix_ne_zero h1
  have e2 := eq_add_of_toMatrix_ne_zero h2
  rw [Pauli.herm_x] at e1 e2
  have hp : p = (q.1 + Symp.x u, q.2 + Symp.x u) := by
    ext1
    · rw [e1, add_add_self_F2]
    · exact e2
  have hgpq : g p = g q := by rw [hp, hg]
  rw [hgpq]
  ring

/-- A diagonal operator invariant under the shifts of the checks commutes with the syndrome
projectors of the bilateral check measurement. -/
theorem commute_diagonal_syndromeProj {r : ℕ} (M : Fin r → Pauli ι) (s : Fin r → F2)
    {g : (ι → F2) × (ι → F2) → ℂ}
    (hg : ∀ j, ∀ p : (ι → F2) × (ι → F2),
      g (p.1 + Symp.x (M j).toSymp, p.2 + Symp.x (M j).toSymp) = g p) :
    Commute (diagonal g) (syndromeProj M s) := by
  rw [syndromeProj]
  refine Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hy
  dsimp only
  unfold bitProj
  exact ((Commute.one_right _).add_right
    ((commute_diagonal_bilateralOp _ (hg j)).smul_right _)).smul_right _

/-- **Spectral form of the syndrome projector**: `Π_s = ∑_{syn v = s} |Φ_v⟩⟨Φ_v|`. -/
theorem syndromeProj_eq_sum {r : ℕ} (M : Fin r → Pauli ι) (s : Fin r → F2) :
    syndromeProj M s = ∑ v, if StabCode.sympSyndrome M v = s then
      vecMulVec (pauliBell v) (star (pauliBell v)) else 0 := by
  conv_lhs => rw [← Matrix.mul_one (syndromeProj M s),
    ← (Pauli.hermBasis ι).sum_vecMulVec_bellVec]
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_vecMulVec]
  have h := syndromeProj_mulVec_pauliBell M s v
  simp only [pauliBell] at h ⊢
  rw [h]
  split_ifs <;> simp

theorem conjTranspose_syndromeProj {r : ℕ} (M : Fin r → Pauli ι) (s : Fin r → F2) :
    (syndromeProj M s)ᴴ = syndromeProj M s := by
  rw [syndromeProj_eq_sum, conjTranspose_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [conjTranspose_vecMulVec, star_star]
  · exact conjTranspose_zero

theorem syndromeProj_mul_self {r : ℕ} (M : Fin r → Pauli ι) (s : Fin r → F2) :
    syndromeProj M s * syndromeProj M s = syndromeProj M s := by
  conv_lhs => arg 2; rw [syndromeProj_eq_sum M s]
  conv_rhs => rw [syndromeProj_eq_sum M s]
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with h
  · rw [mul_vecMulVec]
    have h' := syndromeProj_mulVec_pauliBell M s v
    simp only [pauliBell] at h' ⊢
    rw [h', ite_eq_left h]
  · exact Matrix.mul_zero _

omit [Fintype ι] [DecidableEq ι] in
theorem add_eq_zero_iff_F2 (a a' : ι → F2) : a + a' = 0 ↔ a = a' := by
  constructor
  · intro h
    rw [← add_add_self_F2 a a', h, zero_add]
  · rintro rfl
    funext i
    exact (by decide : ∀ u : F2, u + u = 0) (a i)

/-- **The Bell states with bit-flip label `x`, summed over the phase-flip labels**, give the
projector onto the computational basis states `|a, a + x⟩`: the phase information is erased. -/
theorem sum_vecMulVec_pauliBell_mk (x : ι → F2) :
    ∑ z : ι → F2, vecMulVec (pauliBell (Symp.mk x z)) (star (pauliBell (Symp.mk x z))) =
      diagonal fun p => if p.2 = p.1 + x then 1 else 0 := by
  have hΦ : ∀ z a b : ι → F2, pauliBell (Symp.mk x z) (a, b) = (if b = a + x then
      Complex.I ^ Pauli.numY (Symp.mk x z) * (-1) ^ (z ⬝ᵥ a).val else 0) * amp (ι → F2) :=
    fun z a b => pauliBell_apply _ _ _
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, hΦ, diagonal_apply,
    Prod.mk.injEq]
  by_cases hb : b = a + x
  · by_cases hb' : b' = a' + x
    · have hterm : ∀ z : ι → F2,
          (if b = a + x then Complex.I ^ Pauli.numY (Symp.mk x z) * (-1) ^ (z ⬝ᵥ a).val
            else 0) * amp (ι → F2) *
          star ((if b' = a' + x then Complex.I ^ Pauli.numY (Symp.mk x z) *
            (-1) ^ (z ⬝ᵥ a').val else 0) * amp (ι → F2)) =
          amp (ι → F2) * amp (ι → F2) * (-1) ^ (z ⬝ᵥ (a + a')).val := by
        intro z
        rw [ite_eq_left hb, ite_eq_left hb', dotProduct_add, neg_one_pow_val_add, star_mul',
          star_mul', star_amp, HierarchyTeleportation.star_neg_one_pow_val]
        have h := star_I_pow_mul_self (Pauli.numY (Symp.mk x z))
        linear_combination (amp (ι → F2) * amp (ι → F2) * (-1) ^ (z ⬝ᵥ a).val *
          (-1) ^ (z ⬝ᵥ a').val) * h
      simp only [hterm, ← Finset.mul_sum]
      have hs : ∑ z : ι → F2, (-1 : ℂ) ^ (z ⬝ᵥ (a + a')).val =
          if a + a' = 0 then (2 : ℂ) ^ Fintype.card ι else 0 :=
        HierarchyTeleportation.sum_neg_one_pow_dotProduct (a + a')
      rw [hs, amp_mul_amp]
      by_cases ha : a = a'
      · subst ha
        have h2 : (Fintype.card (ι → F2) : ℂ) = 2 ^ Fintype.card ι := by
          simp [ZMod.card]
        have hbb : b = b' := hb.trans hb'.symm
        rw [ite_eq_left ((add_eq_zero_iff_F2 a a).2 rfl), h2, ite_eq_left ⟨rfl, hbb⟩,
          ite_eq_left hb]
        exact inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
      · rw [ite_eq_right fun h => ha ((add_eq_zero_iff_F2 a a').1 h),
          ite_eq_right fun h => ha h.1, mul_zero]
    · simp only [hb', ite_false, zero_mul, star_zero, mul_zero, Finset.sum_const_zero]
      by_cases h : a = a' ∧ b = b'
      · obtain ⟨rfl, rfl⟩ := h
        exact absurd hb hb'
      · rw [ite_eq_right h]
  · simp [hb]

/-- **Bob's Pauli correction `σ_q` shifts the diagonal** of an operator by the bit flips `x_q` on
Bob's side: `(1 ⊗ σ_q)† D_f (1 ⊗ σ_q) = D_{f(·, · + x_q)}`. -/
theorem conjTranspose_corr_mul_diagonal_mul_corr (q : Symp ι F2)
    (f : (ι → F2) × (ι → F2) → ℂ) :
    ((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ Pauli.toMatrix (Pauli.herm q))ᴴ * diagonal f *
        ((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ Pauli.toMatrix (Pauli.herm q)) =
      diagonal fun p => f (p.1, p.2 + Symp.x q) := by
  set c : (ι → F2) → ℂ := fun s =>
    Complex.I ^ (Pauli.herm q).phase.val * (-1) ^ ((Pauli.herm q).z ⬝ᵥ s).val
  have hc : ∀ s, star (c s) * c s = 1 := fun s => by
    simp only [c, star_mul', HierarchyTeleportation.star_neg_one_pow_val]
    have h := star_I_pow_mul_self (Pauli.herm q).phase.val
    have h2 : ((-1 : ℂ) ^ ((Pauli.herm q).z ⬝ᵥ s).val) *
        (-1) ^ ((Pauli.herm q).z ⬝ᵥ s).val = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination ((-1 : ℂ) ^ ((Pauli.herm q).z ⬝ᵥ s).val) ^ 2 * h + h2
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, diagonal_apply, Pauli.toMatrix_apply, Pauli.herm_x, Prod.mk.injEq]
  change ∑ t₁, ∑ t₂, star ((if t₁ = a then (1 : ℂ) else 0) *
      (if t₂ = b + Symp.x q then c b else 0)) * f (t₁, t₂) *
      ((if t₁ = a' then (1 : ℂ) else 0) * (if t₂ = b' + Symp.x q then c b' else 0)) = _
  rw [Finset.sum_eq_single a (fun t _ ht => Finset.sum_eq_zero fun u _ => by simp [ht])
    (by simp), Finset.sum_eq_single (b + Symp.x q) (fun u _ hu => by simp [hu]) (by simp)]
  by_cases ha : a = a'
  · by_cases hb : b = b'
    · subst ha hb
      simp only [↓reduceIte, one_mul, true_and]
      rw [mul_comm (star (c b)), mul_assoc, hc, mul_one]
    · have hb' : ¬ b + Symp.x q = b' + Symp.x q := fun h => hb (add_right_cancel h)
      simp [hb, hb']
  · simp [ha]

end Projectors

/-! ### The Shor-Preskill commutation -/

section Commutation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem trace_mul_conj {n : Type} [Fintype n] (A B Y : Matrix n n ℂ) :
    (A * (B * Y * Bᴴ)).trace = (Bᴴ * A * B * Y).trace := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- A sum over the symplectic vectors is a sum over the bit-flip and phase-flip parts. -/
theorem sum_symp_eq {α : Type} [AddCommMonoid α] (F : Symp ι F2 → α) :
    ∑ v, F v = ∑ x : ι → F2, ∑ z : ι → F2, F (Symp.mk x z) := by
  rw [← (Equiv.sumArrowEquivProdArrow ι ι F2).symm.sum_comp, Fintype.sum_prod_type]
  rfl

theorem trace_diagonal_mul {n : Type} [Fintype n] [DecidableEq n] (d : n → ℂ)
    (Y : Matrix n n ℂ) : (diagonal d * Y).trace = ∑ p, d p * Y p p := by
  simp only [trace, Matrix.diag, diagonal_mul]

/-- **The Shor-Preskill commutation, general form.** Let the one-way hashing protocol measure the
bilateral checks `M` and correct Bob's side with the table `Q`, whose bit-flip part depends only
on the bit flips: `x(Q(syn v)) = dec(x_v)`. Let `f` be a weight on the computational basis
states `|a, b⟩` that is invariant under the joint shifts `(a, b) ↦ (a + x_j, b + x_j)` by the
bit-flip parts of the checks. Then the `f`-weighted computational-basis statistics after the
quantum protocol are those of the **classical protocol on the raw strings**, in which Bob replaces
`b` by `b + dec(a + b)`: `∑_p f(p) ⟨p|hash(ρ)|p⟩ = ∑_{(a,b)} f(a, b + dec(a + b)) ⟨a, b|ρ|a, b⟩`.
The phase-error part of the protocol (the `X` checks and the phase corrections) drops out of the
computational-basis statistics. The identity holds for every matrix `ρ`, hence also blockwise
with an extra system of Eve. -/
theorem trace_diagonal_mul_hashingOutput {r : ℕ} (M : Fin r → Pauli ι)
    (Q : (Fin r → F2) → Symp ι F2) (dec : (ι → F2) → (ι → F2))
    (hQ : ∀ v, Symp.x (Q (StabCode.sympSyndrome M v)) = dec (Symp.x v))
    {f : (ι → F2) × (ι → F2) → ℂ}
    (hf : ∀ j, ∀ p : (ι → F2) × (ι → F2),
      f (p.1 + Symp.x (M j).toSymp, p.2 + Symp.x (M j).toSymp) = f p)
    (ρ : Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ) :
    (diagonal f * hashingOutput M Q ρ).trace =
      ∑ p : (ι → F2) × (ι → F2), f (p.1, p.2 + dec (p.1 + p.2)) * ρ p p := by
  set g : (Fin r → F2) → (ι → F2) × (ι → F2) → ℂ := fun s p => f (p.1, p.2 + Symp.x (Q s))
  have hg : ∀ s j, ∀ p : (ι → F2) × (ι → F2),
      g s (p.1 + Symp.x (M j).toSymp, p.2 + Symp.x (M j).toSymp) = g s p := by
    intro s j p
    simp only [g]
    rw [add_right_comm p.2]
    exact hf j (p.1, p.2 + Symp.x (Q s))
  have hstep : ∀ s, (diagonal f * ((1 ⊗ₖ Pauli.toMatrix (Pauli.herm (Q s))) *
      (syndromeProj M s * ρ * (syndromeProj M s)ᴴ) *
      (1 ⊗ₖ Pauli.toMatrix (Pauli.herm (Q s)))ᴴ)).trace =
      ∑ v, if StabCode.sympSyndrome M v = s then
        (diagonal (g s) * vecMulVec (pauliBell v) (star (pauliBell v)) * ρ).trace else 0 := by
    intro s
    rw [trace_mul_conj, conjTranspose_corr_mul_diagonal_mul_corr, trace_mul_conj,
      conjTranspose_syndromeProj]
    change (syndromeProj M s * diagonal (g s) * syndromeProj M s * ρ).trace = _
    rw [← (commute_diagonal_syndromeProj M s (hg s)).eq, Matrix.mul_assoc (diagonal (g s)),
      syndromeProj_mul_self, syndromeProj_eq_sum, Matrix.mul_sum, Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · rfl
    · rw [Matrix.mul_zero, Matrix.zero_mul, trace_zero]
  rw [hashingOutput, Matrix.mul_sum, trace_sum]
  simp only [hstep]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, g, hQ]
  rw [sum_symp_eq]
  simp only [Symp.x_mk]
  have hx : ∀ x : ι → F2, ∑ z : ι → F2,
      (diagonal (fun p : (ι → F2) × (ι → F2) => f (p.1, p.2 + dec x)) *
      vecMulVec (pauliBell (Symp.mk x z)) (star (pauliBell (Symp.mk x z))) * ρ).trace =
      ∑ p : (ι → F2) × (ι → F2), if p.2 = p.1 + x then f (p.1, p.2 + dec x) * ρ p p
        else 0 := by
    intro x
    rw [← trace_sum, ← Finset.sum_mul, ← Matrix.mul_sum, sum_vecMulVec_pauliBell_mk,
      diagonal_mul_diagonal, trace_diagonal_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  simp only [hx]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (p.1 + p.2)]
  · rw [ite_eq_left (by rw [← add_assoc, (add_eq_zero_iff_F2 p.1 p.1).2 rfl, zero_add])]
  · intro x _ hx
    refine ite_eq_right_iff.2 fun h => absurd ?_ hx
    rw [h, ← add_assoc, (add_eq_zero_iff_F2 p.1 p.1).2 rfl, zero_add]
  · simp

end Commutation

/-! ### The Shor-Preskill commutation for BB84 -/

section BB84Commutation

variable {G : Type} [Fintype G] [DecidableEq G]

/-- **The key bits of a raw string**: the bits of `M a` at the key positions (outside
`R_X ∪ R_Z`), i.e. the result of measuring the key qubits after the decoding circuit
`|a⟩ ↦ |M a⟩`. Classically this is the privacy amplification of the raw string `a` by the
linear hash `a ↦ (M a)|_{key}`. -/
def keyBits (M : (Matrix G G F2)ˣ) (RX RZ : Finset G) (a : G → F2) : KeySite RX RZ → F2 :=
  fun g => ((M : Matrix G G F2) *ᵥ a) g

/-- **Bob's classical error correction**: Alice announces the syndrome `H_Z a` of her raw string,
Bob computes `H_Z a + H_Z b = H_Z (a + b)` and flips the bits `dec(H_Z (a + b))` found by
typical-set decoding. -/
noncomputable def bobCorrect (M : (Matrix G G F2)ˣ) (RZ : Finset G) (t : ℕ) (a b : G → F2) :
    G → F2 :=
  b + typDecoder (zChecks M RZ) t (zChecks M RZ *ᵥ a + zChecks M RZ *ᵥ b)

/-- **The diagonal of the key pairs**: the probability of the key pair `k` after the decoding
circuit is the weight of the raw strings whose key bits are `k`. -/
theorem keyPairs_apply_self (M : (Matrix G G F2)ˣ) (RX RZ : Finset G)
    (Y : Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ)
    (k : (KeySite RX RZ → F2) × (KeySite RX RZ → F2)) :
    keyPairs M RX RZ Y k k = ∑ p : (G → F2) × (G → F2),
      if (keyBits M RX RZ p.1, keyBits M RX RZ p.2) = k then Y p p else 0 := by
  set e := (splitPair (keySplit RX RZ)).symm.trans (decodePair M)
  have hkey : ∀ x, (keyBits M RX RZ (e x).1, keyBits M RX RZ (e x).2) = x.1 := by
    rintro ⟨⟨u, v⟩, ⟨c, d⟩⟩
    have hMM : ∀ w : G → F2, (M : Matrix G G F2) *ᵥ
        (((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2) *ᵥ w) = w := fun w => by
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    ext g
    · change ((M : Matrix G G F2) *ᵥ (((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2) *ᵥ
        (splitFun (keySplit RX RZ)).symm (u, c))) g = u g
      rw [hMM]
      exact splitFun_symm_apply_inl (keySplit RX RZ) (u, c) g
    · change ((M : Matrix G G F2) *ᵥ (((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2) *ᵥ
        (splitFun (keySplit RX RZ)).symm (v, d))) g = v g
      rw [hMM]
      exact splitFun_symm_apply_inl (keySplit RX RZ) (v, d) g
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [hkey]
  rw [Finset.sum_eq_single k (fun b _ hb => Finset.sum_eq_zero fun _ _ =>
    ite_eq_right_iff.2 fun h => absurd h hb) (by simp)]
  simp only [↓reduceIte]
  rw [keyPairs, partialTraceRight_apply]
  rfl

/-- The bit-flip part of a check of the random CSS code is invisible off `R_X`: after the
decoding circuit it is supported on `R_X`. -/
theorem mulVec_x_checks_apply (M : (Matrix G G F2)ˣ) (RX RZ : Finset G) (j)
    {g : G} (hg : g ∉ RX) :
    ((M : Matrix G G F2) *ᵥ Symp.x (checks M RX RZ j).toSymp) g = 0 := by
  rw [checks]
  generalize (Fintype.equivFin (RX ⊕ RZ)).symm j = k
  rcases k with r | b
  · rw [CSSCode.checkGenerators_inl, GenPauli.toSymp_ofX, Symp.x_mk]
    change ((M : Matrix G G F2) * ((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2)) g r = 0
    rw [Units.mul_inv, one_apply_ne fun h => hg (by rw [h]; exact r.property)]
  · rw [CSSCode.checkGenerators_inr, GenPauli.toSymp_ofZ, Symp.x_mk, mulVec_zero, Pi.zero_apply]

/-- **The Shor-Preskill commutation for BB84** (Shor-Preskill 2000, Section 5). For every
operator `ρ` of the `N` key pairs (in particular every block of a state of the key pairs and
Eve's system), every pair of final keys `k`, and every syndrome `σ` announced by Alice, the
statistics of the quantum CSS protocol (bilateral `X` and `Z` checks, Bob's Pauli correction
from the decoding table, decoding circuit, `Z` measurement of all decoded qubits, Alice
announcing her `R_Z` outcomes `σ = (M a)|_{R_Z} = H_Z a`) equal those of the classical
protocol on the raw `Z` outcomes `(a, b)`: Alice announces `H_Z a`, Bob corrects `b` to
`b + dec(H_Z a + H_Z b)`, and both apply the hash `x ↦ (M x)|_{key}`. In particular Alice and
Bob may measure first and post-process classically. -/
theorem sum_hashingOutput_apply_self_eq (M : (Matrix G G F2)ˣ) {RX RZ : Finset G}
    (h : Disjoint RX RZ) (t : ℕ)
    (ρ : Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ)
    (k : (KeySite RX RZ → F2) × (KeySite RX RZ → F2)) (σ : RZ → F2) :
    ∑ p : (G → F2) × (G → F2),
        (if (keyBits M RX RZ p.1, keyBits M RX RZ p.2) = k ∧ zChecks M RZ *ᵥ p.1 = σ then
          hashingOutput (checks M RX RZ) (decTable M RX RZ t) ρ p p else 0) =
      ∑ p : (G → F2) × (G → F2),
        if (keyBits M RX RZ p.1, keyBits M RX RZ (bobCorrect M RZ t p.1 p.2)) = k ∧
          zChecks M RZ *ᵥ p.1 = σ then ρ p p else 0 := by
  set f : (G → F2) × (G → F2) → ℂ := fun p =>
    if (keyBits M RX RZ p.1, keyBits M RX RZ p.2) = k ∧ zChecks M RZ *ᵥ p.1 = σ then 1 else 0
  have hkey : ∀ j (a : G → F2),
      keyBits M RX RZ (a + Symp.x (checks M RX RZ j).toSymp) = keyBits M RX RZ a := by
    intro j a
    funext g
    simp only [keyBits, mulVec_add, Pi.add_apply]
    rw [mulVec_x_checks_apply M RX RZ j fun hg => g.property (Finset.mem_union_left _ hg), add_zero]
  have hsyn : ∀ j (a : G → F2),
      zChecks M RZ *ᵥ (a + Symp.x (checks M RX RZ j).toSymp) = zChecks M RZ *ᵥ a := by
    intro j a
    funext b
    rw [mulVec_add, Pi.add_apply]
    change _ + ((M : Matrix G G F2) *ᵥ Symp.x (checks M RX RZ j).toSymp) b = _
    rw [mulVec_x_checks_apply M RX RZ j (Finset.disjoint_right.1 h b.property), add_zero]
  have hf : ∀ j, ∀ p : (G → F2) × (G → F2), f (p.1 + Symp.x (checks M RX RZ j).toSymp,
      p.2 + Symp.x (checks M RX RZ j).toSymp) = f p := by
    intro j p
    simp only [f, hkey, hsyn]
  have hQ : ∀ v, Symp.x (decTable M RX RZ t (StabCode.sympSyndrome (checks M RX RZ) v)) =
      typDecoder (zChecks M RZ) t (zChecks M RZ *ᵥ Symp.x v) := fun v => by
    rw [decTable_sympSyndrome, Symp.x_mk]
  have hcore := trace_diagonal_mul_hashingOutput (checks M RX RZ) (decTable M RX RZ t)
    (fun x => typDecoder (zChecks M RZ) t (zChecks M RZ *ᵥ x)) hQ hf ρ
  rw [trace_diagonal_mul] at hcore
  convert hcore using 2 with p _ p _
  · simp only [f, ite_mul, one_mul, zero_mul]
  · simp only [f, bobCorrect, mulVec_add, ite_mul, one_mul, zero_mul]
    exact if_congr Iff.rfl rfl rfl

/-- **The key pairs measured after the quantum protocol are the classical key**: the probability
of the final key pair `k` in `BB84.finalKeyState`-style processing of any operator `ρ` of the
key pairs is the weight of the raw strings `(a, b)` with `((M a)|_{key}, (M b')|_{key}) = k`,
`b'` Bob's corrected string. -/
theorem keyPairs_hashingOutput_apply_self (M : (Matrix G G F2)ˣ) {RX RZ : Finset G}
    (h : Disjoint RX RZ) (t : ℕ)
    (ρ : Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ)
    (k : (KeySite RX RZ → F2) × (KeySite RX RZ → F2)) :
    keyPairs M RX RZ (hashingOutput (checks M RX RZ) (decTable M RX RZ t) ρ) k k =
      ∑ p : (G → F2) × (G → F2),
        if (keyBits M RX RZ p.1, keyBits M RX RZ (bobCorrect M RZ t p.1 p.2)) = k then
          ρ p p else 0 := by
  rw [keyPairs_apply_self]
  have hσ : ∀ (P : (G → F2) × (G → F2) → Prop) [DecidablePred P] (F : _ → ℂ),
      ∑ p, (if P p then F p else 0) =
        ∑ σ : RZ → F2, ∑ p, if P p ∧ zChecks M RZ *ᵥ p.1 = σ then F p else 0 := by
    intro P _ F
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hP : P p <;> simp [hP]
  rw [hσ, hσ]
  exact Finset.sum_congr rfl fun σ _ => sum_hashingOutput_apply_self_eq M h t ρ k σ

end BB84Commutation

end BB84

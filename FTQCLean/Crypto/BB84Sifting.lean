/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.BB84Transcript

/-!
# BB84 with random bases and sifting

In BB84 (Gottesman, Ch. 21; Shor-Preskill 2000) Alice encodes random bits in randomly chosen
bases, Bob measures in randomly chosen bases, and after Bob's measurement both announce their
bases and **discard the positions where the bases differ** (sifting). The prepare-and-measure
security theorems `BB84.bb84_prepareMeasure_security_transcript` and
`BB84.bb84_prepareMeasure_keyRate_security` start after sifting: the `3 N` positions, grouped in
triples with public roles `ω` (key, `Z` test, `X` test), are prepared and measured in the agreed
bases `BB84.testBases ω`. This file adds the sifting step and reduces it to those theorems.

## The reduction

The transmitted positions `P` split into kept positions `S` and discarded positions `R`
(`P ≃ S ⊕ R`). Alice's discarded BB84 states, averaged over her bits, are the maximally mixed
state **whatever the bases**, and Bob's measurement of the discarded positions with the outcomes
thrown away is the partial trace **whatever the bases**. So the discarded positions are part of
Eve's attack: `BB84.reducedAttack e Att` prepares the maximally mixed state on `R`, applies
`Att` and traces out Bob's qubits on `R` (a channel, `BB84.isTP_reducedAttack`). The state of
the sifted protocol (`BB84.siftedState`: bits and bases on all of `P`, the test, keys and
transcript on the kept positions) is the prepare-and-measure state with the reduced attack
(`BB84.siftedState_eq`), as soon as Alice's and Bob's bases on the kept positions are those of
the roles. The proof sums out the discarded bits and outcomes with the orthonormality of the
BB84 states (`BB84.sum_bobBlock_bitsEquiv`).

## The sifting rule

We sift **groups of three positions**: for each of `K` groups Alice and Bob choose bases for the
three positions and Alice a key-position bit, uniformly at random (`BB84.SiftData`, `128`
values). A group is kept when Alice's and Bob's bases agree and exactly one of them is the
Hadamard basis (`BB84.keptData`, `6` values, probability `3/64`); its data determine roles
`π` (`BB84.roleVal`: `π 2` the Hadamard position, `π 0` the key position chosen by Alice's bit).
The protocol aborts if fewer than `N` groups are kept and otherwise uses the first `N` kept
groups (`BB84.selectGroups`). Conditioned on the kept set, the roles of the used groups are
uniformly random (`BB84.card_fibre_eq`, `BB84.sum_siftData_eq`), since exchanging the data of two
role assignments at the selected groups preserves the kept set.

## Main results

* `BB84.siftedState_eq`: **sifted BB84 is prepare-and-measure BB84 on the kept positions**, with
  the discarded positions absorbed into Eve's attack.
* `BB84.bb84_sifted_keyRate_security`: **BB84 with random bases and sifting is secure at the key
  rate `1 - 2 H(δ)`**: for all large `N`, every `K ≥ N` and every attack on the `3 K`
  transmitted states, the distance from an ideal key, weighted by the passing probability and
  averaged over the public sifting data and codes (abort contributing `0`), is at most `ε`. The
  hypotheses on `δ`, `R` are those of `BB84.bb84_prepareMeasure_keyRate_security` (satisfiable:
  `BB84.keyRate_hyp_half`).
* `BB84.abort_prob_le`, `BB84.tendsto_abort_prob`: the **abort probability** is at most
  `C(K, K + 1 - N) (61/64)^{K + 1 - N}` and tends to `0` as `K → ∞` for fixed `N`.

## Scope

The sifting rule keeps or discards **whole groups of three** positions; textbook BB84 sifts
single positions and then partitions the kept positions into key and test positions. With
single-position sifting the bases of the kept positions are not those of a role assignment
grouped in triples, so `BB84.siftedState_eq` (which holds for any kept set and any bases there)
applies only after a further regrouping and role choice, which is not formalized; the group rule
keeps a fraction `3/64` of the groups (and of the positions) instead of `1/2` of the positions.
Eve learns the sifting data: the bound is averaged over it, as over the roles and codes.

## References

* P. W. Shor and J. Preskill, *Simple proof of security of the BB84 quantum key distribution
  protocol*, Phys. Rev. Lett. 85, 441 (2000).
* D. Gottesman, *Quantum Error Correction and Fault Tolerance*, Ch. 21.
-/

open Matrix Finset BellPair
open scoped Kronecker ComplexOrder

namespace BB84

/-! ### Splitting the transmitted positions into kept and discarded ones -/

section Split

variable {P S R : Type} [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S] [Fintype R]
  [DecidableEq R]

/-- Bit strings on the transmitted positions `P ≃ S ⊕ R` split into the **kept** positions `S`
and the **discarded** positions `R`. -/
def bitsEquiv (e : P ≃ S ⊕ R) : (P → F2) ≃ (S → F2) × (R → F2) :=
  (e.arrowCongr (Equiv.refl F2)).trans (Equiv.sumArrowEquivProdArrow S R F2)

omit [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R] in
theorem bitsEquiv_symm_apply (e : P ≃ S ⊕ R) (u : S → F2) (r : R → F2) (x : P) :
    (bitsEquiv e).symm (u, r) x = Sum.elim u r (e x) :=
  rfl

omit [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R] in
theorem bitsEquiv_symm_apply_inl (e : P ≃ S ⊕ R) (u : S → F2) (r : R → F2) (s : S) :
    (bitsEquiv e).symm (u, r) (e.symm (Sum.inl s)) = u s := by
  rw [bitsEquiv_symm_apply, Equiv.apply_symm_apply, Sum.elim_inl]

omit [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R] in
theorem bitsEquiv_symm_apply_inr (e : P ≃ S ⊕ R) (u : S → F2) (r : R → F2) (x : R) :
    (bitsEquiv e).symm (u, r) (e.symm (Sum.inr x)) = r x := by
  rw [bitsEquiv_symm_apply, Equiv.apply_symm_apply, Sum.elim_inr]

/-- A sum over the strings of all positions is a sum over the kept and the discarded parts. -/
theorem sum_bitsEquiv {M : Type} [AddCommMonoid M] (e : P ≃ S ⊕ R) (g : (P → F2) → M) :
    ∑ v, g v = ∑ u, ∑ r, g ((bitsEquiv e).symm (u, r)) := by
  rw [← Fintype.sum_prod_type', Equiv.sum_comp (bitsEquiv e).symm g]

/-- The bases at the kept positions. -/
def keptBases (e : P ≃ S ⊕ R) (β : P → Bool) : S → Bool := fun s => β (e.symm (Sum.inl s))

/-- The bases at the discarded positions. -/
def restBases (e : P ≃ S ⊕ R) (β : P → Bool) : R → Bool := fun x => β (e.symm (Sum.inr x))

omit [DecidableEq P] [DecidableEq S] [DecidableEq R] in
/-- **The BB84 states factor** over the kept and the discarded positions. -/
theorem bbState_bitsEquiv (e : P ≃ S ⊕ R) (β : P → Bool) (u v : S → F2) (r w : R → F2) :
    bbState β ((bitsEquiv e).symm (u, r)) ((bitsEquiv e).symm (v, w)) =
      bbState (keptBases e β) u v * bbState (restBases e β) r w := by
  simp only [bbState]
  rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type]
  simp only [bitsEquiv_symm_apply_inl, bitsEquiv_symm_apply_inr, keptBases, restBases]

end Split

/-! ### The discarded positions are part of Eve's attack -/

section Reduced

variable {P S R : Type} [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S] [Fintype R]
  [DecidableEq R] {E : Type} [Fintype E]

/-- The amplitude `2^{-|R|/2}` of the maximally mixed state on the discarded positions. -/
noncomputable def mixAmp (R : Type) [Fintype R] [DecidableEq R] : ℂ :=
  (((Real.sqrt (Fintype.card (R → F2)))⁻¹ : ℝ) : ℂ)

theorem mixAmp_mul_star : mixAmp R * star (mixAmp R) = ((Fintype.card (R → F2) : ℂ))⁻¹ := by
  have h : (0 : ℝ) ≤ Fintype.card (R → F2) := Nat.cast_nonneg _
  rw [mixAmp, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt h]
  push_cast
  rfl

/-- The block `⟨·, w| A |·, d⟩` of an operator `A` from the transmitted positions to the
transmitted positions and `E`, with the discarded input positions in the state `|d⟩` and the
discarded output positions in the state `|w⟩`. -/
def restOp (e : P ≃ S ⊕ R) (A : Matrix ((P → F2) × E) (P → F2) ℂ) (d w : R → F2) :
    Matrix ((S → F2) × E) (S → F2) ℂ :=
  of fun out u => A ((bitsEquiv e).symm (out.1, w), out.2) ((bitsEquiv e).symm (u, d))

/-- **The attack with the discarded positions absorbed** (the reduction of the sifted protocol
to the protocol on the kept positions). Eve's attack `Att` on all transmitted positions `P`,
preceded by the preparation of the **maximally mixed state** on the discarded positions `R`
(Alice's discarded BB84 states, averaged over her bits, in any bases) and followed by the
**partial trace** over Bob's discarded qubits (Bob's measurement of them, in any bases, with the
outcomes thrown away): a channel from the kept positions to Bob's kept qubits and Eve's system
`E`. Its Kraus operators are `2^{-|R|/2} ⟨·, w| Att_i |·, d⟩`. -/
noncomputable def reducedAttack (e : P ≃ S ⊕ R) (Att : KrausFamily (P → F2) ((P → F2) × E)) :
    KrausFamily (S → F2) ((S → F2) × E) where
  Index := Att.Index × (R → F2) × (R → F2)
  op := fun id => mixAmp R • restOp e (Att.op id.1) id.2.1 id.2.2

/-- A sum over the outputs `(P → F2) × E` is a sum over the discarded output bits `w` and the
outputs `(S → F2) × E` of the kept positions. -/
theorem sum_rest_out (e : P ≃ S ⊕ R) (G : (P → F2) × E → ℂ) :
    ∑ w : R → F2, ∑ out : (S → F2) × E, G ((bitsEquiv e).symm (out.1, w), out.2) =
      ∑ y, G y := by
  simp only [Fintype.sum_prod_type]
  rw [sum_bitsEquiv e (fun x => ∑ f, G (x, f))]
  exact Finset.sum_comm

/-- The attack with the discarded positions absorbed is a channel. -/
theorem isTP_reducedAttack (e : P ≃ S ⊕ R) {Att : KrausFamily (P → F2) ((P → F2) × E)}
    (hAtt : Att.IsTP) : (reducedAttack e Att).IsTP := by
  have hA : ∀ x x' : P → F2, ∑ i, ∑ y, star (Att.op i y x) * Att.op i y x' =
      if x = x' then 1 else 0 := fun x x' => by
    have hAtt' : ∑ i, (Att.op i)ᴴ * Att.op i = 1 := hAtt
    have h := congrFun (congrFun hAtt' x) x'
    rw [Matrix.sum_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    rfl
  change ∑ id, (((reducedAttack e Att).op id)ᴴ * (reducedAttack e Att).op id) = 1
  ext u u'
  rw [Matrix.sum_apply, Matrix.one_apply]
  refine (Fintype.sum_prod_type _).trans ?_
  simp only [Fintype.sum_prod_type]
  have hre : ∀ (i : Att.Index) (d : R → F2), ∑ w : R → F2,
      (((reducedAttack e Att).op (i, d, w))ᴴ * (reducedAttack e Att).op (i, d, w)) u u' =
      (mixAmp R * star (mixAmp R)) * ∑ y, star (Att.op i y ((bitsEquiv e).symm (u, d))) *
        Att.op i y ((bitsEquiv e).symm (u', d)) := fun i d => by
    rw [← sum_rest_out e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun out _ => ?_
    simp only [reducedAttack, restOp, conjTranspose_apply, Matrix.smul_apply, of_apply, smul_eq_mul,
      star_mul']
    ring
  simp only [hre]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hA, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true]
  rw [mixAmp_mul_star]
  by_cases h : u = u'
  · simp only [h, ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · simp [h]

end Reduced

/-! ### Bob's amplitudes -/

section Amplitudes

variable {B Z E : Type} [Fintype B] [Fintype Z]

/-- **Bob's amplitude** `⟨ψ, f| A |φ⟩` of an operator `A` from `Z` to Bob's qubits `B` and Eve's
system `E`, for the input vector `φ`, Bob's outcome vector `ψ` and Eve's basis state `f`. -/
noncomputable def bobAmp (A : Matrix (B × E) Z ℂ) (φ : Z → ℂ) (ψ : B → ℂ) (f : E) : ℂ :=
  ∑ x, star (ψ x) * (A *ᵥ φ) (x, f)

/-- **Eve's conditional state is a sum of rank-one terms**: for a channel applied to the pure
state `|φ⟩`, `⟨ψ| Att(|φ⟩⟨φ|) |ψ⟩ = ∑ᵢ |⟨ψ| Attᵢ |φ⟩⟩⟨⟨ψ| Attᵢ |φ⟩|`. -/
theorem bobBlock_map_vecMulVec (K : KrausFamily Z (B × E)) (φ : Z → ℂ) (ψ : B → ℂ) (f f' : E) :
    bobBlock (K.map (vecMulVec φ (star φ))) ψ f f' =
      ∑ i, bobAmp (K.op i) φ ψ f * star (bobAmp (K.op i) φ ψ f') := by
  have h : ∀ i, K.op i * vecMulVec φ (star φ) * (K.op i)ᴴ =
      vecMulVec (K.op i *ᵥ φ) (star (K.op i *ᵥ φ)) := fun i => by
    rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]
  simp only [bobBlock, KrausFamily.map_apply, h, Matrix.sum_apply, vecMulVec_apply, bobAmp,
    star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  simp only [Pi.star_apply]
  ring

/-- **Invariance of sums of squares under an orthogonal change of basis**: if the columns of
`U` are orthonormal, `∑ₐ (U X)ₐ conj (U Y)ₐ = ∑_b X_b conj Y_b`. -/
theorem sum_mul_star_orth {A Bi : Type} [Fintype A] [Fintype Bi] [DecidableEq Bi]
    (U : A → Bi → ℂ) (hU : ∀ b b', ∑ a, U a b * star (U a b') = if b = b' then 1 else 0)
    (X Y : Bi → ℂ) :
    ∑ a, (∑ b, U a b * X b) * star (∑ b, U a b * Y b) = ∑ b, X b * star (Y b) := by
  simp only [star_sum, star_mul', Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  have : ∀ b', ∑ a, U a b * X b * (star (U a b') * star (Y b')) =
      (if b = b' then 1 else 0) * (X b * star (Y b')) := fun b' => by
    rw [← hU, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Amplitudes

/-! ### The sifted protocol is the protocol on the kept positions -/

section Sifted

variable {P S R : Type} [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S] [Fintype R]
  [DecidableEq R] {E : Type}

omit [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R] [DecidableEq P] [Fintype P] in
theorem bobAmp_smul (c : ℂ) {B Z : Type} [Fintype B] [Fintype Z] (A : Matrix (B × E) Z ℂ)
    (φ : Z → ℂ) (ψ : B → ℂ) (f : E) : bobAmp (c • A) φ ψ f = c * bobAmp A φ ψ f := by
  simp only [bobAmp, smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

omit [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R] [DecidableEq P] [Fintype P] in
theorem star_bbState_apply {ι : Type} [Fintype ι] (β : ι → Bool) (a v : ι → F2) :
    star (bbState β a v) = bbState β a v :=
  congrFun (star_bbState β a) v

/-- **Bob's amplitudes split** over the kept and the discarded positions: the amplitude of the
BB84 state `|(u, r)_α⟩` and Bob's outcome `|(v, w)_{α'}⟩` is the discarded-position basis change
of the amplitudes of the blocks `⟨·, w'| A |·, d⟩` on the kept positions. -/
theorem bobAmp_bitsEquiv (e : P ≃ S ⊕ R) (A : Matrix ((P → F2) × E) (P → F2) ℂ)
    (α α' : P → Bool) (u v : S → F2) (r w : R → F2) (f : E) :
    bobAmp A (bbState α ((bitsEquiv e).symm (u, r))) (bbState α' ((bitsEquiv e).symm (v, w))) f =
      ∑ w', bbState (restBases e α') w w' * ∑ d, bbState (restBases e α) r d *
        bobAmp (restOp e A d w') (bbState (keptBases e α) u) (bbState (keptBases e α') v) f := by
  simp only [bobAmp, mulVec, dotProduct, restOp, of_apply]
  simp_rw [sum_bitsEquiv e, bbState_bitsEquiv, star_mul', star_bbState_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ => ?_
  simp only [Finset.mul_sum]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun z _ => ?_
  ring

/-- **The discarded positions sum out**: summed over Alice's discarded bits `r` and Bob's
discarded outcomes `w`, Eve's conditional states of the full attack are `2^{|R|}` times those of
the attack with the discarded positions absorbed, on the kept positions. -/
theorem sum_bobBlock_bitsEquiv (e : P ≃ S ⊕ R) (Att : KrausFamily (P → F2) ((P → F2) × E))
    (α α' : P → Bool) (u v : S → F2) (f f' : E) :
    ∑ r, ∑ w, bobBlock (Att.map (vecMulVec (bbState α ((bitsEquiv e).symm (u, r)))
        (star (bbState α ((bitsEquiv e).symm (u, r)))))) (bbState α' ((bitsEquiv e).symm (v, w)))
        f f' =
      (Fintype.card (R → F2) : ℂ) * bobBlock ((reducedAttack e Att).map
        (vecMulVec (bbState (keptBases e α) u) (star (bbState (keptBases e α) u))))
        (bbState (keptBases e α') v) f f' := by
  have hidx : ∀ F : (reducedAttack e Att).Index → ℂ,
      ∑ id, F id = ∑ i, ∑ d, ∑ w, F (i, d, w) := fun F =>
    (Fintype.sum_prod_type _).trans (by simp only [Fintype.sum_prod_type])
  have horth : ∀ β : R → Bool, ∀ b b' : R → F2,
      ∑ a, bbState β a b * star (bbState β a b') = if b = b' then 1 else 0 := fun β b b' => by
    simp only [star_bbState_apply, sum_mul_bbState]
  simp only [bobBlock_map_vecMulVec, hidx]
  simp only [reducedAttack, bobAmp_smul, star_mul']
  have hm : ∀ x y : ℂ, mixAmp R * x * (star (mixAmp R) * y) =
      ((Fintype.card (R → F2) : ℂ))⁻¹ * (x * y) := fun x y => by
    rw [← mixAmp_mul_star]; ring
  simp only [hm]
  simp only [← Finset.mul_sum]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]
  conv_lhs => enter [2, r]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [bobAmp_bitsEquiv]
  simp only [sum_mul_star_orth _ (horth _)]
  rw [Finset.sum_comm]
  simp only [sum_mul_star_orth _ (horth _)]
  exact Finset.sum_comm

/-- Alice's or Bob's bits at the kept positions. -/
def keptBits (e : P ≃ S ⊕ R) (a : P → F2) : S → F2 := fun s => a (e.symm (Sum.inl s))

omit [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R] in
theorem keptBits_bitsEquiv_symm (e : P ≃ S ⊕ R) (u : S → F2) (r : R → F2) :
    keptBits e ((bitsEquiv e).symm (u, r)) = u :=
  funext fun s => bitsEquiv_symm_apply_inl e u r s

theorem card_bits_eq_mul (e : P ≃ S ⊕ R) :
    Fintype.card (P → F2) = Fintype.card (S → F2) * Fintype.card (R → F2) := by
  rw [Fintype.card_congr (bitsEquiv e), Fintype.card_prod]

end Sifted

section SiftedState

variable {G P R : Type} [Fintype G] [DecidableEq G] [Fintype P] [DecidableEq P] [Fintype R]
  [DecidableEq R] {E : Type}

/-- **The joint state of the keys, Eve's system and the public transcript in sifted BB84**
(unnormalized, on passing the test), for given public basis strings. Alice draws uniformly random
bits `a` on all transmitted positions `P` and sends `|a_α⟩` in her bases `α : P → Bool`; Eve
applies her attack `Att`; Bob measures every position in his bases `α' : P → Bool`, with outcome
`b`. Sifting keeps the positions `e.symm (Sum.inl (g, k))`, grouped in triples with the roles `ω`
(at which, in the intended use, `α` and `α'` agree, `BB84.siftedState_eq`), and discards the
other positions `R` with their bits; the test, the keys (`BB84.classicalKeys`) and the transcript
(`BB84.transcript`) are those of prepare-and-measure BB84 on the kept bits. -/
noncomputable def siftedState (thr t : ℕ) (ω : Roles G) (M : (Matrix G G F2)ˣ) (RX RZ : Finset G)
    (e : P ≃ (G × Fin 3) ⊕ R) (α α' : P → Bool) (Att : KrausFamily (P → F2) ((P → F2) × E)) :
    Matrix (((KeySite RX RZ → F2) × (KeySite RX RZ → F2)) × (E × Transcript G RZ))
      (((KeySite RX RZ → F2) × (KeySite RX RZ → F2)) × (E × Transcript G RZ)) ℂ :=
  Matrix.of fun q q' => if q.1 = q'.1 ∧ q.2.2 = q'.2.2 then
    ∑ c : (P → F2) × (P → F2),
      if LocalPasses thr ω (keptBits e c.1) (keptBits e c.2) ∧
          classicalKeys M RX RZ t (keyPart ω (keptBits e c.1)) (keyPart ω (keptBits e c.2)) =
            q.1 ∧
          transcript ω M RZ (keptBits e c.1, keptBits e c.2) = q.2.2 then
        (Fintype.card (P → F2) : ℂ)⁻¹ *
          bobBlock (Att.map (vecMulVec (bbState α c.1) (star (bbState α c.1))))
            (bbState α' c.2) q.2.1 q'.2.1
      else 0
    else 0

/-- **Sifted BB84 is prepare-and-measure BB84 on the kept positions** (the reduction of the
sifting step). If Alice's and Bob's bases at the kept positions are the bases
`BB84.testBases ω` of the roles `ω`, the state of the sifted protocol with Eve's attack `Att` is
the state of prepare-and-measure BB84 (`BB84.pmTranscriptState`) on the kept positions with the
attack `BB84.reducedAttack e Att`: the discarded positions are part of Eve's attack, whatever
the bases there. -/
theorem siftedState_eq (thr t : ℕ) {ω : Roles G} (M : (Matrix G G F2)ˣ) (RX RZ : Finset G)
    (e : P ≃ (G × Fin 3) ⊕ R) {α α' : P → Bool} (hα : keptBases e α = testBases ω)
    (hα' : keptBases e α' = testBases ω) (Att : KrausFamily (P → F2) ((P → F2) × E)) :
    siftedState thr t ω M RX RZ e α α' Att =
      pmTranscriptState thr t ω M RX RZ (reducedAttack e Att) := by
  ext q q'
  simp only [siftedState, pmTranscriptState, of_apply]
  split_ifs with hq
  swap
  · rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [sum_bitsEquiv e]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [keptBits_bitsEquiv_symm]
  split_ifs with hC
  · simp only [← Finset.mul_sum]
    rw [sum_bobBlock_bitsEquiv, hα, hα', card_bits_eq_mul e, Nat.cast_mul, mul_inv, mul_assoc,
      ← mul_assoc _ (Fintype.card (R → F2) : ℂ),
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]
  · simp

end SiftedState


/-! ### Kept positions from an embedding -/

section Embedding

variable {P S : Type} [DecidableEq P] [Fintype S]

/-- The kept positions `S`, embedded in the transmitted positions by `j`, and the discarded
positions (those not in the image of `j`). -/
noncomputable def splitEquiv (j : S ↪ P) : P ≃ S ⊕ {p : P // p ∉ univ.map j} :=
  (Equiv.sumCompl (fun p => p ∈ univ.map j)).symm.trans
    (Equiv.sumCongr ((Equiv.ofInjective j j.injective).trans
      (Equiv.subtypeEquivRight fun p => by simp)).symm (Equiv.refl _))

theorem splitEquiv_symm_inl (j : S ↪ P) (s : S) : (splitEquiv j).symm (Sum.inl s) = j s :=
  rfl

end Embedding

/-! ### Sifting with random bases -/

section Sifting

/-- **The public sifting data of a group of three transmitted positions**: Alice's bases, Bob's
bases (`false` for the computational basis, `true` for the Hadamard basis), both announced after
Bob's measurement, and Alice's public choice bit of the key position. -/
abbrev SiftData : Type := (Fin 3 → Bool) × (Fin 3 → Bool) × Bool

/-- The sifting data of a kept group with the roles `π`: Alice and Bob both chose the Hadamard
basis at the position `π 2` only (the `X` test position), and Alice's bit tells which of the two
other positions is the key position `π 0`. -/
def roleVal (π : Equiv.Perm (Fin 3)) : SiftData :=
  (fun k => decide (k = π 2), fun k => decide (k = π 2), decide (π 0 = π 2 + 1))

theorem roleVal_injective : Function.Injective roleVal := by
  decide

/-- The sifting data of the kept groups: those of some roles. -/
def keptData : Finset SiftData := univ.map ⟨roleVal, roleVal_injective⟩

theorem mem_keptData {q : SiftData} : q ∈ keptData ↔ ∃ π, roleVal π = q := by
  simp [keptData]

theorem card_keptData : #keptData = 6 := by
  rw [keptData, card_map, card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

theorem card_siftData : Fintype.card SiftData = 128 := by
  simp [SiftData, Fintype.card_prod, Fintype.card_bool]

/-- The roles of a kept group (the identity for a discarded group). -/
noncomputable def roleOf (q : SiftData) : Equiv.Perm (Fin 3) :=
  if h : ∃ π, roleVal π = q then h.choose else 1

theorem roleOf_roleVal (π : Equiv.Perm (Fin 3)) : roleOf (roleVal π) = π := by
  have h : ∃ σ, roleVal σ = roleVal π := ⟨π, rfl⟩
  rw [roleOf, dite_eq_left_of_eq_true (eq_true h)]
  exact roleVal_injective h.choose_spec

theorem roleVal_roleOf {q : SiftData} (hq : q ∈ keptData) : roleVal (roleOf q) = q := by
  obtain ⟨π, rfl⟩ := mem_keptData.1 hq
  rw [roleOf_roleVal]

theorem swap_mem_keptData_iff {a b q : SiftData} (ha : a ∈ keptData) (hb : b ∈ keptData) :
    Equiv.swap a b q ∈ keptData ↔ q ∈ keptData := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simp [ha, hb]
  · subst h2; simp [ha, hb]
  · rfl

variable {K N : ℕ}

/-- **The kept groups** of the public sifting data `pub` of `K` groups. -/
def keptSet (pub : Fin K → SiftData) : Finset (Fin K) := {g | pub g ∈ keptData}

/-- **The selection of the groups used**: the first `N` kept groups of the kept set `A` (on
abort, when fewer than `N` groups are kept, the first `N` groups). -/
noncomputable def selectGroups (hNK : N ≤ K) (A : Finset (Fin K)) : Fin N ↪ Fin K :=
  if h : N ≤ #A then (Fin.castLEEmb h).trans (A.orderEmbOfFin rfl).toEmbedding
  else Fin.castLEEmb hNK

theorem selectGroups_mem (hNK : N ≤ K) {A : Finset (Fin K)} (h : N ≤ #A) (n : Fin N) :
    selectGroups hNK A n ∈ A := by
  rw [selectGroups, dite_eq_left_of_eq_true (eq_true h)]
  exact A.orderEmbOfFin_mem rfl _

/-- **The roles of the sifted groups**, announced with the sifting data. -/
noncomputable def siftRoles (hNK : N ≤ K) (pub : Fin K → SiftData) : Roles (Fin N) :=
  fun n => roleOf (pub (selectGroups hNK (keptSet pub) n))

/-- The transmitted positions `(g, k)` of the selected groups `g = ι n`. -/
def keptEmb (ι : Fin N ↪ Fin K) : Fin N × Fin 3 ↪ Fin K × Fin 3 :=
  ι.prodMap (Function.Embedding.refl _)

/-- The splitting of the `3 K` transmitted positions into those of the selected groups and the
discarded ones, for the kept set `A`. -/
noncomputable def siftEquiv (hNK : N ≤ K) (A : Finset (Fin K)) :
    Fin K × Fin 3 ≃ (Fin N × Fin 3) ⊕ {p // p ∉ univ.map (keptEmb (selectGroups hNK A))} :=
  splitEquiv (keptEmb (selectGroups hNK A))

/-- Alice's bases on the `3 K` transmitted positions. -/
def aliceBases (pub : Fin K → SiftData) : Fin K × Fin 3 → Bool := fun p => (pub p.1).1 p.2

/-- Bob's bases on the `3 K` transmitted positions. -/
def bobBases (pub : Fin K → SiftData) : Fin K × Fin 3 → Bool := fun p => (pub p.1).2.1 p.2

theorem pub_selectGroups (hNK : N ≤ K) {pub : Fin K → SiftData} (h : N ≤ #(keptSet pub))
    (n : Fin N) : pub (selectGroups hNK (keptSet pub) n) = roleVal (siftRoles hNK pub n) := by
  have hmem := selectGroups_mem hNK h n
  rw [keptSet, mem_filter] at hmem
  exact (roleVal_roleOf hmem.2).symm

/-- **On the selected groups, Alice's bases are those of the roles.** -/
theorem keptBases_aliceBases (hNK : N ≤ K) {pub : Fin K → SiftData} (h : N ≤ #(keptSet pub)) :
    keptBases (siftEquiv hNK (keptSet pub)) (aliceBases pub) = testBases (siftRoles hNK pub) := by
  funext s
  change (pub (selectGroups hNK (keptSet pub) s.1)).1 s.2 = testBases (siftRoles hNK pub) s
  rw [pub_selectGroups hNK h]
  rfl

/-- **On the selected groups, Bob's bases are those of the roles** (they agree with Alice's). -/
theorem keptBases_bobBases (hNK : N ≤ K) {pub : Fin K → SiftData} (h : N ≤ #(keptSet pub)) :
    keptBases (siftEquiv hNK (keptSet pub)) (bobBases pub) = testBases (siftRoles hNK pub) := by
  funext s
  change (pub (selectGroups hNK (keptSet pub) s.1)).2.1 s.2 = testBases (siftRoles hNK pub) s
  rw [pub_selectGroups hNK h]
  rfl

end Sifting

/-! ### The roles of the sifted groups are uniformly random -/

section Uniform

variable {K N : ℕ}

/-- The permutation of the sifting data of the group `g` exchanging the data of the roles
`ω n` and `ω' n` if `g = ι n` is a selected group. -/
noncomputable def roleSwap (ι : Fin N ↪ Fin K) (ω ω' : Roles (Fin N)) (g : Fin K) :
    Equiv.Perm SiftData :=
  if h : ∃ n, ι n = g then Equiv.swap (roleVal (ω h.choose)) (roleVal (ω' h.choose)) else 1

theorem roleSwap_apply (ι : Fin N ↪ Fin K) (ω ω' : Roles (Fin N)) (n : Fin N) :
    roleSwap ι ω ω' (ι n) = Equiv.swap (roleVal (ω n)) (roleVal (ω' n)) := by
  have h : ∃ m, ι m = ι n := ⟨n, rfl⟩
  rw [roleSwap, dite_eq_left_of_eq_true (eq_true h),
    ι.injective (of_eq_true (eq_true h)).choose_spec]

theorem roleSwap_mem_keptData_iff (ι : Fin N ↪ Fin K) (ω ω' : Roles (Fin N)) (g : Fin K)
    (q : SiftData) : roleSwap ι ω ω' g q ∈ keptData ↔ q ∈ keptData := by
  rw [roleSwap]
  split_ifs
  · exact swap_mem_keptData_iff (mem_keptData.2 ⟨_, rfl⟩) (mem_keptData.2 ⟨_, rfl⟩)
  · rfl

/-- **The number of sifting data with given kept groups and given roles does not depend on the
roles** (provided at least `N` groups are kept): exchanging the data of the roles `ω n` and
`ω' n` at each selected group is a bijection between the two sets. -/
theorem card_fibre_le (hNK : N ≤ K) {A : Finset (Fin K)} (hA : N ≤ #A) (ω ω' : Roles (Fin N)) :
    #{pub : Fin K → SiftData | keptSet pub = A ∧ siftRoles hNK pub = ω} ≤
      #{pub : Fin K → SiftData | keptSet pub = A ∧ siftRoles hNK pub = ω'} := by
  set ι := selectGroups hNK A
  let T : (Fin K → SiftData) → (Fin K → SiftData) := fun pub g => roleSwap ι ω ω' g (pub g)
  have hkept : ∀ pub, keptSet (T pub) = keptSet pub := fun pub => by
    ext g
    simp only [keptSet, mem_filter, mem_univ, true_and, T, roleSwap_mem_keptData_iff]
  refine card_le_card_of_injOn T (fun pub hpub => ?_) (fun pub _ pub' _ h => ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hpub ⊢
    obtain ⟨hk, hr⟩ := hpub
    refine ⟨(hkept pub).trans hk, funext fun n => ?_⟩
    have hp := pub_selectGroups hNK (hk ▸ hA) n
    rw [hr, hk] at hp
    simp only [siftRoles, hkept, hk, T]
    rw [roleSwap_apply, hp, Equiv.swap_apply_left, roleOf_roleVal]
  · funext g
    exact (roleSwap ι ω ω' g).injective (congrFun h g)

theorem card_fibre_eq (hNK : N ≤ K) {A : Finset (Fin K)} (hA : N ≤ #A) (ω ω' : Roles (Fin N)) :
    #{pub : Fin K → SiftData | keptSet pub = A ∧ siftRoles hNK pub = ω} =
      #{pub : Fin K → SiftData | keptSet pub = A ∧ siftRoles hNK pub = ω'} :=
  le_antisymm (card_fibre_le hNK hA ω ω') (card_fibre_le hNK hA ω' ω)

/-- **Conditioning on the kept groups, the roles are uniformly random**: a sum over the sifting
data of a function of the kept groups and the roles, vanishing on abort, is a sum over the kept
sets `A` of a weight `n_A` (the number of sifting data with the kept set `A` and given roles)
times the sum over all roles. -/
theorem sum_siftData_eq (hNK : N ≤ K) (F : Finset (Fin K) → Roles (Fin N) → ℝ)
    (hF : ∀ A ω, #A < N → F A ω = 0) :
    ∑ pub : Fin K → SiftData, F (keptSet pub) (siftRoles hNK pub) =
      ∑ A, (#{pub : Fin K → SiftData | keptSet pub = A ∧ siftRoles hNK pub = 1} : ℝ) *
        ∑ ω, F A ω := by
  rw [← Finset.sum_fiberwise' univ (fun pub => (keptSet pub, siftRoles hNK pub))
    (fun y => F y.1 y.2), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [sum_const, nsmul_eq_mul]
  by_cases hA : N ≤ #A
  · simp only [Prod.mk.injEq]
    rw [card_fibre_eq hNK hA ω 1]
  · rw [hF A ω (not_le.1 hA), mul_zero, mul_zero]

end Uniform

/-! ### The number of kept groups -/

section Abort

variable {K : ℕ}

theorem card_compl_keptData : #keptDataᶜ = 122 := by
  rw [card_compl, card_siftData, card_keptData]

/-- The sifting data with all groups of `T` discarded: `122^{|T|} 128^{K - |T|}` of them. -/
theorem card_discarded_on (T : Finset (Fin K)) :
    #{pub : Fin K → SiftData | ∀ g ∈ T, pub g ∉ keptData} = 122 ^ #T * 128 ^ (K - #T) := by
  have h : ({pub : Fin K → SiftData | ∀ g ∈ T, pub g ∉ keptData} : Finset _) =
      Fintype.piFinset fun g => if g ∈ T then keptDataᶜ else univ := by
    ext pub
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun hp g => ?_, fun hp g hg => ?_⟩
    · split_ifs with hg
      · exact mem_compl.2 (hp g hg)
      · exact mem_univ _
    · simpa [hg] using hp g
  rw [h, Fintype.card_piFinset]
  simp only [apply_ite card, card_compl_keptData, card_univ, card_siftData]
  rw [prod_ite, prod_const, prod_const]
  have h1 : ({g | g ∈ T} : Finset (Fin K)) = T := by ext; simp
  have h2 : ({g | g ∉ T} : Finset (Fin K)) = Tᶜ := by ext; simp
  rw [h1, h2, card_compl, Fintype.card_fin]

/-- **Few kept groups are unlikely** (union bound): the number of sifting data with fewer than
`N` kept groups is at most `C(K, m) 122^m 128^{K-m}` with `m = K + 1 - N`, since then some `m`
groups are all discarded. -/
theorem card_abort_le (N : ℕ) :
    #{pub : Fin K → SiftData | #(keptSet pub) < N} ≤
      K.choose (K + 1 - N) * (122 ^ (K + 1 - N) * 128 ^ (K - (K + 1 - N))) := by
  set m := K + 1 - N
  have hsub : ({pub : Fin K → SiftData | #(keptSet pub) < N} : Finset _) ⊆
      (powersetCard m (univ : Finset (Fin K))).biUnion
        fun T => {pub : Fin K → SiftData | ∀ g ∈ T, pub g ∉ keptData} := by
    intro pub hpub
    rw [mem_filter] at hpub
    have hU := card_filter_add_card_filter_not (s := (univ : Finset (Fin K)))
      (fun g => pub g ∈ keptData)
    rw [card_univ, Fintype.card_fin] at hU
    obtain ⟨T, hTU, hT⟩ := exists_subset_card_eq (s := ({g | pub g ∉ keptData} : Finset _))
      (n := m) (by simp only [keptSet] at hpub; omega)
    refine mem_biUnion.2 ⟨T, mem_powersetCard.2 ⟨subset_univ _, hT⟩, ?_⟩
    exact mem_filter.2 ⟨mem_univ _, fun g hg => (mem_filter.1 (hTU hg)).2⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl fun T hT => by rw [card_discarded_on, (mem_powersetCard.1 hT).2],
    sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

/-- **The abort probability is exponentially small**: the probability that fewer than `N` of
the `K` groups are kept (each is kept with probability `3/64`) is at most
`C(K, K + 1 - N) (61/64)^{K + 1 - N}`. -/
theorem abort_prob_le (N : ℕ) :
    (#{pub : Fin K → SiftData | #(keptSet pub) < N} : ℝ) / 128 ^ K ≤
      K.choose (K + 1 - N) * (61 / 64 : ℝ) ^ (K + 1 - N) := by
  set m := K + 1 - N
  have h := card_abort_le (K := K) N
  rw [div_le_iff₀ (by positivity)]
  by_cases hm : m ≤ K
  · calc (#{pub : Fin K → SiftData | #(keptSet pub) < N} : ℝ)
        ≤ ((K.choose m * (122 ^ m * 128 ^ (K - m)) : ℕ) : ℝ) := by exact_mod_cast h
      _ = K.choose m * (61 / 64 : ℝ) ^ m * 128 ^ K := by
          have hK : (128 : ℝ) ^ K = 128 ^ m * 128 ^ (K - m) := by
            rw [← pow_add, Nat.add_sub_cancel' hm]
          rw [hK, div_pow]
          push_cast
          field_simp
          rw [mul_assoc, mul_assoc, ← mul_pow, ← mul_pow]
          norm_num
  · rw [Nat.choose_eq_zero_of_lt (not_le.1 hm), zero_mul] at h
    have h0 : #{pub : Fin K → SiftData | #(keptSet pub) < N} = 0 := Nat.le_zero.1 h
    rw [h0, Nat.choose_eq_zero_of_lt (not_le.1 hm)]
    simp

open Filter Topology in
/-- **With many transmitted groups the protocol does not abort**: for a fixed number `N` of
groups used, the probability that fewer than `N` of `K` groups are kept tends to `0` as
`K → ∞`. -/
theorem tendsto_abort_prob (N : ℕ) :
    Tendsto (fun K : ℕ => (#{pub : Fin K → SiftData | #(keptSet pub) < N} : ℝ) / 128 ^ K)
      atTop (𝓝 0) := by
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (N - 1)
    (r := 61 / 64) (by rw [abs_of_pos (by norm_num)]; norm_num)).const_mul ((64 / 61 : ℝ) ^ N)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun K => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop N] with K hK
  refine (abort_prob_le N).trans ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · norm_num
  have hc : (K.choose (K + 1 - N) : ℝ) ≤ (K : ℝ) ^ (N - 1) := by
    rw [Nat.choose_symm_of_eq_add (show K = (K + 1 - N) + (N - 1) by omega)]
    exact_mod_cast Nat.choose_le_pow K (N - 1)
  have hp : (61 / 64 : ℝ) ^ (K + 1 - N) = (64 / 61 : ℝ) ^ (N - 1) * (61 / 64) ^ K := by
    have : K = (K + 1 - N) + (N - 1) := by omega
    conv_rhs => rw [this, pow_add]
    rw [← mul_assoc, mul_comm ((64 / 61 : ℝ) ^ (N - 1)), mul_assoc, ← mul_pow]
    norm_num
  rw [hp]
  calc (K.choose (K + 1 - N) : ℝ) * ((64 / 61) ^ (N - 1) * (61 / 64) ^ K)
      ≤ (K : ℝ) ^ (N - 1) * ((64 / 61) ^ (N - 1) * (61 / 64) ^ K) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (64 / 61 : ℝ) ^ N * ((K : ℝ) ^ (N - 1) * (61 / 64) ^ K) := by
        have : (64 / 61 : ℝ) ^ (N - 1) ≤ (64 / 61) ^ N :=
          pow_le_pow_right₀ (by norm_num) (Nat.sub_le N 1)
        nlinarith [show (0 : ℝ) ≤ (K : ℝ) ^ (N - 1) * (61 / 64) ^ K by positivity]

end Abort

/-! ### Security of sifted BB84 -/

section Security

/-- The distance `p · D(ρ / p, σ)` of the normalized state `ρ / p` from `σ`, weighted by the
probability `p = tr ρ`. -/
noncomputable def weightedDist {X : Type} [Fintype X] [DecidableEq X] (ρ σ : Matrix X X ℂ) : ℝ :=
  ρ.trace.re * traceDistance ((((ρ.trace.re)⁻¹ : ℝ) : ℂ) • ρ) σ

open Classical in
/-- **BB84 with random bases and sifting is secure at the key rate `1 - 2 H(δ)`** (Shor-Preskill
2000, with the sifting step). Let `δ < 1/2` be the tolerated error rate, `0 ≤ R < 1 - 2 H₂(δ)`
the key rate and `ε > 0`. For all large `N` there are a decoding threshold `t` and disjoint check
sets `R_X`, `R_Z` such that the key has **at least `R N` bits** and, for **every number
`K ≥ N` of transmitted groups** and **every attack** `Att` of Eve on the `3 K` transmitted BB84
states (a channel to Bob's qubits and any finite system `E`), the following holds. Alice and Bob
choose their bases and Alice her key-position bits uniformly at random (the public sifting data
`pub`, `128^K` values); the groups where their bases agree with exactly one Hadamard basis are
kept (`BB84.keptSet`, each with probability `3/64`); the protocol **aborts** if fewer than `N`
groups are kept and otherwise runs prepare-and-measure BB84 on the first `N` kept groups with the
roles announced by the sifting data (`BB84.siftedState`), discarding the other positions. Then
there are states `τ pub M` of Eve's system and the public transcript such that the trace distance
between the joint state of the keys, `E` and the transcript and an ideal key independent of Eve,
weighted by the passing probability and averaged over the public sifting data and codes, with
**abort contributing `0`**, is **at most `ε`**.

The proof: on the selected groups the bases are those of the roles
(`BB84.keptBases_aliceBases`), so the sifted protocol is prepare-and-measure BB84 with the
attack `BB84.reducedAttack`, which absorbs the discarded positions (`BB84.siftedState_eq`);
conditioned on the kept groups the roles are uniformly random (`BB84.sum_siftData_eq`); and
`BB84.bb84_prepareMeasure_keyRate_security` applies for each kept set. -/
theorem bb84_sifted_keyRate_security {δ R : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (hR0 : 0 ≤ R) (hR : R * Real.log 2 + 2 * Real.binEntropy δ < Real.log 2) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (t : ℕ) (RX RZ : Finset (Fin N)), Disjoint RX RZ ∧
      R * N ≤ Fintype.card (KeySite RX RZ) ∧
      ∀ (K : ℕ) (hNK : N ≤ K) (E : Type) [Fintype E] [Nonempty E]
        (Att : KrausFamily (Fin K × Fin 3 → F2) ((Fin K × Fin 3 → F2) × E)), Att.IsTP →
        ∃ τ : (Fin K → SiftData) → (Matrix (Fin N) (Fin N) F2)ˣ →
            Matrix (E × Transcript (Fin N) RZ) (E × Transcript (Fin N) RZ) ℂ,
          (∀ pub M, (τ pub M).PosSemidef ∧ (τ pub M).trace = 1) ∧
          ((128 : ℝ) ^ K * Fintype.card (Matrix (Fin N) (Fin N) F2)ˣ)⁻¹ *
            ∑ pub : Fin K → SiftData, (if N ≤ #(keptSet pub) then
              ∑ M : (Matrix (Fin N) (Fin N) F2)ˣ,
                weightedDist (siftedState ⌊δ * N⌋₊ t (siftRoles hNK pub) M RX RZ
                    (siftEquiv hNK (keptSet pub)) (aliceBases pub) (bobBases pub) Att)
                  (idealKey (KeySite RX RZ → F2) ⊗ₖ τ pub M)
              else 0) ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := bb84_prepareMeasure_keyRate_security hδ0 hδ hR0 hR hε
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨t, RX, RZ, hd, hkey, hsec⟩ := hN₀ N hN
  refine ⟨t, RX, RZ, hd, hkey, fun K hNK E _ _ Att hAtt => ?_⟩
  choose τA hτA hbA using fun A : Finset (Fin K) =>
    hsec E (reducedAttack (siftEquiv hNK A) Att) (isTP_reducedAttack _ hAtt)
  refine ⟨fun pub M => τA (keptSet pub) (siftRoles hNK pub) M, fun pub M => hτA _ _ _, ?_⟩
  set C : ℝ := (Fintype.card (Matrix (Fin N) (Fin N) F2)ˣ : ℝ) with hC
  have hCpos : 0 < C := by rw [hC]; exact_mod_cast Fintype.card_pos
  let F : Finset (Fin K) → Roles (Fin N) → ℝ := fun A ω => if N ≤ #A then
    ∑ M, weightedDist (pmTranscriptState ⌊δ * N⌋₊ t ω M RX RZ
      (reducedAttack (siftEquiv hNK A) Att)) (idealKey (KeySite RX RZ → F2) ⊗ₖ τA A ω M)
    else 0
  have hterm : ∀ pub : Fin K → SiftData, (if N ≤ #(keptSet pub) then
      ∑ M : (Matrix (Fin N) (Fin N) F2)ˣ,
        weightedDist (siftedState ⌊δ * N⌋₊ t (siftRoles hNK pub) M RX RZ
            (siftEquiv hNK (keptSet pub)) (aliceBases pub) (bobBases pub) Att)
          (idealKey (KeySite RX RZ → F2) ⊗ₖ τA (keptSet pub) (siftRoles hNK pub) M)
      else 0) = F (keptSet pub) (siftRoles hNK pub) := fun pub => by
    simp only [F]
    split_ifs with h
    · refine Finset.sum_congr rfl fun M _ => ?_
      rw [siftedState_eq _ _ M RX RZ _ (keptBases_aliceBases hNK h) (keptBases_bobBases hNK h)]
    · rfl
  have hF0 : ∀ A ω, #A < N → F A ω = 0 := fun A ω h => ite_eq_right (not_le.2 h)
  have hFle : ∀ A, ∑ ω, F A ω ≤ (if N ≤ #A then 6 ^ N * C * ε else 0) := fun A => by
    simp only [F]
    split_ifs with h
    · have hb := hbA A
      rw [inv_mul_le_iff₀ (by positivity)] at hb
      simpa only [weightedDist, Fintype.card_fin, hC] using hb
    · simp
  -- the passing sifting data
  let F1 : Finset (Fin K) → Roles (Fin N) → ℝ := fun A _ => if N ≤ #A then 1 else 0
  have hcount := sum_siftData_eq hNK F1 fun A ω h => ite_eq_right (not_le.2 h)
  have hpass : ∑ pub : Fin K → SiftData, F1 (keptSet pub) (siftRoles hNK pub) ≤ 128 ^ K := by
    calc _ ≤ ∑ _pub : Fin K → SiftData, (1 : ℝ) :=
          Finset.sum_le_sum fun pub _ => by simp only [F1]; split_ifs <;> norm_num
      _ = 128 ^ K := by
          rw [sum_const, card_univ, Fintype.card_fun, card_siftData, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
          norm_cast
  have hnn : ∀ A : Finset (Fin K),
      (0 : ℝ) ≤ #{pub : Fin K → SiftData | keptSet pub = A ∧ siftRoles hNK pub = 1} :=
    fun A => Nat.cast_nonneg _
  have hsum : ∑ pub : Fin K → SiftData, F (keptSet pub) (siftRoles hNK pub) ≤
      C * ε * 128 ^ K := by
    rw [sum_siftData_eq hNK F hF0]
    calc _ ≤ ∑ A : Finset (Fin K),
          (#{pub : Fin K → SiftData | keptSet pub = A ∧ siftRoles hNK pub = 1} : ℝ) *
            (if N ≤ #A then 6 ^ N * C * ε else 0) :=
          Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hFle A) (hnn A)
      _ = C * ε * ∑ pub : Fin K → SiftData, F1 (keptSet pub) (siftRoles hNK pub) := by
          rw [hcount, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          simp only [F1, sum_const, card_univ, Fintype.card_pi, Fintype.card_perm,
            Fintype.card_fin, prod_const, nsmul_eq_mul]
          split_ifs <;> push_cast <;> ring
      _ ≤ C * ε * 128 ^ K :=
          mul_le_mul_of_nonneg_left hpass (by positivity)
  rw [Finset.sum_congr rfl fun pub _ => hterm pub, inv_mul_le_iff₀ (by positivity)]
  linarith

end Security

end BB84

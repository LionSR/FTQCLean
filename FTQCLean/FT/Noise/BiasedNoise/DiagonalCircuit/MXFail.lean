/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.MXMeasLast

/-!
# The failure probability of the logical `X̄` measurement extended rectangle

The composition of the amplitude bound of part (c1) with the coherent record theorem of part (c2)
(`docs/research/coherent-noise/biased-c2-composition-plan.md`): under coherent biased noise with
location operators `V_l = G_l + D_l + O_l`, the probability that the decoded outcome of the logical
`X̄` measurement differs from the logical input `x` plus the decoded outcome of the leading error
correction is at most `κ² ‖Ψ₀‖²` (`MXQ.prob_fail_le`).
-/

open Finset PhaseCodeThreshold BiasedCoherent

namespace DiagCirc

namespace MXQ

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {t : ℕ} (M : MXQ Q t)

omit [Fintype Q] [DecidableEq Q] in
theorem pos_lt (l : Loc t) : M.pos l < M.steps.length := by
  rw [steps, List.length_append, List.length_append, length_repsX]
  rcases l with l | ⟨r, rl⟩ | l
  · have := M.E₁.lpos_lt l; simp only [pos, Sum.elim_inl]; omega
  · have := roundX_lt r rl; simp only [pos, Sum.elim_inl, Sum.elim_inr]; omega
  · have := M.E₂.lpos_lt l; simp only [pos, Sum.elim_inr]; omega

omit [Fintype Q] [DecidableEq Q] in
/-- The time order of the locations has no repetition. -/
theorem timeOf_nodup : (timeOf M.pos (two t) M.steps.length).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun k _ => List.nodup_reverse.mpr (lsOf_nodup _ _ k), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range)
  intro a b _ _ hab l hla hlb
  rw [List.mem_reverse, mem_lsOf] at hla hlb
  exact hab (hla.symm.trans hlb)

omit [Fintype Q] [DecidableEq Q] in
/-- The time order of the locations contains every location. -/
theorem mem_timeOf (l : Loc t) : l ∈ timeOf M.pos (two t) M.steps.length := by
  simp only [timeOf, List.mem_flatMap, List.mem_range, List.mem_reverse, mem_lsOf]
  exact ⟨_, M.pos_lt l, rfl⟩

omit [Fintype Q] [FiniteDimensional ℂ H] in
theorem projRec_sum (ss : List (Step Q)) (m : ℕ → Bool) {ι : Type*} (s : Finset ι)
    (f : ι → HVec Q H) : projRec ss m (∑ i ∈ s, f i) = ∑ i ∈ s, projRec ss m (f i) :=
  map_sum (AddMonoidHom.mk' (projRec ss m) (projRec_add ss m)) f s

/-- The records on which the decoded outcome of the `X̄` measurement is not `x` plus the decoded
outcome of the leading error correction. -/
noncomputable def failSet (x : Bool) : Finset (ℕ → Bool) :=
  (recSet M.steps).filter fun m =>
    PhaseRepetition.majority t (fun k : Fin (2 * t + 1) =>
      F2.ofBool (m (M.E₁.steps.length + ridxX t k))) ≠
    F2.ofBool x + PhaseRepetition.majority t (fun k : Fin (2 * t + 1) => F2.ofBool (m (ridx t k)))

/-- **The failure probability of the logical `X̄` measurement extended rectangle under coherent
biased noise** (parts (c1) and (c2) of `docs/research/baths/biased-hamiltonian-plan.md`, composed;
Aliferis–Preskill, arXiv:0710.1301, Section 4, for the phase code of
`PhaseCodeThreshold.ExRec.measX` built from `|+⟩` preparations, `CZ` and `X` measurements).

The noisy extended rectangle is the product, in time order, of the location operators
`V_l = G_l + D_l + O_l` on `ℓ²(Q → Bool) ⊗ H` (measurements deferred), applied to the input `Ψ`.
The conclusion: the squared norm of its branches on the records of `failSet x` (the probability
of a wrong decoded `X̄` outcome, the records being orthogonal branches) is at most
`κ² ‖Ψ‖²`, with `κ = (C(A, t+1) (2 q_Z)^{t+1} + A · 2 q_X) ((1 + 2 q_Z)(1 + 2 q_X))^A` and `A`
the number of locations.

**Hypotheses that are not derived here** (the result reads: *given these forms of the location
operators, a record-only failure has probability at most `κ²`*):
* `G_l = T^G_l ∘ U_l` with `T^G_l` acting on the bath only (`hTG`): the ideal part of a location
  is its ideal gate `U_l` (a `CZ`, or nothing for preparations and measurements) times a bath
  operator.
* `D_l = T^D_l ∘ U_l` with `T^D_l` diagonal on the qubits of the location (`hTD`). At the `CZ`
  and wait locations this is the block-diagonal form given by `BiasedHam.location_decomposition`
  for a block-diagonal dephasing Hamiltonian, which is cited, not composed here. At the `|+⟩`
  preparations and the `X` measurements it is the hypothesis P3 of the plan: by
  `BiasedHam.exists_mul_plusProj` and `BiasedHam.exists_plusProj_mul` an operator acts on a
  `|+⟩` ancilla, or before a `⟨±|` measurement, as one of the form `1 ⊗ A + Z ⊗ B`; that
  reduction is cited, not composed here, and the split `V = G + D + O` with the norm bounds at
  these locations is assumed, not derived from a Hamiltonian.
* The norm bounds `‖V_l‖ ≤ 1`, `‖D_l‖ ≤ q_Z`, `‖O_l‖ ≤ q_X` (`hV`, `hD`, `hO`).
* The input: logical value `x` on the data block `D₁` (`hx`), and the block `A₁` and all ancillas
  fresh (`|+⟩`; `hA₁`, `hanc₁`, `hancX`, `hanc₂`).

Not covered: the other extended rectangles, and the output state passed on (part (c3)). -/
theorem prob_fail_le [Nontrivial H] {qZ qX : ℝ} (hZ : 0 ≤ qZ) (hX : 0 ≤ qX)
    (TG TD : Loc t → (Q → Bool) → H →ₗ[ℂ] H) (O : Loc t → HS Q H →L[ℂ] HS Q H)
    (hTG : ∀ l x y, TG l x = TG l y)
    (hTD : ∀ l x y, x (M.q₁ l) = y (M.q₁ l) → x (M.q₂ l) = y (M.q₂ l) → TD l x = TD l y)
    (hV : ∀ l, ‖toR (locLin TG M.q₁ M.q₂ (two t) l) + toR (locLin TD M.q₁ M.q₂ (two t) l) +
      O l‖ ≤ 1)
    (hD : ∀ l, ‖toR (locLin TD M.q₁ M.q₂ (two t) l)‖ ≤ qZ) (hO : ∀ l, ‖O l‖ ≤ qX)
    {Ψ : HVec Q H} {x : Bool} (hx : ∀ y, Ψ y ≠ 0 → par (univ.image M.E₁.D) y = x)
    (hA₁ : ∀ i, FreshH (M.E₁.A i) Ψ) (hanc₁ : ∀ k, FreshH (M.E₁.anc k) Ψ)
    (hancX : ∀ k, FreshH (M.ancX k) Ψ) (hanc₂ : ∀ k, FreshH (M.E₂.anc k) Ψ) :
    ∑ m ∈ M.failSet x, nsq (projRec M.steps m (WithLp.ofLp
      (((timeOf M.pos (two t) M.steps.length).reverse.map fun l =>
        toR (locLin TG M.q₁ M.q₂ (two t) l) + toR (locLin TD M.q₁ M.q₂ (two t) l) + O l).prod
        (WithLp.toLp 2 Ψ)))) ≤
      ((((Fintype.card (Loc t)).choose (t + 1) : ℝ) * (2 * qZ) ^ (t + 1) +
        Fintype.card (Loc t) * (2 * qX)) * ((1 + 2 * qZ) * (1 + 2 * qX)) ^ Fintype.card (Loc t))
          ^ 2 * nsq Ψ := by
  classical
  set G : Loc t → HS Q H →L[ℂ] HS Q H := fun l => toR (locLin TG M.q₁ M.q₂ (two t) l)
  set D : Loc t → HS Q H →L[ℂ] HS Q H := fun l => toR (locLin TD M.q₁ M.q₂ (two t) l)
  set ord := (timeOf M.pos (two t) M.steps.length).reverse
  have hnd : ord.Nodup := List.nodup_reverse.mpr M.timeOf_nodup
  have hall : ∀ l, l ∈ ord := fun l => List.mem_reverse.mpr (M.mem_timeOf l)
  set Good : (Loc t → Pat) → Prop := fun ρ => count ρ ≤ t
  set v := WithLp.toLp 2 Ψ
  rw [← sum_pathOp G D O hnd hall, ← sum_filter_add_sum_filter_not univ (IsBad Good),
    _root_.add_apply, WithLp.ofLp_add, add_comm]
  -- the good part vanishes on the failure records
  refine (sum_nsq_le_of_vanish M.steps (filter_subset _ _) _ _ fun m hm => ?_).trans ?_
  · rw [_root_.sum_apply, WithLp.ofLp_sum, projRec_sum]
    refine sum_eq_zero fun Φ hΦ => ?_
    have hΦ' := (mem_filter.mp hΦ).2
    simp only [IsBad, not_or, not_exists, not_and, not_not] at hΦ'
    obtain ⟨hinr, hgood⟩ := hΦ'
    have hinr' : ∀ l, Sum.inr l ∉ Φ := hinr
    set T : Loc t → (Q → Bool) → H →ₗ[ℂ] H := fun l => if Sum.inl l ∈ Φ then TD l else TG l
    have hloc : ∀ l x y, x (M.q₁ l) = y (M.q₁ l) → x (M.q₂ l) = y (M.q₂ l) → T l x = T l y := by
      intro l x y h1 h2
      by_cases hl : Sum.inl l ∈ Φ
      · simp only [T, hl, ↓reduceIte]; exact hTD l x y h1 h2
      · simp only [T, hl, ↓reduceIte]; exact hTG l x y
    rw [pathOp_eq_runL M.q₁ M.q₂ (two t) TG TD O Φ hinr' ord v, List.reverse_reverse,
      WithLp.ofLp_toLp, ← M.evolveD_eq_runL T, ← evolveH_eq_projRec _ _ (M.measLast T hloc)]
    by_contra hne
    set Φ' : Finset (Loc t) := univ.filter fun l => Sum.inl l ∈ Φ
    have hcard : Φ'.card ≤ t := by
      have := hgood (fun l => if Sum.inl l ∈ Φ then ((1 : F2), (0 : F2)) else 0) (fun l hl => by
        by_contra h; exact hl (by simp [h]))
      refine le_trans (le_of_eq ?_) this
      simp only [count, Φ']
      congr 1
      ext l
      by_cases h : Sum.inl l ∈ Φ <;> simp [h]
    have hid : ∀ l ∉ Φ', ∀ x y, T l x = T l y := fun l hl x y => by
      have : Sum.inl l ∉ Φ := fun h => hl (by simp [Φ', h])
      simp only [T, this, ↓reduceIte]; exact hTG l x y
    obtain ⟨hX', -⟩ := M.coherent_mx (lsOf M.pos (two t)) (lsOf_nodup _ _)
      (fun l k => mem_lsOf _ _ l k) T hloc Φ' hcard hid hx hA₁ hanc₁ hancX hanc₂ m hne
    exact (mem_filter.mp hm).2 hX'
  -- the bad part is bounded by the amplitude bound
  · have hb := norm_sum_isBad_le hZ hX
      (isLocallyBounded_pathOp (R := HS Q H →L[ℂ] HS Q H) (G := G) (D := D) (O := O) hZ hX hV
        hD hO hnd hall) (Good := Good) (t := t) fun ρ h => h
    rw [nsq_eq_norm, WithLp.toLp_ofLp, nsq_eq_norm]
    have hnorm := ContinuousLinearMap.le_opNorm (∑ Φ with IsBad Good Φ, pathOp G D O ord Φ) v
    have h0 : 0 ≤ ‖∑ Φ with IsBad Good Φ, pathOp G D O ord Φ‖ :=
      ContinuousLinearMap.opNorm_nonneg _
    calc ‖(∑ Φ with IsBad Good Φ, pathOp G D O ord Φ) v‖ ^ 2
        ≤ (‖∑ Φ with IsBad Good Φ, pathOp G D O ord Φ‖ * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hb 2) (sq_nonneg _)

end MXQ

end DiagCirc

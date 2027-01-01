/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.NoisyInput
import FTQCLean.FT.Magic.Cultivation.Unverified

/-!
# The number of rounds for an arbitrary input is exactly `d`

`VerifiedCat.colorCode_cultivation` shows that `d` rounds on an arbitrary input tolerate fewer than
`d` faults. Here we show that `r` rounds never tolerate `r` faults on an arbitrary input
(`VerifiedCat.rounds_necessary`): start from the encoded state `|0̄⟩ - ω^n |1̄⟩`, the eigenvector of
`H_XY^{⊗ n}` with eigenvalue `-1`, and flip one outcome of the readout in each round. Every check is
then passed and the state, which is orthogonal to the magic state, is unchanged. So `r ≥ d` rounds
are necessary for the fault distance `d` on arbitrary inputs, and by the theorem above sufficient.

The attack uses the freedom of the input. If the preparation is trusted to need some faults before
it gives this state, fewer rounds can be enough; that is not decided here.

## Main statements

* `VerifiedCat.stdCheck_flip`: one fault turns the projection `(1 + M)/2` into `(1 - M)/2`.
* `VerifiedCat.rounds_necessary`: `r` faults defeat `r` rounds.
-/

open Matrix
open scoped ComplexOrder

namespace VerifiedCat

open Cultivation

variable {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]

section Flip

variable {T : Finset (Fin n)} {hT : T.Nonempty} {P : Finset (Finset (Fin n))}
  {U : Matrix F2 F2 ℂ} {hU : U * Uᴴ = 1}

/-- Without faults some outcome leaves a nonzero multiple of `v + M v`. -/
theorem stdCheck_accept (hP : ∀ f ∈ P, f ⊆ T) : ∃ K m, ∃ a : ℂ, a ≠ 0 ∧
    (stdCheck T hT P U hU).check.Run (stdCheck T hT P U hU).check.circuit 0 K ∧
    ∀ v, slice (K *ᵥ input v) m = a • (v + (stdCheck T hT P U hU).check.measured *ᵥ v) := by
  have hmem : ∀ q ∈ T, q ∈ T.min' hT :: (T.erase (T.min' hT)).toList := fun q hq => by
    by_cases h : q = T.min' hT <;> simp [h, hq]
  obtain ⟨a, ha0, ha⟩ := Check.std_ideal (fun _ => U) (fun _ => hU) (fun e : Pairs P => e.val) 0
    (T.min' hT) (T.erase (T.min' hT)).toList
    (List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩) T hmem Finset.univ.toList
    (Finset.nodup_toList _) (fun e => by simp) fun e => by
      obtain ⟨f, hf, h1, h2⟩ := e.property.2
      exact ⟨hmem _ (hP f hf h1), hmem _ (hP f hf h2)⟩
  refine ⟨_, 0, a 0, ha0 0 fun _ _ => rfl, Check.run_ideal _ _, fun v => ?_⟩
  have h1 := ha v 0
  simp only [Pi.zero_apply, ↓reduceIte, Finset.prod_const_one, one_smul, implies_true] at h1
  exact h1

/-- **One fault flips the outcome of a check**: with a wrong outcome of the readout of one cat
qubit, some accepted outcome leaves a nonzero multiple of `v - M v`. -/
theorem stdCheck_flip (hP : ∀ f ∈ P, f ⊆ T) : ∃ K m, ∃ a : ℂ, a ≠ 0 ∧
    (stdCheck T hT P U hU).check.Run (stdCheck T hT P U hU).check.circuit 1 K ∧
    ∀ v, slice (K *ᵥ input v) m = a • (v - (stdCheck T hT P U hU).check.measured *ᵥ v) := by
  set t := T.min' hT with ht
  set l := (T.erase t).toList with hl
  have hnd : (t :: l).Nodup := List.nodup_cons.2 ⟨by simp [hl], Finset.nodup_toList _⟩
  have hmem : ∀ q ∈ T, q ∈ t :: l := fun q hq => by
    by_cases h : q = t <;> simp [hl, h, hq]
  let c : Check (Fin n) (Pairs P) := (stdCheck T hT P U hU).check
  let c' : Check (Fin n) (Pairs P) := Check.std (fun _ => U) (fun _ => hU) (fun e => e.val)
    (Pi.single t 1) t l hnd T hmem Finset.univ.toList (Finset.nodup_toList _) fun e => by simp
  let bad : Loc (Fin n) (Pairs P) → Bool
    | .read q => q = t
    | _ => false
  have hop : ∀ ℓ, bad ℓ = false → c'.op ℓ = c.op ℓ := by
    intro ℓ hℓ
    cases ℓ with
    | read q =>
      have hq : q ≠ t := by simpa [bad] using hℓ
      change single (cat q) (projX ((Pi.single t 1 : Fin n → F2) q)) =
        single (cat q) (projX 0)
      rw [Pi.single_eq_of_ne hq]
    | _ => rfl
  have hsupp : ∀ ℓ, (c'.op ℓ).IsSupportedOn (X := fun _ => F2) (c.support ℓ) := fun ℓ => by
    have h : c.support ℓ = c'.support ℓ := by cases ℓ <;> rfl
    rw [h]
    exact c'.isSupportedOn_op ℓ
  have hcount : c.circuit.countP bad = 1 := by
    have h1 : c.circuit = c.prep ++ c.main ++ (t :: l).map .read := rfl
    rw [h1, List.countP_append, List.countP_append]
    have h2 : c.prep.countP bad = 0 := by
      rw [List.countP_eq_zero]
      intro ℓ hℓ
      rcases c.prep_mem ℓ hℓ with ⟨r, rfl⟩ | ⟨q, rfl⟩ | ⟨p, q, rfl⟩ <;> simp [bad]
    have h3 : c.main.countP bad = 0 := by
      rw [List.countP_eq_zero]
      intro ℓ hℓ
      rcases c.main_mem ℓ hℓ with ⟨r, rfl⟩ | ⟨e, b, rfl⟩ | ⟨e, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
        <;> simp [bad]
    have h4 : (l.map (Loc.read : Fin n → Loc (Fin n) (Pairs P))).countP bad = 0 := by
      rw [List.countP_eq_zero]
      intro ℓ hℓ
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hℓ
      have : q ≠ t := by
        rintro rfl
        exact (List.nodup_cons.1 hnd).1 hq
      simp [bad, this]
    rw [h2, h3, List.map_cons, List.countP_cons_of_pos (by simp [bad]), h4]
  obtain ⟨a, ha0, ha⟩ := Check.std_ideal (fun _ => U) (fun _ => hU) (fun e : Pairs P => e.val)
    (Pi.single t 1) t l hnd T hmem Finset.univ.toList (Finset.nodup_toList _) (fun e => by simp)
    fun e => by
      obtain ⟨f, hf, h1, h2⟩ := e.property.2
      exact ⟨hmem _ (hP f hf h1), hmem _ (hP f hf h2)⟩
  have hsign : ∏ q ∈ (t :: l).toFinset,
      (if (Pi.single t 1 : Fin n → F2) q = 0 then (1 : ℂ) else -1) = -1 := by
    rw [Finset.prod_eq_single t]
    · simp
    · intro q _ hq
      simp [Pi.single_eq_of_ne hq]
    · simp
  have heq : seqOp c'.op c.circuit = c'.ideal c.circuit := seqOp_eq_ideal c' _ fun _ _ => rfl
  refine ⟨seqOp c'.op c.circuit, 0, a 0, ha0 0 fun _ _ => rfl, ?_, fun v => ?_⟩
  · have h := run_seqOp c bad hop hsupp c.circuit
    rwa [hcount] at h
  · have h1 := ha v 0
    simp only [Pi.zero_apply, implies_true, ↓reduceIte, hsign, neg_smul, one_smul,
      ← sub_eq_add_neg] at h1
    exact (congrArg (fun A => slice (A *ᵥ input v) (0 : Fin n ⊕ Pairs P → F2)) heq).trans h1

end Flip

theorem Rounds.append {cs cs' : List (AnyCheck (Fin n))} {s s' : ℕ} {v u w : (Fin n → F2) → ℂ}
    (h : Rounds cs s v u) (h' : Rounds cs' s' u w) : Rounds (cs ++ cs') (s + s') v w := by
  induction h with
  | nil => rwa [zero_add]
  | cons m hK _ ih => rw [add_assoc]; exact .cons m hK (ih h')

/-- Checks that fix `v` can pass without faults and leave a nonzero multiple of it. -/
theorem rounds_of_fixed {cs : List (AnyCheck (Fin n))} {v : (Fin n → F2) → ℂ}
    (h : ∀ c ∈ cs, ∃ K m, ∃ a : ℂ, a ≠ 0 ∧ c.check.Run c.check.circuit 0 K ∧
      ∀ v, slice (K *ᵥ input v) m = a • (v + c.check.measured *ᵥ v))
    (hv : ∀ c ∈ cs, c.check.measured *ᵥ v = v) :
    ∀ y : ℂ, y ≠ 0 → ∃ z : ℂ, z ≠ 0 ∧ Rounds cs 0 (y • v) (z • v) := by
  induction cs with
  | nil => exact fun y hy => ⟨y, hy, .nil _⟩
  | cons c cs ih =>
    intro y hy
    obtain ⟨K, m, a, ha, hK, hs⟩ := h c List.mem_cons_self
    have hstep : slice (K *ᵥ input (y • v)) m = (a * (2 * y)) • v := by
      rw [hs, Matrix.mulVec_smul, hv c List.mem_cons_self]
      module
    obtain ⟨z, hz, hr⟩ := ih (fun c' h' => h c' (List.mem_cons_of_mem _ h'))
      (fun c' h' => hv c' (List.mem_cons_of_mem _ h')) (a * (2 * y))
      (mul_ne_zero ha (mul_ne_zero two_ne_zero hy))
    exact ⟨z, hz, .cons (s := 0) (s' := 0) m hK (hstep ▸ hr)⟩

theorem star_cosetState (C : CSSCode (Fin n)) (u : Fin n → F2) :
    star (C.cosetState u) = C.cosetState u := by
  funext σ
  simp only [Pi.star_apply, CSSCode.cosetState]
  split_ifs <;> simp

theorem cosetState_orth (C : CSSCode (Fin n)) (h1 : (1 : Fin n → F2) ∉ C.C_X) :
    C.cosetState 0 ⬝ᵥ C.cosetState 1 = 0 := by
  rw [dotProduct]
  refine Finset.sum_eq_zero fun σ _ => ?_
  simp only [CSSCode.cosetState, sub_zero]
  by_cases h : σ ∈ C.C_X
  · have : σ - 1 ∉ C.C_X := fun h' => h1 (by simpa using C.C_X.sub_mem h h')
    simp [this]
  · simp [h]

theorem cosetState_self_ne_zero (C : CSSCode (Fin n)) (u : Fin n → F2) :
    C.cosetState u ⬝ᵥ C.cosetState u ≠ 0 := by
  intro h
  have h1 : C.cosetState u = 0 := by
    rw [← dotProduct_star_self_eq_zero, star_cosetState, h]
  have h2 := congrFun h1 u
  simp [CSSCode.cosetState] at h2

/-- **`r` faults defeat `r` rounds on an arbitrary input.** On a self-dual doubly even color code
with an odd number of qubits, for every number `r` of rounds there are an input `v` in the code and
a run with `r` faults that is accepted and leaves a state in the code that is not a multiple of the
magic state. Together with `VerifiedCat.colorCode_cultivation`, the least number of rounds that
tolerates every set of fewer than `d` faults on every input is `d`. -/
theorem rounds_necessary (K : ColorComplex2D (Fin n) Φ) (hDE : K.toCSSCode.IsDoublyEven)
    (hodd : Odd n) (hne : ∀ f, (K.face f).Nonempty)
    (hn : (Finset.univ : Finset (Fin n)).Nonempty) (r : ℕ) :
    ∃ v ∈ K.toStabCode.codeSpace, ∃ w,
      Rounds (List.replicate r (colorRound K hne hn)).flatten r v w ∧
      ¬ ∃ z : ℂ, ∀ φ ∈ K.toStabCode.codeSpace,
        star φ ⬝ᵥ w = z * (star φ ⬝ᵥ magic K.toCSSCode) := by
  classical
  set C := K.toCSSCode with hC
  have hone := one_mem_dual_C_Z C K.isSelfDual hDE
  have hone' : (1 : Fin n → F2) ∉ C.C_X := one_notMem_C_X C hDE (by rwa [Fintype.card_fin])
  set ω := omega ^ Fintype.card (Fin n) with hω
  have hω0 : ω ≠ 0 := pow_ne_zero _ omega_ne_zero
  set v : (Fin n → F2) → ℂ := C.cosetState 0 - ω • C.cosetState 1 with hv
  have h0 : C.cosetState 0 ∈ K.toStabCode.codeSpace :=
    CSSCode.cosetState_mem_codeSpace (Submodule.zero_mem _)
  have h1 : C.cosetState 1 ∈ K.toStabCode.codeSpace := CSSCode.cosetState_mem_codeSpace hone
  have hvQ : v ∈ K.toStabCode.codeSpace := Submodule.sub_mem _ h0 (Submodule.smul_mem _ _ h1)
  have hMv : hxyN (Fin n) *ᵥ v = -v := by
    rw [hv, mulVec_sub, mulVec_smul, hxyN_mulVec_cosetState_zero C hDE,
      hxyN_mulVec_cosetState_one C hDE, smul_smul, inv_pow, mul_inv_cancel₀ hω0, one_smul, neg_sub]
  have hT : (stdCheck Finset.univ hn (Finset.univ.image K.face) tGate
      tGate_unitary).check.measured = hxyN (Fin n) := by
    rw [stdCheck_measured, hxyN]
    congr 1
    funext q
    simp [tGate_conj]
  -- one round
  have hround : ∀ y : ℂ, y ≠ 0 → ∃ z : ℂ, z ≠ 0 ∧
      Rounds (colorRound K hne hn) 1 (y • v) (z • v) := by
    intro y hy
    let st : List (AnyCheck (Fin n)) :=
      Finset.univ.toList.map (fun f => stdCheck (K.face f) (hne f) {K.face f} 1 (by simp)) ++
        Finset.univ.toList.map
          (fun f => stdCheck (K.face f) (hne f) {K.face f} hadamard hadamard_unitary)
    have hsplit : colorRound K hne hn =
        st ++ [stdCheck Finset.univ hn (Finset.univ.image K.face) tGate tGate_unitary] := by
      rw [colorRound, ← List.append_assoc]
    have hsub : ∀ f, ∀ g ∈ ({K.face f} : Finset (Finset (Fin n))), g ⊆ K.face f := fun f g hg =>
      (Finset.mem_singleton.1 hg).subset
    have hgenby := CSSCode.ofCheck_isGeneratedBy K.checkMatrix K.checkMatrix
      K.checkMatrix_mul_transpose_eq_zero
    obtain ⟨z, hz, hst⟩ := rounds_of_fixed (cs := st) (v := v) (fun c hc => by
        rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
        · exact stdCheck_accept (hsub f)
        · exact stdCheck_accept (hsub f))
      (fun c hc => by
        rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
        · exact (congrArg (· *ᵥ v) (piKron_X (K.face f))).trans
            (hgenby.mem_codeSpace_iff.1 hvQ (Sum.inl f))
        · exact (congrArg (· *ᵥ v) (piKron_Z (K.face f))).trans
            (hgenby.mem_codeSpace_iff.1 hvQ (Sum.inr f))) y hy
    obtain ⟨A, m, a, ha, hA, hs⟩ := stdCheck_flip (T := Finset.univ) (hT := hn)
      (P := Finset.univ.image K.face) (U := tGate) (hU := tGate_unitary)
      fun f _ => Finset.subset_univ f
    have hstep : slice (A *ᵥ input (z • v)) m = (a * (2 * z)) • v := by
      rw [hs, hT, Matrix.mulVec_smul, hMv]
      module
    refine ⟨a * (2 * z), mul_ne_zero ha (mul_ne_zero two_ne_zero hz), ?_⟩
    rw [hsplit]
    have hnil : Rounds [] 0 (slice (A *ᵥ input (z • v)) m) ((a * (2 * z)) • v) := by
      rw [hstep]
      exact .nil _
    have hlast := hst.append (Rounds.cons (c := stdCheck Finset.univ hn (Finset.univ.image K.face)
      tGate tGate_unitary) m hA hnil)
    exact hlast
  have hall : ∀ r : ℕ, ∀ y : ℂ, y ≠ 0 → ∃ z : ℂ, z ≠ 0 ∧
      Rounds (List.replicate r (colorRound K hne hn)).flatten r (y • v) (z • v) := by
    intro r
    induction r with
    | zero => exact fun y hy => ⟨y, hy, .nil _⟩
    | succ r ih =>
      intro y hy
      obtain ⟨z, hz, h1⟩ := hround y hy
      obtain ⟨z', hz', h2⟩ := ih z hz
      refine ⟨z', hz', ?_⟩
      rw [List.replicate_succ, List.flatten_cons, add_comm]
      exact h1.append h2
  obtain ⟨z, hz, hrun⟩ := hall r 1 one_ne_zero
  rw [one_smul] at hrun
  refine ⟨v, hvQ, z • v, hrun, ?_⟩
  rintro ⟨y, hy⟩
  -- the overlaps with the coset states
  have hstar := star_cosetState C
  have horth := cosetState_orth C hone'
  have hself := cosetState_self_ne_zero C
  have e0 := hy _ h0
  have e1 := hy _ h1
  rw [hstar, dotProduct_smul, hv, magic, dotProduct_sub, dotProduct_add, dotProduct_smul,
    horth] at e0
  rw [hstar, dotProduct_smul, hv, magic, dotProduct_sub, dotProduct_add, dotProduct_smul,
    dotProduct_comm (C.cosetState 1) (C.cosetState 0), horth] at e1
  simp only [smul_eq_mul, mul_zero, sub_zero, add_zero, zero_sub, zero_add] at e0 e1
  have f0 : z = y := mul_right_cancel₀ (hself 0) e0
  have f1 : -z = y := by
    refine mul_right_cancel₀ (mul_ne_zero hω0 (hself 1)) ?_
    linear_combination e1
  have : (2 : ℂ) * z = 0 := by linear_combination f0 - f1
  exact hz ((mul_eq_zero.1 this).resolve_left two_ne_zero)

end VerifiedCat

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.BaconShor.BaconShor5Compile
import FTQCLean.FT.Tower.Coherent.QubitBathOps
import FTQCLean.FT.Tower.Coherent.Distill
import FTQCLean.FT.Gadget.LogicalCircuits.LogicalCSSLaw
import FTQCLean.ForMathlib.Fintype.Enumeration

/-!
# Gate teleportation as a CSS circuit

This file proves the Hilbert-space identity behind gate teleportation (Gottesman,
arXiv:1310.2984, Section 6, l.441) in the Kraus formalism of `CSSTower`, with no faults. A data
register `W_0` of `n = card ι` qubits carrying `ψ` is teleported `N` times: the step `k`
consumes the pair `(A_k, W_{k+1})` prepared in the normalized vectorized operator
`2^{-n/2} ∑_a |a⟩ ⊗ U_k|a⟩`, applies transversal `CNOT`s from `W_k` to `A_k`, measures `A_k` in
the `Z` basis (outcomes `x_k`) and `W_k` in the `X` basis (outcomes `z_k`). The output register
`W_N` is measured in the `Z` or the `X` basis.

## Main statements

* `LogicalTeleport.kprod_stepsProg_mulVec`: the branch lemma, for arbitrary matrices `U_k`; on
  the record `(x, z)` the output register carries
  `U_{N-1} X^{x_{N-1}} Z^{z_{N-1}} ⋯ U_0 X^{x_0} Z^{z_0} ψ`, up to an explicit scalar.
* `LogicalTeleport.bornLawI_teleChain`: if every `U_k` is Clifford with the frame map `Γ_k`, the
  Born law of the chain, read out with the Pauli-frame correction, is `|(U_{N-1} ⋯ U_0 ψ)(y)|²`
  for a final `Z` measurement and `|(H^{⊗n} U_{N-1} ⋯ U_0 ψ)(y)|²` for a final `X` measurement.
* `LogicalTeleport.bornLawI_teleChain_permMat`: for one step through a logical CNOT circuit this
  recovers `LogicalCSS.born_permVec_cssVec`.

## Conventions

`pmat a b = X^a Z^b`; the frame is updated by `f ↦ Γ_k((x_k | z_k) + f)`, where `Γ_k` is any map
(linearity of `Γ_k` is not needed). No unitarity of `U_k` and no normalization of `ψ` are
assumed. The pair registers are not separate circuits: the whole chain is one `Circuit` on the
qubits `(Fin (N + 1) ⊕ Fin N) × ι`.
-/

open Matrix Finset

open scoped ComplexOrder

namespace LogicalTeleport

open CSSTower CSSInput MagicRealize BS5Compile

/-! ### Registers -/

section Reg

variable {R ι : Type} [DecidableEq R]

/-- The register `r` of a basis word of the qubits `R × ι`. -/
def reg (s : R × ι → F2) (r : R) : ι → F2 := fun i => s (r, i)

/-- The basis word `s` with the register `r` replaced by `u`. -/
def setReg (s : R × ι → F2) (r : R) (u : ι → F2) : R × ι → F2 :=
  fun q => if q.1 = r then u q.2 else s q

theorem reg_setReg_self (s : R × ι → F2) (r : R) (u : ι → F2) : reg (setReg s r u) r = u := by
  funext i
  simp [reg, setReg]

theorem reg_setReg_of_ne (s : R × ι → F2) {r r' : R} (h : r' ≠ r) (u : ι → F2) :
    reg (setReg s r u) r' = reg s r' := by
  funext i
  simp [reg, setReg, h]

theorem setReg_reg (s : R × ι → F2) (r : R) : setReg s r (reg s r) = s := by
  funext q
  by_cases h : q.1 = r
  · simp only [setReg, h, ↓reduceIte, reg]
    rw [← h]
  · simp [setReg, h]

theorem setReg_setReg (s : R × ι → F2) (r : R) (u u' : ι → F2) :
    setReg (setReg s r u) r u' = setReg s r u' := by
  funext q
  by_cases h : q.1 = r <;> simp [setReg, h]

end Reg

/-! ### The three layers of a teleportation step -/

section Layers

variable {R ι : Type} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

omit [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι] in
theorem ne_pair {d a : R} (h : d ≠ a) (i : ι) : (d, i) ≠ (a, i) :=
  fun e => h (congrArg Prod.fst e)

/-- **The transversal `CNOT`s** from the register `d` to the register `a`, on the qubits of a
list without repetition: the register `a` is shifted by the register `d` on the listed qubits,
times `∏ bz`, which vanishes on a branch with a nonzero `CNOT` outcome. -/
theorem foldl_cnot {d a : R} (h : d ≠ a) (b : ι → Bool) (v : (R × ι → F2) → ℂ) :
    ∀ l : List ι, l.Nodup →
      l.foldl (fun v i => kraus false (.cnot (d, i) (a, i) (ne_pair h i)) 0 (b i) *ᵥ v) v =
        (l.map fun i => bz (b i)).prod •
          fun s => v (setReg s a (reg s a + fun i => if i ∈ l then s (d, i) else 0)) := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _
    funext s
    simp only [List.foldl_nil, List.map_nil, List.prod_nil, one_smul, List.not_mem_nil,
      ↓reduceIte]
    rw [show (fun _ : ι => (0 : F2)) = 0 from rfl, add_zero, setReg_reg]
  | append_singleton l i ih =>
    intro hl
    rw [List.nodup_append] at hl
    have hi : i ∉ l := fun hm => hl.2.2 i hm i List.mem_cons_self rfl
    rw [List.foldl_append, ih hl.1, List.foldl_cons, List.foldl_nil, k_cnot, Matrix.mulVec_smul,
      smul_smul, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      mul_comm]
    congr 1
    funext s
    rw [Clifford.cnot_mulVec_apply (ne_pair h i)]
    congr 1
    funext q
    obtain ⟨r, j⟩ := q
    by_cases hr : r = a
    · subst hr
      by_cases hj : j = i
      · subst hj
        simp [setReg, reg, hi]
      · have hj' : (r, j) ≠ (r, i) := fun e => hj (congrArg Prod.snd e)
        simp [setReg, reg, hj]
    · have hr' : (r, j) ≠ (a, i) := fun e => hr (congrArg Prod.fst e)
      simp [setReg, hr]

/-- **The transversal `Z` measurement** of the register `a` with the outcomes `b`. -/
theorem foldl_measZ (a : R) (b : ι → Bool) :
    ∀ (l : List ι) (v : (R × ι → F2) → ℂ),
      l.foldl (fun v i => kraus false (.meas (a, i)) 0 (b i) *ᵥ v) v =
        fun s => if ∀ i ∈ l, s (a, i) = F2.ofBool (b i) then v s else 0
  | [], v => by simp
  | i :: l, v => by
    rw [List.foldl_cons, foldl_measZ a b l]
    funext s
    simp only [k_measZ, measZ_mulVec, List.forall_mem_cons]
    by_cases h1 : s (a, i) = F2.ofBool (b i) <;>
      by_cases h2 : ∀ i' ∈ l, s (a, i') = F2.ofBool (b i') <;> simp [h1, h2]

/-- **The transversal `X` measurement** of the register `d` with the outcomes `b`, on the qubits of
a list without repetition: the average over the words `u` of the register that agree with `s` off
the list, with the signs `(-1)^{b · (u + s_d)}`. -/
theorem foldl_measX (d : R) (b : ι → Bool) (v : (R × ι → F2) → ℂ) :
    ∀ l : List ι, l.Nodup →
      l.foldl (fun v i => kraus true (.meas (d, i)) 0 (b i) *ᵥ v) v =
        fun s => (1 / 2 : ℂ) ^ l.length * ∑ u : ι → F2,
          if ∀ i, i ∉ l → u i = s (d, i) then
            F2.sign ℂ ((fun i => F2.ofBool (b i)) ⬝ᵥ (u + reg s d)) * v (setReg s d u) else 0 := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _
    funext s
    simp only [List.foldl_nil, List.length_nil, pow_zero, one_mul, List.not_mem_nil,
      not_false_eq_true, forall_const]
    rw [Finset.sum_eq_single (reg s d)]
    · simp [F2.vec_add_self, setReg_reg, reg]
    · intro u _ hu
      rw [ite_eq_right_iff]
      intro h
      exact absurd (funext h) hu
    · simp
  | append_singleton l i ih =>
    intro hl
    rw [List.nodup_append] at hl
    have hi : i ∉ l := fun hm => hl.2.2 i hm i List.mem_cons_self rfl
    rw [List.foldl_append, ih hl.1, List.foldl_cons, List.foldl_nil, k_measX]
    funext s
    rw [measX_mulVec]
    set bv : ι → F2 := fun i => F2.ofBool (b i)
    set s' := Function.update s (d, i) (s (d, i) + 1)
    have hs' : ∀ j, s' (d, j) = s (d, j) + (Pi.single i (1 : F2) : ι → F2) j := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [s']
      · simp [s', hj]
    have h1 : ∀ u, setReg s' d u = setReg s d u := by
      intro u
      funext q
      by_cases hq : q.1 = d
      · simp [setReg, hq]
      · have hq' : q ≠ (d, i) := fun e => hq (congrArg Prod.fst e)
        simp [setReg, hq, s', Function.update_of_ne hq']
    have h2 : reg s' d = reg s d + (Pi.single i (1 : F2) : ι → F2) := funext hs'
    have hF : ∀ x y : F2, x ≠ y → x = y + 1 := by decide
    have key : ∀ u : ι → F2,
        (if ∀ j, j ∉ l → u j = s (d, j) then
          F2.sign ℂ (bv ⬝ᵥ (u + reg s d)) * v (setReg s d u) else 0) +
        F2.sign ℂ (bv i) * (if ∀ j, j ∉ l → u j = s' (d, j) then
          F2.sign ℂ (bv ⬝ᵥ (u + reg s' d)) * v (setReg s' d u) else 0) =
        if ∀ j, j ∉ l ++ [i] → u j = s (d, j) then
          F2.sign ℂ (bv ⬝ᵥ (u + reg s d)) * v (setReg s d u) else 0 := by
      intro u
      have hsg : F2.sign ℂ (bv i) * (F2.sign ℂ (bv ⬝ᵥ (u + reg s' d)) * v (setReg s' d u)) =
          F2.sign ℂ (bv ⬝ᵥ (u + reg s d)) * v (setReg s d u) := by
        rw [h1, h2, ← add_assoc, dotProduct_add, F2.sign_add, dotProduct_single, mul_one,
          ← mul_assoc, ← mul_assoc, mul_comm (F2.sign ℂ (bv i)),
            mul_assoc (F2.sign ℂ _) (F2.sign ℂ (bv i)),
          F2.sign_mul_self, mul_one]
      by_cases hu : u i = s (d, i)
      · have c2 : ¬ ∀ j, j ∉ l → u j = s' (d, j) := fun h => by
          have := h i hi
          rw [hs', hu, Pi.single_eq_same] at this
          exact (show ∀ x : F2, x ≠ x + 1 by decide) _ this
        have hc : (∀ j, j ∉ l → u j = s (d, j)) ↔ ∀ j, j ∉ l ++ [i] → u j = s (d, j) := by
          constructor
          · intro h j hj
            exact h j fun hm => hj (List.mem_append_left _ hm)
          · intro h j hj
            by_cases hji : j = i
            · rw [hji, hu]
            · exact h j (by simp [hj, hji])
        rw [ite_eq_right c2, mul_zero, add_zero]
        exact if_congr hc rfl rfl
      · have c1 : ¬ ∀ j, j ∉ l → u j = s (d, j) := fun h => hu (h i hi)
        have hc : (∀ j, j ∉ l → u j = s' (d, j)) ↔ ∀ j, j ∉ l ++ [i] → u j = s (d, j) := by
          constructor
          · intro h j hj
            have hji : j ≠ i := fun e => hj (by simp [e])
            rw [h j fun hm => hj (List.mem_append_left _ hm), hs', Pi.single_eq_of_ne hji,
              add_zero]
          · intro h j hj
            rw [hs']
            by_cases hji : j = i
            · subst hji
              rw [Pi.single_eq_same]
              exact hF _ _ hu
            · rw [Pi.single_eq_of_ne hji, add_zero]
              exact h j (by simp [hj, hji])
        rw [ite_eq_right c1, zero_add]
        by_cases hc' : ∀ j, j ∉ l ++ [i] → u j = s (d, j)
        · rw [ite_eq_left (hc.mpr hc'), ite_eq_left hc', hsg]
        · rw [ite_eq_right (fun h => hc' (hc.mp h)), ite_eq_right hc', mul_zero]
    rw [List.length_append, List.length_singleton, pow_succ,
      ← Finset.sum_congr rfl fun u _ => key u, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

/-- **One teleportation step** (Gottesman, arXiv:1310.2984, Section 6, l.441). On a word whose
amplitude is `Θ · χ(s_d) · M(s_b, s_a)`, with `Θ` independent of the registers `d` and `a`: the
transversal `CNOT`s from `d` to `a`, the `Z` measurement of `a` with the outcomes `x` and the `X`
measurement of `d` with the outcomes `z` leave `a` in `|x⟩`, `d` in the sign state
`(-1)^{z · s_d}`, and the register `b` in `2^{-n} M X^x Z^z χ`. The factor `∏ bz` vanishes on a
branch with a nonzero `CNOT` outcome. -/
theorem teleStep_apply {d a b : R} (hda : d ≠ a) (hdb : d ≠ b) (hab : a ≠ b) (c x z : ι → Bool)
    (Θ : (R × ι → F2) → ℂ) (hΘd : ∀ s u, Θ (setReg s d u) = Θ s)
    (hΘa : ∀ s u, Θ (setReg s a u) = Θ s) (χ : (ι → F2) → ℂ) (M : Matrix (ι → F2) (ι → F2) ℂ) :
    (Fintype.univList ι).foldl (fun v i => kraus true (.meas (d, i)) 0 (z i) *ᵥ v)
      ((Fintype.univList ι).foldl (fun v i => kraus false (.meas (a, i)) 0 (x i) *ᵥ v)
        ((Fintype.univList ι).foldl (fun v i => kraus false (.cnot (d, i) (a, i) (ne_pair hda i)) 0
            (c i) *ᵥ v)
          fun s => Θ s * χ (reg s d) * M (reg s b) (reg s a))) =
      (∏ i, bz (c i)) • fun s =>
        (if reg s a = (fun i => F2.ofBool (x i)) then
          (1 / 2 : ℂ) ^ Fintype.card ι * F2.sign ℂ ((fun i => F2.ofBool (z i)) ⬝ᵥ reg s d) else 0) *
            Θ s *
          (M *ᵥ (pmat (fun i => F2.ofBool (x i)) (fun i => F2.ofBool (z i)) *ᵥ χ)) (reg s b) := by
  rw [foldl_cnot hda c _ _ Fintype.nodup_univList, foldl_measZ, foldl_measX _ _ _ _
      Fintype.nodup_univList]
  funext s
  simp only [Fintype.univList, Finset.mem_toList, Finset.mem_univ, not_true_eq_false,
      IsEmpty.forall_iff,
    forall_const, ↓reduceIte, Finset.length_toList, Finset.card_univ, Pi.smul_apply,
    smul_eq_mul, implies_true, Finset.prod_map_toList]
  have e1 : ∀ u : ι → F2, (fun i => setReg s d u (d, i)) = u := fun u => reg_setReg_self s d u
  have e2 : ∀ u : ι → F2, reg (setReg s d u) a = reg s a := fun u => reg_setReg_of_ne s hda.symm u
  have e3 : ∀ u : ι → F2, (∀ i, setReg s d u (a, i) = F2.ofBool (x i)) ↔
    reg s a = fun i => F2.ofBool (x i) :=
    fun u => by rw [← e2 u, funext_iff]; rfl
  have hΘ : ∀ u : ι → F2, Θ (setReg (setReg s d u) a (reg s a + u)) = Θ s := fun u => by
    rw [hΘa, hΘd]
  have rd : ∀ u : ι → F2, reg (setReg (setReg s d u) a (reg s a + u)) d = u := fun u => by
    rw [reg_setReg_of_ne _ hda, reg_setReg_self]
  have rb : ∀ u : ι → F2, reg (setReg (setReg s d u) a (reg s a + u)) b = reg s b := fun u => by
    rw [reg_setReg_of_ne _ hab.symm, reg_setReg_of_ne _ hdb.symm]
  have ra : ∀ u : ι → F2, reg (setReg (setReg s d u) a (reg s a + u)) a = reg s a + u :=
    fun u => reg_setReg_self _ _ _
  simp only [e1, e2, e3, hΘ, rd, rb, ra]
  by_cases hx : reg s a = fun i => F2.ofBool (x i)
  · simp only [hx, ↓reduceIte]
    have hR : (M *ᵥ (pmat (fun i => F2.ofBool (x i)) (fun i => F2.ofBool (z i)) *ᵥ χ)) (reg s b) =
        ∑ u, M (reg s b) (u + fun i => F2.ofBool (x i)) * (F2.sign ℂ ((fun i => F2.ofBool (z i)) ⬝ᵥ
          u) * χ u) := by
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (Equiv.addRight (fun i => F2.ofBool (x i)))]
      simp only [Equiv.coe_addRight, CSSTower.pmat_mulVec_apply, add_assoc, F2.vec_add_self,
        add_zero]
    rw [hR, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [dotProduct_add, F2.sign_add, add_comm (fun i => F2.ofBool (x i)) u]
    ring
  · simp [hx]

end Layers

/-! ### The teleportation chain -/

section Chain

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The labels of the chain: `(k, j, i)` for the `CNOT` (`j = 0`), the `Z` measurement (`j = 1`)
and the `X` measurement (`j = 2`) of the qubit `i` in the step `k`; `i` for the final
measurement of the qubit `i` of the output register. -/
abbrev Lab (N : ℕ) (ι : Type) : Type := Fin N × Fin 3 × ι ⊕ ι

/-- The registers of the chain: the data registers `W_0, …, W_N` (`W_0` the input, `W_{k+1}` the
second half of the pair consumed by the step `k`) and the first halves `A_0, …, A_{N-1}`. -/
abbrev Rg (N : ℕ) : Type := Fin (N + 1) ⊕ Fin N

variable (ι) in
/-- **The locations of the step `k`**: the transversal `CNOT`s from `W_k` to `A_k`, the
transversal `Z` measurement of `A_k` and the transversal `X` measurement of `W_k`. -/
noncomputable def stepProg (k : Fin N) : List (Lab N ι × Op (Rg N × ι)) :=
  (Fintype.univList ι).map (fun i => (.inl (k, 0, i),
      .cnot (.inl k.castSucc, i) (.inr k, i) (ne_pair Sum.inl_ne_inr i))) ++
    (Fintype.univList ι).map (fun i => (.inl (k, 1, i), .meas (.inr k, i))) ++
    (Fintype.univList ι).map (fun i => (.inl (k, 2, i), .meas (.inl k.castSucc, i)))

/-- The bases of the chain: the `X` measurements of the steps, and the final measurement in the
`X` basis exactly when `xb`. -/
def basisC (xb : Bool) : Lab N ι → Bool
  | .inl p => decide (p.2.1 = 2)
  | .inr _ => xb

/-- The `Z` outcomes of the step `k` (the measurement of `A_k`). -/
def bellX (r : Lab N ι → Bool) (k : Fin N) : ι → F2 := fun i => F2.ofBool (r (.inl (k, 1, i)))

/-- The `X` outcomes of the step `k` (the measurement of `W_k`). -/
def bellZ (r : Lab N ι → Bool) (k : Fin N) : ι → F2 := fun i => F2.ofBool (r (.inl (k, 2, i)))

/-- **The register after the steps `ks`** on the branch `m`:
`U_k X^{x_k} Z^{z_k} ⋯ U_0 X^{x_0} Z^{z_0} ψ`. -/
noncomputable def chiL (U : Fin N → Matrix (ι → F2) (ι → F2) ℂ) (ψ : (ι → F2) → ℂ)
    (m : Lab N ι → Bool) (ks : List (Fin N)) : (ι → F2) → ℂ :=
  ks.foldl (fun φ k => U k *ᵥ (pmat (bellX m k) (bellZ m k) *ᵥ φ)) ψ

/-- The factor of the pair `k` of a word: the input pair `2^{-n/2} U_k(s_{W_{k+1}}, s_{A_k})`
before the step `k`, and `2^{-n/2} 2^{-n} (-1)^{z_k · s_{W_k}}` on `s_{A_k} = x_k` after it. -/
noncomputable def chainF (U : Fin N → Matrix (ι → F2) (ι → F2) ℂ) (m : Lab N ι → Bool) (n : ℕ)
    (k : Fin N) (s : Rg N × ι → F2) : ℂ :=
  if (k : ℕ) < n then
    (if reg s (.inr k) = bellX m k then
      is2 ^ Fintype.card ι * (1 / 2 : ℂ) ^ Fintype.card ι *
        F2.sign ℂ (bellZ m k ⬝ᵥ reg s (.inl k.castSucc)) else 0)
  else is2 ^ Fintype.card ι * U k (reg s (.inl k.succ)) (reg s (.inr k))

/-- **The input of the chain**: `ψ` on `W_0` and the normalized vectorized operator
`2^{-n/2} ∑_a |a⟩ ⊗ U_k|a⟩` on `(A_k, W_{k+1})`. -/
noncomputable def chainIn (U : Fin N → Matrix (ι → F2) (ι → F2) ℂ) (ψ : (ι → F2) → ℂ) :
    (Rg N × ι → F2) → ℂ :=
  fun s => ψ (reg s (.inl 0)) *
    ∏ k, is2 ^ Fintype.card ι * U k (reg s (.inl k.succ)) (reg s (.inr k))

/-- One step of the chain on the vector. -/
theorem foldl_stepProg (xb : Bool) (m : Lab N ι → Bool) (k : Fin N) (v : (Rg N × ι → F2) → ℂ) :
    (stepProg ι k).foldl (fun v x => kraus (basisC xb x.1) x.2 ((0 : Lab N ι → Fault) x.1)
      (m x.1) *ᵥ v) v =
    (Fintype.univList ι).foldl (fun v i => kraus true (.meas (.inl k.castSucc, i)) 0
        (m (.inl (k, 2, i))) *ᵥ v)
      ((Fintype.univList ι).foldl (fun v i => kraus false (.meas (.inr k, i)) 0 (m (.inl (k, 1, i)))
          *ᵥ v)
        ((Fintype.univList ι).foldl (fun v i => kraus false (.cnot (.inl k.castSucc, i) (.inr k, i)
          (ne_pair Sum.inl_ne_inr i)) 0 (m (.inl (k, 0, i))) *ᵥ v) v)) := by
  simp only [stepProg, List.foldl_append, List.foldl_map, Pi.zero_apply]
  rfl

omit [DecidableEq ι] in
theorem chainF_setReg (U : Fin N → Matrix (ι → F2) (ι → F2) ℂ) (m : Lab N ι → Bool) (n : ℕ)
    (j : Fin N) (s : Rg N × ι → F2) {r : Rg N} (u : ι → F2) (h1 : Sum.inr j ≠ r)
    (h2 : (j : ℕ) < n → Sum.inl j.castSucc ≠ r) (h3 : ¬ (j : ℕ) < n → Sum.inl j.succ ≠ r) :
    chainF U m n j (setReg s r u) = chainF U m n j s := by
  unfold chainF
  by_cases h : (j : ℕ) < n
  · simp only [h, ↓reduceIte, reg_setReg_of_ne _ h1, reg_setReg_of_ne _ (h2 h)]
  · simp only [h, ↓reduceIte, reg_setReg_of_ne _ h1, reg_setReg_of_ne _ (h3 h)]

/-- **The chain after its first `n` steps**, on the branch `m`, for arbitrary operators `U k`:
the pairs consumed so far are left in `|x_k⟩ ⊗ (-1)^{z_k · s}`, the data register `W_n` holds
`U_{n-1} X^{x_{n-1}} Z^{z_{n-1}} ⋯ U_0 X^{x_0} Z^{z_0} ψ`. -/
theorem foldl_steps (xb : Bool) (U : Fin N → Matrix (ι → F2) (ι → F2) ℂ) (ψ : (ι → F2) → ℂ)
    (m : Lab N ι → Bool) (n : Fin (N + 1)) :
    ((List.finRange N).take n).foldl (fun v k => (stepProg ι k).foldl (fun v x =>
        kraus (basisC xb x.1) x.2 ((0 : Lab N ι → Fault) x.1) (m x.1) *ᵥ v) v) (chainIn U ψ) =
      (∏ k : Fin N, if (k : ℕ) < n then ∏ i, bz (m (.inl (k, 0, i))) else 1) •
        fun s => (∏ k, chainF U m n k s) *
          chiL U ψ m ((List.finRange N).take n) (reg s (.inl n)) := by
  induction n using Fin.induction with
  | zero =>
    funext s
    simp only [Fin.val_zero, List.take_zero, List.foldl_nil, not_lt_zero, ↓reduceIte,
      Finset.prod_const_one, one_smul, chainF, chiL, chainIn]
    ring
  | succ k ih =>
    set n := Fintype.card ι
    have hda : (Sum.inl k.castSucc : Rg N) ≠ Sum.inr k := Sum.inl_ne_inr
    have hdb : (Sum.inl k.castSucc : Rg N) ≠ Sum.inl k.succ := by
      simp [Fin.ext_iff]
    have hab : (Sum.inr k : Rg N) ≠ Sum.inl k.succ := Sum.inr_ne_inl
    set Θ : (Rg N × ι → F2) → ℂ := fun s => is2 ^ n * ∏ j ∈ {k}ᶜ, chainF U m k j s with hΘ
    have hW : (fun s => (∏ j, chainF U m (k : ℕ) j s) *
        chiL U ψ m ((List.finRange N).take k) (reg s (.inl k.castSucc))) =
        fun s => Θ s * chiL U ψ m ((List.finRange N).take k) (reg s (.inl k.castSucc)) *
          U k (reg s (.inl k.succ)) (reg s (.inr k)) := by
      funext s
      rw [Fintype.prod_eq_mul_prod_compl k]
      simp only [chainF, lt_irrefl, ↓reduceIte, hΘ]
      ring
    have hΘd : ∀ s u, Θ (setReg s (.inl k.castSucc) u) = Θ s := by
      intro s u
      simp only [hΘ]
      congr 1
      refine Finset.prod_congr rfl fun j hj => chainF_setReg U m k j s u Sum.inr_ne_inl
        (fun h e => ?_) (fun h e => ?_)
      · have := Fin.castSucc_injective _ (Sum.inl_injective e)
        exact (Finset.mem_compl.mp hj) (Finset.mem_singleton.mpr this)
      · have := congrArg Fin.val (Sum.inl_injective e)
        simp only [Fin.val_succ, Fin.val_castSucc] at this
        omega
    have hΘa : ∀ s u, Θ (setReg s (.inr k) u) = Θ s := by
      intro s u
      simp only [hΘ]
      congr 1
      refine Finset.prod_congr rfl fun j hj => chainF_setReg U m k j s u (fun e => ?_)
        (fun _ => Sum.inl_ne_inr) (fun _ => Sum.inl_ne_inr)
      exact (Finset.mem_compl.mp hj) (Finset.mem_singleton.mpr (Sum.inr_injective e))
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ, take_finRange_succ k.isLt, Fin.eta, List.foldl_append, ih, List.foldl_cons,
      List.foldl_nil, foldl_stepProg, QDistill.foldl_mulVec_smul, QDistill.foldl_mulVec_smul,
      QDistill.foldl_mulVec_smul, hW, teleStep_apply hda hdb hab _ _ _ Θ hΘd hΘa, smul_smul]
    have hx : (fun i => F2.ofBool (m (.inl (k, 1, i)))) = bellX m k := rfl
    have hz : (fun i => F2.ofBool (m (.inl (k, 2, i)))) = bellZ m k := rfl
    have hlt : ∀ j : Fin N, j ∈ ({k}ᶜ : Finset (Fin N)) → ((j : ℕ) < k + 1 ↔ (j : ℕ) < k) := by
      intro j hj
      have : (j : ℕ) ≠ k := fun e => (Finset.mem_compl.mp hj) (Finset.mem_singleton.mpr (Fin.ext e))
      omega
    congr 1
    · rw [Fintype.prod_eq_mul_prod_compl k, Fintype.prod_eq_mul_prod_compl k (fun j : Fin N =>
        if (j : ℕ) < (k : ℕ) + 1 then ∏ i, bz (m (.inl (j, 0, i))) else 1)]
      simp only [lt_irrefl, ↓reduceIte, one_mul, lt_add_one]
      rw [mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j hj => if_congr (hlt j hj).symm rfl rfl
    · funext s
      have hchi : chiL U ψ m ((List.finRange N).take k ++ [k]) = U k *ᵥ
          (pmat (bellX m k) (bellZ m k) *ᵥ chiL U ψ m ((List.finRange N).take k)) := by
        simp only [chiL, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hx, hz, hchi, Fintype.prod_eq_mul_prod_compl k]
      have hrest : ∏ j ∈ {k}ᶜ, chainF U m ((k : ℕ) + 1) j s = ∏ j ∈ {k}ᶜ, chainF U m k j s :=
        Finset.prod_congr rfl fun j hj => by
          unfold chainF
          exact if_congr (hlt j hj) rfl rfl
      rw [hrest]
      simp only [chainF, lt_add_one, ↓reduceIte, hΘ]
      split_ifs <;> ring

variable (N ι) in
/-- The locations of the `N` steps. -/
noncomputable def stepsProg : List (Lab N ι × Op (Rg N × ι)) :=
  (List.finRange N).flatMap (stepProg ι)

variable (N ι) in
/-- The final transversal measurement of the output register `W_N`. -/
noncomputable def finProg : List (Lab N ι × Op (Rg N × ι)) :=
  (Fintype.univList ι).map fun i => (.inr i, .meas (.inl (Fin.last N), i))

omit [DecidableEq ι] in
theorem map_fst_stepsProg : (stepsProg N ι).map Prod.fst =
    ((List.finRange N) ×ˢ ((List.finRange 3) ×ˢ Fintype.univList ι)).map Sum.inl := by
  have h3 : List.finRange 3 = [0, 1, 2] := rfl
  have hp : ∀ {α β : Type} (l₁ : List α) (l₂ : List β),
      l₁ ×ˢ l₂ = l₁.flatMap fun a => l₂.map (Prod.mk a) := fun _ _ => rfl
  simp only [stepsProg, stepProg, List.map_flatMap, h3, hp, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_append, List.map_map, Function.comp_def,
    List.append_assoc]

omit [DecidableEq ι] in
theorem nodup_chainProg : ((stepsProg N ι ++ finProg N ι).map Prod.fst).Nodup := by
  rw [List.map_append, List.nodup_append, map_fst_stepsProg]
  refine ⟨((List.nodup_finRange N).product ((List.nodup_finRange 3).product
      Fintype.nodup_univList)).map
    Sum.inl_injective, ?_, ?_⟩
  · simp only [finProg, List.map_map]
    exact Fintype.nodup_univList.map fun a b h => Sum.inr_injective h
  · intro a ha b hb
    simp only [List.mem_map] at ha
    simp only [finProg, List.map_map, List.mem_map, Function.comp_apply] at hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, rfl⟩ := hb
    exact Sum.inl_ne_inr

omit [DecidableEq ι] in
theorem complete_chainProg (l : Lab N ι) : l ∈ (stepsProg N ι ++ finProg N ι).map Prod.fst := by
  rw [List.map_append, List.mem_append, map_fst_stepsProg]
  rcases l with ⟨k, j, i⟩ | i
  · exact Or.inl (List.mem_map.mpr ⟨(k, j, i), List.mem_product.mpr
      ⟨List.mem_finRange k, List.mem_product.mpr ⟨List.mem_finRange j, by simp⟩⟩, rfl⟩)
  · refine Or.inr (List.mem_map.mpr ⟨(.inr i, .meas (.inl (Fin.last N), i)), ?_, rfl⟩)
    simp [finProg]

/-- **The Pauli frame after the steps `ks`**, read from the record `r`: `f ↦ Γ_k((x_k | z_k) + f)`
at the step `k`, from `0`. -/
def frameOf (Γ : Fin N → Symp ι F2 → Symp ι F2) (r : Lab N ι → Bool) (ks : List (Fin N)) :
    Symp ι F2 :=
  ks.foldl (fun f k => Γ k (Symp.mk (bellX r k) (bellZ r k) + f)) 0

/-- **The read-out**: the final outcomes corrected by the `X` part of the frame (final `Z`
measurement) or by its `Z` part (final `X` measurement). -/
def teleRead (Γ : Fin N → Symp ι F2 → Symp ι F2) (xb : Bool) (r : Lab N ι → Bool) : ι → F2 :=
  fun i => F2.ofBool (r (.inr i)) +
    (if xb then Symp.z (frameOf Γ r (List.finRange N))
      else Symp.x (frameOf Γ r (List.finRange N))) i

variable (N ι) in
/-- **The teleportation chain** (Gottesman, arXiv:1310.2984, Section 6, l.441), a CSS circuit of
`CNOT`s and `Z`/`X` measurements: the data register is teleported `N` times, the step `k` through
the pair `(A_k, W_{k+1})`, and the output register `W_N` is measured in the `Z` basis
(`xb = false`) or the `X` basis (`xb = true`). The read-out corrects the outcomes by the Pauli
frame tracked with the frame maps `Γ k`. -/
noncomputable def teleChain (xb : Bool) (Γ : Fin N → Symp ι F2 → Symp ι F2) :
    Circuit (ι → F2) where
  Q := Rg N × ι
  L := Lab N ι
  prog := stepsProg N ι ++ finProg N ι
  nodup := nodup_chainProg
  complete := complete_chainProg
  basis := basisC xb
  readout := teleRead Γ xb

/-- **The branch lemma** (gate teleportation through vectorized operators, Gottesman,
arXiv:1310.2984, Section 6, l.441): for arbitrary operators `U k`, the Kraus operator of the
steps of the chain on the branch `m` maps the input `ψ ⊗ ⨂_k 2^{-n/2} vec(U_k)` to
`U_{N-1} X^{x_{N-1}} Z^{z_{N-1}} ⋯ U_0 X^{x_0} Z^{z_0} ψ` on the output register, the consumed
registers being left in `|x_k⟩` and `(-1)^{z_k · s}`, with the amplitude `2^{-3n/2}` per step;
`x_k`, `z_k` are the `Z` and `X` outcomes of the step `k`. The factor `∏ bz` is `0` on a branch
with a nonzero `CNOT` outcome and `1` otherwise. For `N = 1` this is the one-step teleportation
identity `ψ ↦ 2^{-n} U X^x Z^z ψ`. -/
theorem kprod_stepsProg_mulVec (xb : Bool) (U : Fin N → Matrix (ι → F2) (ι → F2) ℂ)
    (ψ : (ι → F2) → ℂ) (m : Lab N ι → Bool) :
    kprod (basisC xb) 0 (stepsProg N ι) m *ᵥ chainIn U ψ =
      (∏ k : Fin N, ∏ i, bz (m (.inl (k, 0, i)))) • fun s =>
        (∏ k : Fin N, if reg s (.inr k) = bellX m k then
          is2 ^ Fintype.card ι * (1 / 2 : ℂ) ^ Fintype.card ι *
            F2.sign ℂ (bellZ m k ⬝ᵥ reg s (.inl k.castSucc)) else 0) *
        chiL U ψ m (List.finRange N) (reg s (.inl (Fin.last N))) := by
  rw [kprod, foldl_mul_mulVec, Matrix.one_mulVec, stepsProg, List.foldl_flatMap]
  have h := foldl_steps xb U ψ m (Fin.last N)
  rw [Fin.val_last, List.take_of_length_le (by simp)] at h
  rw [h]
  simp only [Fin.is_lt, ↓reduceIte, chainF]

end Chain

/-! ### The Born weights of a branch -/

section Weights

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The squared norm of a branch**: on the words whose pair registers `A_k` are fixed to `x_k`,
with unimodular signs on the consumed data registers and the amplitude `F` on the output
register, the sum of the squared amplitudes factorizes over the registers. -/
theorem sum_norm_sq_chain (B κ : ℂ) (xv zv : Fin N → ι → F2) (F : (ι → F2) → ℂ) :
    ∑ s : Rg N × ι → F2, ‖B * ((∏ k : Fin N, if reg s (.inr k) = xv k then
        κ * F2.sign ℂ (zv k ⬝ᵥ reg s (.inl k.castSucc)) else 0) * F (reg s (.inl (Fin.last N))))‖ ^
          2 =
      ‖B‖ ^ 2 * (2 ^ Fintype.card ι * ‖κ‖ ^ 2) ^ N * ∑ u, ‖F u‖ ^ 2 := by
  set g : Rg N → (ι → F2) → ℝ := fun r u => match r with
    | .inl j => if j = Fin.last N then ‖F u‖ ^ 2 else 1
    | .inr k => if u = xv k then ‖κ‖ ^ 2 else 0 with hg
  have hs : ∀ s : Rg N × ι → F2, ‖B * ((∏ k : Fin N, if reg s (.inr k) = xv k then
      κ * F2.sign ℂ (zv k ⬝ᵥ reg s (.inl k.castSucc)) else 0) * F (reg s (.inl (Fin.last N))))‖ ^ 2
        =
      ‖B‖ ^ 2 * ∏ r, g r (reg s r) := by
    intro s
    rw [Fintype.prod_sum_type, Fin.prod_univ_castSucc]
    simp only [hg, Fin.castSucc_ne_last, ↓reduceIte, Finset.prod_const_one, one_mul,
      norm_mul, mul_pow, norm_prod]
    congr 1
    rw [mul_comm, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> simp [F2.norm_sign]
  rw [Finset.sum_congr rfl fun s _ => hs s, ← Finset.mul_sum,
    ← Fintype.sum_equiv (Equiv.curry (Rg N) ι F2).symm (fun S => ∏ r, g r (S r))
      (fun s => ∏ r, g r (reg s r)) (fun S => rfl), ← Fintype.prod_sum,
    Fintype.prod_sum_type, Fin.prod_univ_castSucc]
  simp only [hg, Fin.castSucc_ne_last, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_one, Finset.prod_const,
    Finset.sum_ite_eq', Finset.mem_univ, Fintype.card_fin]
  push_cast
  ring

/-- The weight of the outcome `b` at the location `(k, j, i)`: `1` or `0` at a `CNOT` (outcome
`0` or `1`), `1/2` at a measurement. -/
noncomputable def nrmT (p : Fin N × Fin 3 × ι) (b : Bool) : ℝ :=
  if p.2.1 = 0 then (if b then 0 else 1) else 1 / 2

omit [Fintype ι] [DecidableEq ι] in
theorem sum_nrmT (p : Fin N × Fin 3 × ι) : ∑ b, nrmT p b = 1 := by
  rw [Fintype.sum_bool]
  by_cases h : p.2.1 = 0 <;> simp [nrmT, h]
  norm_num

omit [DecidableEq ι] in
/-- The weight of a branch: `‖∏ bz‖² (2^n ‖2^{-n/2} 2^{-n}‖²)^N` is the product of the weights
`nrmT` of its outcomes. -/
theorem weight_eq_prod_nrmT (m : Lab N ι → Bool) :
    ‖∏ k : Fin N, ∏ i, bz (m (.inl (k, 0, i)))‖ ^ 2 * (2 ^ Fintype.card ι *
      ‖is2 ^ Fintype.card ι * (1 / 2 : ℂ) ^ Fintype.card ι‖ ^ 2) ^ N =
      ∏ p : Fin N × Fin 3 × ι, nrmT p (m (.inl p)) := by
  have hc : (2 : ℝ) ^ Fintype.card ι *
      ‖is2 ^ Fintype.card ι * (1 / 2 : ℂ) ^ Fintype.card ι‖ ^ 2 =
      (1 / 2) ^ Fintype.card ι * (1 / 2) ^ Fintype.card ι := by
    rw [norm_mul, mul_pow, norm_pow, norm_pow, ← pow_mul, ← pow_mul, mul_comm _ 2, pow_mul,
      pow_mul, norm_is2_sq]
    simp only [one_div, norm_inv, RCLike.norm_ofNat]
    rw [← mul_assoc, ← mul_pow, ← mul_pow, ← mul_pow]
    norm_num
  rw [hc, norm_prod, ← Finset.prod_pow, Fintype.prod_prod_type]
  simp only [norm_prod, ← Finset.prod_pow, norm_bz_sq]
  rw [show ((1 / 2 : ℝ) ^ Fintype.card ι * (1 / 2) ^ Fintype.card ι) ^ N =
    ∏ _k : Fin N, ((1 / 2 : ℝ) ^ Fintype.card ι * (1 / 2) ^ Fintype.card ι) by simp,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fintype.prod_prod_type, Fin.prod_univ_three]
  simp only [nrmT, ↓reduceIte, Finset.prod_const, Finset.card_univ,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
  ring

end Weights

/-! ### The Born law of the chain -/

section Born

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The operators `U_{N-1} ⋯ U_0` applied to `ψ` (for the list of steps `ks`). -/
noncomputable def wordL (U : Fin N → Matrix (ι → F2) (ι → F2) ℂ) (ψ : (ι → F2) → ℂ)
    (ks : List (Fin N)) : (ι → F2) → ℂ :=
  ks.foldl (fun φ k => U k *ᵥ φ) ψ

/-- The Hadamard transform `H^{⊗n} w` of a register amplitude. -/
noncomputable def hadV (w : (ι → F2) → ℂ) (y : ι → F2) : ℂ :=
  is2 ^ Fintype.card ι * ∑ t, F2.sign ℂ (y ⬝ᵥ t) * w t

/-- The amplitudes read by the final measurement: `w` for the `Z` basis, `H^{⊗n} w` for the `X`
basis. -/
noncomputable def outV (xb : Bool) (w : (ι → F2) → ℂ) : (ι → F2) → ℂ :=
  if xb then hadV w else w

/-- **The frame of the chain** (Gottesman, arXiv:1310.2984, Section 6, l.441): if every `U k` is
Clifford with the frame map `Γ k`, `U_k X^a Z^b = c X^{a'} Z^{b'} U_k` with `|c| = 1` and
`(a' | b') = Γ_k (a | b)`, then the register after the steps `ks` is
`U_{ks} ψ` up to the Pauli frame `frameOf Γ m ks` and a unimodular scalar. -/
theorem chiL_eq_frame (U : Fin N → Matrix (ι → F2) (ι → F2) ℂ) (Γ : Fin N → Symp ι F2 → Symp ι F2)
    (hU : ∀ k p, ∃ c : ℂ, ‖c‖ = 1 ∧ U k * pmat (Symp.x p) (Symp.z p) =
      c • (pmat (Symp.x (Γ k p)) (Symp.z (Γ k p)) * U k))
    (ψ : (ι → F2) → ℂ) (m : Lab N ι → Bool) (ks : List (Fin N)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ chiL U ψ m ks = c • (pmat (Symp.x (frameOf Γ m ks))
      (Symp.z (frameOf Γ m ks)) *ᵥ wordL U ψ ks) := by
  induction ks using List.reverseRecOn with
  | nil =>
    refine ⟨1, norm_one, ?_⟩
    simp [chiL, frameOf, wordL, pmat_zero_zero]
  | append_singleton ks k ih =>
    obtain ⟨c, hc, h⟩ := ih
    obtain ⟨c', hc', h'⟩ := hU k (Symp.mk (bellX m k) (bellZ m k) + frameOf Γ m ks)
    refine ⟨c * F2.sign ℂ (bellZ m k ⬝ᵥ Symp.x (frameOf Γ m ks)) * c', by
      rw [norm_mul, norm_mul, hc, hc', F2.norm_sign, one_mul, one_mul], ?_⟩
    have e1 : chiL U ψ m (ks ++ [k]) =
        U k *ᵥ (pmat (bellX m k) (bellZ m k) *ᵥ chiL U ψ m ks) := by
      simp only [chiL, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have e2 : frameOf Γ m (ks ++ [k]) =
        Γ k (Symp.mk (bellX m k) (bellZ m k) + frameOf Γ m ks) := by
      simp only [frameOf, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have e3 : wordL U ψ (ks ++ [k]) = U k *ᵥ wordL U ψ ks := by
      simp only [wordL, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have e4 : pmat (Symp.x (Symp.mk (bellX m k) (bellZ m k) + frameOf Γ m ks))
        (Symp.z (Symp.mk (bellX m k) (bellZ m k) + frameOf Γ m ks)) =
        pmat (bellX m k + Symp.x (frameOf Γ m ks)) (bellZ m k + Symp.z (frameOf Γ m ks)) := by
      simp only [map_add, Symp.x_mk, Symp.z_mk]
    have key : U k * pmat (bellX m k) (bellZ m k) *
        pmat (Symp.x (frameOf Γ m ks)) (Symp.z (frameOf Γ m ks)) =
        (F2.sign ℂ (bellZ m k ⬝ᵥ Symp.x (frameOf Γ m ks)) * c') •
          (pmat (Symp.x (Γ k (Symp.mk (bellX m k) (bellZ m k) + frameOf Γ m ks)))
            (Symp.z (Γ k (Symp.mk (bellX m k) (bellZ m k) + frameOf Γ m ks))) * U k) := by
      rw [Matrix.mul_assoc, CSSTower.pmat_mul_pmat, ← e4, Matrix.mul_smul, h', smul_smul]
    rw [e1, e2, e3, h]
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    rw [key, Matrix.smul_mulVec, smul_smul, ← mul_assoc]

/-- The amplitude of the output register after its final measurement with the outcomes `y`:
`|y⟩⟨y| χ` for the `Z` basis, `2^{-n} ∑_t (-1)^{y · (t + u)} χ(t)` for the `X` basis. -/
noncomputable def finV (xb : Bool) (χ : (ι → F2) → ℂ) (y : ι → F2) (u : ι → F2) : ℂ :=
  if xb then (1 / 2 : ℂ) ^ Fintype.card ι * ∑ t, F2.sign ℂ (y ⬝ᵥ (t + u)) * χ t
  else if u = y then χ u else 0

theorem sum_norm_finV (xb : Bool) (χ : (ι → F2) → ℂ) (y : ι → F2) :
    ∑ u, ‖finV xb χ y u‖ ^ 2 = ‖outV xb χ y‖ ^ 2 := by
  cases xb
  · simp only [finV, Bool.false_eq_true, ↓reduceIte, outV]
    rw [Finset.sum_eq_single y (fun u _ hu => by simp [hu]) (by simp)]
    simp
  · simp only [finV, ↓reduceIte, outV, hadV]
    have e : ∀ u : ι → F2, ∑ t, F2.sign ℂ (y ⬝ᵥ (t + u)) * χ t = F2.sign ℂ (y ⬝ᵥ u) * ∑ t,
      F2.sign ℂ (y ⬝ᵥ t) * χ t := by
      intro u
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [dotProduct_add, F2.sign_add]
      ring
    have h1 : ∀ u : ι → F2, ‖(1 / 2 : ℂ) ^ Fintype.card ι *
        (F2.sign ℂ (y ⬝ᵥ u) * ∑ t, F2.sign ℂ (y ⬝ᵥ t) * χ t)‖ ^ 2 =
        (1 / 4) ^ Fintype.card ι * ‖∑ t, F2.sign ℂ (y ⬝ᵥ t) * χ t‖ ^ 2 := by
      intro u
      rw [norm_mul, norm_mul, F2.norm_sign, one_mul, mul_pow, norm_pow, ← pow_mul,
        mul_comm _ 2, pow_mul]
      norm_num
    simp only [e]
    rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, nsmul_eq_mul, norm_mul, mul_pow, norm_pow, ← pow_mul,
      mul_comm _ 2, pow_mul, norm_is2_sq]
    push_cast
    rw [← mul_assoc, ← mul_pow]
    norm_num

/-- **The Pauli frame shifts the outcomes**: a unimodular multiple of `X^a Z^b w` has the
outcome amplitudes of `w` at `y + a` (final `Z` measurement) or `y + b` (final `X`
measurement), up to a unimodular factor. -/
theorem norm_outV_frame (xb : Bool) {c : ℂ} (hc : ‖c‖ = 1) (a b : ι → F2) (w : (ι → F2) → ℂ)
    (y : ι → F2) :
    ‖outV xb (c • (pmat a b *ᵥ w)) y‖ = ‖outV xb w (y + if xb then b else a)‖ := by
  cases xb
  · simp [outV, CSSTower.pmat_mulVec_apply, F2.norm_sign, hc]
  · simp only [outV, ↓reduceIte, hadV, Pi.smul_apply, CSSTower.pmat_mulVec_apply,
      smul_eq_mul]
    rw [← Equiv.sum_comp (Equiv.addRight a)]
    have e : ∀ t : ι → F2, F2.sign ℂ (y ⬝ᵥ (t + a)) * (c * (F2.sign ℂ (b ⬝ᵥ (t + a + a)) * w (t + a
      + a))) =
        (c * F2.sign ℂ (y ⬝ᵥ a)) * (F2.sign ℂ ((y + b) ⬝ᵥ t) * w t) := by
      intro t
      rw [add_assoc, F2.vec_add_self, add_zero, dotProduct_add, F2.sign_add, add_dotProduct,
        F2.sign_add]
      ring
    simp only [Equiv.coe_addRight, e, ← Finset.mul_sum, norm_mul, hc, F2.norm_sign, one_mul]

/-- **A branch of the chain**: its Kraus operator maps the input to the consumed registers in
`|x_k⟩ ⊗ (-1)^{z_k · s}` and the output register in the measured amplitude `finV` of
`U_{N-1} X^{x_{N-1}} Z^{z_{N-1}} ⋯ U_0 X^{x_0} Z^{z_0} ψ`. -/
theorem kprod_prog_mulVec (xb : Bool) (U : Fin N → Matrix (ι → F2) (ι → F2) ℂ)
    (ψ : (ι → F2) → ℂ) (m : Lab N ι → Bool) :
    kprod (basisC xb) 0 (stepsProg N ι ++ finProg N ι) m *ᵥ chainIn U ψ =
      (∏ k : Fin N, ∏ i, bz (m (.inl (k, 0, i)))) • fun s =>
        (∏ k : Fin N, if reg s (.inr k) = bellX m k then
          is2 ^ Fintype.card ι * (1 / 2 : ℂ) ^ Fintype.card ι *
            F2.sign ℂ (bellZ m k ⬝ᵥ reg s (.inl k.castSucc)) else 0) *
        finV xb (chiL U ψ m (List.finRange N)) (fun i => F2.ofBool (m (.inr i)))
          (reg s (.inl (Fin.last N))) := by
  have hS : (stepsProg N ι).foldl (fun v x => kraus (basisC xb x.1) x.2
      ((0 : Lab N ι → Fault) x.1) (m x.1) *ᵥ v) (chainIn U ψ) =
      kprod (basisC xb) 0 (stepsProg N ι) m *ᵥ chainIn U ψ := by
    rw [kprod, foldl_mul_mulVec, Matrix.one_mulVec]
  rw [kprod, foldl_mul_mulVec, Matrix.one_mulVec, List.foldl_append, hS,
    kprod_stepsProg_mulVec, finProg, List.foldl_map, QDistill.foldl_mulVec_smul]
  congr 1
  simp only [basisC, Pi.zero_apply]
  have hc : ∀ k : Fin N, (Sum.inr k : Rg N) ≠ Sum.inl (Fin.last N) := fun _ => Sum.inr_ne_inl
  have hd : ∀ k : Fin N, (Sum.inl k.castSucc : Rg N) ≠ Sum.inl (Fin.last N) :=
    fun k e => Fin.castSucc_ne_last k (Sum.inl_injective e)
  cases xb
  · rw [foldl_measZ]
    funext s
    simp only [Fintype.univList, Finset.mem_toList, Finset.mem_univ, forall_const, finV,
        Bool.false_eq_true,
      ↓reduceIte]
    have hiff : (∀ i, s (Sum.inl (Fin.last N), i) = F2.ofBool (m (Sum.inr i))) ↔
        reg s (Sum.inl (Fin.last N)) = fun i => F2.ofBool (m (Sum.inr i)) := funext_iff.symm
    rw [if_congr hiff rfl rfl]
    split_ifs <;> simp
  · rw [foldl_measX _ _ _ _ Fintype.nodup_univList]
    funext s
    simp only [Fintype.univList, Finset.mem_toList, Finset.mem_univ, not_true_eq_false,
        IsEmpty.forall_iff,
      implies_true, ↓reduceIte, Finset.length_toList, Finset.card_univ, finV,
      reg_setReg_of_ne _ (hc _), reg_setReg_of_ne _ (hd _), reg_setReg_self]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring

theorem teleRead_qrec (xb : Bool) (Γ : Fin N → Symp ι F2 → Symp ι F2) (m : Lab N ι → Bool) :
    teleRead Γ xb (qrec (basisC xb) 0 (stepsProg N ι ++ finProg N ι) m) = teleRead Γ xb m := by
  have hq : ∀ l q, (l, Op.meas q) ∈ stepsProg N ι ++ finProg N ι →
      qrec (basisC xb) 0 (stepsProg N ι ++ finProg N ι) m l = m l :=
    fun l q h => qrec_meas _ m l q _ 0 nodup_chainProg h
  have hst : ∀ k (x : Lab N ι × Op (Rg N × ι)), x ∈ stepProg ι k →
      x ∈ stepsProg N ι ++ finProg N ι :=
    fun k x h => List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, h⟩)
  have hx : bellX (qrec (basisC xb) 0 (stepsProg N ι ++ finProg N ι) m) = bellX m := by
    funext k i
    rw [bellX, bellX, hq _ (.inr k, i) (hst k _ (by simp [stepProg]))]
  have hz : bellZ (qrec (basisC xb) 0 (stepsProg N ι ++ finProg N ι) m) = bellZ m := by
    funext k i
    rw [bellZ, bellZ, hq _ (.inl k.castSucc, i) (hst k _ (by simp [stepProg]))]
  have hr : ∀ i, qrec (basisC xb) 0 (stepsProg N ι ++ finProg N ι) m (.inr i) = m (.inr i) :=
    fun i => hq _ (.inl (Fin.last N), i) (List.mem_append_right _ (by simp [finProg]))
  unfold teleRead frameOf
  rw [hx, hz]
  simp only [hr]

/-- **The weights of the branches read out as `y` sum to one.** -/
theorem sum_chainWeights (xb : Bool) (Γ : Fin N → Symp ι F2 → Symp ι F2) (y : ι → F2) :
    ∑ m : Lab N ι → Bool, (if teleRead Γ xb m = y then
      ∏ p : Fin N × Fin 3 × ι, nrmT p (m (.inl p)) else 0) = 1 := by
  rw [sum_sumArrow]
  have e : ∀ u : Fin N × Fin 3 × ι → Bool, ∑ v : ι → Bool,
      (if teleRead Γ xb (Sum.elim u v) = y then
        ∏ p : Fin N × Fin 3 × ι, nrmT p (Sum.elim u v (.inl p)) else 0) =
      ∏ p : Fin N × Fin 3 × ι, nrmT p (u p) := by
    intro u
    set X : ι → F2 := fun i => (if xb then Symp.z (frameOf Γ (Sum.elim u fun _ => false)
      (List.finRange N)) else Symp.x (frameOf Γ (Sum.elim u fun _ => false)
        (List.finRange N))) i
    have hX : ∀ v : ι → Bool, teleRead Γ xb (Sum.elim u v) = (fun i => F2.ofBool (v i)) + X :=
      fun v => rfl
    simp only [Sum.elim_inl, hX]
    have h : ∀ v : ι → Bool, (if (fun i => F2.ofBool (v i)) + X = y then
        ∏ p : Fin N × Fin 3 × ι, nrmT p (u p) else 0) =
        (∏ p : Fin N × Fin 3 × ι, nrmT p (u p)) *
          (if (fun i => F2.ofBool (v i)) = y + X then 1 else 0) := by
      intro v
      have hiff : (fun i => F2.ofBool (v i)) + X = y ↔ (fun i => F2.ofBool (v i)) = y + X := by
        constructor
        · intro h; rw [← h, add_assoc, F2.vec_add_self, add_zero]
        · intro h; rw [h, add_assoc, F2.vec_add_self, add_zero]
      by_cases hv : (fun i => F2.ofBool (v i)) = y + X
      · rw [ite_eq_left (hiff.mpr hv), ite_eq_left hv, mul_one]
      · rw [ite_eq_right fun h => hv (hiff.mp h), ite_eq_right hv, mul_zero]
    rw [Finset.sum_congr rfl fun v _ => h v, ← Finset.mul_sum, sum_bf_eq, mul_one]
  rw [Finset.sum_congr rfl fun u _ => e u, ← Fintype.prod_sum,
    Finset.prod_eq_one fun p _ => sum_nrmT p]

/-- **Gate teleportation of a Clifford circuit** (Gottesman, arXiv:1310.2984, Section 6, l.441):
if every `U k` is Clifford with the frame map `Γ k`
(`U_k X^a Z^b = c X^{a'} Z^{b'} U_k`, `|c| = 1`, `(a' | b') = Γ_k (a | b)`), the Born law of the
teleportation chain on `|ψ⟩ ⊗ ⨂_k 2^{-n/2} vec(U_k)`, read out with the frame correction, is the
law of the final measurement of `U_{N-1} ⋯ U_0 ψ`: `y ↦ |(U_{N-1} ⋯ U_0 ψ)(y)|²` in the `Z` basis
(`xb = false`), `y ↦ |(H^{⊗n} U_{N-1} ⋯ U_0 ψ)(y)|²` in the `X` basis (`xb = true`). -/
theorem bornLawI_teleChain (xb : Bool) (Γ : Fin N → Symp ι F2 → Symp ι F2)
    (U : Fin N → Matrix (ι → F2) (ι → F2) ℂ)
    (hU : ∀ k p, ∃ c : ℂ, ‖c‖ = 1 ∧ U k * pmat (Symp.x p) (Symp.z p) =
      c • (pmat (Symp.x (Γ k p)) (Symp.z (Γ k p)) * U k))
    (ψ : (ι → F2) → ℂ) :
    bornLawI (teleChain N ι xb Γ) (vecMulVec (chainIn U ψ) (star (chainIn U ψ))) 0 =
      fun y => ‖outV xb (wordL U ψ (List.finRange N)) y‖ ^ 2 := by
  funext y
  unfold bornLawI
  refine (Finset.sum_congr rfl fun r _ =>
    if_congr Iff.rfl (recDistI_pure (teleChain N ι xb Γ) (chainIn U ψ) r) rfl).trans ?_
  refine (sum_record_swap (teleRead Γ xb) (qrec (basisC xb) 0 (stepsProg N ι ++ finProg N ι))
    (fun _ m => ∑ s, ‖(kprod (basisC xb) 0 (stepsProg N ι ++ finProg N ι) m *ᵥ
      chainIn U ψ) s‖ ^ 2) y).trans ?_
  have e2 : ∀ m : Lab N ι → Bool,
      (if teleRead Γ xb (qrec (basisC xb) 0 (stepsProg N ι ++ finProg N ι) m) = y then
        ∑ s, ‖(kprod (basisC xb) 0 (stepsProg N ι ++ finProg N ι) m *ᵥ chainIn U ψ) s‖ ^ 2
        else 0) =
      (if teleRead Γ xb m = y then ∏ p : Fin N × Fin 3 × ι, nrmT p (m (.inl p)) else 0) *
        ‖outV xb (wordL U ψ (List.finRange N)) y‖ ^ 2 := by
    intro m
    rw [teleRead_qrec]
    split_ifs with hy
    · rw [kprod_prog_mulVec]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [sum_norm_sq_chain, weight_eq_prod_nrmT, sum_norm_finV]
      obtain ⟨c, hc, h⟩ := chiL_eq_frame U Γ hU ψ m (List.finRange N)
      rw [h, norm_outV_frame xb hc, ← hy]
      cases xb <;> rfl
    · rw [zero_mul]
  rw [Finset.sum_congr rfl fun m _ => e2 m, ← Finset.sum_mul, sum_chainWeights, one_mul]

end Born

/-! ### Sanity check: a logical CNOT circuit -/

section Perm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The permutation matrix `|x⟩ ↦ |M x⟩` of an invertible linear map `M` (a logical CNOT
circuit). -/
def permMat (M : (ι → F2) ≃ₗ[F2] (ι → F2)) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun y x => if y = M x then 1 else 0

/-- The `Z` part of the frame of a permutation: the vector `b'` with `b' · M u = b · u`. -/
def dualV (M : (ι → F2) ≃ₗ[F2] (ι → F2)) (b : ι → F2) : ι → F2 :=
  fun i => b ⬝ᵥ M.symm (Pi.single i 1)

/-- The frame map of the permutation `M`: `(a | b) ↦ (M a | M^{-T} b)`. -/
def permFrame (M : (ι → F2) ≃ₗ[F2] (ι → F2)) (p : Symp ι F2) : Symp ι F2 :=
  Symp.mk (M (Symp.x p)) (dualV M (Symp.z p))

/-- The defining property of `dualV`: `dualV M b · M u = b · u`. -/
theorem dualV_dotProduct (M : (ι → F2) ≃ₗ[F2] (ι → F2)) (b u : ι → F2) :
    dualV M b ⬝ᵥ M u = b ⬝ᵥ u := by
  have hu : M u = ∑ i, (M u) i • (Pi.single i 1 : ι → F2) := by
    conv_lhs => rw [← Finset.univ_sum_single (M u)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  calc dualV M b ⬝ᵥ M u = ∑ i, (M u) i * (b ⬝ᵥ M.symm (Pi.single i 1)) := by
        simp only [dotProduct, dualV, mul_comm]
    _ = b ⬝ᵥ M.symm (M u) := by
        conv_rhs => rw [hu]
        rw [map_sum, dotProduct_sum]
        simp only [map_smul, dotProduct_smul, smul_eq_mul]
    _ = b ⬝ᵥ u := by rw [LinearEquiv.symm_apply_apply]

/-- The permutation matrix acts on amplitudes as `LogicalCSS.permVec`. -/
theorem permMat_mulVec (M : (ι → F2) ≃ₗ[F2] (ι → F2)) (ψ : (ι → F2) → ℂ) :
    permMat M *ᵥ ψ = LogicalCSS.permVec M ψ := by
  funext y
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    LogicalCSS.permVec]
  rw [Finset.sum_eq_single (M.symm y)]
  · simp
  · intro x _ hx
    rw [ite_eq_right_iff]
    rintro rfl
    exact absurd (M.symm_apply_apply x).symm hx
  · simp

/-- **A logical CNOT circuit is Clifford**: `P_M X^a Z^b = X^{M a} Z^{M^{-T} b} P_M`. -/
theorem permMat_mul_pmat (M : (ι → F2) ≃ₗ[F2] (ι → F2)) (a b : ι → F2) :
    permMat M * pmat a b = pmat (M a) (dualV M b) * permMat M := by
  ext y x
  rw [mul_pmat_apply, pmat_mul_apply]
  simp only [permMat, Matrix.of_apply, map_add]
  have hiff : y = M x + M a ↔ y + M a = M x := by
    constructor
    · intro h; rw [h, add_assoc, F2.vec_add_self, add_zero]
    · intro h; rw [← h, add_assoc, F2.vec_add_self, add_zero]
  by_cases h : y + M a = M x
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, h, dualV_dotProduct]
    ring
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
    ring

/-- **Sanity check** (`LogicalCSS.born_permVec_cssVec` recovered): teleporting the logical CSS
state `|W⟩` once through the vectorized permutation matrix of a logical CNOT circuit `M`, with the
frame map of `M`, gives the uniform law on `M W` in the `Z` basis. -/
theorem bornLawI_teleChain_permMat (M : (ι → F2) ≃ₗ[F2] (ι → F2)) (W : Submodule F2 (ι → F2)) :
    bornLawI (teleChain 1 ι false fun _ => permFrame M)
      (vecMulVec (chainIn (fun _ => permMat M) (LogicalCSS.cssVec W))
        (star (chainIn (fun _ => permMat M) (LogicalCSS.cssVec W)))) 0 =
      LogicalCSS.unifOn (W.map M.toLinearMap) := by
  rw [bornLawI_teleChain false _ _ (fun _ p => ⟨1, norm_one, by
    rw [one_smul, permMat_mul_pmat]; rfl⟩), ← LogicalCSS.born_permVec_cssVec]
  funext y
  simp [outV, wordL, permMat_mulVec, List.finRange_succ]

end Perm

end LogicalTeleport

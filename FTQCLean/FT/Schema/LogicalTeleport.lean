/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BaconShor5Compile
import FTQCLean.FT.Tower.QubitBathOps
import FTQCLean.FT.Tower.DistillTower
import FTQCLean.FT.Schema.LogicalCSSLaw

/-!
# Gate teleportation as a CSS circuit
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
    rw [cnot_mulVec (ne_pair h i)]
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
        fun s => if ∀ i ∈ l, s (a, i) = bf (b i) then v s else 0
  | [], v => by simp
  | i :: l, v => by
    rw [List.foldl_cons, foldl_measZ a b l]
    funext s
    simp only [k_measZ, measZ_mulVec, List.forall_mem_cons]
    by_cases h1 : s (a, i) = bf (b i) <;>
      by_cases h2 : ∀ i' ∈ l, s (a, i') = bf (b i') <;> simp [h1, h2]

/-- **The transversal `X` measurement** of the register `d` with the outcomes `b`, on the qubits of
a list without repetition: the average over the words `u` of the register that agree with `s` off
the list, with the signs `(-1)^{b · (u + s_d)}`. -/
theorem foldl_measX (d : R) (b : ι → Bool) (v : (R × ι → F2) → ℂ) :
    ∀ l : List ι, l.Nodup →
      l.foldl (fun v i => kraus true (.meas (d, i)) 0 (b i) *ᵥ v) v =
        fun s => (1 / 2 : ℂ) ^ l.length * ∑ u : ι → F2,
          if ∀ i, i ∉ l → u i = s (d, i) then
            sg ((fun i => bf (b i)) ⬝ᵥ (u + reg s d)) * v (setReg s d u) else 0 := by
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
    set bv : ι → F2 := fun i => bf (b i)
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
          sg (bv ⬝ᵥ (u + reg s d)) * v (setReg s d u) else 0) +
        sg (bv i) * (if ∀ j, j ∉ l → u j = s' (d, j) then
          sg (bv ⬝ᵥ (u + reg s' d)) * v (setReg s' d u) else 0) =
        if ∀ j, j ∉ l ++ [i] → u j = s (d, j) then
          sg (bv ⬝ᵥ (u + reg s d)) * v (setReg s d u) else 0 := by
      intro u
      have hsg : sg (bv i) * (sg (bv ⬝ᵥ (u + reg s' d)) * v (setReg s' d u)) =
          sg (bv ⬝ᵥ (u + reg s d)) * v (setReg s d u) := by
        rw [h1, h2, ← add_assoc, dotProduct_add, sg_add, dotProduct_single, mul_one,
          ← mul_assoc, ← mul_assoc, mul_comm (sg (bv i)), mul_assoc (sg _) (sg (bv i)),
          sg_mul_self, mul_one]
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

/-- The qubits of a register, listed once each. -/
noncomputable abbrev elems (ι : Type) [Fintype ι] : List ι := (Finset.univ : Finset ι).toList

omit [DecidableEq ι] in
theorem nodup_elems : (elems ι).Nodup := Finset.nodup_toList _

/-- **One teleportation step** (Gottesman, arXiv:1310.2984, Section 6, l.441). On a word whose
amplitude is `Θ · χ(s_d) · M(s_b, s_a)`, with `Θ` independent of the registers `d` and `a`: the
transversal `CNOT`s from `d` to `a`, the `Z` measurement of `a` with the outcomes `x` and the `X`
measurement of `d` with the outcomes `z` leave `a` in `|x⟩`, `d` in the sign state
`(-1)^{z · s_d}`, and the register `b` in `2^{-n} M X^x Z^z χ`. The factor `∏ bz` vanishes on a
branch with a nonzero `CNOT` outcome. -/
theorem step_apply {d a b : R} (hda : d ≠ a) (hdb : d ≠ b) (hab : a ≠ b) (c x z : ι → Bool)
    (Θ : (R × ι → F2) → ℂ) (hΘd : ∀ s u, Θ (setReg s d u) = Θ s)
    (hΘa : ∀ s u, Θ (setReg s a u) = Θ s) (χ : (ι → F2) → ℂ) (M : Matrix (ι → F2) (ι → F2) ℂ) :
    (elems ι).foldl (fun v i => kraus true (.meas (d, i)) 0 (z i) *ᵥ v)
      ((elems ι).foldl (fun v i => kraus false (.meas (a, i)) 0 (x i) *ᵥ v)
        ((elems ι).foldl (fun v i => kraus false (.cnot (d, i) (a, i) (ne_pair hda i)) 0 (c i) *ᵥ v)
          fun s => Θ s * χ (reg s d) * M (reg s b) (reg s a))) =
      (∏ i, bz (c i)) • fun s =>
        (if reg s a = (fun i => bf (x i)) then
          (1 / 2 : ℂ) ^ Fintype.card ι * sg ((fun i => bf (z i)) ⬝ᵥ reg s d) else 0) * Θ s *
          (M *ᵥ (pmat (fun i => bf (x i)) (fun i => bf (z i)) *ᵥ χ)) (reg s b) := by
  rw [foldl_cnot hda c _ _ nodup_elems, foldl_measZ, foldl_measX _ _ _ _ nodup_elems]
  funext s
  simp only [Finset.mem_toList, Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff,
    forall_const, ↓reduceIte, Finset.length_toList, Finset.card_univ, Pi.smul_apply,
    smul_eq_mul, implies_true, Finset.prod_map_toList]
  have e1 : ∀ u : ι → F2, (fun i => setReg s d u (d, i)) = u := fun u => reg_setReg_self s d u
  have e2 : ∀ u : ι → F2, reg (setReg s d u) a = reg s a := fun u => reg_setReg_of_ne s hda.symm u
  have e3 : ∀ u : ι → F2, (∀ i, setReg s d u (a, i) = bf (x i)) ↔ reg s a = fun i => bf (x i) :=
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
  by_cases hx : reg s a = fun i => bf (x i)
  · simp only [hx, ↓reduceIte]
    have hR : (M *ᵥ (pmat (fun i => bf (x i)) (fun i => bf (z i)) *ᵥ χ)) (reg s b) =
        ∑ u, M (reg s b) (u + fun i => bf (x i)) * (sg ((fun i => bf (z i)) ⬝ᵥ u) * χ u) := by
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (Equiv.addRight (fun i => bf (x i)))]
      simp only [Equiv.coe_addRight, DistillTower.pmat_mulVec_apply, add_assoc, F2.vec_add_self,
        add_zero]
    rw [hR, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [dotProduct_add, sg_add, add_comm (fun i => bf (x i)) u]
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
  (elems ι).map (fun i => (.inl (k, 0, i),
      .cnot (.inl k.castSucc, i) (.inr k, i) (ne_pair Sum.inl_ne_inr i))) ++
    (elems ι).map (fun i => (.inl (k, 1, i), .meas (.inr k, i))) ++
    (elems ι).map (fun i => (.inl (k, 2, i), .meas (.inl k.castSucc, i)))

/-- The bases of the chain: the `X` measurements of the steps, and the final measurement in the
`X` basis exactly when `xb`. -/
def basisC (xb : Bool) : Lab N ι → Bool
  | .inl p => decide (p.2.1 = 2)
  | .inr _ => xb

/-- The `Z` outcomes of the step `k` (the measurement of `A_k`). -/
def bellX (r : Lab N ι → Bool) (k : Fin N) : ι → F2 := fun i => bf (r (.inl (k, 1, i)))

/-- The `X` outcomes of the step `k` (the measurement of `W_k`). -/
def bellZ (r : Lab N ι → Bool) (k : Fin N) : ι → F2 := fun i => bf (r (.inl (k, 2, i)))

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
      is2 ^ Fintype.card ι * ((1 / 2 : ℂ) ^ Fintype.card ι *
        sg (bellZ m k ⬝ᵥ reg s (.inl k.castSucc))) else 0)
  else is2 ^ Fintype.card ι * U k (reg s (.inl k.succ)) (reg s (.inr k))

/-- **The input of the chain**: `ψ` on `W_0` and the normalized vectorized operator
`2^{-n/2} ∑_a |a⟩ ⊗ U_k|a⟩` on `(A_k, W_{k+1})`. -/
noncomputable def chainIn (U : Fin N → Matrix (ι → F2) (ι → F2) ℂ) (ψ : (ι → F2) → ℂ) :
    (Rg N × ι → F2) → ℂ :=
  fun s => ψ (reg s (.inl 0)) *
    ∏ k, is2 ^ Fintype.card ι * U k (reg s (.inl k.succ)) (reg s (.inr k))

theorem foldl_mulVec_smul {Q X : Type} [Fintype Q] [DecidableEq Q] (K : X → Matrix (Q → F2) (Q → F2) ℂ)
    (c : ℂ) : ∀ (l : List X) (v : (Q → F2) → ℂ),
      l.foldl (fun v x => K x *ᵥ v) (c • v) = c • l.foldl (fun v x => K x *ᵥ v) v
  | [], _ => rfl
  | x :: l, v => by
    rw [List.foldl_cons, List.foldl_cons, Matrix.mulVec_smul, foldl_mulVec_smul K c l]

/-- One step of the chain on the vector. -/
theorem foldl_stepProg (xb : Bool) (m : Lab N ι → Bool) (k : Fin N) (v : (Rg N × ι → F2) → ℂ) :
    (stepProg ι k).foldl (fun v x => kraus (basisC xb x.1) x.2 ((0 : Lab N ι → Fault) x.1)
      (m x.1) *ᵥ v) v =
    (elems ι).foldl (fun v i => kraus true (.meas (.inl k.castSucc, i)) 0 (m (.inl (k, 2, i))) *ᵥ v)
      ((elems ι).foldl (fun v i => kraus false (.meas (.inr k, i)) 0 (m (.inl (k, 1, i))) *ᵥ v)
        ((elems ι).foldl (fun v i => kraus false (.cnot (.inl k.castSucc, i) (.inr k, i)
          (ne_pair Sum.inl_ne_inr i)) 0 (m (.inl (k, 0, i))) *ᵥ v) v)) := by
  simp only [stepProg, List.foldl_append, List.foldl_map, Pi.zero_apply]
  rfl

theorem take_finRange_succ (k : Fin N) :
    (List.finRange N).take (k.succ : ℕ) = (List.finRange N).take (k : ℕ) ++ [k] := by
  rw [Fin.val_succ, List.take_add_one, List.getElem?_eq_getElem (by simp)]
  simp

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
        fun s => (∏ k, chainF U m n k s) * chiL U ψ m ((List.finRange N).take n) (reg s (.inl n)) := by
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
    rw [take_finRange_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      foldl_stepProg, foldl_mulVec_smul, foldl_mulVec_smul, foldl_mulVec_smul, hW,
      step_apply hda hdb hab _ _ _ Θ hΘd hΘa, smul_smul]
    have hx : (fun i => bf (m (.inl (k, 1, i)))) = bellX m k := rfl
    have hz : (fun i => bf (m (.inl (k, 2, i)))) = bellZ m k := rfl
    have hlt : ∀ j : Fin N, j ∈ ({k}ᶜ : Finset (Fin N)) → ((j : ℕ) < k + 1 ↔ (j : ℕ) < k) := by
      intro j hj
      have : (j : ℕ) ≠ k := fun e => (Finset.mem_compl.mp hj) (Finset.mem_singleton.mpr (Fin.ext e))
      omega
    congr 1
    · rw [Fintype.prod_eq_mul_prod_compl k, Fintype.prod_eq_mul_prod_compl k (fun j : Fin N =>
        if (j : ℕ) < (k.succ : ℕ) then ∏ i, bz (m (.inl (j, 0, i))) else 1)]
      simp only [lt_irrefl, ↓reduceIte, one_mul, Fin.val_succ, lt_add_one]
      rw [mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j hj => if_congr (hlt j hj).symm rfl rfl
    · funext s
      have hchi : chiL U ψ m ((List.finRange N).take k ++ [k]) = U k *ᵥ
          (pmat (bellX m k) (bellZ m k) *ᵥ chiL U ψ m ((List.finRange N).take k)) := by
        simp only [chiL, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hx, hz, hchi, Fintype.prod_eq_mul_prod_compl k]
      have hrest : ∏ j ∈ {k}ᶜ, chainF U m (k.succ : ℕ) j s = ∏ j ∈ {k}ᶜ, chainF U m k j s :=
        Finset.prod_congr rfl fun j hj => by
          unfold chainF
          rw [Fin.val_succ]
          exact if_congr (hlt j hj) rfl rfl
      rw [hrest]
      simp only [chainF, Fin.val_succ, lt_add_one, ↓reduceIte, hΘ]
      split_ifs <;> ring

variable (N ι) in
/-- The locations of the `N` steps. -/
noncomputable def stepsProg : List (Lab N ι × Op (Rg N × ι)) :=
  (List.finRange N).flatMap (stepProg ι)

variable (N ι) in
/-- The final transversal measurement of the output register `W_N`. -/
noncomputable def finProg : List (Lab N ι × Op (Rg N × ι)) :=
  (elems ι).map fun i => (.inr i, .meas (.inl (Fin.last N), i))

omit [DecidableEq ι] in
theorem map_fst_stepsProg : (stepsProg N ι).map Prod.fst =
    ((List.finRange N) ×ˢ ((List.finRange 3) ×ˢ elems ι)).map Sum.inl := by
  have h3 : List.finRange 3 = [0, 1, 2] := rfl
  have hp : ∀ {α β : Type} (l₁ : List α) (l₂ : List β),
      l₁ ×ˢ l₂ = l₁.flatMap fun a => l₂.map (Prod.mk a) := fun _ _ => rfl
  simp only [stepsProg, stepProg, List.map_flatMap, h3, hp, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_append, List.map_map, Function.comp_def,
    List.append_assoc]

omit [DecidableEq ι] in
theorem nodup_prog : ((stepsProg N ι ++ finProg N ι).map Prod.fst).Nodup := by
  rw [List.map_append, List.nodup_append, map_fst_stepsProg]
  refine ⟨((List.nodup_finRange N).product ((List.nodup_finRange 3).product nodup_elems)).map
    Sum.inl_injective, ?_, ?_⟩
  · simp only [finProg, List.map_map]
    exact nodup_elems.map fun a b h => Sum.inr_injective h
  · intro a ha b hb
    simp only [List.mem_map] at ha
    simp only [finProg, List.map_map, List.mem_map, Function.comp_apply] at hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, rfl⟩ := hb
    exact Sum.inl_ne_inr

omit [DecidableEq ι] in
theorem complete_prog (l : Lab N ι) : l ∈ (stepsProg N ι ++ finProg N ι).map Prod.fst := by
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
  fun i => bf (r (.inr i)) +
    (if xb then Symp.z (frameOf Γ r (List.finRange N)) else Symp.x (frameOf Γ r (List.finRange N))) i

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
  nodup := nodup_prog
  complete := complete_prog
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
          is2 ^ Fintype.card ι * ((1 / 2 : ℂ) ^ Fintype.card ι *
            sg (bellZ m k ⬝ᵥ reg s (.inl k.castSucc))) else 0) *
        chiL U ψ m (List.finRange N) (reg s (.inl (Fin.last N))) := by
  rw [kprod, foldl_mul_mulVec, Matrix.one_mulVec, stepsProg, List.foldl_flatMap]
  have h := foldl_steps xb U ψ m (Fin.last N)
  rw [Fin.val_last, List.take_of_length_le (by simp)] at h
  rw [h]
  simp only [Fin.is_lt, ↓reduceIte, chainF]

end Chain

end LogicalTeleport

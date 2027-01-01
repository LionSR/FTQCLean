/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.Star

/-!
# Lemma 15.7: the \*-decoder after a change of basis of the cells of the preparations

In the model of `QCoh` a preparation records in its cell the value that the qubit had before, in
the basis of the preparation. The gadget of a preparation of `|0̄⟩` prepares the seven qubits of
the block, three of them in the basis `X`; when the block was used before, the seven cells hold
the old block, four positions in the basis `Z` and three in the basis `X`. The ideal decoder
`𝒟` of Gottesman's Lemma 15.7, eq. (15.67), reads the old logical value from all seven
positions in one basis, so it is not a function of the configuration: it is such a function
after a Hadamard transform of the three cells (`QHam.cellHad`).

**The form `QHam.StarShift` is too narrow for the circuits that prepare a used qubit.** Take
three qubits in the state `|000⟩ + |111⟩`, a measurement `m` of the first, a measurement `m₂`
of the third and then a preparation `l` of the second. The spacetime stabilizers `(-1)^(l + m₂)`
and `(-1)^(m + l)` avoid `m` and `m₂` respectively. In the simulation, the run `A` with a
logical flip of the first block inside the extended rectangle of `m` and one fault at the
preparation of the position `2` of the gadget of `l` flipping its cell, and the run `B` with a
logical flip of the third block inside the extended rectangle of `m₂`, have a common
configuration `p` of nonzero amplitude (the cells of the positions `0`, `1`, `3` take all
values in both; the two runs differ there by signs). The field `fix` asks `dC p l = dC p m₂`
for `A` and `dC p l = dC p m` for `B`, and the decoded records of `m` and `m₂` at `p` differ.
So no `QHam.StarShift` exists for this circuit, while the decoder that first applies the
Hadamard transform separates `A` and `B`. This file states the data of the \*-decoder in a
changed basis (`QHam.StarShiftB`) and derives the decoder for all sets of locations from it.

## Main definitions

* `QHam.cellHad`: the Hadamard transform of a set of cells.
* `QHam.prepCells`: the cells that the decoder transforms.
* `QHam.StarShiftB`: the data of `QHam.StarShift` for the fault runs in a changed basis.

## Main statements

* `QHam.StarShiftB.exists_uniformDecoder`: the data give a decoder for all sets of locations.
* `QHam.cellHad_inner`, `QHam.cellHad_single_ne_zero`: the transform is an isometry and
  changes only its cells.
* `QHam.decR_eq_of_forall_meas`: the decoded record depends on the cells of the measurements.
* `QHam.decR_of_cellHad_prepCells_ne_zero`: the transform of the cells of the preparations of the
  data blocks keeps the decoded record.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63) and (15.67); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### The Hadamard transform of a set of cells -/

section CellHad

variable {L Q : Type} [Fintype L] [DecidableEq L]

/-- The sign of two registers on the cells of `C`: `-1` to the number of the cells of `C` where
both are `1`. -/
def cellSign (C : Finset L) (s s' : L → Bool) : ℂ :=
  ∏ l ∈ C, if s l && s' l then -1 else 1

/-- **The Hadamard transform of the cells of `C`**: the amplitude at a configuration is the
sum, over the registers that agree with it outside `C`, of the amplitudes with the sign of the
two registers on `C`, divided by `√2` for every cell of `C`. -/
noncomputable def cellHad (C : Finset L) : (Cfg L Q → ℂ) →ₗ[ℂ] (Cfg L Q → ℂ) where
  toFun ξ p := ((Real.sqrt 2 : ℂ)⁻¹) ^ C.card *
    ∑ s : L → Bool, if ∀ l, l ∉ C → s l = p.1 l then cellSign C s p.1 * ξ (s, p.2) else 0
  map_add' ξ ξ' := by
    funext p
    simp only [Pi.add_apply]
    rw [← mul_add, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun s _ => ?_)
    split_ifs
    · ring
    · simp
  map_smul' c ξ := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    split_ifs
    · ring
    · simp

theorem cellHad_apply (C : Finset L) (ξ : Cfg L Q → ℂ) (p : Cfg L Q) :
    cellHad C ξ p = ((Real.sqrt 2 : ℂ)⁻¹) ^ C.card *
      ∑ s : L → Bool,
        if ∀ l, l ∉ C → s l = p.1 l then cellSign C s p.1 * ξ (s, p.2) else 0 :=
  rfl

/-- **A sum over the registers that agree with `r` outside `C`** of a product over the cells of
`C` is the product, over the cells of `C`, of the sums over the two values of the cell. -/
theorem sum_ite_agree_prod (C : Finset L) (r : L → Bool) (g : L → Bool → ℂ) :
    ∑ s : L → Bool, (if ∀ l, l ∉ C → s l = r l then ∏ l ∈ C, g l (s l) else 0) =
      ∏ l ∈ C, ∑ b, g l b := by
  have h := prod_univ_sum (fun l => if l ∈ C then (univ : Finset Bool) else {r l})
    (fun l b => if l ∈ C then g l b else 1)
  have hl : ∀ l, (∑ b ∈ (if l ∈ C then (univ : Finset Bool) else {r l}),
      if l ∈ C then g l b else 1) = if l ∈ C then ∑ b, g l b else 1 := by
    intro l
    split_ifs <;> simp
  simp only [hl, Fintype.prod_ite_mem] at h
  rw [h, ← sum_filter]
  refine sum_congr ?_ fun s _ => rfl
  ext s
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  refine forall_congr' fun l => ?_
  by_cases hl : l ∈ C <;> simp [hl]

omit [Fintype L] [DecidableEq L] in
/-- The sign of two registers on a set of cells is symmetric. -/
theorem cellSign_comm (C : Finset L) (s s' : L → Bool) : cellSign C s s' = cellSign C s' s := by
  simp only [cellSign, Bool.and_comm]

omit [Fintype L] [DecidableEq L] in
/-- The sign of two registers on a set of cells is real. -/
theorem star_cellSign (C : Finset L) (s s' : L → Bool) :
    star (cellSign C s s') = cellSign C s s' := by
  rw [cellSign, star_prod]
  refine prod_congr rfl fun l _ => ?_
  split_ifs <;> simp

/-- **The sum of the signs over the middle register**: the sum, over the registers `s` that agree
with `r` outside `C`, of the sign of `s` and `r` times the sign of `s'` and `s`, is `2` to the
number of cells of `C` if `s' = r` and `0` otherwise. -/
theorem sum_cellSign_mul_cellSign (C : Finset L) (r s' : L → Bool) :
    (∑ s : L → Bool, if ∀ l, l ∉ C → s l = r l then
        (if ∀ l, l ∉ C → s' l = s l then cellSign C s r * cellSign C s' s else 0) else 0) =
      if s' = r then 2 ^ C.card else 0 := by
  by_cases hs' : ∀ l, l ∉ C → s' l = r l
  · have e : ∀ s : L → Bool, (if ∀ l, l ∉ C → s l = r l then
        (if ∀ l, l ∉ C → s' l = s l then cellSign C s r * cellSign C s' s else 0) else 0) =
        if ∀ l, l ∉ C → s l = r l then ∏ l ∈ C, ((if s l && r l then -1 else 1) *
          (if s' l && s l then -1 else 1)) else 0 := by
      intro s
      split_ifs with hs hss
      · rw [cellSign, cellSign, prod_mul_distrib]
      · exact absurd (fun l hl => (hs' l hl).trans (hs l hl).symm) hss
      · rfl
    rw [sum_congr rfl fun s _ => e s, sum_ite_agree_prod C r fun l b =>
      (if b && r l then -1 else 1) * (if s' l && b then -1 else 1)]
    have hb : ∀ l, (∑ b : Bool, (if b && r l then (-1 : ℂ) else 1) *
        (if s' l && b then -1 else 1)) = if s' l = r l then 2 else 0 := by
      intro l
      cases r l <;> cases s' l <;> norm_num
    simp only [hb, prod_ite_zero, prod_const]
    refine if_congr ⟨fun h => funext fun l => ?_, fun h l _ => congrFun h l⟩ rfl rfl
    by_cases hl : l ∈ C
    · exact h l hl
    · exact hs' l hl
  · have hne : s' ≠ r := fun h => hs' fun l _ => congrFun h l
    simp only [hne, ite_false]
    refine sum_eq_zero fun s _ => ?_
    split_ifs with hs hss
    · exact absurd (fun l hl => (hss l hl).trans (hs l hl)) hs'
    · rfl
    · rfl

/-- The normalization of two transforms: `(1/√2)^n · (1/√2)^n · 2^n = 1`. -/
theorem inv_sqrt_two_pow_mul_self_mul (n : ℕ) :
    ((Real.sqrt 2 : ℂ)⁻¹) ^ n * ((Real.sqrt 2 : ℂ)⁻¹) ^ n * 2 ^ n = 1 := by
  rw [← mul_pow, ← mul_pow, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
  simp

/-- **The Hadamard transform of a set of cells changes only these cells**: the transform of a
configuration is supported on the configurations with the same qubits and the same cells
outside the set. -/
theorem cellHad_single_ne_zero [Fintype Q] (C : Finset L) {p p' : Cfg L Q}
    (h : cellHad C (Pi.single p 1) p' ≠ 0) : p'.2 = p.2 ∧ ∀ l, l ∉ C → p'.1 l = p.1 l := by
  rw [cellHad_apply] at h
  obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  split_ifs at hs with hA
  · have hp : ((s, p'.2) : Cfg L Q) = p := by
      by_contra hne
      exact hs (by rw [Pi.single_eq_of_ne hne, mul_zero])
    subst hp
    exact ⟨rfl, fun l hl => (hA l hl).symm⟩
  · exact absurd rfl hs

/-- **The Hadamard transform of a set of cells is an involution.** -/
theorem cellHad_comp_self (C : Finset L) :
    cellHad (Q := Q) C ∘ₗ cellHad C = LinearMap.id := by
  refine LinearMap.ext fun ξ => funext fun p => ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply, cellHad_apply]
  simp only [cellHad_apply]
  set c : ℂ := ((Real.sqrt 2 : ℂ)⁻¹) ^ C.card
  have e : ∀ s : L → Bool, (if ∀ l, l ∉ C → s l = p.1 l then cellSign C s p.1 *
      (c * ∑ s' : L → Bool, if ∀ l, l ∉ C → s' l = s l then
        cellSign C s' s * ξ (s', p.2) else 0) else 0) =
      c * ∑ s' : L → Bool, ξ (s', p.2) * (if ∀ l, l ∉ C → s l = p.1 l then
        (if ∀ l, l ∉ C → s' l = s l then cellSign C s p.1 * cellSign C s' s else 0) else 0) := by
    intro s
    split_ifs with hs
    · rw [mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun s' _ => ?_
      split_ifs <;> ring
    · simp
  rw [sum_congr rfl fun s _ => e s, ← mul_sum, sum_comm]
  simp only [← mul_sum]
  simp only [sum_cellSign_mul_cellSign, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true,
    Prod.mk.eta]
  have hc : c * c * 2 ^ C.card = 1 := inv_sqrt_two_pow_mul_self_mul C.card
  linear_combination ξ p * hc

/-- **The Hadamard transform of a set of cells commutes with complex conjugation**, the signs
being real. -/
theorem star_cellHad (C : Finset L) (ξ : Cfg L Q → ℂ) (p : Cfg L Q) :
    star (cellHad C ξ p) = cellHad C (star ξ) p := by
  have h2 : star ((Real.sqrt 2 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  rw [cellHad_apply, cellHad_apply, star_mul', star_pow, star_inv₀, h2, star_sum]
  refine congrArg _ (sum_congr rfl fun s _ => ?_)
  split_ifs
  · rw [star_mul', star_cellSign, Pi.star_apply]
  · exact star_zero _

/-- The pairing of the Hadamard transform of `η` with `ζ`, as a sum over the two registers and
the qubits. -/
theorem sum_cellHad_mul_eq [Fintype Q] [DecidableEq Q] (C : Finset L) (η ζ : Cfg L Q → ℂ) :
    ∑ p, cellHad C η p * ζ p = ((Real.sqrt 2 : ℂ)⁻¹) ^ C.card *
      ∑ r : L → Bool, ∑ s : L → Bool, ∑ q : Q → F2,
        if ∀ l, l ∉ C → s l = r l then cellSign C s r * (η (s, q) * ζ (r, q)) else 0 := by
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  conv_rhs => rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [cellHad_apply, mul_assoc, sum_mul]
  refine congrArg _ (sum_congr rfl fun s _ => ?_)
  split_ifs
  · ring
  · rw [zero_mul]

/-- **The Hadamard transform of a set of cells is symmetric** for the bilinear pairing of
amplitude vectors. -/
theorem sum_cellHad_mul [Fintype Q] [DecidableEq Q] (C : Finset L) (η ζ : Cfg L Q → ℂ) :
    ∑ p, cellHad C η p * ζ p = ∑ p, η p * cellHad C ζ p := by
  simp_rw [mul_comm (η _) (cellHad C ζ _)]
  rw [sum_cellHad_mul_eq, sum_cellHad_mul_eq, sum_comm]
  refine congrArg _ (sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl
    fun q _ => ?_)
  simp only [eq_comm (a := s _), cellSign_comm C s r, mul_comm (η _)]

/-- **The Hadamard transform of a set of cells preserves the inner product.** -/
theorem cellHad_inner [Fintype Q] [DecidableEq Q] (C : Finset L) (ξ ξ' : Cfg L Q → ℂ) :
    ∑ p, star (cellHad C ξ p) * cellHad C ξ' p = ∑ p, star (ξ p) * ξ' p := by
  simp only [star_cellHad]
  have h := LinearMap.congr_fun (cellHad_comp_self (Q := Q) C) ξ'
  rw [LinearMap.comp_apply, LinearMap.id_apply] at h
  rw [sum_cellHad_mul, h]
  rfl

end CellHad

/-! ### The decoded record reads the cells of the measurements -/

/-- **The record read from a register depends on the cells of the measurements only.** -/
theorem regRec_congr_of_meas {L Q : Type} [DecidableEq L] (P : List (L × Op Q)) {s s' : L → Bool}
    (h : ∀ x ∈ P, ∀ q, x.2 = .meas q → s x.1 = s' x.1) : regRec P s = regRec P s' := by
  unfold regRec
  generalize (0 : L → Bool) = r
  induction P generalizing r with
  | nil => rfl
  | cons x P ih =>
    simp only [List.foldl_cons]
    have e : qupd x.1 x.2 (s x.1) r = qupd x.1 x.2 (s' x.1) r := by
      obtain ⟨l, op⟩ := x
      cases op with
      | meas q => rw [h (l, .meas q) List.mem_cons_self q rfl]
      | _ => rfl
    rw [e]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

/-- **The decoded record depends on the cells of the measurements only**: two configurations of
the simulation whose registers agree on the cells of the measurements have the same decoded
record. -/
theorem decR_eq_of_forall_meas (E : STower.Circuit Out) (σ : E.L → ℕ)
    {p p' : Cfg (ftW E σ).L (ftW E σ).Q}
    (h : ∀ x ∈ (ftW E σ).prog, ∀ q, x.2 = .meas q → p.1 x.1 = p'.1 x.1) :
    decR E σ p = decR E σ p' := by
  unfold decR decP
  rw [regRec_congr_of_meas (ftW E σ).prog h]

/-! ### The cells of the preparations of the data blocks -/

/-- **The cells transformed by the decoder**: the cells of the preparations of the positions
`0`, `1`, `3` of the data block in the gadget of every preparation of `E` (after its waits on
unprepared qubits are turned into preparations). The gadget prepares these three positions in
the other basis than the four others; after the Hadamard transform of their cells the seven
cells of the data block hold the old block in the basis of the preparation. -/
noncomputable def prepCells (E : STower.Circuit Out) (σ : E.L → ℕ) : Finset (ftW E σ).L :=
  open Classical in
  univ.filter fun c => ∃ x ∈ E.fixC.prog, (∃ q, x.2 = Op.prep q) ∧
    ∃ i : Fin 7, (i = 0 ∨ i = 1 ∨ i = 3) ∧
      c = Sum.inl (gs E.fixC.prog x.1 (Sum.inl (Sum.inl (0, Sum.inl i))))

/-- **The Hadamard transform of the cells of the preparations keeps the decoded record**: it
sends a configuration of the simulation to configurations with the same decoded record. -/
theorem decR_of_cellHad_prepCells_ne_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    {p p' : Cfg (ftW E σ).L (ftW E σ).Q}
    (h : cellHad (prepCells E σ) (Pi.single p 1) p' ≠ 0) : decR E σ p' = decR E σ p := by
  obtain ⟨-, hagree⟩ := cellHad_single_ne_zero _ h
  refine decR_eq_of_forall_meas E σ fun x hx q hq => hagree x.1 fun hmem => ?_
  simp only [prepCells, mem_filter, mem_univ, true_and] at hmem
  obtain ⟨y, hy, ⟨q', hq'⟩, i, -, hxi⟩ := hmem
  rcases mem_wprog.mp hx with ⟨z, hz, rfl⟩ | ⟨c, rfl⟩
  · have hmem : (gs E.fixC.prog y.1 (Sum.inl (Sum.inl (0, Sum.inl i))),
        gadOp y.1 y.2 (Sum.inl (Sum.inl (0, Sum.inl i)))) ∈ CSSTower.ftProg E.fixC.prog :=
      List.mem_flatMap.mpr ⟨y, hy, List.mem_append_left _
        (List.mem_map.mpr ⟨_, mem_hLabels _, rfl⟩)⟩
    have hz' := List.inj_on_of_nodup_map (CSSTower.nodup_ftProg E.fixC.nodup) hz hmem
      (Sum.inl_injective hxi)
    subst hz'
    simp only [hq'] at hq
    cases hq
  · exact Sum.inr_ne_inl hxi

/-! ### The \*-decoder in a changed basis -/

/-- **The \*-decoder of one level in Heisenberg form, in a changed basis** (Section 14.4.2;
Lemma 15.7, eq. (15.67)): an isometry `B` of the amplitude vectors of the simulation that
keeps the decoded record, and the data of `QHam.StarShift` (decoded configurations in a
subgroup `T`, logical shifts) for which the images under `B` of the fault runs with bad
locations in `Ω` are fixed by the logical image of every spacetime stabilizer of `E` avoiding
`Ω`. With `B` the identity this is `QHam.StarShift`. -/
structure StarShiftB (E : STower.Circuit Out) (σ : E.L → ℕ) where
  /-- The change of basis. -/
  B : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg (ftW E σ).L (ftW E σ).Q → ℂ)
  B_inner : ∀ ξ ξ' : Cfg (ftW E σ).L (ftW E σ).Q → ℂ,
    ∑ p, star (B ξ p) * B ξ' p = ∑ p, star (ξ p) * ξ' p
  /-- The change of basis keeps the decoded record. -/
  B_rec : ∀ p p', B (Pi.single p 1) p' ≠ 0 → decR E σ p' = decR E σ p
  /-- The subgroup of the decoded configurations. -/
  T : AddSubgroup (Cfg E.L E.Q)
  /-- The decoded configuration. -/
  dC : Cfg (ftW E σ).L (ftW E σ).Q → Cfg E.L E.Q
  /-- The logical shifts. -/
  sh : Cfg E.L E.Q →
    (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg (ftW E σ).L (ftW E σ).Q → ℂ)
  dC_mem : ∀ p, dC p ∈ T
  sh_add : ∀ t ∈ T, ∀ t' ∈ T, sh (t + t') = sh t ∘ₗ sh t'
  sh_inner : ∀ t ∈ T, ∀ ξ ξ' : Cfg (ftW E σ).L (ftW E σ).Q → ℂ,
    ∑ p, star (sh t ξ p) * sh t ξ' p = ∑ p, star (ξ p) * ξ' p
  sh_fibre : ∀ t ∈ T, ∀ p p', sh t (Pi.single p 1) p' ≠ 0 → dC p' + t = dC p
  /-- The decoded configuration carries the decoded record. -/
  rec_dC : ∀ p, regRec E.prog (dC p).1 = decR E σ p
  /-- The shifts of the spacetime stabilizers are decoded shifts. -/
  stab_mem : ∀ (Ω : Finset E.L) (V : PFrame E.L E.Q), Stab E Ω V → (V.flip, V.pauli.x) ∈ T
  /-- The fault runs with bad locations in `Ω`, in the changed basis, are fixed by the logical
  stabilizers avoiding `Ω` (Lemma 15.7, eq. (15.63), in Heisenberg form). -/
  fix : ∀ (Ω : Finset E.L) (V : PFrame E.L E.Q), Stab E Ω V →
    ∀ Φ : Finset (ftW E σ).L, badW E σ Φ ⊆ Ω → ∀ M ∈ Frames (ftW E σ) Φ,
      (fun p => V.mono (dC p) * sh (V.flip, V.pauli.x) (B (runC (ftW E σ).prog M)) p) =
        B (runC (ftW E σ).prog M)

/-- The \*-decoder data in the given basis are data in a changed basis, with the identity. -/
def StarShift.toB {E : STower.Circuit Out} {σ : E.L → ℕ} (S : StarShift E σ) :
    StarShiftB E σ where
  B := LinearMap.id
  B_inner _ _ := rfl
  B_rec p p' h := by
    classical
    have hp : p' = p := by
      by_contra hne
      exact h (by simp [hne])
    rw [hp]
  T := S.T
  dC := S.dC
  sh := S.sh
  dC_mem := S.dC_mem
  sh_add := S.sh_add
  sh_inner := S.sh_inner
  sh_fibre := S.sh_fibre
  rec_dC := S.rec_dC
  stab_mem := S.stab_mem
  fix := S.fix

/-- A vector is the combination of the configurations with its amplitudes. -/
theorem eq_sum_single {X : Type} [Fintype X] [DecidableEq X] (ξ : X → ℂ) :
    ξ = ∑ p, ξ p • (Pi.single p 1 : X → ℂ) := by
  funext q
  simp [Finset.sum_apply, Pi.single_apply]

/-- **The \*-decoder data in a changed basis give a decoder for all sets of locations**
(Lemma 15.7, eq. (15.67)): the decoder of the data after the change of basis; the junk is the
space of the configurations of the simulation. -/
theorem StarShiftB.exists_uniformDecoder {E : STower.Circuit Out} {σ : E.L → ℕ}
    (S : StarShiftB E σ) (hE : PrepFirstH E.gates ∅ E.prog) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)),
      IsUniformDecoder E σ J Dec := by
  classical
  obtain ⟨Dec, hin, hsup, hsh, hmul⟩ :=
    exists_shiftDecoder S.T S.dC S.sh S.dC_mem S.sh_add S.sh_inner S.sh_fibre
  refine ⟨Cfg (ftW E σ).L (ftW E σ).Q, inferInstance, Dec ∘ₗ S.B,
    ⟨fun ξ ξ' => (hin _ _).trans (S.B_inner ξ ξ'), fun p q h => ?_⟩, fun Ω ξ hξ => ?_⟩
  · obtain ⟨p', hp', hq⟩ :
        ∃ p', S.B (Pi.single p 1) p' ≠ 0 ∧ Dec (Pi.single p' 1) q ≠ 0 := by
      by_contra! hc
      refine h ?_
      rw [LinearMap.comp_apply, eq_sum_single (S.B (Pi.single p 1)), map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun p' _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      by_cases h0 : S.B (Pi.single p 1) p' = 0
      · rw [h0, zero_mul]
      · rw [hc p' h0, mul_zero]
    rw [hsup p' q hq]
    exact (S.rec_dC p').trans (S.B_rec p p' hp')
  · rw [badRuns_eq_span] at hξ
    refine (Submodule.span_le (p := (slices _ (runSpanC E Ω)).comap (Dec ∘ₗ S.B))).mpr ?_ hξ
    rintro _ ⟨Φ, hΦ, M, hM, rfl⟩
    refine slices_mono _ (stabFix_le_runSpanC E hE Ω) fun j => mem_stabFix.mpr fun V hV => ?_
    rw [PFrame.act_eq_mono]
    funext y
    have e := congrArg (fun η => Dec η (y, j)) (S.fix Ω V hV Φ hΦ M hM)
    simp only [hmul (fun y => V.mono y)] at e
    rw [hsh _ (S.stab_mem Ω V hV)] at e
    exact e

end QHam

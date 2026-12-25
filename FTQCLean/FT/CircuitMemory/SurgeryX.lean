/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Surgery
import FTQCLean.FT.CircuitMemory.XMemory

/-!
# Circuit-level lattice surgery: the `X ⊗ X` merge, by Hadamard duality

The Hadamard dual (`FT/CircuitMemory/XMemory.lean`) of the random-start memory of
`FT/CircuitMemory/RandomStart.lean` is an `X`-memory in which a set `B` of `X`-checks starts with
random outcomes (`CSSExtraction.memoryRH_decoded_tv_le_hook`). Applied to the swapped rectangular
rotated surface code on a `d × (2d + 1)` grid, with `B` the `X`-checks touching the seam column
`d`, this is the `X ⊗ X` lattice-surgery merge of two distance-`d` patches side by side: the seam
qubits start in `|0⟩`, the merged code is measured for `T + 1` rounds with the `CNOT`s of every
`Z`-check ordered column by column, the data are read out in the `X` basis, and the observable is
the logical `X ⊗ X = xcol (d - 1) + xcol (d + 1)` of the two patches. Its circuit-level distance
is the full `d`.

## Main results

* `CSSExtraction.memoryRH_decoded_tv_le_hook`: the Hadamard-dual random-start memory bound.
* `RotRect.hZ_dotProduct_xcol`, `RotRect.xcol_eq`, `RotRect.hook_col`: the columns of the
  rectangular code are logical `X` representatives, hook-safe for the column-by-column order.
* `CircuitSurgery.surgeryX_decoded_tv_le`, `CircuitSurgery.surgeryX_seam_minWeight_tv_le`,
  `CircuitSurgery.surgeryX_threshold`: **the `X ⊗ X` merge** and its threshold theorem.
-/

open Finset Matrix FlatCircuit ComposableFT Symp

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

variable (S T) in
/-- The detectors of the dual circuit with random-start checks `B`. -/
noncomputable abbrev detectorsRH (zL : V → F2) (B : Finset (Fin S.nZ)) :
    DetectorData (circH S T) (Fin (T + 2) × Fin S.nZ) Unit :=
  hDet (detectorsR S T zL B)

/-- The dual circuit with random-start checks has the detector error model of the original. -/
theorem dem_circRH (zL : V → F2) (B : Finset (Fin S.nZ)) :
    dem (circH S T) (detectorsRH S T zL B) (faultModelH S T) = memDemR S T zL B :=
  dem_hc isZInstr_circ _ _

/-- **Circuit-level threshold for the Hadamard-dual memory with random-start checks.** Under the
hypotheses of `memoryR_decoded_tv_le_hook`, the decoded noisy dual circuit started in any
normalized vector of `stateHCode A` reproduces the ideal logical readout up to the same cluster
bound. -/
theorem memoryRH_decoded_tv_le_hook (A : LinearCode F2 V) (zL : V → F2) (B : Finset (Fin S.nZ))
    (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) (hZA : ∀ b ∉ B, S.hZ b ∈ A.dual)
    (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) (hzLA : zL ∈ A.dual) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.nX × Fin S.W =>
      S.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.nZ × Fin S.W =>
      S.sZ p.1 p.2 = some q).card ≤ cZ)
    {d : ℕ} (hd1 : 1 ≤ d) (z : Fin d → V → F2) (lam : Fin d → Fin S.nZ → F2)
    (hz : ∀ i, z i = zL + ∑ b, lam i b • S.hZ b) (hlam : ∀ i, ∀ b ∈ B, lam i b = 0)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k u v i j, hookFlip S (z i) a k u v ≠ 0 → hookFlip S (z j) a k u v ≠ 0 → i = j)
    {dec : Decoder (dem (circH S T) (detectorsRH S T zL B) (faultModelH S T))}
    (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin S.nZ → F2) (o₀ : Unit → F2),
      ∀ {ψ : (Qb V S T → F2) → ℂ}, ψ ∈ (stateHCode A).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech V S.nX S.nZ S.W T) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circH S T) (detectorsRH S T zL B) (faultModelH S T) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) w) (liftIdeal (PostSelect.dirac o₀)) ≤
            (Fintype.card (Mech V S.nX S.nZ S.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) := by
  have hdem := dem_circRH (S := S) (T := T) zL B
  refine qicCircuit_decoded_tv_le_of_isStateDeterministic (circH S T) measHermitian_circH
    (detectorsRH S T zL B) (faultModelH S T) (stateHCode A)
    (isStateDeterministic_hc isZInstr_circ _ (mem_stateHCode_hat A)
      (detectorsR_isStateDeterministic A zL B horth hZA hzL hzLA))
    (fun k => (isCommutingCheck_hc _ isZInstr_circ _).2 (isCommutingCheck_detR zL B k))
    (fun o => (isCommutingCheck_hc _ isZInstr_circ _).2 (isCommutingCheck_obsR zL B o)) hdec
    ?_ (one_le_memDelta _ _ _) ?_ hd1
  · rw [hdem]; exact degree_memDemR_le zL B hX hZ
  · rw [hdem]
    exact distGE_memDemR_hook zL B z lam hz hlam hdisj hhook
      fun i a => by rw [hz]; exact hX_dotProduct_rep zL (lam i) horth hzL a

end CSSExtraction

open CSSExtraction

namespace RotRect

open SurfaceMemory RotatedMemory

variable {R C : ℕ}

theorem hZ_dot_eq (r : Fin (R + 1)) (c : Fin (C + 1)) (v : RQ R C → F2) :
    (rectSched R C).hZ (finProdFinEquiv (r, c)) ⬝ᵥ v = ∑ k : Fin 4, zAt v (rotZ R C r c k) := by
  refine (Sched.hX_dotProduct (rectSched R C).swap (finProdFinEquiv (r, c)) v).trans ?_
  change ∑ k : Fin 4, zAt v ((rectSched R C).sZ (finProdFinEquiv (r, c)) k) = _
  rw [rectSched_sZ]

/-- The column `j` of data qubits, a logical `X`. -/
def xcol (R C j : ℕ) : RQ R C → F2 := fun q => if q.2.val = j then 1 else 0

/-- Every `Z`-check meets every column evenly. -/
theorem hZ_dotProduct_xcol (b : Fin (rectSched R C).nZ) (j : ℕ) :
    (rectSched R C).hZ b ⬝ᵥ xcol R C j = 0 := by
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [hZ_dot_eq, Fin.sum_univ_four]
  simp only [rotZ, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Order.lt_two_iff, zero_le,
    ↓reduceIte, Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero, Nat.reduceMod,
    lt_self_iff_false, Nat.mod_self, Nat.not_ofNat_le_one, zAt_ite_none, zAt_qAt, xcol]
  split_ifs <;> first | rfl | omega

/-- The coordinates `(r, c)` of an `X`-plaquette. -/
def coordC (a : Fin (rectSched R C).nX) : Fin (R + 1) × Fin (C + 1) := finProdFinEquiv.symm a

@[simp] theorem coordC_apply (r : Fin (R + 1)) (c : Fin (C + 1)) :
    coordC (finProdFinEquiv (r, c) : Fin (rectSched R C).nX) = (r, c) :=
  finProdFinEquiv.symm_apply_apply _

/-- Sums over the `X`-plaquettes as double sums over their coordinates. -/
theorem rsum_nX {M : Type*} [AddCommMonoid M] (f : Fin (rectSched R C).nX → M) :
    ∑ a, f a = ∑ r : Fin (R + 1), ∑ c : Fin (C + 1), f (finProdFinEquiv (r, c)) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv f).symm

/-- The `X`-plaquettes of column `j + 1` add up to the data columns `j` and `j + 1`. -/
theorem sum_col_hX (j : ℕ) (hj : j + 1 < C) :
    ∑ a : Fin (rectSched R C).nX, (if (coordC a).2.val = j + 1 then (1 : F2) else 0) •
      (rectSched R C).hX a = xcol R C j + xcol R C (j + 1) := by
  funext q
  rw [Finset.sum_apply, rsum_nX, Finset.sum_comm]
  simp only [coordC_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (⟨j + 1, by omega⟩ : Fin (C + 1))
    (fun c _ hc => Finset.sum_eq_zero fun r _ => by
      rw [ite_eq_right fun h => hc (Fin.ext h), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  obtain ⟨x, y⟩ := q
  simp only [ite_true, one_mul, hX_apply, xcol, Pi.add_apply]
  rw [Finset.sum_congr rfl fun r _ =>
    ((f2_ite_add (P := (r.val + (j + 1)) % 2 = 0 ∧ (y.val = j ∨ y.val = j + 1) ∧
        r.val = x.val + 1)
      (Q := (r.val + (j + 1)) % 2 = 0 ∧ (y.val = j ∨ y.val = j + 1) ∧ r.val = x.val)
      (by omega)).trans (if_congr (by omega) rfl rfl)).symm, Finset.sum_add_distrib,
    Finset.sum_eq_single (⟨x.val + 1, by omega⟩ : Fin (R + 1))
      (fun r _ hr => ite_eq_right fun h => hr (Fin.ext h.2.2))
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (⟨x.val, by omega⟩ : Fin (R + 1))
      (fun r _ hr => ite_eq_right fun h => hr (Fin.ext h.2.2))
      (fun h => absurd (Finset.mem_univ _) h)]
  have e1 : ((⟨x.val + 1, by omega⟩ : Fin (R + 1)) : ℕ) = x.val + 1 := rfl
  have e2 : ((⟨x.val, by omega⟩ : Fin (R + 1)) : ℕ) = x.val := rfl
  split_ifs <;> first | rfl | omega

/-- The coefficients of the column `j` in terms of column `0` and the `X`-plaquettes: the
plaquette columns `1, …, j`. -/
def lamC (R C j : ℕ) (a : Fin (rectSched R C).nX) : F2 :=
  if 0 < (coordC a).2.val ∧ (coordC a).2.val ≤ j then 1 else 0

/-- **Every column is a representative of the logical `X`.** -/
theorem xcol_eq (j : ℕ) (hj : j < C) :
    xcol R C j = xcol R C 0 + ∑ a, lamC R C j a • (rectSched R C).hX a := by
  induction j with
  | zero =>
    have h0 : ∀ a, lamC R C 0 a = 0 := fun a => ite_eq_right (by omega)
    simp [h0]
  | succ j ih =>
    have hlam : ∀ a, lamC R C (j + 1) a =
        lamC R C j a + if (coordC a).2.val = j + 1 then 1 else 0 := fun a => by
      simp only [lamC]
      rw [f2_ite_add (by omega)]
      exact if_congr (by omega) rfl rfl
    simp only [hlam, add_smul, Finset.sum_add_distrib]
    rw [sum_col_hX j hj, ← add_assoc, ← ih (by omega), ← add_assoc, F2.vec_add_self, zero_add]

theorem hookFlip_swap_eq (r : Fin (R + 1)) (c : Fin (C + 1)) (k : Fin 4) (z : RQ R C → F2)
    (u v : F2) :
    hookFlip (rectSched R C).swap z (finProdFinEquiv (r, c)) k u v =
      u * (∑ k' : Fin 4, if k < k' then zAt z (rotZ R C r c k') else 0) +
        v * zAt z (rotZ R C r c k) := by
  change u * (∑ k' : Fin 4, if k < k' then zAt z ((rectSched R C).sZ (finProdFinEquiv (r, c)) k')
      else 0) + v * zAt z ((rectSched R C).sZ (finProdFinEquiv (r, c)) k) = _
  rw [rectSched_sZ]

/-- **The hook of the column-by-column order flips only one column.** -/
theorem hook_col (r : Fin (R + 1)) (c : Fin (C + 1)) (k : Fin 4) (u v : F2) (j : ℕ)
    (h : hookFlip (rectSched R C).swap (xcol R C j) (finProdFinEquiv (r, c)) k u v ≠ 0) :
    j = if k.val < 2 then c.val - 1 else c.val := by
  rw [hookFlip_swap_eq] at h
  by_contra hne
  apply h
  fin_cases k <;>
    simp only [Order.lt_two_iff, zero_le, ↓reduceIte, Fin.zero_eta, Fin.isValue, rotZ, zAt_ite_none,
      zAt_qAt, xcol, Fin.sum_univ_four, lt_self_iff_false, zero_lt_one, Fin.coe_ofNat_eq_mod,
      Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero, dite_eq_ite, zero_add, Fin.reduceLT,
      Nat.reduceMod, Nat.not_ofNat_le_one, Nat.mod_self, Nat.zero_mod, mul_ite, mul_dite, mul_one,
      mul_zero, Fin.mk_one, not_lt_zero, add_zero, Fin.reduceFinMk, Fin.lt_one_iff, Nat.reduceAdd,
      Fin.reduceEq] at hne ⊢ <;>
    split_ifs <;> first | omega | simp only [mul_zero, add_zero, zero_add, F2.add_self]

/-- The column of the hook of slot `k` of a `Z`-check. -/
theorem exists_hook_col (b : Fin (rectSched R C).swap.nX) (k : Fin (rectSched R C).swap.W) :
    ∃ ρ : ℕ, ∀ u v j, hookFlip (rectSched R C).swap (xcol R C j) b k u v ≠ 0 → j = ρ := by
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective b
  exact ⟨_, fun u v j h => hook_col r c k u v j h⟩

end RotRect

namespace CircuitSurgery

open RotRect

variable {d : ℕ}

/-- The `X`-checks of the merged patch touching the seam column `d`: they start random. -/
def mergeBX (d : ℕ) : Finset (Fin (rectSched d (2 * d + 1)).nX) :=
  univ.filter fun a => (coordC a).2.val = d ∨ (coordC a).2.val = d + 1

/-- The `Z`-stabilizer space of the input of `surgeryX_seam_minWeight_tv_le`: the vectors on the
seam column. Its Hadamard-dual input state has the seam in `|0⟩` and all other data in `|+⟩`. -/
def seamCodeX (d : ℕ) : LinearCode F2 (RQ d (2 * d + 1)) where
  carrier := {x | ∀ q : RQ d (2 * d + 1), q.2.val ≠ d → x q = 0}
  add_mem' := by
    intro x y hx hy q hq
    simp [hx q hq, hy q hq]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro c x hx q hq
    simp [hx q hq]

/-- The logical `X ⊗ X` of the two patches, measured by the merge. -/
def zXX (d : ℕ) : RQ d (2 * d + 1) → F2 :=
  xcol d (2 * d + 1) (d - 1) + xcol d (2 * d + 1) (d + 1)

/-- The `i`-th representative of `X ⊗ X`. -/
def xS (d : ℕ) (i : Fin d) : RQ d (2 * d + 1) → F2 :=
  xcol d (2 * d + 1) i.val + xcol d (2 * d + 1) (2 * d - i.val)

/-- The coefficients of `xS i` in terms of `zXX` and the `X`-checks. -/
def lamX (d : ℕ) (i : Fin d) (a : Fin (rectSched d (2 * d + 1)).nX) : F2 :=
  lamC d (2 * d + 1) i.val a + lamC d (2 * d + 1) (d - 1) a +
    lamC d (2 * d + 1) (2 * d - i.val) a + lamC d (2 * d + 1) (d + 1) a

theorem mem_dual_seamCodeX {v : RQ d (2 * d + 1) → F2}
    (hv : ∀ q : RQ d (2 * d + 1), q.2.val = d → v q = 0) : v ∈ (seamCodeX d).dual := by
  refine LinearCode.mem_dual.2 fun x hx => ?_
  rw [dotProduct]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases h : q.2.val = d
  · rw [hv q h, mul_zero]
  · rw [hx q h, zero_mul]

/-- The `X`-checks off the seam vanish on the seam. -/
theorem hX_seam {a : Fin (rectSched d (2 * d + 1)).nX} (ha : a ∉ mergeBX d)
    (q : RQ d (2 * d + 1)) (hq : q.2.val = d) : (rectSched d (2 * d + 1)).hX a q = 0 := by
  simp only [mergeBX, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  obtain ⟨x, y⟩ := q
  have hy : y.val = d := hq
  have ha' : a = finProdFinEquiv (coordC a) := (finProdFinEquiv.apply_symm_apply a).symm
  rw [ha', hX_apply]
  exact ite_eq_right (fun h => by omega)

theorem zXX_seam (hd : 1 ≤ d) (q : RQ d (2 * d + 1)) (hq : q.2.val = d) : zXX d q = 0 := by
  simp only [zXX, xcol, Pi.add_apply]
  rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega), add_zero]

theorem hZ_dotProduct_zXX (b : Fin (rectSched d (2 * d + 1)).nZ) :
    (rectSched d (2 * d + 1)).hZ b ⬝ᵥ zXX d = 0 := by
  rw [zXX, dotProduct_add, hZ_dotProduct_xcol, hZ_dotProduct_xcol, add_zero]

theorem xcol_add_xcol {R C : ℕ} (i k : ℕ) (hi : i < C) (hk : k < C) :
    xcol R C i + xcol R C k = ∑ a, (lamC R C i a + lamC R C k a) • (rectSched R C).hX a := by
  rw [xcol_eq i hi, xcol_eq k hk, add_add_add_comm, F2.vec_add_self, zero_add, ← sum_add_distrib]
  simp only [add_smul]

/-- **The representatives of `X ⊗ X`.** -/
theorem xS_eq (hd : 1 ≤ d) (i : Fin d) :
    xS d i = zXX d + ∑ a, lamX d i a • (rectSched d (2 * d + 1)).hX a := by
  have := i.isLt
  have key : ∀ a b c e : F2, a + c = b + e + (a + b + c + e) := by decide
  rw [xS, zXX, xcol_add_xcol _ _ (by omega) (by omega), xcol_add_xcol _ _ (by omega) (by omega),
    ← sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← add_smul, lamX, key]

theorem lamX_mergeBX (i : Fin d) {a : Fin (rectSched d (2 * d + 1)).nX} (ha : a ∈ mergeBX d) :
    lamX d i a = 0 := by
  simp only [mergeBX, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  have := i.isLt
  simp only [lamX, lamC]
  split_ifs <;> first | omega | rfl

theorem xS_disj (q : RQ d (2 * d + 1)) (i j : Fin d) (hi : xS d i q ≠ 0) (hj : xS d j q ≠ 0) :
    i = j := by
  have := i.isLt
  have := j.isLt
  simp only [xS, xcol, Pi.add_apply] at hi hj
  apply Fin.ext
  split_ifs at hi hj <;> first | omega | exact absurd rfl hi | exact absurd rfl hj

theorem xS_hook (b : Fin (rectSched d (2 * d + 1)).swap.nX)
    (k : Fin (rectSched d (2 * d + 1)).swap.W) (u v : F2) (i j : Fin d)
    (hi : hookFlip (rectSched d (2 * d + 1)).swap (xS d i) b k u v ≠ 0)
    (hj : hookFlip (rectSched d (2 * d + 1)).swap (xS d j) b k u v ≠ 0) : i = j := by
  obtain ⟨ρ, hρ⟩ := exists_hook_col b k
  have key : ∀ m : Fin d, hookFlip (rectSched d (2 * d + 1)).swap (xS d m) b k u v ≠ 0 →
      m.val = ρ ∨ 2 * d - m.val = ρ := by
    intro m hm
    rw [xS, hookFlip_add] at hm
    by_cases h1 : hookFlip (rectSched d (2 * d + 1)).swap (xcol d (2 * d + 1) m.val) b k u v = 0
    · rw [h1, zero_add] at hm
      exact Or.inr (hρ u v _ hm)
    · exact Or.inl (hρ u v _ h1)
  have := i.isLt
  have := j.isLt
  have := key i hi
  have := key j hj
  apply Fin.ext
  omega

/-- **The circuit-level threshold bound for the lattice-surgery `X ⊗ X` merge.** Two
distance-`d` rotated surface-code patches side by side are merged across a seam column of `d`
fresh qubits into the `d × (2d + 1)` rotated surface code, which is measured for `T + 1` rounds
(the `CNOT`s of every `Z`-check ordered column by column) and read out in the `X` basis; the
observable is the logical `X ⊗ X` of the patches. From every input state on which the old
`X`-checks and `X ⊗ X` are deterministic (the Hadamard dual `stateHCode A` of a state on which
the corresponding `Z`-type operators are), under local stochastic circuit noise of strength
`p < (2 e Δ)⁻²`, every cluster-halving decoder outputs the ideal outcome up to the cluster bound
with exponent `d`. -/
theorem surgeryX_decoded_tv_le (d T : ℕ) (hd : 1 ≤ d) (A : LinearCode F2 (RQ d (2 * d + 1)))
    (hXA : ∀ a ∉ mergeBX d, (rectSched d (2 * d + 1)).hX a ∈ A.dual) (hzLA : zXX d ∈ A.dual)
    {dec : Decoder (dem (circH (rectSched d (2 * d + 1)).swap T)
      (detectorsRH (rectSched d (2 * d + 1)).swap T (zXX d) (mergeBX d))
      (faultModelH (rectSched d (2 * d + 1)).swap T))}
    (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin (rectSched d (2 * d + 1)).swap.nZ → F2) (o₀ : Unit → F2),
      ∀ {ψ : (Qb (RQ d (2 * d + 1)) (rectSched d (2 * d + 1)).swap T → F2) → ℂ},
        ψ ∈ (stateHCode (S := (rectSched d (2 * d + 1)).swap) (T := T) A).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ d (2 * d + 1)) (rectSched d (2 * d + 1)).swap.nX
            (rectSched d (2 * d + 1)).swap.nZ 4 T) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circH (rectSched d (2 * d + 1)).swap T)
              (detectorsRH (rectSched d (2 * d + 1)).swap T (zXX d) (mergeBX d))
              (faultModelH (rectSched d (2 * d + 1)).swap T) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) w) (liftIdeal (PostSelect.dirac o₀)) ≤
            (Fintype.card (Mech (RQ d (2 * d + 1)) (rectSched d (2 * d + 1)).swap.nX
                (rectSched d (2 * d + 1)).swap.nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  memoryRH_decoded_tv_le_hook (S := (rectSched d (2 * d + 1)).swap) A (zXX d) (mergeBX d)
    (fun a b => (dotProduct_comm _ _).trans (horth b a)) hXA hZ_dotProduct_zXX hzLA card_sZ_le
    card_sX_le hd (xS d) (lamX d) (xS_eq hd) (fun i _ ha => lamX_mergeBX i ha) xS_disj xS_hook
    hdec

/-- The seam input of the `X ⊗ X` merge: the patches in `|+…+⟩`, the seam in `|0⟩`. -/
noncomputable abbrev seamStateX (d T : ℕ) :
    (Qb (RQ d (2 * d + 1)) (rectSched d (2 * d + 1)).swap T → F2) → ℂ :=
  cssZeroState (inputHCSS (S := (rectSched d (2 * d + 1)).swap) (T := T) (seamCodeX d))

/-- **The `X ⊗ X` merge from the seam input with minimum-weight decoding.** -/
theorem surgeryX_seam_minWeight_tv_le (d T : ℕ) (hd : 1 ≤ d) :
    ∃ (d₀ : Fin (T + 2) × Fin (rectSched d (2 * d + 1)).swap.nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (RQ d (2 * d + 1)) (rectSched d (2 * d + 1)).swap.nX
          (rectSched d (2 * d + 1)).swap.nZ 4 T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        statDist (mixedDecodedOutLaw (circH (rectSched d (2 * d + 1)).swap T)
            (detectorsRH (rectSched d (2 * d + 1)).swap T (zXX d) (mergeBX d))
            (faultModelH (rectSched d (2 * d + 1)).swap T)
            (dem (circH (rectSched d (2 * d + 1)).swap T)
              (detectorsRH (rectSched d (2 * d + 1)).swap T (zXX d) (mergeBX d))
              (faultModelH (rectSched d (2 * d + 1)).swap T)).minWeightDecoder d₀
            (Matrix.vecMulVec (seamStateX d T) (star (seamStateX d T))) w)
            (liftIdeal (PostSelect.dirac o₀)) ≤
          (Fintype.card (Mech (RQ d (2 * d + 1)) (rectSched d (2 * d + 1)).swap.nX
              (rectSched d (2 * d + 1)).swap.nZ 4 T) : ℝ) /
              (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
            (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
            (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  obtain ⟨d₀, o₀, h⟩ := surgeryX_decoded_tv_le d T hd (seamCodeX d)
    (fun a ha => mem_dual_seamCodeX (hX_seam ha)) (mem_dual_seamCodeX (zXX_seam hd))
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving
  exact ⟨d₀, o₀, fun hw hp hpt =>
    h (cssZeroState_mem_zeroCodeSpace _) (cssZeroState_norm _) hw hp hpt⟩

/-- The number of fault mechanisms of `d + 1` rounds of the `X ⊗ X` merge is cubic in `d`. -/
theorem card_mech_surgeryX_le (d : ℕ) :
    (Fintype.card (Mech (RQ d (2 * d + 1)) (rectSched d (2 * d + 1)).swap.nX
      (rectSched d (2 * d + 1)).swap.nZ 4 d) : ℝ) ≤ 280 * ((d : ℝ) + 1) ^ 3 := by
  have h : Fintype.card (Mech (RQ d (2 * d + 1)) (rectSched d (2 * d + 1)).swap.nX
      (rectSched d (2 * d + 1)).swap.nZ 4 d) =
      (d + 1) * (3 * (d * (2 * d + 1)) + 16 * 4 * ((d + 1) * (2 * d + 1 + 1)) +
        16 * 4 * ((d + 1) * (2 * d + 1 + 1)) + 3 * ((d + 1) * (2 * d + 1 + 1)) +
        4 * ((d + 1) * (2 * d + 1 + 1))) + d * (2 * d + 1) := by
    refine (card_mech (S := (rectSched d (2 * d + 1)).swap) (T := d)).trans ?_
    simp only [Sched.swap, rectSched, Fintype.card_prod, Fintype.card_fin]
  have hn : Fintype.card (Mech (RQ d (2 * d + 1)) (rectSched d (2 * d + 1)).swap.nX
      (rectSched d (2 * d + 1)).swap.nZ 4 d) ≤ 280 * (d + 1) ^ 3 := by
    rw [h]
    have h1 : d * (2 * d + 1) ≤ 2 * ((d + 1) * (d + 1)) := by nlinarith
    have h2 : d * (2 * d + 1) ≤ 2 * ((d + 1) * (d + 1) * (d + 1)) := by nlinarith
    nlinarith
  exact_mod_cast hn

/-- **The threshold theorem for the lattice-surgery `X ⊗ X` merge.** -/
theorem surgeryX_threshold {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ (d₀ : Fin (d + 2) × Fin (rectSched d (2 * d + 1)).swap.nZ → F2) (o₀ : Unit → F2),
        ∀ {w : Finset (Mech (RQ d (2 * d + 1)) (rectSched d (2 * d + 1)).swap.nX
            (rectSched d (2 * d + 1)).swap.nZ 4 d) → ℝ},
          IsLocalStochastic w (fun _ => p) →
          statDist (mixedDecodedOutLaw (circH (rectSched d (2 * d + 1)).swap d)
              (detectorsRH (rectSched d (2 * d + 1)).swap d (zXX d) (mergeBX d))
              (faultModelH (rectSched d (2 * d + 1)).swap d)
              (dem (circH (rectSched d (2 * d + 1)).swap d)
                (detectorsRH (rectSched d (2 * d + 1)).swap d (zXX d) (mergeBX d))
                (faultModelH (rectSched d (2 * d + 1)).swap d)).minWeightDecoder d₀
              (Matrix.vecMulVec (seamStateX d d) (star (seamStateX d d))) w)
              (liftIdeal (PostSelect.dirac o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := RotatedMemory.eventually_cubic_bound_le' (K := 280) (by norm_num) hp0 hp hε
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨hd1, hN⟩ := hD d hd
  obtain ⟨d₀, o₀, h⟩ := surgeryX_seam_minWeight_tv_le d d hd1
  exact ⟨d₀, o₀, fun hw => (h hw hp0 hp).trans (hN _ (card_mech_surgeryX_le d))⟩

end CircuitSurgery

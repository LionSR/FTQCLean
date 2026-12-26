/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ColorCode
import FTQCLean.Codes.Quantum.DistillationHilbert
import FTQCLean.FT.LatticeSurgeryMulti

/-!
# Growing a color code by Bell pairs

Gidney, Shutty and Jones, *Magic state cultivation*, arXiv:2409.17595v1, §"Cultivation stage"
(`main.tex` lines 454–457 and Fig. `color-code-growth`): "To grow a color code, we prepare the
data qubits covered by the new larger color code, but not the old smaller color code, into Bell
pairs. The Bell pairs are chosen so that they determine the stabilizers whose colors match the
boundary that is being moved. The missing red stabilizers are initialized by the next
measurement cycle."

The generic part: an old register `α` placed in a larger register `β` by an injection `e`, and
an involution `p` of `β` whose fixed points are exactly the old qubits, pairing the new ones.
`grownState e p ψ` is `ψ` on the old qubits tensored with the Bell state `|00⟩ + |11⟩` on each
pair `{b, p b}` (unnormalized). A Pauli `X(v)` or `Z(v)` with `v` constant on every pair acts on
the grown state as `X(v ∘ e)` or `Z(v ∘ e)` acts on `ψ` (`ofX_mulVec_grownState`,
`ofZ_mulVec_grownState`), and the grown state determines `ψ` (`grownState_injective`).

The instance: the `[[7, 1, 3]]` code `tri7` grown into the `[[19, 1, 5]]` `6.6.6` code `tri19`
(`ColorCode2D.e7to19`, `ColorCode2D.pair19`, found by exhaustive search over placements and
pairings). The grown state of every code state of `tri7` is fixed by the `X`- and `Z`-type
operators of the six faces of `tri19` of colors `0` and `1`
(`ColorCode2D.tri19_face_mulVec_grownState`), and the logical operators `X^{⊗19}`, `Z^{⊗19}` of
`tri19` act on it as `X^{⊗7}`, `Z^{⊗7}` act on the code state. The three faces of color `2` are
the "missing" stabilizers of the source (its colors are a relabelling of ours). Two of them,
`redFace 0` and `redFace 1`, cut Bell pairs, so their checks `X(F)`, `Z(F)` give random outcomes;
the third, `redFace 2`, lies on the old qubits and is determined (`growthBranch_eq_zero`).
`growthBranch a b ψ` is the state after the outcomes `b` of the `Z`-checks and `a` of the
`X`-checks of these faces. The Pauli frame `X(growthCorr b) Z(growthCorr a)`, supported on the Bell
pairs `{3, 9}` and `{7, 8}`, takes every branch to the branch `grownEncode ψ` of the trivial
outcomes (`growthCorr_mulVec_growthBranch`), and `grownEncode ψ` is the `tri19` encoding of the
logical state of `ψ`: it is a code state of `tri19` (`grownEncode_mem_codeSpace`), `X^{⊗19}` and
`Z^{⊗19}` act on it as `X^{⊗7}` and `Z^{⊗7}` act on `ψ`, and it determines `ψ`
(`grownEncode_injOn`, through the decomposition `grownState_eq_sum` of the grown state into its
corrected branches).

## Main statements

* `ColorCodeGrowth.ofX_mulVec_grownState`, `ColorCodeGrowth.ofZ_mulVec_grownState`.
* `ColorCodeGrowth.grownState_injective`.
* `ColorCode2D.tri19_face_mulVec_grownState`, `ColorCode2D.tri19_logicalX_mulVec_grownState`,
  `ColorCode2D.tri19_logicalZ_mulVec_grownState`.
* `ColorCode2D.growthCorr_mulVec_growthBranch`, `ColorCode2D.growthBranch_eq_zero`: the
  measurement of the faces of color `2` and its Pauli correction.
* `ColorCode2D.grownEncode_mem_codeSpace`, `ColorCode2D.tri19_logicalX_mulVec_grownEncode`,
  `ColorCode2D.tri19_logicalZ_mulVec_grownEncode`, `ColorCode2D.grownEncode_injOn`: the corrected
  state is the `tri19` encoding of the `tri7` logical state.
-/

open Matrix

namespace ColorCodeGrowth

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The grown state (Gidney–Shutty–Jones, arXiv:2409.17595v1, Fig. `color-code-growth`): `ψ` on
the old qubits `e a`, and the unnormalized Bell state `|00⟩ + |11⟩` on every pair `{b, p b}`
of new qubits. -/
def grownState (e : α → β) (p : β → β) (ψ : (α → F2) → ℂ) : (β → F2) → ℂ :=
  fun t => if ∀ b, t (p b) = t b then ψ (t ∘ e) else 0

/-- An `X`-type Pauli constant on the pairs acts on the grown state through the old qubits
(Gidney–Shutty–Jones, arXiv:2409.17595v1, Fig. `color-code-growth`: `XX` fixes a Bell pair). -/
theorem ofX_mulVec_grownState (e : α → β) (p : β → β) (ψ : (α → F2) → ℂ) {v : β → F2}
    (hv : ∀ b, v (p b) = v b) :
    Pauli.toMatrix (Pauli.ofX v) *ᵥ grownState e p ψ =
      grownState e p (Pauli.toMatrix (Pauli.ofX (v ∘ e)) *ᵥ ψ) := by
  funext t
  rw [Pauli.toMatrix_ofX_mulVec_apply, grownState, grownState]
  have hc : (∀ b, (t + v) (p b) = (t + v) b) ↔ ∀ b, t (p b) = t b := by
    refine forall_congr' fun b => ?_
    simp only [Pi.add_apply, hv b]
    exact add_left_inj _
  by_cases h : ∀ b, t (p b) = t b
  · rw [ite_eq_left (hc.2 h), ite_eq_left h, Pauli.toMatrix_ofX_mulVec_apply]
    rfl
  · rw [ite_eq_right (fun h' => h (hc.1 h')), ite_eq_right h]

/-- A `Z`-type Pauli constant on the pairs acts on the grown state through the old qubits
(Gidney–Shutty–Jones, arXiv:2409.17595v1, Fig. `color-code-growth`: `ZZ` fixes a Bell pair):
on the support of the grown state the pairs contribute an even number to the parity. -/
theorem ofZ_mulVec_grownState {e : α → β} (he : Function.Injective e) {p : β → β}
    (hp : Function.Involutive p) (hfix : ∀ b, p b = b ↔ ∃ a, e a = b) (ψ : (α → F2) → ℂ)
    {v : β → F2} (hv : ∀ b, v (p b) = v b) :
    Pauli.toMatrix (Pauli.ofZ v) *ᵥ grownState e p ψ =
      grownState e p (Pauli.toMatrix (Pauli.ofZ (v ∘ e)) *ᵥ ψ) := by
  classical
  funext t
  rw [Pauli.toMatrix_ofZ_mulVec_apply, grownState, grownState]
  by_cases h : ∀ b, t (p b) = t b
  · rw [ite_eq_left h, ite_eq_left h, Pauli.toMatrix_ofZ_mulVec_apply]
    congr 3
    set S : Finset β := Finset.univ.image e
    have hS : ∀ b, b ∈ S ↔ ∃ a, e a = b := fun b => by simp [S]
    have hsplit : v ⬝ᵥ t = (∑ b ∈ S, v b * t b) +
        ∑ b, (if b ∈ S then 0 else v b * t b) := by
      rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
      congr 1
      · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b ∈ S <;> simp [hb]
    have hzero : ∑ b, (if b ∈ S then 0 else v b * t b) = 0 := by
      refine Finset.sum_ninvolution p (fun b => ?_) (fun b hb => ?_) (fun b => Finset.mem_univ _)
        hp
      · by_cases hb : b ∈ S
        · have hpb : p b = b := (hfix b).2 ((hS b).1 hb)
          simp [hb, hpb]
        · have hpb : p b ∉ S := fun hpb' => hb (by
            obtain ⟨a, ha⟩ := (hS _).1 hpb'
            have : p (p b) = p b := (hfix _).2 ⟨a, ha⟩
            rw [hp b] at this
            rw [this, ← ha]
            exact (hS _).2 ⟨a, rfl⟩)
          rw [ite_eq_right hb, ite_eq_right hpb, hv b, h b]
          exact CharTwo.add_self_eq_zero _
      · intro hpb
        apply hb
        have hbS : b ∈ S := (hS b).2 ((hfix b).1 hpb)
        simp [hbS]
    rw [hsplit, hzero, add_zero, dotProduct, Finset.sum_image fun a _ a' _ h => he h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
/-- **The grown state determines the old state** (Gidney–Shutty–Jones, arXiv:2409.17595v1:
growth keeps the logical state): `ψ ↦ grownState e p ψ` is injective when the fixed points of
`p` are the old qubits. -/
theorem grownState_injective {e : α → β} (he : Function.Injective e) {p : β → β}
    (hfix : ∀ b, p b = b ↔ ∃ a, e a = b) (hp : Function.Involutive p) :
    Function.Injective (grownState e p) := by
  classical
  intro ψ ψ' h
  funext s
  let t : β → F2 := fun b => if hb : ∃ a, e a = b then s hb.choose else 0
  have hte : t ∘ e = s := by
    funext a
    have hb : ∃ a', e a' = e a := ⟨a, rfl⟩
    simp only [Function.comp_apply, t, dite_eq_left hb]
    rw [he hb.choose_spec]
  have htp : ∀ b, t (p b) = t b := by
    intro b
    by_cases hb : ∃ a, e a = b
    · rw [(hfix b).2 hb]
    · have hpb : ¬ ∃ a, e a = p b := fun ⟨a, ha⟩ => hb (by
        have h1 : p (p b) = p b := (hfix _).2 ⟨a, ha⟩
        rw [hp b] at h1
        exact ⟨a, ha.trans h1.symm⟩)
      simp only [t, dite_eq_right hb, dite_eq_right hpb]
  have := congrFun h t
  simp only [grownState, ite_eq_left htp, hte] at this
  exact this

/-! ### Measuring `X`- and `Z`-type checks -/

section Measurement

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(-1)^{a+b} = (-1)^a (-1)^b` for bits. -/
theorem neg_one_pow_val_add (a b : F2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 by decide, show (1 : F2).val = 1 from rfl]

/-- `(-1)^a (-1)^a = 1` for a bit `a`. -/
theorem neg_one_pow_val_mul_self (a : F2) : (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ a.val = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The projector of the outcome `(-1)^b` of the measurement of `P` is `(1 + (-1)^b P) / 2`. -/
theorem measProj_mulVec (P : Pauli ι) (b : F2) (φ : (ι → F2) → ℂ) :
    measProj P b *ᵥ φ = (1 / 2 : ℂ) • (φ + (-1 : ℂ) ^ b.val • (toMatrix P *ᵥ φ)) := by
  rw [measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp
  · simp [toMatrix_neg, Matrix.neg_mulVec, show (1 : F2).val = 1 from rfl]

/-- A state fixed by `P` has no component of the outcome `-1` of the measurement of `P`. -/
theorem measProj_one_mulVec_of_fixed {P : Pauli ι} {φ : (ι → F2) → ℂ}
    (h : toMatrix P *ᵥ φ = φ) : measProj P 1 *ᵥ φ = 0 := by
  rw [measProj_mulVec, h, show (1 : F2).val = 1 from rfl, pow_one, neg_one_smul,
    add_neg_cancel, smul_zero]

/-- `X(u)` is an involution. -/
theorem ofX_mulVec_ofX_mulVec (u : ι → F2) (φ : (ι → F2) → ℂ) :
    toMatrix (ofX u) *ᵥ (toMatrix (ofX u) *ᵥ φ) = φ := by
  funext t
  have hu : u + u = 0 := funext fun i => CharTwo.add_self_eq_zero (u i)
  rw [Pauli.toMatrix_ofX_mulVec_apply, Pauli.toMatrix_ofX_mulVec_apply, add_assoc, hu,
    add_zero]

/-- `Z(u)` is an involution. -/
theorem ofZ_mulVec_ofZ_mulVec (u : ι → F2) (φ : (ι → F2) → ℂ) :
    toMatrix (ofZ u) *ᵥ (toMatrix (ofZ u) *ᵥ φ) = φ := by
  funext t
  rw [Pauli.toMatrix_ofZ_mulVec_apply, Pauli.toMatrix_ofZ_mulVec_apply, ← mul_assoc,
    neg_one_pow_val_mul_self, one_mul]

/-- `X(u)` commutes with the measurement of `X(v)`. -/
theorem ofX_mulVec_measProj_ofX (u v : ι → F2) (a : F2) (φ : (ι → F2) → ℂ) :
    toMatrix (ofX u) *ᵥ (measProj (ofX v) a *ᵥ φ) =
      measProj (ofX v) (a + 0) *ᵥ (toMatrix (ofX u) *ᵥ φ) := by
  funext t
  simp only [add_zero, measProj_mulVec, Pi.smul_apply, Pi.add_apply,
    Pauli.toMatrix_ofX_mulVec_apply, smul_eq_mul, add_right_comm t u v]

/-- `Z(u)` commutes with the measurement of `Z(v)`. -/
theorem ofZ_mulVec_measProj_ofZ (u v : ι → F2) (b : F2) (φ : (ι → F2) → ℂ) :
    toMatrix (ofZ u) *ᵥ (measProj (ofZ v) b *ᵥ φ) =
      measProj (ofZ v) (b + 0) *ᵥ (toMatrix (ofZ u) *ᵥ φ) := by
  funext t
  simp only [add_zero, measProj_mulVec, Pi.smul_apply, Pi.add_apply,
    Pauli.toMatrix_ofZ_mulVec_apply, smul_eq_mul]
  ring

/-- Moving `Z(w)` through the measurement of `X(v)` flips its outcome by `w ⬝ v`. -/
theorem ofZ_mulVec_measProj_ofX (w v : ι → F2) (a : F2) (φ : (ι → F2) → ℂ) :
    toMatrix (ofZ w) *ᵥ (measProj (ofX v) a *ᵥ φ) =
      measProj (ofX v) (a + w ⬝ᵥ v) *ᵥ (toMatrix (ofZ w) *ᵥ φ) := by
  funext t
  simp only [measProj_mulVec, Pi.smul_apply, Pi.add_apply, Pauli.toMatrix_ofX_mulVec_apply,
    Pauli.toMatrix_ofZ_mulVec_apply,
    smul_eq_mul, dotProduct_add, neg_one_pow_val_add]
  linear_combination (-(1 / 2 : ℂ) * (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ (w ⬝ᵥ t).val *
    φ (t + v)) * neg_one_pow_val_mul_self (w ⬝ᵥ v)

/-- Moving `X(u)` through the measurement of `Z(v)` flips its outcome by `v ⬝ u`. -/
theorem ofX_mulVec_measProj_ofZ (u v : ι → F2) (b : F2) (φ : (ι → F2) → ℂ) :
    toMatrix (ofX u) *ᵥ (measProj (ofZ v) b *ᵥ φ) =
      measProj (ofZ v) (b + v ⬝ᵥ u) *ᵥ (toMatrix (ofX u) *ᵥ φ) := by
  funext t
  simp only [measProj_mulVec, Pi.smul_apply, Pi.add_apply, Pauli.toMatrix_ofX_mulVec_apply,
    Pauli.toMatrix_ofZ_mulVec_apply,
    smul_eq_mul, dotProduct_add, neg_one_pow_val_add]
  ring

/-- `X(v)` acts as the identity after the outcome `+1` of the measurement of `X(v)`. -/
theorem ofX_mulVec_measProj_ofX_zero (v : ι → F2) (φ : (ι → F2) → ℂ) :
    toMatrix (ofX v) *ᵥ (measProj (ofX v) 0 *ᵥ φ) = measProj (ofX v) 0 *ᵥ φ := by
  rw [measProj_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    ofX_mulVec_ofX_mulVec, show (0 : F2).val = 0 from rfl, pow_zero, one_smul, one_smul,
    add_comm]

/-- `Z(v)` acts as the identity after the outcome `+1` of the measurement of `Z(v)`. -/
theorem ofZ_mulVec_measProj_ofZ_zero (v : ι → F2) (φ : (ι → F2) → ℂ) :
    toMatrix (ofZ v) *ᵥ (measProj (ofZ v) 0 *ᵥ φ) = measProj (ofZ v) 0 *ᵥ φ := by
  rw [measProj_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    ofZ_mulVec_ofZ_mulVec, show (0 : F2).val = 0 from rfl, pow_zero, one_smul, one_smul,
    add_comm]

/-- An operator that moves through the measurement of each `M j`, flipping its outcome by
`c j`, moves through the sequence of measurements, flipping the outcome vector by `c`. -/
theorem mulVec_synProj_of_forall {r : ℕ} (E : Matrix (ι → F2) (ι → F2) ℂ)
    (M : Fin r → Pauli ι) (c : Fin r → F2)
    (h : ∀ j b φ, E *ᵥ (measProj (M j) b *ᵥ φ) = measProj (M j) (b + c j) *ᵥ (E *ᵥ φ))
    (s : Fin r → F2) (φ : (ι → F2) → ℂ) :
    E *ᵥ (AncillaMeas.synProj M s *ᵥ φ) = AncillaMeas.synProj M (s + c) *ᵥ (E *ᵥ φ) := by
  induction r with
  | zero => simp [AncillaMeas.synProj]
  | succ r ih =>
    have hs : ∀ s' : Fin (r + 1) → F2, AncillaMeas.synProj M s' =
        measProj (M 0) (s' 0) * AncillaMeas.synProj (fun j => M j.succ) (fun j => s' j.succ) :=
      fun s' => by simp [AncillaMeas.synProj, List.ofFn_succ]
    rw [hs, hs, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h,
      ih (fun j => M j.succ) (fun j => c j.succ) (fun j b φ => h j.succ b φ)]
    rfl

/-- The sequence of three measurements: `M 2` first, then `M 1`, then `M 0`. -/
theorem synProj_three_mulVec (M : Fin 3 → Pauli ι) (s : Fin 3 → F2) (φ : (ι → F2) → ℂ) :
    AncillaMeas.synProj M s *ᵥ φ =
      measProj (M 0) (s 0) *ᵥ (measProj (M 1) (s 1) *ᵥ (measProj (M 2) (s 2) *ᵥ φ)) := by
  simp [AncillaMeas.synProj, List.ofFn_succ, Matrix.mulVec_mulVec]

/-- The branch projectors of all outcome vectors sum to the identity. -/
theorem sum_synProj {r : ℕ} (M : Fin r → Pauli ι) : ∑ s, AncillaMeas.synProj M s = 1 := by
  rw [← Finset.sum_fiberwise Finset.univ (fun s : Fin r → F2 => ∑ j, s j),
    show (Finset.univ : Finset F2) = {0, 1} from rfl, Finset.sum_pair (by decide)]
  simp only [LatticeSurgery.sum_synProj_eq_measProj]
  exact AncillaMeas.measProj_zero_add_measProj_one _

end Measurement

end ColorCodeGrowth

namespace ColorCode2D

open ColorCodeGrowth

/-- The placement of the `[[7, 1, 3]]` code `tri7` in the corner of the `[[19, 1, 5]]` code
`tri19` (Gidney–Shutty–Jones, arXiv:2409.17595v1, Fig. `color-code-growth`): the faces
`{0,1,2,3}`, `{0,1,4,5}`, `{0,2,4,6}` of `tri7` go to `{1,4,5,6}`, `{1,4,12,13}`, `{4,5,13,16}`. -/
def e7to19 : Fin 7 → Fin 19 := ![4, 1, 5, 6, 13, 12, 16]

/-- The Bell pairs `{0,2}`, `{3,9}`, `{7,8}`, `{10,15}`, `{11,18}`, `{14,17}` of the twelve new
qubits of `tri19`, as an involution fixing the old qubits (Gidney–Shutty–Jones,
arXiv:2409.17595v1, Fig. `color-code-growth`, the wedges). -/
def pair19 : Fin 19 → Fin 19 := ![2, 1, 0, 9, 4, 5, 6, 8, 7, 3, 15, 18, 12, 13, 17, 10, 16, 14, 11]

theorem e7to19_injective : Function.Injective e7to19 := by decide

theorem pair19_involutive : Function.Involutive pair19 := by
  intro b
  revert b
  decide

theorem pair19_eq_self_iff : ∀ b, pair19 b = b ↔ ∃ a, e7to19 a = b := by decide

/-- Every face of `tri19` of color `0` or `1` is constant on the Bell pairs. -/
theorem tri19_row_pair19 : ∀ i : Fin 9, tri19.color i ≠ 2 → ∀ b : Fin 19,
    tri19.checkMatrix.row i (pair19 b) = tri19.checkMatrix.row i b := by
  decide

/-- The faces of `tri19` of colors `0` and `1` restrict on the old qubits to a face of `tri7`
or to nothing. -/
theorem tri19_row_comp_e7to19 : ∀ i : Fin 9, tri19.color i ≠ 2 →
    tri19.checkMatrix.row i ∘ e7to19 = 0 ∨
      ∃ j, tri19.checkMatrix.row i ∘ e7to19 = tri7.checkMatrix.row j := by
  decide

/-- The restriction of a face of color `0` or `1` lies in the stabilizer code of `tri7`. -/
theorem tri19_row_comp_mem (i : Fin 9) (hi : tri19.color i ≠ 2) :
    tri19.checkMatrix.row i ∘ e7to19 ∈ LinearCode.ofGenerator tri7.checkMatrix := by
  rcases tri19_row_comp_e7to19 i hi with h | ⟨j, h⟩
  · rw [h]; exact Submodule.zero_mem _
  · rw [h]; exact LinearCode.row_mem_ofGenerator _ j

/-- **The grown state is fixed by the faces of the two matched colors** (Gidney–Shutty–Jones,
arXiv:2409.17595v1, Fig. `color-code-growth`: "the Bell pairs must be positioned to imply the
values of the blue and green stabilizers"): for every code state `ψ` of `tri7`, the grown
state on `tri19` is fixed by `X(F)` and `Z(F)` for every face `F` of `tri19` of color `0` or
`1`. The faces of color `2` are left to the next measurement cycle. -/
theorem tri19_face_mulVec_grownState {ψ : (Fin 7 → F2) → ℂ}
    (hψ : ψ ∈ tri7.toStabCode.codeSpace) (i : Fin 9) (hi : tri19.color i ≠ 2) :
    Pauli.toMatrix (Pauli.ofX (tri19.checkMatrix.row i)) *ᵥ grownState e7to19 pair19 ψ =
        grownState e7to19 pair19 ψ ∧
      Pauli.toMatrix (Pauli.ofZ (tri19.checkMatrix.row i)) *ᵥ grownState e7to19 pair19 ψ =
        grownState e7to19 pair19 ψ := by
  have hmem := tri19_row_comp_mem i hi
  constructor
  · rw [ofX_mulVec_grownState _ _ _ (tri19_row_pair19 i hi),
      (StabCode.mem_codeSpace.1 hψ) _ (CSSCode.ofX_mem_toStabCode_iff.2 hmem)]
  · rw [ofZ_mulVec_grownState e7to19_injective pair19_involutive pair19_eq_self_iff _
      (tri19_row_pair19 i hi),
      (StabCode.mem_codeSpace.1 hψ) _ (CSSCode.ofZ_mem_toStabCode_iff.2 hmem)]

/-- **Growth carries the logical `X`** (Gidney–Shutty–Jones, arXiv:2409.17595v1, §"Cultivation
stage"): the logical `X^{⊗19}` of `tri19` acts on the grown state as `X^{⊗7}` of `tri7` acts on
the old state. -/
theorem tri19_logicalX_mulVec_grownState (ψ : (Fin 7 → F2) → ℂ) :
    Pauli.toMatrix (Pauli.ofX (1 : Fin 19 → F2)) *ᵥ grownState e7to19 pair19 ψ =
      grownState e7to19 pair19 (Pauli.toMatrix (Pauli.ofX (1 : Fin 7 → F2)) *ᵥ ψ) :=
  ofX_mulVec_grownState _ _ _ fun _ => rfl

/-- **Growth carries the logical `Z`** (Gidney–Shutty–Jones, arXiv:2409.17595v1, §"Cultivation
stage"): the logical `Z^{⊗19}` of `tri19` acts on the grown state as `Z^{⊗7}` of `tri7` acts on
the old state. -/
theorem tri19_logicalZ_mulVec_grownState (ψ : (Fin 7 → F2) → ℂ) :
    Pauli.toMatrix (Pauli.ofZ (1 : Fin 19 → F2)) *ᵥ grownState e7to19 pair19 ψ =
      grownState e7to19 pair19 (Pauli.toMatrix (Pauli.ofZ (1 : Fin 7 → F2)) *ᵥ ψ) :=
  ofZ_mulVec_grownState e7to19_injective pair19_involutive pair19_eq_self_iff _ fun _ => rfl

/-! ### The faces of color `2`: measurement and Pauli correction -/

open Pauli

/-- The three faces of `tri19` of color `2`, the faces the Bell pairs do not fix (the red
stabilizers of Gidney–Shutty–Jones, arXiv:2409.17595v1, §"Cultivation stage", up to relabelling
of colors). -/
def redFace : Fin 3 → Fin 9 := ![2, 4, 6]

/-- The faces of color `2` are exactly `redFace 0`, `redFace 1`, `redFace 2`. -/
theorem tri19_color_eq_two_iff (i : Fin 9) : tri19.color i = 2 ↔ ∃ k, redFace k = i := by
  revert i; decide

/-- The `X`-type checks `X(F)` of the faces of color `2`. -/
def redX : Fin 3 → Pauli (Fin 19) := fun k => ofX (tri19.checkMatrix.row (redFace k))

/-- The `Z`-type checks `Z(F)` of the faces of color `2`. -/
def redZ : Fin 3 → Pauli (Fin 19) := fun k => ofZ (tri19.checkMatrix.row (redFace k))

/-- The measurement of the faces of color `2` on the grown state (Gidney–Shutty–Jones,
arXiv:2409.17595v1, `main.tex` lines 454–457: "The missing red stabilizers are initialized by the
next measurement cycle"): the unnormalized state after the outcomes `(-1)^{b k}` of `Z(F_k)` and
then `(-1)^{a k}` of `X(F_k)`. -/
noncomputable def growthBranch (a b : Fin 3 → F2) (ψ : (Fin 7 → F2) → ℂ) :
    (Fin 19 → F2) → ℂ :=
  AncillaMeas.synProj redX a *ᵥ
    (AncillaMeas.synProj redZ b *ᵥ grownState e7to19 pair19 ψ)

/-- The grown state in the branch of the trivial outcomes: the `tri19` encoding of the
`tri7` state `ψ` (`grownEncode_mem_codeSpace`, `tri19_logicalX_mulVec_grownEncode`,
`tri19_logicalZ_mulVec_grownEncode`, `grownEncode_injOn`). -/
noncomputable def grownEncode (ψ : (Fin 7 → F2) → ℂ) : (Fin 19 → F2) → ℂ :=
  growthBranch 0 0 ψ

/-- The Pauli frame of the outcomes: `a 0` on the Bell pair `{3, 9}` and `a 1` on the Bell
pair `{7, 8}`. The pair `{3, 9}` meets `redFace 0` in one qubit and `redFace 1` in none, the
pair `{7, 8}` the other way round, and `redFace 2` lies on the old qubits. -/
def growthCorr (a : Fin 3 → F2) : Fin 19 → F2 :=
  fun q => if q = 3 ∨ q = 9 then a 0 else if q = 7 ∨ q = 8 then a 1 else 0

/-- The frame anticommutes with the check of `redFace k` exactly when `a k = 1`, `k ≠ 2`. -/
theorem growthCorr_dotProduct_red : ∀ (a : Fin 3 → F2) (k : Fin 3),
    growthCorr a ⬝ᵥ tri19.checkMatrix.row (redFace k) = if k = 2 then 0 else a k := by
  decide

/-- The frame is constant on the Bell pairs. -/
theorem growthCorr_pair19 : ∀ (a : Fin 3 → F2) (q : Fin 19),
    growthCorr a (pair19 q) = growthCorr a q := by
  decide

/-- The frame vanishes on the old qubits. -/
theorem growthCorr_comp : ∀ a : Fin 3 → F2, growthCorr a ∘ e7to19 = 0 := by
  decide

/-- Every face of `tri19` meets a face of color `2` in an even number of qubits. -/
theorem row_dotProduct_red : ∀ (i : Fin 9) (k : Fin 3),
    tri19.checkMatrix.row i ⬝ᵥ tri19.checkMatrix.row (redFace k) = 0 := by
  decide

/-- The faces of color `2` have even weight. -/
theorem one_dotProduct_red : ∀ k : Fin 3,
    (1 : Fin 19 → F2) ⬝ᵥ tri19.checkMatrix.row (redFace k) = 0 := by
  decide

/-- The face `redFace 2` is constant on the Bell pairs: it lies on the old qubits. -/
theorem red_two_pair19 : ∀ q : Fin 19,
    tri19.checkMatrix.row (redFace 2) (pair19 q) = tri19.checkMatrix.row (redFace 2) q := by
  decide

/-- The face `redFace 2` restricts to the face `{0, 2, 4, 6}` of `tri7`. -/
theorem red_two_comp : tri19.checkMatrix.row (redFace 2) ∘ e7to19 = tri7.checkMatrix.row 2 := by
  decide

/-- `Z(w)` through the measurement of the `X`-checks of color `2`. -/
theorem ofZ_mulVec_synProj_redX (w : Fin 19 → F2) (a : Fin 3 → F2) (φ : (Fin 19 → F2) → ℂ) :
    toMatrix (ofZ w) *ᵥ (AncillaMeas.synProj redX a *ᵥ φ) =
      AncillaMeas.synProj redX (a + fun k => w ⬝ᵥ tri19.checkMatrix.row (redFace k)) *ᵥ
        (toMatrix (ofZ w) *ᵥ φ) :=
  mulVec_synProj_of_forall _ redX _ (fun _ b φ => ofZ_mulVec_measProj_ofX w _ b φ) a φ

/-- `X(u)` through the measurement of the `X`-checks of color `2`. -/
theorem ofX_mulVec_synProj_redX (u : Fin 19 → F2) (a : Fin 3 → F2) (φ : (Fin 19 → F2) → ℂ) :
    toMatrix (ofX u) *ᵥ (AncillaMeas.synProj redX a *ᵥ φ) =
      AncillaMeas.synProj redX a *ᵥ (toMatrix (ofX u) *ᵥ φ) := by
  rw [mulVec_synProj_of_forall _ redX 0 (fun _ b φ => ofX_mulVec_measProj_ofX u _ b φ) a φ,
    add_zero]

/-- `Z(w)` through the measurement of the `Z`-checks of color `2`. -/
theorem ofZ_mulVec_synProj_redZ (w : Fin 19 → F2) (b : Fin 3 → F2) (φ : (Fin 19 → F2) → ℂ) :
    toMatrix (ofZ w) *ᵥ (AncillaMeas.synProj redZ b *ᵥ φ) =
      AncillaMeas.synProj redZ b *ᵥ (toMatrix (ofZ w) *ᵥ φ) := by
  rw [mulVec_synProj_of_forall _ redZ 0 (fun _ b φ => ofZ_mulVec_measProj_ofZ w _ b φ) b φ,
    add_zero]

/-- `X(u)` through the measurement of the `Z`-checks of color `2`. -/
theorem ofX_mulVec_synProj_redZ (u : Fin 19 → F2) (b : Fin 3 → F2) (φ : (Fin 19 → F2) → ℂ) :
    toMatrix (ofX u) *ᵥ (AncillaMeas.synProj redZ b *ᵥ φ) =
      AncillaMeas.synProj redZ (b + fun k => tri19.checkMatrix.row (redFace k) ⬝ᵥ u) *ᵥ
        (toMatrix (ofX u) *ᵥ φ) :=
  mulVec_synProj_of_forall _ redZ _ (fun _ b φ => ofX_mulVec_measProj_ofZ u _ b φ) b φ

/-- The `X` part of the frame fixes the grown state (it is a product of `XX` on Bell pairs). -/
theorem ofX_growthCorr_mulVec_grownState (a : Fin 3 → F2) (ψ : (Fin 7 → F2) → ℂ) :
    toMatrix (ofX (growthCorr a)) *ᵥ grownState e7to19 pair19 ψ = grownState e7to19 pair19 ψ := by
  rw [ofX_mulVec_grownState _ _ _ (growthCorr_pair19 a), growthCorr_comp, GenPauli.ofX_zero,
    map_one, Matrix.one_mulVec]

/-- The `Z` part of the frame fixes the grown state (it is a product of `ZZ` on Bell pairs). -/
theorem ofZ_growthCorr_mulVec_grownState (a : Fin 3 → F2) (ψ : (Fin 7 → F2) → ℂ) :
    toMatrix (ofZ (growthCorr a)) *ᵥ grownState e7to19 pair19 ψ = grownState e7to19 pair19 ψ := by
  rw [ofZ_mulVec_grownState e7to19_injective pair19_involutive pair19_eq_self_iff _
    (growthCorr_pair19 a), growthCorr_comp, GenPauli.ofZ_zero, map_one, Matrix.one_mulVec]

/-- The checks of `redFace 2` fix the grown state of a code state of `tri7`. -/
theorem red_two_mulVec_grownState {ψ : (Fin 7 → F2) → ℂ}
    (hψ : ψ ∈ tri7.toStabCode.codeSpace) :
    toMatrix (redX 2) *ᵥ grownState e7to19 pair19 ψ = grownState e7to19 pair19 ψ ∧
      toMatrix (redZ 2) *ᵥ grownState e7to19 pair19 ψ = grownState e7to19 pair19 ψ := by
  have hmem : tri19.checkMatrix.row (redFace 2) ∘ e7to19 ∈
      LinearCode.ofGenerator tri7.checkMatrix := by
    rw [red_two_comp]; exact LinearCode.row_mem_ofGenerator _ 2
  constructor
  · rw [redX, ofX_mulVec_grownState _ _ _ red_two_pair19,
      (StabCode.mem_codeSpace.1 hψ) _ (CSSCode.ofX_mem_toStabCode_iff.2 hmem)]
  · rw [redZ, ofZ_mulVec_grownState e7to19_injective pair19_involutive pair19_eq_self_iff _
      red_two_pair19, (StabCode.mem_codeSpace.1 hψ) _ (CSSCode.ofZ_mem_toStabCode_iff.2 hmem)]

/-- **The Pauli correction of the growth** (Gidney–Shutty–Jones, arXiv:2409.17595v1,
§"Cultivation stage"):
when the checks of `redFace 2` give `+1`, the frame `X(growthCorr b) Z(growthCorr a)` of the
outcomes takes the branch `(a, b)` to the branch of the trivial outcomes. It holds for every
state `ψ` of the old qubits. -/
theorem growthCorr_mulVec_growthBranch (a b : Fin 3 → F2) (ha : a 2 = 0) (hb : b 2 = 0)
    (ψ : (Fin 7 → F2) → ℂ) :
    toMatrix (ofX (growthCorr b)) *ᵥ (toMatrix (ofZ (growthCorr a)) *ᵥ growthBranch a b ψ) =
      grownEncode ψ := by
  have ha' : (a + fun k => growthCorr a ⬝ᵥ tri19.checkMatrix.row (redFace k)) = 0 := by
    funext k
    rw [Pi.add_apply, growthCorr_dotProduct_red]
    fin_cases k <;> simp [ha, CharTwo.add_self_eq_zero]
  have hb' : (b + fun k => tri19.checkMatrix.row (redFace k) ⬝ᵥ growthCorr b) = 0 := by
    funext k
    rw [Pi.add_apply, dotProduct_comm, growthCorr_dotProduct_red]
    fin_cases k <;> simp [hb, CharTwo.add_self_eq_zero]
  rw [growthBranch, ofZ_mulVec_synProj_redX, ha', ofZ_mulVec_synProj_redZ,
    ofZ_growthCorr_mulVec_grownState, ofX_mulVec_synProj_redX, ofX_mulVec_synProj_redZ, hb',
    ofX_growthCorr_mulVec_grownState]
  rfl

/-- The checks of `redFace 2` are determined by the grown state: the outcome `-1` has
amplitude zero. -/
theorem growthBranch_eq_zero {ψ : (Fin 7 → F2) → ℂ} (hψ : ψ ∈ tri7.toStabCode.codeSpace)
    (a b : Fin 3 → F2) (h : a 2 = 1 ∨ b 2 = 1) : growthBranch a b ψ = 0 := by
  obtain ⟨hX, hZ⟩ := red_two_mulVec_grownState hψ
  rcases h with h | h
  · have hfix : toMatrix (redX 2) *ᵥ (AncillaMeas.synProj redZ b *ᵥ
        grownState e7to19 pair19 ψ) = AncillaMeas.synProj redZ b *ᵥ
          grownState e7to19 pair19 ψ := by
      have h0 : (b + fun k => tri19.checkMatrix.row (redFace k) ⬝ᵥ
          tri19.checkMatrix.row (redFace 2)) = b := by
        funext k; rw [Pi.add_apply, row_dotProduct_red, add_zero]
      rw [redX, ofX_mulVec_synProj_redZ, h0, ← redX, hX]
    rw [growthBranch, synProj_three_mulVec, h, measProj_one_mulVec_of_fixed hfix,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  · rw [growthBranch, synProj_three_mulVec redZ, h, measProj_one_mulVec_of_fixed hZ,
      Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- The `X`-checks of color `2` commute with their measurements. -/
theorem redX_comm (k j : Fin 3) (a : F2) (φ : (Fin 19 → F2) → ℂ) :
    toMatrix (redX k) *ᵥ (measProj (redX j) a *ᵥ φ) =
      measProj (redX j) a *ᵥ (toMatrix (redX k) *ᵥ φ) :=
  (ofX_mulVec_measProj_ofX _ _ a φ).trans (by rw [add_zero]; rfl)

/-- The `Z`-checks of color `2` commute with their measurements. -/
theorem redZ_comm (k j : Fin 3) (a : F2) (φ : (Fin 19 → F2) → ℂ) :
    toMatrix (redZ k) *ᵥ (measProj (redZ j) a *ᵥ φ) =
      measProj (redZ j) a *ᵥ (toMatrix (redZ k) *ᵥ φ) :=
  (ofZ_mulVec_measProj_ofZ _ _ a φ).trans (by rw [add_zero]; rfl)

set_option maxRecDepth 4000 in
/-- On the image of the three projectors of outcome `0`, each of the three operators acts as
the identity. -/
theorem mulVec_synProj_zero_of_absorb (M : Fin 3 → Pauli (Fin 19))
    (hc : ∀ k j a φ, toMatrix (M k) *ᵥ (measProj (M j) a *ᵥ φ) =
      measProj (M j) a *ᵥ (toMatrix (M k) *ᵥ φ))
    (habs : ∀ k φ, toMatrix (M k) *ᵥ (measProj (M k) 0 *ᵥ φ) = measProj (M k) 0 *ᵥ φ)
    (k : Fin 3) (φ : (Fin 19 → F2) → ℂ) :
    toMatrix (M k) *ᵥ (AncillaMeas.synProj M 0 *ᵥ φ) = AncillaMeas.synProj M 0 *ᵥ φ := by
  simp only [synProj_three_mulVec, Pi.zero_apply]
  fin_cases k
  · exact habs _ _
  · rw [hc]
    exact congrArg (measProj (M 0) 0 *ᵥ ·) (habs 1 _)
  · rw [hc, hc]
    exact congrArg (measProj (M 0) 0 *ᵥ ·) (congrArg (measProj (M 1) 0 *ᵥ ·) (habs 2 _))

set_option maxRecDepth 2000 in
/-- After the trivial outcomes, the `X`-checks of color `2` act as the identity. -/
theorem redX_mulVec_synProj_zero (k : Fin 3) (φ : (Fin 19 → F2) → ℂ) :
    toMatrix (redX k) *ᵥ (AncillaMeas.synProj redX 0 *ᵥ φ) = AncillaMeas.synProj redX 0 *ᵥ φ :=
  mulVec_synProj_zero_of_absorb redX redX_comm
    (fun _ φ => ofX_mulVec_measProj_ofX_zero _ φ) k φ

/-- After the trivial outcomes, the `Z`-checks of color `2` act as the identity. -/
theorem redZ_mulVec_synProj_zero (k : Fin 3) (φ : (Fin 19 → F2) → ℂ) :
    toMatrix (redZ k) *ᵥ (AncillaMeas.synProj redZ 0 *ᵥ φ) = AncillaMeas.synProj redZ 0 *ᵥ φ :=
  mulVec_synProj_zero_of_absorb redZ redZ_comm
    (fun _ φ => ofZ_mulVec_measProj_ofZ_zero _ φ) k φ

set_option maxRecDepth 4000 in
/-- **The grown and measured state is a code state of `tri19`** (Gidney–Shutty–Jones,
arXiv:2409.17595v1,
Fig. `color-code-growth`): for every code state `ψ` of `tri7`, the branch of the trivial
outcomes is fixed by `X(F)` and `Z(F)` for all nine faces `F` of `tri19`. -/
theorem grownEncode_mem_codeSpace {ψ : (Fin 7 → F2) → ℂ} (hψ : ψ ∈ tri7.toStabCode.codeSpace) :
    grownEncode ψ ∈ tri19.toStabCode.codeSpace := by
  rw [ColorComplex2D.toStabCode, ColorComplex2D.toCSSCode,
    (CSSCode.ofCheck_isGeneratedBy _ _ _).mem_codeSpace_iff]
  rintro (i | i)
  · rw [CSSCode.checkGenerators_inl]
    by_cases hi : tri19.color i = 2
    · obtain ⟨k, rfl⟩ := (tri19_color_eq_two_iff i).1 hi
      exact redX_mulVec_synProj_zero k _
    · have h0 : ((0 : Fin 3 → F2) + fun k =>
          tri19.checkMatrix.row (redFace k) ⬝ᵥ tri19.checkMatrix.row i) = 0 := by
        funext k; rw [Pi.add_apply, dotProduct_comm, row_dotProduct_red]; rfl
      rw [grownEncode, growthBranch, ofX_mulVec_synProj_redX, ofX_mulVec_synProj_redZ, h0,
        (tri19_face_mulVec_grownState hψ i hi).1]
  · rw [CSSCode.checkGenerators_inr]
    have h0 : ((0 : Fin 3 → F2) + fun k =>
        tri19.checkMatrix.row i ⬝ᵥ tri19.checkMatrix.row (redFace k)) = 0 := by
      funext k; rw [Pi.add_apply, row_dotProduct_red]; rfl
    rw [grownEncode, growthBranch, ofZ_mulVec_synProj_redX, h0]
    apply congrArg (AncillaMeas.synProj redX 0 *ᵥ ·)
    by_cases hi : tri19.color i = 2
    · obtain ⟨k, rfl⟩ := (tri19_color_eq_two_iff i).1 hi
      exact redZ_mulVec_synProj_zero k _
    · rw [ofZ_mulVec_synProj_redZ, (tri19_face_mulVec_grownState hψ i hi).2]

/-- **Growth carries the logical `X`** (Gidney–Shutty–Jones, arXiv:2409.17595v1,
§"Cultivation stage"):
`X^{⊗19}` acts on the encoded state as `X^{⊗7}` acts on the old state. -/
theorem tri19_logicalX_mulVec_grownEncode (ψ : (Fin 7 → F2) → ℂ) :
    toMatrix (ofX (1 : Fin 19 → F2)) *ᵥ grownEncode ψ =
      grownEncode (toMatrix (ofX (1 : Fin 7 → F2)) *ᵥ ψ) := by
  have h0 : ((0 : Fin 3 → F2) + fun k =>
      tri19.checkMatrix.row (redFace k) ⬝ᵥ (1 : Fin 19 → F2)) = 0 := by
    funext k; rw [Pi.add_apply, dotProduct_comm, one_dotProduct_red]; rfl
  rw [grownEncode, growthBranch, ofX_mulVec_synProj_redX, ofX_mulVec_synProj_redZ, h0,
    tri19_logicalX_mulVec_grownState]
  rfl

/-- **Growth carries the logical `Z`** (Gidney–Shutty–Jones, arXiv:2409.17595v1,
§"Cultivation stage"):
`Z^{⊗19}` acts on the encoded state as `Z^{⊗7}` acts on the old state. -/
theorem tri19_logicalZ_mulVec_grownEncode (ψ : (Fin 7 → F2) → ℂ) :
    toMatrix (ofZ (1 : Fin 19 → F2)) *ᵥ grownEncode ψ =
      grownEncode (toMatrix (ofZ (1 : Fin 7 → F2)) *ᵥ ψ) := by
  have h0 : ((0 : Fin 3 → F2) + fun k =>
      (1 : Fin 19 → F2) ⬝ᵥ tri19.checkMatrix.row (redFace k)) = 0 := by
    funext k; rw [Pi.add_apply, one_dotProduct_red]; rfl
  rw [grownEncode, growthBranch, ofZ_mulVec_synProj_redX, h0, ofZ_mulVec_synProj_redZ,
    tri19_logicalZ_mulVec_grownState]
  rfl

/-- Every branch with trivial outcome on `redFace 2` is the frame applied to the encoded
state. -/
theorem growthBranch_eq {a b : Fin 3 → F2} (ha : a 2 = 0) (hb : b 2 = 0)
    (ψ : (Fin 7 → F2) → ℂ) :
    growthBranch a b ψ =
      toMatrix (ofZ (growthCorr a)) *ᵥ (toMatrix (ofX (growthCorr b)) *ᵥ grownEncode ψ) := by
  rw [← growthCorr_mulVec_growthBranch a b ha hb, ofX_mulVec_ofX_mulVec, ofZ_mulVec_ofZ_mulVec]

/-- The grown state is the sum of its branches, each the frame of its outcomes applied to the
encoded state. -/
theorem grownState_eq_sum {ψ : (Fin 7 → F2) → ℂ} (hψ : ψ ∈ tri7.toStabCode.codeSpace) :
    grownState e7to19 pair19 ψ = ∑ a : Fin 3 → F2, ∑ b : Fin 3 → F2,
      if a 2 = 0 ∧ b 2 = 0 then
        toMatrix (ofZ (growthCorr a)) *ᵥ (toMatrix (ofX (growthCorr b)) *ᵥ grownEncode ψ)
      else 0 := by
  have hsum : grownState e7to19 pair19 ψ = ∑ a, ∑ b, growthBranch a b ψ := by
    simp only [growthBranch, ← Matrix.mulVec_sum, ← Matrix.sum_mulVec, sum_synProj,
      Matrix.one_mulVec]
  rw [hsum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · exact growthBranch_eq h.1 h.2 ψ
  · refine growthBranch_eq_zero hψ a b ?_
    rcases F2.eq_zero_or_eq_one (a 2) with ha | ha
    · rcases F2.eq_zero_or_eq_one (b 2) with hb | hb
      · exact absurd ⟨ha, hb⟩ h
      · exact Or.inr hb
    · exact Or.inl ha

/-- **The encoding loses nothing** (Gidney–Shutty–Jones, arXiv:2409.17595v1,
§"Cultivation stage"): on the code
space of `tri7`, the encoded state determines the old state. -/
theorem grownEncode_injOn :
    Set.InjOn grownEncode (tri7.toStabCode.codeSpace : Set ((Fin 7 → F2) → ℂ)) :=
  fun ψ hψ ψ' hψ' h => grownState_injective e7to19_injective pair19_eq_self_iff
    pair19_involutive (by rw [grownState_eq_sum hψ, grownState_eq_sum hψ', h])

end ColorCode2D

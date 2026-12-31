/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceSeamRepeat

/-!
# A persistent facing-data fault in repeated open ZZ extraction

The patch waits while the first bridges and targets are prepared. An X
on one left-facing data qubit at this charged location exists before the
first left CNOT. All subsequent seam extractions and the split are ideal.
-/

open Finset Matrix
open Toric.Extraction (bitSign mul_pauli pauli_mul)
open LatticeSurgery.Seam.Noise

namespace LatticeSurgery.Seam.Persistent

variable {m T : ℕ}

def facing (r : Row m) : Patches m := .inl (.inl (r,Fin.last m))
def rowBit (r : Row m) : Rows m := Pi.single r 1
def patchBit (r : Row m) : Patches m → F2 := Pi.single (facing r) 1
def dataBit (r : Row m) : DataBits m := Sum.elim (patchBit r) 0

noncomputable abbrev shift {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → F2) :=
  Pauli.toMatrix (Pauli.ofX u)

/-- The matrix entries of an `X` shift. -/
theorem shift_apply {ι : Type} [Fintype ι] [DecidableEq ι] (u x y : ι → F2) :
    shift u x y = if x = y + u then 1 else 0 := by
  simp [shift, Pauli.toMatrix_apply]

/-- An `X` shift is self-adjoint. -/
theorem conjTranspose_shift {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → F2) :
    (shift u)ᴴ = shift u := by
  ext x y
  have h : y = x + u ↔ x = y + u := ⟨fun h => by rw [h, add_assoc, F2.vec_add_self, add_zero],
    fun h => by rw [h, add_assoc, F2.vec_add_self, add_zero]⟩
  rw [conjTranspose_apply, shift_apply, shift_apply, apply_ite star, star_one, star_zero]
  simp only [h]

def location (r : Row m) : Fault m := .waitPatch (facing r) (Pauli.ofX 1)
def noise (r : Row m) := collect [location r]

theorem dataBit_single (r : Row m) : dataBit r = Pi.single (.inl (facing r)) 1 := by
  funext q
  cases q <;> simp [dataBit,patchBit,Pi.single_apply]

theorem syndrome_bit (r : Row m) : syndrome (dataBit r) = rowBit r := by
  funext j
  rw [dataBit_single,syndrome,dotProduct_single,mul_one]
  simp [facing,surfaceMergeHZ,rowBit,Pi.single_apply]

private theorem final_frame (r : Row m) : (noise r).finalFrame =
    Pauli.ofX (Sum.elim (rowBit r) (dataBit r)) := by
  let v := Sum.elim (0 : Rows m) (dataBit r)
  have prep : (noise r).prepared = Pauli.ofX v := by
    change _ * 1 = Pauli.ofX v
    rw [mul_one]
    apply GenPauli.ext
    · change Pi.single (.inr (.inl (facing r)) : Wire m) 1 = v
      funext w
      rcases w with j|(q|i) <;> simp [v,dataBit,patchBit,Pi.single_apply]
    · funext w
      change (Pi.single (.inr (.inl (facing r))) 0 : Bits m) w = 0
      simp
    · rfl
  have after (d : Phase) : (noise r).after d = 1 := one_mul _
  have prop (d : Phase) (x : Bits m) : propagate d (Pauli.ofX x) = Pauli.ofX (step d x) := by
    ext1
    · rfl
    · funext w
      cases w <;> simp [propagate,back]
    · rfl
  simp only [Insertions.finalFrame,frameAfter,schedule,List.foldl_cons,List.foldl_nil,
    prep,after,one_mul,prop,v,four_steps,zero_add,syndrome_bit]

theorem first_output (r : Row m) (s : Rows m) :
    faulty (noise r) s = shift (dataBit r) * ideal (s + rowBit r) := by
  have flip : (noise r).flip = rowBit r := by
    rw [Insertions.flip,final_frame]
    change 0 + rowBit r = _
    exact zero_add _
  have out : (noise r).outputPauli = Pauli.ofX (dataBit r) := by
    rw [Insertions.outputPauli,final_frame]
    change (1*1) * Pauli.ofX (dataBit r) = _
    simp
  rw [faulty_eq,flip,out,Insertions.readSign,final_frame,flip]
  change bitSign (0 ⬝ᵥ _) • _ = _
  simp [bitSign]

private theorem toggle {ι : Type} (a b c : ι → F2) : a+b=c ↔ a=c+b := by
  constructor <;> intro h
  · rw [← h,add_assoc,F2.vec_add_self,add_zero]
  · rw [h,add_assoc,F2.vec_add_self,add_zero]

theorem first_input (r : Row m) (s : Rows m) :
    faulty (noise r) s = ideal s * shift (patchBit r) := by
  rw [first_output]
  ext y x
  rw [pauli_mul,mul_pauli]
  simp only [ideal,branch_apply,ideal_record]
  have syn : syndrome (y + dataBit r) = syndrome y + rowBit r := by
    funext j
    exact (dotProduct_add _ _ _).trans (congrArg (_ + ·) (congrFun (syndrome_bit r) j))
  have equal (a b c : Rows m) : a+b=c+b ↔ a=c := add_left_inj _
  change _ * (if syndrome (y + dataBit r) = s + rowBit r ∧
    (y ∘ Sum.inl) + patchBit r = x then _ else _) = _
  simp only [syn,equal,toggle (y ∘ Sum.inl) (patchBit r) x,GenPauli.ofX_z,GenPauli.ofX_x,
    GenPauli.ofX_phase,zero_dotProduct,bitSign,ZMod.val_zero,pow_zero,mul_one,one_mul]
  rfl

noncomputable def beforeSplit (r : Row m) (obs : Fin (T + 1) → Rows m) :=
  rereads (List.ofFn fun i : Fin T => obs i.succ) (faulty (noise r) (obs 0))

noncomputable def history (r : Row m) (obs : Fin (T + 1) → Rows m) (t : Fin m → F2) :=
  Pauli.toMatrix (Split.frame t) * (bridgeRead t * beforeSplit r obs)

private theorem pull_input (rs : List (Rows m)) (A : Matrix (DataBits m) (Patches m → F2) ℂ)
    (B : Matrix (Patches m → F2) (Patches m → F2) ℂ) :
    rereads rs (A*B) = rereads rs A * B := by
  induction rs generalizing A with
  | nil => rfl
  | cons p rs ih =>
    change rereads rs (reread p * (A*B)) = _
    rw [← Matrix.mul_assoc,ih]
    rfl

/-- The complete faulty record, including the physical bridge word and
its feedback, equals the ideal repeated operator on a translated input. -/
theorem history_eq (r : Row m) (obs : Fin (T + 1) → Rows m) (t : Fin m → F2) :
    history r obs t = repeated 0 obs t * shift (patchBit r) := by
  rw [history,beforeSplit,first_input,pull_input,repeated]
  simp only [Pi.zero_apply,add_zero,Matrix.mul_assoc]

theorem projector_shift {Q : Type} [Fintype Q] [DecidableEq Q] (u v : Q → F2) (b : F2) :
    Pauli.measProj (Pauli.ofZ u) b * shift v =
      shift v * Pauli.measProj (Pauli.ofZ u) (b + u ⬝ᵥ v) := by
  simp only [zproj]
  ext y x
  simp only [diagonal_mul,mul_diagonal,shift,Pauli.toMatrix_apply,GenPauli.ofX_x]
  by_cases h : y = x + v
  · subst y
    rw [dotProduct_add]
    have iff (p z : F2) : p+z=b ↔ p=b+z := by
      constructor <;> intro hh
      · rw [← hh,add_assoc,F2.add_self,add_zero]
      · rw [hh,add_assoc,F2.add_self,add_zero]
    simp [iff]
  · simp [h]

theorem parity_shift (r : Row m) (b : F2) :
    Split.parityProj m b * shift (patchBit r) = shift (patchBit r) * Split.parityProj m (b+1) := by
  rw [Split.parityProj,logical_ZZ,projector_shift]
  have hit : mask m ⬝ᵥ patchBit r = 1 := by
    simp [patchBit,dotProduct_single,mask,facing,surfaceZLogRight]
  rw [hit,Split.parityProj,logical_ZZ]

theorem before_constant (r : Row m) (s : Rows m) (T : ℕ) :
    beforeSplit r (T := T) (fun _ => s) = faulty (noise r) s := by
  rw [beforeSplit,first_input,pull_input,rereads_ideal]
  simp

theorem basis_encoded (m : ℕ) (a b : F2) : basis m a b ∈ (incoming m).codeSpace :=
  tensorSum_mem_codeSpace_sumBlock ((surfaceLogicalBlock m).ket_mem_codeSpace a)
    ((surfaceLogicalBlockLeft m).ket_mem_codeSpace b)

theorem basis_mass (m : ℕ) (a b : F2) :
    star (basis m a b) ⬝ᵥ basis m a b = 1 := by
  rw [basis,star_tensorSum_dotProduct,LogicalBlock.star_ket_dotProduct,
    LogicalBlock.star_ket_dotProduct]
  simp

/-- Unnormalized Born mass of a branch on a pure input. -/
def mass {ι : Type} [Fintype ι] (ψ : ι → ℂ) := star ψ ⬝ᵥ ψ

/-- Pointwise equality of the two full classical distributions. The
returned patch vectors can differ. In one experiment a single data X
acts on encoded 00. In the other, encoded 10 is fault free. -/
theorem same_distribution (r : Row m) (obs : Fin (T + 1) → Rows m) (t : Fin m → F2) :
    mass (history r obs t *ᵥ basis m 0 0) = mass (repeated 0 obs t *ᵥ basis m 1 0) := by
  rw [history_eq,repeated_eq]
  split
  · rw [Matrix.smul_mul,parity_shift,Matrix.smul_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec]
    simp only [Split.parityProj,basis,zzMerge_action_on_basis,add_zero]
    generalize (∑ i, (obs 0 + (0 : Fin (T + 1) → Rows m) 0) i) = b
    rcases F2.eq_zero_or_eq_one b with h|h <;> subst b
    all_goals simp only [F2.add_self,zero_add,ite_true,show (0 : F2) ≠ 1 by decide,
      show (1 : F2) ≠ 0 by decide,ite_false,Matrix.mulVec_zero,smul_zero]
    unfold mass
    simp only [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    rw [Matrix.star_mulVec_dotProduct_mulVec_of_isometry
      (Unitary.star_mul_self_of_mem (Pauli.toMatrix_mem_unitaryGroup _)),basis_mass,basis_mass]
  · simp

theorem constant_ideal (s : Rows m) (t : Fin m → F2) (T : ℕ) :
    repeated 0 (T := T) (fun _ => s) t =
      Split.scalar s t • Split.parityProj m (∑ j, s j) := by
  have eq : (fun _ : Fin (T + 1) => s) = reports (0 : Fin (T + 1) → Rows m) s := by
    funext i; simp [reports]
  rw [eq,repeated_reports]

open scoped ComplexOrder in
/-- Each constant odd row word and every bridge word witnesses the
ambiguity on two nonzero physical branches, at any positive round count. -/
theorem shared_record (r : Row m) (s : Rows m) (odd : ∑ j, s j = 1) (t : Fin m → F2) (T : ℕ) :
    history r (T := T) (fun _ => s) t *ᵥ basis m 0 0 ≠ 0 ∧
    repeated 0 (T := T) (fun _ => s) t *ᵥ basis m 1 0 ≠ 0 := by
  have nz : repeated 0 (T := T) (fun _ => s) t *ᵥ basis m 1 0 ≠ 0 := by
    rw [constant_ideal,odd,Matrix.smul_mulVec]
    simp only [Split.parityProj,basis,zzMerge_action_on_basis,add_zero,ite_true]
    apply smul_ne_zero
    · simp [Split.scalar,Split.globalSign,bitSign]
    · intro h
      have n := basis_mass m 1 0
      change basis m 1 0 = 0 at h
      simp [h] at n
  refine ⟨?_,nz⟩
  intro zero
  have eq := same_distribution r (T := T) (fun _ => s) t
  rw [zero] at eq
  apply nz
  apply dotProduct_star_self_eq_zero.mp
  simpa [mass] using eq.symm

/-- No deterministic function of all seam reports and all bridge X outcomes
returns the incoming logical parity on both of these admitted experiments. -/
theorem no_record_decoder (r : Row m) (T : ℕ) (decode : Transcript m T → F2) :
    ∃ (v : Transcript m T),
      (history r v.1 v.2 *ᵥ basis m 0 0 ≠ 0 ∧ decode v ≠ 0) ∨
      (repeated 0 v.1 v.2 *ᵥ basis m 1 0 ≠ 0 ∧ decode v ≠ 1) := by
  let v : Transcript m T := (fun _ => rowBit r,0)
  have both := shared_record r (rowBit r) (by simp [rowBit,Pi.single_apply]) 0 T
  refine ⟨v,?_⟩
  by_cases h : decode v = 0
  · exact Or.inr ⟨both.2,h ▸ (by decide : (0 : F2) ≠ 1)⟩
  · exact Or.inl ⟨both.1,h⟩

end LatticeSurgery.Seam.Persistent

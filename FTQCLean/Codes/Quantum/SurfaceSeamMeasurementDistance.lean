/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceSeamFaults

/-!
# One-round measurement distance of the raw logical ZZ report

The decoder announces the XOR of the reported seam bits. A faulty
terminal report is one charged physical location. A wrong result is
counted only on a nonzero branch of an encoded logical basis input.
-/

open Finset Matrix
open LatticeSurgery.Seam.Split (frame)

namespace LatticeSurgery.Seam.Noise

variable {m : ℕ}

def reportsOnly (e : Rows m) : Insertions m := ⟨1,fun _ => 1,e,1⟩

theorem collect_nil : collect ([] : List (Fault m)) = reportsOnly 0 := rfl

theorem collect_report (r : Row m) : collect [.report r] = reportsOnly (Pi.single r 1) := by
  change Insertions.mk (1*1) (fun _ => 1*1) (Pi.single r 1 + 0) (1*1) = _
  simp [reportsOnly]

private theorem propagate_one (d : Phase) : propagate d (1 : Pauli (Wire m)) = 1 := by
  ext1
  · funext w
    cases w <;> simp [propagate,step,increment,GenPauli.one_x]
  · funext w
    cases w <;> simp [propagate,back,GenPauli.one_z]
  · rfl

/-- An X on the bridge output of its upper CNOT has missed that
check. It flips precisely the next row's lower-link read. This concrete
gate fault is outside the repeated report-only model. -/
theorem upper_bridge_flip (i : Fin m) :
    let b : Link m := .inr (.inr (.inl i))
    let Q : Pauli Bool := Pauli.ofX (Pi.single true 1)
    (collect [.gate b Q]).flip = Pi.single i.succ 1 := by
  intro b Q
  let P := atGate b Q
  let h : Insertions m := ⟨1,fun d => if Phase.upper = d then P else 1,0,1⟩
  have grouped : collect [.gate b Q] = h := by
    change Insertions.mk (1*1) (fun d => (if Phase.upper = d then P else 1)*1) (0+0) (1*1) = _
    simp [h]
  have final : h.finalFrame = propagate .lower P := by
    simp [Insertions.finalFrame,frameAfter,schedule,h,propagate_one]
  have hx : P.x ∘ Sum.inr = Pi.single (.inr i) 1 := by
    funext q
    simp [P,atGate,b,Q,control,Pi.single_apply]
  have ha : P.x ∘ Sum.inl = 0 := by
    funext r
    simp [P,atGate,b,Q]
  rw [grouped,Insertions.flip,final]
  change 0 + ((P.x ∘ Sum.inl) + increment .lower (P.x ∘ Sum.inr)) = _
  rw [hx,ha,zero_add,zero_add,increment,sum_eq_single (.inr (.inr (.inr i)) : Link m)]
  · simp [control,target]
  · intro u hu ne
    have hp : phase u = .lower := (mem_filter.mp hu).2
    rcases u with r|(r|(j|j)) <;> simp_all [phase,control]
  · intro miss
    exact False.elim (miss (mem_filter.mpr ⟨mem_univ _,rfl⟩))

theorem frame_self (t : Fin m → F2) : frame t * frame t = 1 := by
  change GenPauli.ofZ _ * GenPauli.ofZ _ = _
  rw [← GenPauli.ofZ_add,F2.vec_add_self,GenPauli.ofZ_zero]

theorem reportsOnly_finished (e s : Rows m) (t : Fin m → F2) :
    finished (reportsOnly e) s t =
      Split.scalar (s+e) t • Split.parityProj m (∑ r, (s+e) r) := by
  have final : (reportsOnly e).finalFrame = 1 := by
    simp [Insertions.finalFrame,frameAfter,reportsOnly,schedule,propagate_one]
  have flip : (reportsOnly e).flip = e := by
    rw [Insertions.flip,final]
    change e+0=e
    exact add_zero _
  have out : (reportsOnly e).outputPauli = 1 := by
    rw [Insertions.outputPauli,final]
    change (1 : Pauli (Data m)) * 1 = 1
    exact one_mul _
  rw [finished_eq]
  simp only [flip,out,Insertions.readSign,final]
  change (Toric.Extraction.bitSign (0 ⬝ᵥ (s+e)) * Toric.Extraction.bitSign (t ⬝ᵥ 0) *
    Split.scalar (s+e) (t+0)) • (Pauli.toMatrix (frame t * 1 * frame (t+0)) * _) = _
  simp [Toric.Extraction.bitSign,frame_self]

/-- Any Pauli on the target registers just before Z read gives the same
classical displacement as its X mask, with a unit phase at fixed record. -/
theorem terminal_target_pauli (P : Pauli (Row m)) (s : Rows m) :
    let W : Pauli (Wire m) := ⟨Sum.elim P.x 0,Sum.elim P.z 0,P.phase⟩
    readK s * Pauli.toMatrix W =
      (Complex.I ^ P.phase.val * Toric.Extraction.bitSign (P.z ⬝ᵥ (s + P.x))) • readK (s+P.x) := by
  dsimp only
  rw [read_pauli]
  change Toric.Extraction.bitSign (P.z ⬝ᵥ (s+P.x)) •
    (Pauli.toMatrix (⟨0,0,P.phase⟩ : Pauli (Data m)) * readK (s+P.x)) = _
  ext y x
  rw [Matrix.smul_apply,Toric.Extraction.pauli_mul,Matrix.smul_apply]
  change _ * ((Complex.I ^ P.phase.val * Toric.Extraction.bitSign (0 ⬝ᵥ (y+0))) *
    readK (s+P.x) (y+0) x) = _ * _
  simp only [add_zero,zero_dotProduct,show Toric.Extraction.bitSign 0 = 1 from rfl,mul_one]
  ring

noncomputable abbrev basis (m : ℕ) (a b : F2) :=
  tensorSum ((surfaceLogicalBlock m).ket a) ((surfaceLogicalBlockLeft m).ket b)

private theorem basis_ne_zero (m : ℕ) (a b : F2) : basis m a b ≠ 0 := by
  have norm : star (basis m a b) ⬝ᵥ basis m a b = 1 := by
    rw [basis,star_tensorSum_dotProduct,LogicalBlock.star_ket_dotProduct,
      LogicalBlock.star_ket_dotProduct]
    simp
  intro h
  simp [h] at norm

/-- The cost counts after-location insertions. At the minimum exhibited
here there is exactly one faulty location, with no duplicated labels. -/
def WrongReport (m k : ℕ) : Prop :=
  ∃ (fs : List (Fault m)) (s : Rows m) (t : Fin m → F2) (a b : F2),
    fs.length = k ∧ (∑ r, s r) ≠ a+b ∧ finished (collect fs) s t *ᵥ basis m a b ≠ 0

/-- One flipped terminal ancilla report gives a nonzero even-state branch
whose reported XOR is odd, for every size and either open endpoint. -/
theorem single_report_wrong (r : Row m) : WrongReport m 1 := by
  let e : Rows m := Pi.single r 1
  refine ⟨[.report r],e,0,0,0,rfl,?_,?_⟩
  · simp [e,Pi.single_apply]
  · rw [collect_report,reportsOnly_finished]
    change (Split.scalar (e+e) 0 • Split.parityProj m (∑ i, (e+e) i)) *ᵥ basis m 0 0 ≠ 0
    rw [F2.vec_add_self]
    simp only [Pi.zero_apply,sum_const_zero,Matrix.smul_mulVec,Split.parityProj,basis,
      zzMerge_action_on_basis,zero_add,ite_true]
    apply smul_ne_zero _ (basis_ne_zero m 0 0)
    simp [Split.scalar,Split.globalSign,Toric.Extraction.bitSign]

theorem raw_measurement_distance (m : ℕ) : IsLeast {k | WrongReport m k} 1 := by
  refine ⟨single_report_wrong (0 : Row m),?_⟩
  intro k hk
  by_contra! small
  obtain ⟨fs,s,t,a,b,len,wrong,nonzero⟩ := hk
  have hlen : fs.length = 0 := by omega
  obtain rfl := List.length_eq_zero_iff.mp hlen
  rw [collect_nil,reportsOnly_finished,add_zero,Matrix.smul_mulVec] at nonzero
  simp [Split.parityProj,basis,zzMerge_action_on_basis,Ne.symm wrong] at nonzero

end LatticeSurgery.Seam.Noise

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.InheritedScan

/-!
# Strict-radius recovery of the open ZZ surgery instrument

An arbitrary tensor product of X errors acts on the two original patch
data registers before extraction. The seam rounds, inherited checks and
physical bridge split are ideal. After applying the observed bridge Z
frame, use the measured inherited word to apply a patch X correction.
-/

open Matrix Finset QuantumCircuit ManyBody
open LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Persistent (shift projector_shift)

namespace LatticeSurgery.Seam.Early

variable {m : ℕ}

private def xSite (u : Word m) : (w : Wire m) → KrausFamily (InSystem m w) (InSystem m w)
  | .inl _ | .inr (.inr _) => .single 1
  | .inr (.inl q) => .single (fun (x y : F2) => if x = y + u q then 1 else 0)

/-- Onsite X layer on precisely the indicated patch sites. Empty ancilla
wires pass through. This layer realizes either the early Pauli or its frame. -/
def xLayer (u : Word m) : Layer (geometry m) KrausGate (InSystem m) (InSystem m) :=
  .ofOnsite (xSite u)

def xIndex (u : Word m) : (xLayer u).Index :=
  ⟨fun z => False.elim (notMem_empty _ z.property),fun w => by
    rcases w with ⟨r|(q|i),h⟩ <;> exact ()⟩

theorem xLayer_kraus (u : Word m) (i : (xLayer u).Index) :
    ((xLayer u).kraus KrausGate.ev i).submatrix input input = shift u := by
  ext x y
  rw [Matrix.submatrix_apply]
  erw [Layer.kraus_ofOnsite (Γ := geometry m) (G := KrausGate) KrausGate.ev (xSite u) i,
    piKronecker_apply,Fintype.prod_sum_type,Fintype.prod_sum_type]
  change (∏ _ : Row m, (1 : ℂ)) * ((∏ q, if x q = y q + u q then (1 : ℂ) else 0) *
    ∏ _ : Fin m, (1 : ℂ)) = _
  simp only [prod_const_one,one_mul,mul_one,Fintype.prod_boole,shift,Pauli.toMatrix_apply,
    GenPauli.ofX_x,GenPauli.ofX_z,GenPauli.ofX_phase,zero_dotProduct,ZMod.val_zero,
    pow_zero,mul_one,← funext_iff]
  rfl

/-- Apply the known Z split frame first and then the X correction from
the inherited word. This order fixes the scalar phase of every branch. -/
noncomputable def recovered (e : Word m) (s : Rows m) (rs : List (Rows m))
    (w : OldWord m) (t : Fin m → F2) :=
  let c := correction w
  ((xLayer c).kraus KrausGate.ev (xIndex c)).submatrix input input *
    (Pauli.toMatrix (Split.frame t) * (bridgeRead t * beforeSplit e s rs w))

def parity (s : Rows m) (c : Word m) := (∑ i, s i) + mask m ⬝ᵥ c

theorem split_once (s : Rows m) (t : Fin m → F2) :
    Pauli.toMatrix (Split.frame t) * (bridgeRead t * ideal s) =
      Split.scalar s t • Split.parityProj m (∑ i, s i) := by
  simpa [repeated,rereads] using Persistent.constant_ideal s t 0

private theorem correct_projected (e c : Word m) (s : Rows m)
    (stabilizer : Pauli.ofX (c + e) ∈ incoming m) (tag : mask m ⬝ᵥ c = mask m ⬝ᵥ e)
    {ψ : Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    shift c *ᵥ (Split.parityProj m (∑ i, s i) *ᵥ (shift e *ᵥ ψ)) =
      Split.parityProj m (parity s c) *ᵥ ψ := by
  have slide :
      Split.parityProj m (∑ i, s i) * shift e = shift e * Split.parityProj m (parity s c) := by
    rw [Split.parityProj,Split.parityProj,logical_ZZ,projector_shift,parity,tag]
  have addX : shift c * shift e = shift (c + e) := by
    simp only [shift,GenPauli.ofX_add,map_mul]
  rw [Matrix.mulVec_mulVec ψ,slide,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec _ (shift c),
    addX]
  exact StabCode.mem_codeSpace.mp (Split.projected_mem _ enc) _ stabilizer

/-- Every raw branch on any incoming code state, with no conditioning.
The incompatible seam/bulk histories vanish. The equality retains the
observed scalar as well as the incoming logical projection. -/
theorem recovered_apply (e : Word m) (s : Rows m) (rs : List (Rows m))
    (w : OldWord m) (t : Fin m → F2) (radius : 2 * hammingNorm e < m + 1)
    {ψ : Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    recovered e s rs w t *ᵥ ψ = if (∀ v ∈ rs, v = s) ∧ w = oldWord e then
      Split.scalar s t • (Split.parityProj m (parity s (correction w)) *ᵥ ψ) else 0 := by
  rw [recovered]
  dsimp only
  rw [xLayer_kraus,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    beforeSplit_apply _ _ _ _ enc]
  split
  · rename_i hit
    obtain ⟨stab,tag⟩ := bounded_residual e (correction w)
      (hit.2 ▸ (correction_spec e).1) (hit.2 ▸ (correction_spec e).2) radius
    rw [Matrix.mulVec_mulVec (shift e *ᵥ ψ),Matrix.mulVec_mulVec (shift e *ᵥ ψ),split_once,
      Matrix.smul_mulVec,Matrix.mulVec_smul,correct_projected e _ s stab tag enc]
  · simp

/-- Columnwise encoded inputs may be entangled with any spectator. This
is the exact unnormalized joint output, including all off-diagonal
coherences of a reference purification. -/
theorem recovered_reference {R : Type} (Ψ : Matrix (Word m) R ℂ)
    (enc : ∀ j, Ψ.col j ∈ (incoming m).codeSpace) (e : Word m) (s : Rows m)
    (rs : List (Rows m)) (w : OldWord m) (t : Fin m → F2)
    (radius : 2 * hammingNorm e < m + 1) :
    recovered e s rs w t * Ψ = if (∀ v ∈ rs, v = s) ∧ w = oldWord e then
      Split.scalar s t • (Split.parityProj m (parity s (correction w)) * Ψ) else 0 := by
  ext x j
  have h := congrFun (recovered_apply e s rs w t radius (enc j)) x
  split
  · rename_i good
    rw [ite_eq_left good] at h
    exact h
  · rename_i bad
    rw [ite_eq_right bad] at h
    exact h

/-- Reading the corrected classical tag on a logical basis input returns
the incoming ZZ parity on every nonzero complete physical branch. -/
theorem reported_parity (e : Word m) (s : Rows m) (rs : List (Rows m))
    (w : OldWord m) (t : Fin m → F2) (a b : F2) (radius : 2 * hammingNorm e < m + 1)
    (nz : recovered e s rs w t *ᵥ basis m a b ≠ 0) :
    parity s (correction w) = a + b := by
  rw [recovered_apply _ _ _ _ _ radius (Persistent.basis_encoded _ a b)] at nz
  split at nz
  · by_contra wrong
    simp [Split.parityProj,basis,zzMerge_action_on_basis,Ne.symm wrong] at nz
  · exact (nz rfl).elim

end LatticeSurgery.Seam.Early

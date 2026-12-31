/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.SrcSource
import FTQCLean.FT.SurfaceGrowthNoisy

/-!
# The leaf of a factory: a raw state grown to a full patch

Section 17.3.5 starts a factory from raw states: a small patch prepared in the state, grown to
the full distance by merges with fresh qubits (Section 17.3.4). This file makes the growth a
`PatchSource` with explicit slots and records.

* `StageSlot k`, `StageRec k`: the fault slots and the records of stage `k` of linear growth
  (two merges, each with `X` and `Z` faults over `k + 2` rounds, reports and perfect readouts).
* `leafStage`: the stages with minimum-weight decoders, read off a fault set and a record of
  all `K` stages; `leafVec`: the grown state of the raw state `(rect 1 1).magic α β`.
* `leafSource`: the normalized grown state as a source of `patchState (K + 1) v` when the raw
  amplitudes `α`, `β` encode `v` on the full patch, with weight `injWeight 0 p` (independent of
  `K`, `SurfaceGrowth.linear_witnessed`).

**Restriction (phenomenological noise, perfect last round):** the raw patch is prepared exactly
and every fault is a data or report fault of the growth rounds; each merge ends with a perfect
readout. The normalization of `leafVec` is taken for each fault set (`leafNorm`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Sections 17.3.4 (growing a patch) and 17.3.5 (raw magic states).
-/

open Finset Matrix
open HGP.OpenPatch (Qubit)
open ComposableFT (clusterBound)
open LatticeSurgery.Seam.Persistent (shift)
namespace SurfaceDelivery

open SurfaceGrowth CodeGrowth ZFrame

variable {m : ℕ}

theorem mem_C_Z_iff (v : Qubit m m → F2) :
    v ∈ (surfaceCode m).C_Z ↔ ∃ g, (HZ m m)ᵀ *ᵥ g = v := by
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator]
  simp only [Matrix.mulVec_transpose]

/-- **The code space of `rect m m` lies in that of `surfaceCode m`.** -/
theorem rect_space_le : (rect m m).space ≤ (surfaceCode m).toStabCode.codeSpace := by
  intro ψ hψ
  rw [StabCode.mem_codeSpace]
  intro g hg
  obtain ⟨hx, hz, hph⟩ := CSSCode.mem_toStabCode.1 hg
  obtain ⟨gx, hgx⟩ := (SurfaceComputation.mem_C_X_iff g.x).1 hx
  obtain ⟨gz, hgz⟩ := (mem_C_Z_iff g.z).1 hz
  rw [SurfaceDual.toMatrix_eq_ofX_mul_ofZ g hph, ← hgx, ← hgz]
  rw [(rect m m).mem_space] at hψ
  conv_lhs => rw [← hψ]
  rw [Matrix.mulVec_mulVec]
  change (shift ((rect m m).HXᵀ *ᵥ gx) * zph ((rect m m).HZᵀ *ᵥ gz) * (rect m m).proj) *ᵥ ψ = _
  rw [Matrix.mul_assoc, (rect m m).zph_stab_mul_proj, (rect m m).shift_stab_mul_proj, hψ]

/-- The injection weight of a grown magic patch (`SurfaceGrowth.linear_witnessed`). -/
noncomputable def injWeight (N₀ p : ℝ) : ℝ :=
  (N₀ + 3 * 384 * (2 * Real.exp 1 * 20) ^ 2 / (Real.exp 1 * 20)) * p

end SurfaceDelivery

namespace CodeGrowth.Code

variable {P : Type} [Fintype P] [DecidableEq P] {QX QZ : Type} [Fintype QX] [DecidableEq QX]
  [Fintype QZ] (C : Code P QX QZ)

/-- The encoded `|0̄⟩` vanishes at the support of `X̄`. -/
theorem ket0_xL : C.ket0 C.xL = 0 := by
  rw [C.apply_eq_of_mem C.ket0_mem C.zph_zL_ket0]
  have h : C.zL ⬝ᵥ C.xL = 1 := by rw [dotProduct_comm]; exact C.cross
  exact ite_eq_right fun h' => one_ne_zero (h.symm.trans h'.2)

/-- **The encoded magic state vanishes only for vanishing amplitudes**: its values at `0` and
at `X̄` are `α` and `β` times the nonzero value of `|0̄⟩` at `0`. -/
theorem magic_ne_zero {α β : ℂ} (h : (α, β) ≠ (0, 0)) : C.magic α β ≠ 0 := by
  intro h0
  have h1 := congrFun h0 0
  have h2 := congrFun h0 C.xL
  simp only [magic, Pi.add_apply, Pi.smul_apply, smul_eq_mul, LatticeSurgery.Seam.Time.shift_apply,
    zero_add,
    C.ket0_xL, F2.vec_add_self, Pi.zero_apply, mul_zero, add_zero] at h1 h2
  rw [(mul_eq_zero.mp h1).resolve_right C.ket0_zero_ne,
    (mul_eq_zero.mp h2).resolve_right C.ket0_zero_ne] at h
  exact h rfl

/-- A Pauli operator `X^a Z^b` without syndrome maps the code space into itself. -/
theorem W_mulVec_mem {a b : P → F2} (ha : C.HZ *ᵥ a = 0) (hb : C.HX *ᵥ b = 0)
    {φ : (P → F2) → ℂ} (hφ : φ ∈ C.space) : W a b *ᵥ φ ∈ C.space := by
  have h : C.proj * W a b = W a b * C.proj := by
    rw [proj, M_mul_W, ha, hb, add_zero, add_zero]
  rw [mem_space] at hφ ⊢
  rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, hφ]

end CodeGrowth.Code

namespace CodeGrowth

section Decoding

variable {P : Type} [Fintype P] {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The residual of a growth-step correction has zero syndrome**, whether or not the decoder
fails. On a run whose reports are those of the fault history `f` with random first values `s`
(vanishing on the old checks), the correction `corr` plus the frame `final f` plus the gauge
`gg s` of the random first values has zero syndrome (the syndrome half of `corr_resid`). -/
theorem corr_syndrome {T : ℕ} (B : Matrix Q P F2) (old : Q → Bool) (lo : P → F2)
    (gg : (Q → F2) → P → F2) (hgg : ∀ s, (∀ c, old c = true → s c = 0) → B *ᵥ gg s = s)
    (dec : Decoder (prob B old lo T)) (hdec : dec.IsConsistent)
    (f : FrameDem.Fault P Q T → F2) (o : Fin (T + 1) → Q → F2) (w s : Q → F2)
    (hs : ∀ c, old c = true → s c = 0)
    (ho : ∀ j, o j + FrameDem.flip f j + B *ᵥ FrameDem.acc f j.castSucc = s)
    (hw : w + B *ᵥ FrameDem.final f = s) :
    B *ᵥ (corr B old lo gg dec o w + FrameDem.final f + gg s) = 0 := by
  classical
  have hrec : rec o w = fun i => s + FrameDem.record B f i := by
    funext i
    unfold rec FrameDem.record
    split_ifs with hi
    · have h := ho ⟨i.val, hi⟩
      have hc : (⟨i.val, hi⟩ : Fin (T + 1)).castSucc = i := Fin.ext rfl
      rw [hc, add_assoc, F2.vec_add_eq_iff] at h
      rw [h, FrameDem.flipE, dite_eq_left hi, add_comm (FrameDem.flip f _)]
    · have hl : i = Fin.last (T + 1) := Fin.ext (by simp; omega)
      subst hl
      rw [F2.vec_add_eq_iff] at hw
      rw [hw, FrameDem.acc_last, FrameDem.flipE, dite_eq_right (by simp), add_zero]
  have hdet : LatticeSurgery.DeformDem.detect B B (fun c => old c = true) (rec o w) 0 0 =
      (prob B old lo T).H *ᵥ f := by
    rw [hrec, ← detect_u B _ _ (0 + FrameDem.data f 0) 0]
    exact LatticeSurgery.DeformDem.detect_tape f s 0 0 fun c hc => by simp [hs c hc]
  have hcorr : corr B old lo gg dec o w = FrameDem.final (dec.decode ((prob B old lo T).H *ᵥ f)) +
      gg (w + B *ᵥ FrameDem.final (dec.decode ((prob B old lo T).H *ᵥ f))) := by
    simp only [corr, hdet]
  set fh := dec.decode ((prob B old lo T).H *ᵥ f)
  have hδ : (prob B old lo T).H *ᵥ (f + fh) = 0 := by
    rw [Matrix.mulVec_add, hdec f, F2.vec_add_self]
  have hw' : w = s + B *ᵥ FrameDem.final f := (F2.vec_add_eq_iff _ _ _).mp hw
  have ht : ∀ c, old c = true → (w + B *ᵥ FrameDem.final fh) c = 0 := by
    intro c hc
    have h1 := final_old_zero B old lo _ hδ c hc
    rw [FrameDem.final_add, Matrix.mulVec_add] at h1
    rw [hw', Pi.add_apply, Pi.add_apply, hs c hc, zero_add]
    simpa using h1
  rw [hcorr, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, hgg _ ht, hgg s hs, hw']
  funext c
  simp only [Pi.add_apply, Pi.zero_apply]
  ring_nf
  simp [show (2 : F2) = 0 from rfl]

end Decoding

section Joint

variable {P : Type} [Fintype P] [DecidableEq P] {QX QZ : Type} [Fintype QX] [DecidableEq QX]
  [Fintype QZ] [DecidableEq QZ]

/-- A Pauli operator `X^a Z^b` annihilates no nonzero vector: its square is a sign. -/
theorem W_mulVec_ne_zero (a b : P → F2) {χ : (P → F2) → ℂ} (hχ : χ ≠ 0) : W a b *ᵥ χ ≠ 0 := by
  intro h
  apply hχ
  have h2 : W a b * W a b = F2.sign ℂ (b ⬝ᵥ a) • (1 : Matrix (P → F2) (P → F2) ℂ) := by
    rw [W_mul_W, F2.vec_add_self, F2.vec_add_self, W_zero]
  have h3 := congrArg (W a b *ᵥ ·) h
  simp only [Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero, Matrix.smul_mulVec,
    Matrix.one_mulVec] at h3
  exact (smul_eq_zero.mp h3).resolve_left (left_ne_zero_of_mul_eq_one (F2.sign_mul_self (R :=
    ℂ)  _))

omit [DecidableEq QZ] in
/-- **Some outcome of a joint check measurement does not annihilate a nonzero vector**: the
projectors of all outcomes sum to the identity. -/
theorem exists_M_mulVec_ne_zero (HZ : Matrix QZ P F2) (HX : Matrix QX P F2)
    {χ : (P → F2) → ℂ} (hχ : χ ≠ 0) : ∃ r r', M HZ HX r r' *ᵥ χ ≠ 0 := by
  classical
  by_contra h
  push Not at h
  apply hχ
  have hsum := congrArg (· *ᵥ χ) (sum_M HZ HX)
  simp only [Matrix.one_mulVec, Matrix.sum_mulVec] at hsum
  rw [← hsum]
  exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun r' _ => h r r'

end Joint

namespace Growth

variable {P : Type} [Fintype P] [DecidableEq P] {QX QZ : Type} [Fintype QX] [DecidableEq QX]
  [Fintype QZ] [DecidableEq QZ] (G : Growth P QX QZ) {T : ℕ}

/-- **A noisy growth step ends in the grown code** on every run: the readout after the last
round is perfect and the decoders are consistent, so on the input subspace every Kraus operator
lands in the code space of the grown code, whether or not a decoder fails. -/
theorem kraus_mem_space (decX : Decoder (prob G.HZ G.oldZ G.zL T))
    (decZ : Decoder (prob G.HX G.oldX G.xL T)) (hX : decX.IsConsistent)
    (hZ : decZ.IsConsistent) (fX : FrameDem.Fault P QZ T → F2) (fZ : FrameDem.Fault P QX T → F2)
    (oZ : Fin (T + 1) → QZ → F2) (oX : Fin (T + 1) → QX → F2) (wZ : QZ → F2) (wX : QX → F2)
    {ψ : (P → F2) → ℂ} (hψ : ψ ∈ G.Sin) :
    G.kraus decX decZ fX fZ oZ oX wZ wX *ᵥ ψ ∈ G.space := by
  obtain ⟨c, hR, hcons⟩ := G.rounds_eq fX fZ oZ oX (Fin.last T)
  set sZ := G.sZ0 fX oZ
  set sX := G.sX0 fZ oX
  set cX := corr G.HZ G.oldZ G.zL G.gZ decX oZ wZ
  set cZ := corr G.HX G.oldX G.xL G.gX decZ oX wX
  set dl := FrameDem.data fX (Fin.last (T + 1))
  set el := FrameDem.data fZ (Fin.last (T + 1))
  set A := FrameDem.acc fX (Fin.last T).castSucc
  set F := FrameDem.final fX
  set E := FrameDem.final fZ
  have hK : G.kraus decX decZ fX fZ oZ oX wZ wX = (c * F2.sign ℂ (el ⬝ᵥ A)) • (W cX cZ * (W F E *
      (if wZ + G.HZ *ᵥ F = sZ ∧ wX + G.HX *ᵥ E = sX then M G.HZ G.HX sZ sX else 0))) := by
    rw [kraus, hR, Matrix.mul_smul, ← mul_assoc (W dl el), W_mul_W, acc_final, acc_final,
      smul_mul_assoc]
    simp only [Matrix.mul_smul, smul_smul]
    rw [← mul_assoc (M _ _ wZ wX), M_mul_W, mul_assoc, M_mul_M G.orth]
    split_ifs with h
    · rw [h.1, h.2]
    · rfl
  by_cases hw : wZ + G.HZ *ᵥ F = sZ ∧ wX + G.HX *ᵥ E = sX
  swap
  · rw [hK, ite_eq_right hw]
    simp
  by_cases hc : c = 0
  · rw [hK, hc]
    simp
  by_cases hold : (∀ c, G.oldZ c = true → sZ c = 0) ∧ (∀ c, G.oldX c = true → sX c = 0)
  swap
  · rw [hK, ite_eq_left hw, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      G.M_mulVec_Sin hψ, ite_eq_right hold]
    simp
  have hc' := hcons hc
  have hrX := corr_syndrome G.HZ G.oldZ G.zL G.gZ G.gZ_syn decX hX fX oZ wZ sZ hold.1
    (fun j => (hc' j (Fin.le_last j)).1) hw.1
  have hrZ := corr_syndrome G.HX G.oldX G.xL G.gX G.gX_syn decZ hZ fZ oX wX sX hold.2
    (fun j => (hc' j (Fin.le_last j)).2) hw.2
  rw [hK, ite_eq_left hw, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    G.M_mulVec_Sin hψ, ite_eq_left hold, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    W_mul_W, smul_mul_assoc, W_mul_W, smul_smul, Matrix.smul_mulVec, smul_smul]
  exact G.space.smul_mem _ (G.W_mulVec_mem hrX hrZ (G.proj_mem ψ))

omit [DecidableEq QZ] in
/-- `a + b + c + c + b = a` for binary vectors. -/
theorem add_add_add_add_self {κ : Type*} (a b c : κ → F2) : a + b + c + c + b = a := by
  rw [add_assoc (a + b) c c, F2.vec_add_self, add_zero, add_assoc, F2.vec_add_self, add_zero]

omit [DecidableEq QZ] in
/-- **Reports matching a fault history.** If the report of every round is the outcome `sZ`,
`sX` shifted by the syndrome of the accumulated errors and by the flips, the noisy rounds are a
nonzero multiple of the accumulated errors after the measurement with outcomes `sZ`, `sX`. -/
theorem rounds_eq_of_reports (fX : FrameDem.Fault P QZ T → F2)
    (fZ : FrameDem.Fault P QX T → F2) {oZ : Fin (T + 1) → QZ → F2} {oX : Fin (T + 1) → QX → F2}
    {sZ : QZ → F2} {sX : QX → F2}
    (hoZ : ∀ j, oZ j = sZ + G.HZ *ᵥ FrameDem.acc fX j.castSucc + FrameDem.flip fX j)
    (hoX : ∀ j, oX j = sX + G.HX *ᵥ FrameDem.acc fZ j.castSucc + FrameDem.flip fZ j)
    (i : Fin (T + 1)) :
    ∃ ε : ℂ, ε ≠ 0 ∧ G.rounds fX fZ oZ oX i =
      ε • (W (FrameDem.acc fX i.castSucc) (FrameDem.acc fZ i.castSucc) * M G.HZ G.HX sZ sX) := by
  induction i using Fin.induction with
  | zero =>
    refine ⟨1, one_ne_zero, ?_⟩
    simp only [rounds, Fin.induction_zero, round, one_smul, Fin.castSucc_zero, FrameDem.acc_zero,
      hoZ, hoX]
    rw [M_mul_W, add_add_add_add_self, add_add_add_add_self]
  | succ j ih =>
    obtain ⟨ε, hε, hR⟩ := ih
    have hstep : G.rounds fX fZ oZ oX j.succ = G.round fX fZ oZ oX j.succ *
        G.rounds fX fZ oZ oX j.castSucc := by
      simp only [rounds, Fin.induction_succ]
    refine ⟨ε * F2.sign ℂ (FrameDem.data fZ j.succ.castSucc ⬝ᵥ
      FrameDem.acc fX j.castSucc.castSucc), mul_ne_zero hε
      (left_ne_zero_of_mul_eq_one (F2.sign_mul_self (R := ℂ) _)), ?_⟩
    rw [hstep, hR, round, Matrix.mul_smul, mul_assoc, ← mul_assoc (W _ _), W_mul_W,
      smul_mul_assoc, Matrix.mul_smul, ← mul_assoc, M_mul_W, mul_assoc, M_mul_M G.orth,
      ← FrameDem.acc_succ, ← FrameDem.acc_succ, hoZ, hoX, add_add_add_add_self,
        add_add_add_add_self,
      ite_eq_left ⟨rfl, rfl⟩, smul_smul]

/-- **Some record of a noisy growth step does not annihilate a nonzero vector**, whatever the
faults: reports matching the faults after an outcome of the first round that does not
annihilate the vector, then a readout that does not annihilate the result. -/
theorem exists_kraus_mulVec_ne_zero (decX : Decoder (prob G.HZ G.oldZ G.zL T))
    (decZ : Decoder (prob G.HX G.oldX G.xL T)) (fX : FrameDem.Fault P QZ T → F2)
    (fZ : FrameDem.Fault P QX T → F2) {χ : (P → F2) → ℂ} (hχ : χ ≠ 0) :
    ∃ (oZ : Fin (T + 1) → QZ → F2) (oX : Fin (T + 1) → QX → F2) (wZ : QZ → F2) (wX : QX → F2),
      G.kraus decX decZ fX fZ oZ oX wZ wX *ᵥ χ ≠ 0 := by
  obtain ⟨sZ, sX, hs⟩ := exists_M_mulVec_ne_zero G.HZ G.HX hχ
  set oZ : Fin (T + 1) → QZ → F2 := fun j =>
    sZ + G.HZ *ᵥ FrameDem.acc fX j.castSucc + FrameDem.flip fX j
  set oX : Fin (T + 1) → QX → F2 := fun j =>
    sX + G.HX *ᵥ FrameDem.acc fZ j.castSucc + FrameDem.flip fZ j
  obtain ⟨ε, hε, hR⟩ := G.rounds_eq_of_reports fX fZ (oZ := oZ) (oX := oX) (fun _ => rfl)
    (fun _ => rfl) (Fin.last T)
  have hχ₁ : W (FrameDem.data fX (Fin.last (T + 1))) (FrameDem.data fZ (Fin.last (T + 1))) *ᵥ
      (G.rounds fX fZ oZ oX (Fin.last T) *ᵥ χ) ≠ 0 := by
    rw [hR, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
    exact smul_ne_zero hε (W_mulVec_ne_zero _ _ (W_mulVec_ne_zero _ _ hs))
  obtain ⟨wZ, wX, hw⟩ := exists_M_mulVec_ne_zero G.HZ G.HX hχ₁
  refine ⟨oZ, oX, wZ, wX, ?_⟩
  rw [kraus, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact W_mulVec_ne_zero _ _ hw

end Growth

end CodeGrowth

namespace SurfaceGrowth

/-- **A growth stage maps code states to code states** on every run: each of its two merges
ends in the code space of its grown patch. -/
theorem Stage.op_mem {m m' T : ℕ} {Ω : Type*} {h : m ≤ m'} (S : Stage Ω m m' T h) (ω : Ω)
    {φ : (Qubit m m → F2) → ℂ} (hφ : φ ∈ (rect m m).space) :
    S.gadget.op ω *ᵥ φ ∈ (rect m' m').space := by
  simp only [Stage.gadget, CodeGrowth.Gadget.comp, CodeGrowth.Gadget.ofIdeal,
    CodeGrowth.Growth.step, ← Matrix.mulVec_mulVec]
  exact (G₂ h).kraus_mem_space _ _ S.hX₂.1 S.hZ₂.1 _ _ _ _ _ _
    (prep₂_mem h ((G₁ h).kraus_mem_space _ _ S.hX₁.1 S.hZ₁.1 _ _ _ _ _ _ (prep₁_mem h hφ)))

/-- **A noisy growth maps code states to code states** on every run. -/
theorem NoisyGrowth.op_mem {Ω : Type*} (G : NoisyGrowth Ω) (ω : Ω) :
    ∀ K, ∀ φ ∈ (rect (G.m 0) (G.m 0)).space, G.op K ω *ᵥ φ ∈ (rect (G.m K) (G.m K)).space
  | 0, φ, hφ => by simpa [NoisyGrowth.op] using hφ
  | K + 1, φ, hφ => by
    rw [NoisyGrowth.op, ← Matrix.mulVec_mulVec]
    exact (G.stage K).op_mem ω (op_mem G ω K φ hφ)

end SurfaceGrowth

namespace SurfaceComputation

open SurfaceGrowth CodeGrowth SurfaceDelivery LatticeSurgery

/-- The fault slots of stage `k` of linear growth: `X` and `Z` faults of the first merge (to
the `(k + 2) × (k + 1)` patch) and of the second merge (to the `(k + 2) × (k + 2)` patch). -/
abbrev StageSlot (k : ℕ) : Type :=
  FrameDem.Fault (Qubit (k + 2) (k + 1)) (RZ (k + 2) (k + 1)) (k + 1) ⊕
    FrameDem.Fault (Qubit (k + 2) (k + 1)) (RX (k + 2) (k + 1)) (k + 1) ⊕
    FrameDem.Fault (Qubit (k + 2) (k + 2)) (RZ (k + 2) (k + 2)) (k + 1) ⊕
    FrameDem.Fault (Qubit (k + 2) (k + 2)) (RX (k + 2) (k + 2)) (k + 1)

/-- The records of one merge of growth onto the `a × b` patch over `T + 1` rounds: the reports
of the `Z` and `X` checks in every round and the perfect readouts. -/
abbrev MergeRec (a b T : ℕ) : Type :=
  (Fin (T + 1) → RZ a b → F2) × (Fin (T + 1) → RX a b → F2) × (RZ a b → F2) × (RX a b → F2)

/-- The records of a merge are finitely many. -/
instance (a b T : ℕ) : Fintype (MergeRec a b T) := by
  unfold MergeRec
  infer_instance

/-- The records of stage `k` of linear growth: those of its two merges. -/
abbrev StageRec (k : ℕ) : Type :=
  MergeRec (k + 2) (k + 1) (k + 1) × MergeRec (k + 2) (k + 2) (k + 1)

open Classical in
/-- Equality of the records of a stage is decidable. -/
noncomputable instance (k : ℕ) : DecidableEq (StageRec k) := Classical.decEq _

open Classical in
/-- Equality of the fault slots of a stage is decidable. -/
noncomputable instance (k : ℕ) : DecidableEq (StageSlot k) := Classical.decEq _

/-- The fault slots of the growth over `K` stages. -/
abbrev LeafSlot (K : ℕ) : Type := Σ k : Fin K, StageSlot k.val

/-- The records of the growth over `K` stages. -/
abbrev LeafRec (K : ℕ) : Type := (k : Fin K) → StageRec k.val

/-- The records of the growth are finitely many. -/
instance (K : ℕ) : Fintype (LeafRec K) := Pi.instFintype

open Classical in
/-- Equality of the records of the growth is decidable. -/
noncomputable instance (K : ℕ) : DecidableEq (LeafRec K) := Classical.decEq _

/-- The faulty slots of stage `k` among a set of faulty slots of the growth. -/
noncomputable def stageFaults {K : ℕ} (k : Fin K) (F : Finset (LeafSlot K)) :
    Finset (StageSlot k.val) :=
  univ.filter fun s => (⟨k, s⟩ : LeafSlot K) ∈ F

/-- **Stage `k` of the growth over `K` stages**, with minimum-weight decoders: its fault
locations and records are read off the fault set and the record of the whole growth (no fault
and zero records for `k ≥ K`, a stage that is never run). -/
noncomputable def leafStage (K k : ℕ) :
    Stage (Finset (LeafSlot K) × LeafRec K) (k + 1) (k + 2) (k + 1) (by omega) :=
  if h : k < K then
    Stage.minWeight (by omega)
      (fun θ => univ.filter fun s => Sum.inl s ∈ stageFaults ⟨k, h⟩ θ.1)
      (fun θ => univ.filter fun s => Sum.inr (Sum.inl s) ∈ stageFaults ⟨k, h⟩ θ.1)
      (fun θ => univ.filter fun s => Sum.inr (Sum.inr (Sum.inl s)) ∈ stageFaults ⟨k, h⟩ θ.1)
      (fun θ => univ.filter fun s => Sum.inr (Sum.inr (Sum.inr s)) ∈ stageFaults ⟨k, h⟩ θ.1)
      (fun θ => (θ.2 ⟨k, h⟩).1.1) (fun θ => (θ.2 ⟨k, h⟩).1.2.1)
      (fun θ => (θ.2 ⟨k, h⟩).1.2.2.1) (fun θ => (θ.2 ⟨k, h⟩).1.2.2.2)
      (fun θ => (θ.2 ⟨k, h⟩).2.1) (fun θ => (θ.2 ⟨k, h⟩).2.2.1)
      (fun θ => (θ.2 ⟨k, h⟩).2.2.2.1) (fun θ => (θ.2 ⟨k, h⟩).2.2.2.2)
  else
    Stage.minWeight (by omega) (fun _ => ∅) (fun _ => ∅) (fun _ => ∅) (fun _ => ∅)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0)

/-- The embedding of the fault slots of stage `k` into the fault slots of the growth. -/
def stageEmb {K : ℕ} (k : Fin K) : StageSlot k.val ↪ LeafSlot K :=
  Function.Embedding.sigmaMk (β := fun k : Fin K => StageSlot k.val) k

/-- **The faults of each stage sit on faulty slots of the growth**: the fault locations of the
four decoding problems of stage `k` are the faulty slots of stage `k`. -/
theorem leafStage_sound {K : ℕ} (k : Fin K) (θ : Finset (LeafSlot K) × LeafRec K) :
    ((leafStage K k.val).locX₁ θ).map (Function.Embedding.inl.trans (stageEmb k)) ⊆ θ.1 ∧
      ((leafStage K k.val).locZ₁ θ).map
        ((Function.Embedding.inl.trans Function.Embedding.inr).trans (stageEmb k)) ⊆ θ.1 ∧
      ((leafStage K k.val).locX₂ θ).map
        (((Function.Embedding.inl.trans Function.Embedding.inr).trans
          Function.Embedding.inr).trans (stageEmb k)) ⊆ θ.1 ∧
      ((leafStage K k.val).locZ₂ θ).map
        (((Function.Embedding.inr.trans Function.Embedding.inr).trans
          Function.Embedding.inr).trans (stageEmb k)) ⊆ θ.1 := by
  rw [leafStage, dite_eq_left k.isLt]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · intro x hx
    simp only [Stage.minWeight, stageFaults, mem_map, mem_filter, mem_univ, true_and] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    exact hs

/-- The linear growth over `K` stages read off a fault set and a record. -/
noncomputable def leafGrowth (K : ℕ) : NoisyGrowth (Finset (LeafSlot K) × LeafRec K) :=
  NoisyGrowth.linear (leafStage K)

/-- **The grown raw state**: the raw state `(rect 1 1).magic α β` grown by `K` noisy stages to
the `(K + 1) × (K + 1)` patch, for the faulty slots `F` and the record `r`. -/
noncomputable def leafVec (K : ℕ) (α β : ℂ) (F : Finset (LeafSlot K)) (r : LeafRec K) :
    (SurfaceQubit (K + 1) → F2) → ℂ :=
  (leafGrowth K).op K (F, r) *ᵥ (rect 1 1).magic α β

/-- The total squared norm of the grown states for the faulty slots `F`. -/
noncomputable def leafNorm (K : ℕ) (α β : ℂ) (F : Finset (LeafSlot K)) : ℝ :=
  ∑ r, vecNormSq (leafVec K α β F r)

/-- **Stage `k` of the growth on its own**, with minimum-weight decoders: its fault locations
and records are read off a fault set and a record of this stage only. -/
noncomputable def soloStage (k : ℕ) :
    Stage (Finset (StageSlot k) × StageRec k) (k + 1) (k + 2) (k + 1) (by omega) :=
  Stage.minWeight (by omega)
    (fun θ => univ.filter fun s => Sum.inl s ∈ θ.1)
    (fun θ => univ.filter fun s => Sum.inr (Sum.inl s) ∈ θ.1)
    (fun θ => univ.filter fun s => Sum.inr (Sum.inr (Sum.inl s)) ∈ θ.1)
    (fun θ => univ.filter fun s => Sum.inr (Sum.inr (Sum.inr s)) ∈ θ.1)
    (fun θ => θ.2.1.1) (fun θ => θ.2.1.2.1) (fun θ => θ.2.1.2.2.1) (fun θ => θ.2.1.2.2.2)
    (fun θ => θ.2.2.1) (fun θ => θ.2.2.2.1) (fun θ => θ.2.2.2.2.1) (fun θ => θ.2.2.2.2.2)

/-- Stage `k < K` of the growth acts as stage `k` on its own, on the faulty slots and the record
of stage `k`. -/
theorem leafStage_op {K k : ℕ} (h : k < K) (F : Finset (LeafSlot K)) (r : LeafRec K) :
    (leafStage K k).gadget.op (F, r) =
      (soloStage k).gadget.op (stageFaults ⟨k, h⟩ F, r ⟨k, h⟩) := by
  rw [leafStage, dite_eq_left h]
  rfl

/-- **Some record of a stage does not annihilate a nonzero vector**, whatever its faults: a
record of the first merge that does not annihilate the prepared vector, then one of the second
merge. -/
theorem exists_soloStage_op_ne_zero (k : ℕ) (G : Finset (StageSlot k))
    {χ : (Qubit (k + 1) (k + 1) → F2) → ℂ} (hχ : χ ≠ 0) :
    ∃ s : StageRec k, (soloStage k).gadget.op (G, s) *ᵥ χ ≠ 0 := by
  have hk : k + 1 ≤ k + 2 := by omega
  obtain ⟨oZ₁, oX₁, wZ₁, wX₁, h₁⟩ := (G₁ hk).exists_kraus_mulVec_ne_zero
    (DistProblem.minWeightDecoder _) (DistProblem.minWeightDecoder _)
    (F2.indicator (univ.filter fun s => Sum.inl s ∈ G))
    (F2.indicator (univ.filter fun s => Sum.inr (Sum.inl s) ∈ G))
    (prep_ne_zero (emb₁ hk) false hχ)
  obtain ⟨oZ₂, oX₂, wZ₂, wX₂, h₂⟩ := (G₂ hk).exists_kraus_mulVec_ne_zero
    (DistProblem.minWeightDecoder _) (DistProblem.minWeightDecoder _)
    (F2.indicator (univ.filter fun s => Sum.inr (Sum.inr (Sum.inl s)) ∈ G))
    (F2.indicator (univ.filter fun s => Sum.inr (Sum.inr (Sum.inr s)) ∈ G))
    (prep_ne_zero (emb₂ hk) true h₁)
  refine ⟨((oZ₁, oX₁, wZ₁, wX₁), (oZ₂, oX₂, wZ₂, wX₂)), ?_⟩
  simp only [soloStage, Stage.minWeight, Stage.gadget, Gadget.comp, Gadget.ofIdeal, Growth.step,
    ← Matrix.mulVec_mulVec]
  exact h₂

/-- **The first `j` stages of the growth depend only on the records of stages `< j`.** -/
theorem leafGrowth_op_congr {K : ℕ} (F : Finset (LeafSlot K)) :
    ∀ j ≤ K, ∀ r r' : LeafRec K, (∀ k : Fin K, k.val < j → r k = r' k) →
      (leafGrowth K).op j (F, r) = (leafGrowth K).op j (F, r')
  | 0, _, _, _, _ => rfl
  | j + 1, hj, r, r', h => by
    have hk : j < K := by omega
    have e : ((leafGrowth K).stage j).gadget.op (F, r) =
        ((leafGrowth K).stage j).gadget.op (F, r') := by
      change (leafStage K j).gadget.op (F, r) = (leafStage K j).gadget.op (F, r')
      rw [leafStage_op hk, leafStage_op hk, h ⟨j, hk⟩ (by simp)]
    change ((leafGrowth K).stage j).gadget.op (F, r) * (leafGrowth K).op j (F, r) =
      ((leafGrowth K).stage j).gadget.op (F, r') * (leafGrowth K).op j (F, r')
    rw [e, leafGrowth_op_congr F j (by omega) r r' fun k hk' => h k (by omega)]

/-- **Some record of the first `j` stages of the growth does not annihilate a nonzero
vector**, whatever the faults: the records are chosen stage by stage. -/
theorem exists_leafGrowth_op_ne_zero {K : ℕ} (F : Finset (LeafSlot K))
    {ψ : (Qubit ((leafGrowth K).m 0) ((leafGrowth K).m 0) → F2) → ℂ} (hψ : ψ ≠ 0) :
    ∀ j ≤ K, ∃ r : LeafRec K, (leafGrowth K).op j (F, r) *ᵥ ψ ≠ 0
  | 0, _ => ⟨0, by simpa [NoisyGrowth.op] using hψ⟩
  | j + 1, hj => by
    have hk : j < K := by omega
    obtain ⟨r, hr⟩ := exists_leafGrowth_op_ne_zero F hψ j (by omega)
    obtain ⟨s, hs⟩ := exists_soloStage_op_ne_zero j (stageFaults ⟨j, hk⟩ F) hr
    refine ⟨Function.update r ⟨j, hk⟩ s, ?_⟩
    have e : ((leafGrowth K).stage j).gadget.op (F, Function.update r ⟨j, hk⟩ s) =
        (soloStage j).gadget.op (stageFaults ⟨j, hk⟩ F, s) := by
      change (leafStage K j).gadget.op _ = _
      rw [leafStage_op hk, Function.update_self]
    change (((leafGrowth K).stage j).gadget.op _ * (leafGrowth K).op j _) *ᵥ ψ ≠ 0
    rw [← Matrix.mulVec_mulVec, e, leafGrowth_op_congr F j (by omega) _ r fun k hk' =>
      Function.update_of_ne (fun e => by simp [e] at hk') _ _]
    exact hs

/-- A nonzero vector has positive squared norm. -/
theorem vecNormSq_pos {V : Type*} [Fintype V] {ψ : V → ℂ} (h : ψ ≠ 0) : 0 < vecNormSq ψ := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun v _ => Complex.normSq_nonneg _)
    ⟨v, mem_univ _, Complex.normSq_pos.mpr hv⟩

/-- **The growth is a complete instrument up to a positive mass**: the total squared norm of
the grown states does not vanish, for any fault set, as soon as the raw state does not. -/
theorem leafNorm_pos (K : ℕ) {α β : ℂ} (hαβ : (α, β) ≠ (0, 0)) (F : Finset (LeafSlot K)) :
    0 < leafNorm K α β F := by
  obtain ⟨r, hr⟩ := exists_leafGrowth_op_ne_zero F ((rect 1 1).magic_ne_zero hαβ) K le_rfl
  exact Finset.sum_pos' (fun r _ => vecNormSq_nonneg _) ⟨r, mem_univ _, vecNormSq_pos hr⟩

/-- **The grown states are code states**: every merge ends with perfect readouts of both check
types and the corrections of consistent decoders. -/
theorem leafVec_mem (K : ℕ) (α β : ℂ) (F : Finset (LeafSlot K)) (r : LeafRec K) :
    leafVec K α β F r ∈ (surfaceCode (K + 1)).toStabCode.codeSpace :=
  rect_space_le ((leafGrowth K).op_mem (F, r) K _ ((rect 1 1).magic_mem α β))

/-- **A bad growth is witnessed** with weight `injWeight 0 p`, independent of `K`. -/
theorem leaf_witnessed (K : ℕ) (α β : ℂ) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) :
    Witnessed (fun θ : Finset (LeafSlot K) × LeafRec K => θ.1) (fun _ => p) Finset.univ
      ((leafGrowth K).Bad K (fun _ => (rect 1 1).magic α β) α β) (injWeight 0 p) := by
  have hr' : 2 * Real.exp 1 * (20 : ℕ) * Real.sqrt p < 1 := by push_cast; linarith
  have h2 := Witnessed.biUnion (path := fun θ : Finset (LeafSlot K) × LeafRec K => θ.1)
    (ρ := fun _ => p) (fun _ => hp) (univ : Finset (Fin K))
    (E := fun k => (leafStage K k.val).gadget.fails)
    (b := fun k => clusterBound (Stage.vol (k + 1) (k + 2) (k + 1)) 20 (k + 1 + 1) p)
    fun k _ => (leafStage K k.val).witnessed _ _ _ _ hp (by exact_mod_cast hr')
      (fun θ => (leafStage_sound k θ).1) (fun θ => (leafStage_sound k θ).2.1)
      (fun θ => (leafStage_sound k θ).2.2.1) (fun θ => (leafStage_sound k θ).2.2.2)
  refine h2.mono (subset_univ _) (fun θ hθ => ?_) ?_
  · rcases (leafGrowth K).bad_imp (path := fun θ : Finset (LeafSlot K) × LeafRec K => θ.1) K _
      α β ∅ (fun _ _ => rfl) θ hθ with h | ⟨k, hk, hf⟩
    · simp at h
    · exact ⟨⟨k, mem_range.mp hk⟩, mem_univ _, hf⟩
  · have ha := ComposableFT.sum_clusterBound_le K 20 (by norm_num) (N₀ := 0)
      (fun k => (Stage.vol (k + 1) (k + 2) (k + 1) : ℝ)) (fun k => k + 1 + 1) hp
      (by norm_num : (0 : ℝ) ≤ 384) (by exact_mod_cast hr) (fun _ _ => by positivity)
      (fun k _ => vol_linear k) (fun k _ => le_rfl)
    have hsum : ∑ k : Fin K, clusterBound (Stage.vol (k + 1) (k + 2) (k + 1)) 20 (k + 1 + 1) p =
        ∑ k ∈ range K, clusterBound (Stage.vol (k + 1) (k + 2) (k + 1)) 20 (k + 1 + 1) p :=
      Fin.sum_univ_eq_sum_range (fun k => clusterBound (Stage.vol (k + 1) (k + 2) (k + 1)) 20
        (k + 1 + 1) p) K
    unfold injWeight
    push_cast at ha hsum ⊢
    linarith

/-- **Every encoded state of the full patch is a magic vector of the rectangular patch**:
amplitudes `α`, `β` with `(rect m m).magic α β = patchState m v`. -/
theorem exists_rect_magic_eq (m : ℕ) (v : F2 → ℂ) :
    ∃ α β : ℂ, (rect m m).magic α β = patchState m v := by
  set C := rect m m
  have hli : LinearIndependent ℂ ![C.ket0, shift C.xL *ᵥ C.ket0] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_contra hne
    exact C.magic_ne_zero (fun h => hne (Prod.mk.inj h)) hst
  have hle : Submodule.span ℂ (Set.range ![C.ket0, shift C.xL *ᵥ C.ket0]) ≤
      (surfaceCode m).toStabCode.codeSpace := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact rect_space_le C.ket0_mem
    · exact rect_space_le (C.shift_xL_mem C.ket0_mem)
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [StabCode.finrank_codeSpace, numLogical_surfaceCode, finrank_span_eq_card hli]
    simp)
  have hmem := patchState_mem m v
  rw [← heq, Matrix.range_cons_cons_empty] at hmem
  obtain ⟨α, β, h⟩ := Submodule.mem_span_pair.mp hmem
  exact ⟨α, β, h⟩

/-- The amplitudes encoding a unit vector are not both zero. -/
theorem rect_magic_ne_zero {m : ℕ} {v : F2 → ℂ} (hv : vecNormSq v = 1) {α β : ℂ}
    (h : (rect m m).magic α β = patchState m v) : (α, β) ≠ (0, 0) := by
  intro hαβ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hαβ
  have h0 : patchState m v = 0 := by
    rw [← h]
    simp [Code.magic]
  have hv0 : v = 0 := by
    funext a
    have := congrArg (fun ψ => star ((surfaceLogicalBlock m).ket a) ⬝ᵥ ψ) h0
    simpa [patchState, dotProduct_sum, dotProduct_smul,
      (surfaceLogicalBlock m).star_ket_dotProduct] using this
  rw [hv0, vecNormSq_zero] at hv
  exact zero_ne_one hv

/-- **The leaf source**: the grown raw state, normalized, as a source of `patchState (K + 1) v`
when the raw amplitudes `α`, `β` encode `v` on the full patch. It fails when the grown state is
not a multiple of the target. -/
noncomputable def leafSource (K : ℕ) (v : F2 → ℂ) (hv : vecNormSq v = 1) (α β : ℂ)
    (hαβ : (rect (K + 1) (K + 1)).magic α β = patchState (K + 1) v) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) :
    PatchSource (K + 1) v p (injWeight 0 p) where
  Slot := LeafSlot K
  Rec := LeafRec K
  out F r := (((Real.sqrt (leafNorm K α β F) : ℝ) : ℂ)⁻¹) • leafVec K α β F r
  complete F := by
    have hpos := leafNorm_pos K (rect_magic_ne_zero hv hαβ) F
    simp_rw [vecNormSq_smul, Complex.normSq_inv, Complex.normSq_ofReal,
      Real.mul_self_sqrt hpos.le, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (a := leafNorm K α β F) hpos.ne'
  mem F r := Submodule.smul_mem _ _ (leafVec_mem K α β F r)
  fails := (leafGrowth K).Bad K (fun _ => (rect 1 1).magic α β) α β
  witnessed := leaf_witnessed K α β hp hr
  law F r h := by
    obtain ⟨c, hc⟩ := not_not.mp h
    refine ⟨((Real.sqrt (leafNorm K α β F) : ℝ) : ℂ)⁻¹ * c, ?_⟩
    change _ • ((leafGrowth K).op K (F, r) *ᵥ (rect 1 1).magic α β) = _
    rw [hc]
    exact (smul_smul _ _ ((rect (K + 1) (K + 1)).magic α β)).trans (congrArg _ hαβ)

end SurfaceComputation

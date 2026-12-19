/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.GadCoh
import FTQCSkel.FT.MFUniversal.TwoLevel

/-!
# One level reduction with two codes, the error correction of the bits up to phases

`FTQCSkel.FT.MFUniversal.TwoLevel` proves one level of the threshold theorem for circuits with
classical wires from gadgets that are correct (`WGad.Correct`), where the EC gadget of a block
holding a bit must satisfy the ECCP with the logical identity. No EC gadget made of classical
gates does: its locations read the bits, and a location that is ideal up to operators diagonal
in the bits it reads may apply a phase depending on the encoded bit (Gottesman, Section 15.3.1,
p. 287: phase errors on the classical data do not matter, and the classical code does not
correct them).

This file repeats the level reduction with the hypothesis that can be satisfied
(`WGad.CorrectD`): the EC gadget of a block of bits satisfies the ECRP and the ECCP up to
operators diagonal in the encoded bit (`BlockCode.IsECd`). The ideal channel of every location
reads the bits it acts on (`WLoc.clProj_mul_fam_mem_span`), so good rectangles are still
correct up to the labels.

## Main definitions

* `WGad.CorrectD`: the gadgets are correct, the EC gadgets of the bits up to phases.
* `WSpec.simPWX`, `WSpec.simRealWX`, `WSpec.cohLevelD`.

## Main statements

* `WGad.Correct.correctD`, `WLoc.clProj_mul_fam_mem_span`.
* `WSpec.levelReduces_ftD`, `WSpec.statDist_le_ftD`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Definitions 10.2, 10.3, 10.5,
10.6, 10.17, 10.18, Theorems 10.4, 14.1, 14.6, eq. (14.49), Lemma 14.5.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace WGad

variable {W X : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] (G : WGad W X)

/-- **The gadgets are correct for the codes `Wc` with at most `t` faults, the EC gadgets of
the bits up to phases** (Gottesman, Definitions 10.10, 10.11, 10.17, 10.18 with
Section 15.3.1): as `WGad.Correct`, except that the chain of the locations of the EC gadget of
a block of bits satisfies the ECRP and the ECCP up to operators diagonal in the encoded bit;
the EC gadget of a block of a qubit satisfies the ECRP and the ECCP. -/
structure CorrectD {Rb : Type} [Fintype Rb] [DecidableEq Rb] (Wc : WCode X Rb) (bit : W → Bool)
    (dom : Set (WLoc W)) (t : ℕ) : Prop where
  ec : ∀ (b : Bool) {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : X → Eb)
    (f : ℕ → KFam ((X → F2) × (X → Eb))) (a0 : ℕ) (F : Finset ℕ),
    (∀ l < G.N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (G.ec b l).supp) →
    (∀ l < G.N, l ∉ F → KFam.CohIdealOn (G.ec b l).fam (f (a0 + l))) →
    ∀ p, ((Wc.code b).envExt (X → Eb) e₀).IsECd t ((KFam.chain f a0 G.N).op p) F.card ∧
      (b = false →
        ((Wc.code b).envExt (X → Eb) e₀).IsECb t ((KFam.chain f a0 G.N).op p) F.card)
  gad : ∀ k ∈ dom, ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e : W × X → Eb)
    (f : ℕ → KFam ((W × X → F2) × (W × X → Eb))) (a0 : ℕ) (F : Finset ℕ),
    (∀ l ≤ G.M, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (G.gad k l).supp) →
    (∀ l ≤ G.M, l ∉ F → KFam.CohIdealOn (G.gad k l).fam (f (a0 + l))) →
    ∀ p, BlockCode.IsGaCoh (Wc.codeE bit e) t k.supp k.fam
      (CompiledEC.gOp ((KFam.chain f a0 (G.M + 1)).op p)) F.card

variable {G} in
/-- Correct gadgets are correct with the EC gadgets of the bits up to phases. -/
theorem Correct.correctD {Rb : Type} [Fintype Rb] [DecidableEq Rb] {Wc : WCode X Rb}
    {bit : W → Bool} {dom : Set (WLoc W)} {t : ℕ} (h : G.Correct Wc bit dom t) :
    G.CorrectD Wc bit dom t :=
  ⟨fun b _ _ _ e₀ f a0 F h1 h2 p =>
    ⟨(h.ec b e₀ f a0 F h1 h2 p).isECd, fun _ => h.ec b e₀ f a0 F h1 h2 p⟩, h.gad⟩

end WGad

namespace WLoc

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **A projector on the values of the classical wires of `S`, times an operator whose
transitions all end in one value of these wires, is the operator or `0`**: if every nonzero
entry of `M` has a row `σ` agreeing with `v` on the bits of `S`, then `P_u M` is `M` (if `v`
agrees with `u` there) or `0`. -/
theorem clProj_mul_mem_span_of {bit : W → Bool} {S : Finset W} (u : W → F2)
    {M : Matrix (W → F2) (W → F2) ℂ} {sp : Submodule ℂ (Matrix (W → F2) (W → F2) ℂ)}
    (hM : M ∈ sp) (v : W → F2)
    (h : ∀ σ τ, M σ τ ≠ 0 → ∀ b ∈ S, bit b = true → σ b = v b) :
    BlockCode.clProj bit S u * M ∈ sp := by
  by_cases hP : ∀ b ∈ S, bit b = true → v b = u b
  · convert hM using 1
    ext σ τ
    rw [BlockCode.clProj, Matrix.diagonal_mul]
    by_cases h0 : M σ τ = 0
    · rw [h0, mul_zero]
    · rw [ite_eq_left fun b hb hbit => (h σ τ h0 b hb hbit).trans (hP b hb hbit), one_mul]
  · convert sp.zero_mem using 1
    ext σ τ
    rw [BlockCode.clProj, Matrix.diagonal_mul, Matrix.zero_apply]
    by_cases h0 : M σ τ = 0
    · rw [h0, mul_zero]
    · refine (ite_eq_right fun hp => hP fun b hb hbit => ?_).symm ▸ zero_mul _
      exact (h σ τ h0 b hb hbit).symm.trans (hp b hb hbit)

/-- A nonzero entry of a Kraus operator `U P_s` of a gate reading the wires of `D` is a nonzero
entry of `U` whose column has the value `s` on `D`. -/
theorem labFam_op_ne_zero {U : Matrix (W → F2) (W → F2) ℂ} {D : Finset W} {s : Lab D}
    {σ τ : W → F2} (h : (labFam U D).op s σ τ ≠ 0) : U σ τ ≠ 0 ∧ ∀ w ∈ D, τ w = s.val w := by
  change (U * projOn D s) σ τ ≠ 0 at h
  rw [projOn, Matrix.mul_diagonal] at h
  by_cases hs : labOf D τ = s
  · exact ⟨fun h0 => h (by rw [h0, zero_mul]), labOf_eq_iff.1 hs⟩
  · exact absurd (by rw [ite_eq_right hs, mul_zero]) h

omit [DecidableEq W] in
/-- A nonzero entry of the matrix of a map of basis states is a transition `τ ↦ f τ`. -/
theorem eq_of_permM_ne_zero {f : (W → F2) → W → F2} {σ τ : W → F2}
    (h : DepthOne.permM f σ τ ≠ 0) : σ = f τ := by
  by_contra hne
  exact h (by rw [DepthOne.permM_apply, ite_eq_right hne])

/-- **The ideal channel of a location reads the bits it acts on**: the projector on any values
of the bits of the location, after a Kraus operator of the location, is a combination of the
Kraus operators of the location (the operator itself or `0`). -/
theorem clProj_mul_fam_mem_span {bit : W → Bool} {k : WLoc W} (h : k.Ok bit) (u : W → F2)
    (g : k.fam.idx) :
    BlockCode.clProj bit k.supp u * k.fam.op g ∈ Submodule.span ℂ (Set.range k.fam.op) := by
  suffices hv : ∃ v : W → F2,
      ∀ σ τ, k.fam.op g σ τ ≠ 0 → ∀ b ∈ k.supp, bit b = true → σ b = v b by
    obtain ⟨v, hv⟩ := hv
    exact clProj_mul_mem_span_of u (Submodule.subset_span ⟨g, rfl⟩) v hv
  have hq : ∀ {S : Finset W}, (∀ w ∈ S, bit w = false) → ∀ b ∈ S, bit b = true → False :=
    fun hS b hb hbit => Bool.false_ne_true ((hS b hb).symm.trans hbit)
  cases k with
  | idle S => exact ⟨0, fun _ _ _ b hb hbit => (hq h b hb hbit).elim⟩
  | hold S =>
    refine ⟨g.val, fun σ τ h0 b hb _ => ?_⟩
    obtain ⟨h1, h2⟩ := labFam_op_ne_zero (U := 1) (D := S) (s := g) h0
    rw [← h2 b hb]
    by_contra hne
    exact h1 (Matrix.one_apply_ne fun e => hne (congrFun e b))
  | cnot a b =>
    refine ⟨0, fun _ _ _ w hw hbit => (hq (S := {a, b}) ?_ w hw hbit).elim⟩
    simp [h.2.1, h.2.2]
  | had a =>
    exact ⟨0, fun _ _ _ w hw hbit =>
      (hq (S := {a}) (fun w hw => Finset.mem_singleton.1 hw ▸ h) w hw hbit).elim⟩
  | prep S ζ => exact ⟨0, fun _ _ _ b hb hbit => (hq h.1 b hb hbit).elim⟩
  | reset c =>
    change Lab {c} at g
    refine ⟨0, fun σ τ h0 b hb _ => ?_⟩
    rw [Finset.mem_singleton.1 hb]
    by_contra hne
    replace hne : σ c ≠ 0 := hne
    refine h0 ?_
    change eraseOp {c} (fun s : Lab {c} => if s.val c = 0 then (1 : ℂ) else 0) g σ τ = 0
    simp only [eraseOp, of_apply]
    refine ite_eq_right_iff.2 fun _ => ite_eq_right fun h2 => hne ?_
    simpa [labOf] using h2
  | copy q c =>
    refine ⟨fun _ => g.val c + g.val q, fun σ τ h0 b hb hbit => ?_⟩
    obtain ⟨h1, h2⟩ := labFam_op_ne_zero (U := DepthOne.permM (cnotMap q c)) (D := {q, c})
      (s := g) h0
    have hb' : b = c := by
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact absurd (h.1.symm.trans hbit) Bool.false_ne_true
      · exact Finset.mem_singleton.1 hb
    subst hb'
    rw [eq_of_permM_ne_zero h1, cnotMap, Function.update_self, h2 b (by simp),
      h2 q (by simp)]
  | bgate S g' =>
    change Lab S at g
    refine ⟨(g' g).val, fun σ τ h0 b hb _ => ?_⟩
    obtain ⟨h1, h2⟩ := labFam_op_ne_zero (U := DepthOne.permM (bgMap S g')) (D := S)
      (s := g) h0
    rw [eq_of_permM_ne_zero h1, bgMap, ite_eq_left (show b ∈ S from hb), labOf_eq_iff.2 h2]
  | cpauli S q a b =>
    refine ⟨g.val, fun σ τ h0 w hw hbit => ?_⟩
    obtain ⟨h1, h2⟩ := labFam_op_ne_zero (D := S) (s := g) h0
    have hwS : w ∈ S := by
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact absurd (h.2.symm.trans hbit) Bool.false_ne_true
      · exact hw
    have hwq : w ≠ q := fun e => Bool.false_ne_true (h.2.symm.trans (e ▸ h.1 w hwS))
    rw [← h2 w hwS]
    by_contra hne
    exact h1 (by rw [ctl1, of_apply, ite_eq_right fun hc => hne (hc w hwq)])

end WLoc

namespace WSpec

section Real

variable {W X Rb : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Rb]
  [DecidableEq Rb] {n : ℕ} {Out : Type} {Ws : WSpec W n Out} {G : WGad W X} {Wc : WCode X Rb}
  {dom : Set (WLoc W)} {hG : G.WF Ws.bit dom} {hdom : ∀ j, Ws.kind j ∈ dom}
  {F' : Finset (Fin (Ws.ftN G + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : (Ws.ft G Wc hG hdom).circuit.CohLocalRealization (Ws.ft G Wc hG hdom).supp Eb F')
  {t : ℕ}

/-- **The gadget of every location satisfies the GPP and the GCP up to the labels** for the
codes of the wires with the environments in the syndrome registers, with as many faults as
faulty locations of the gadget. -/
theorem gadKW_admD (hC : G.CorrectD Wc Ws.bit dom t) (e : W × X → Eb) (j : Fin (n + 2))
    (a : (gadKW r j).idx) :
    BlockCode.IsGaCoh (Wc.codeE Ws.bit e) t (Ws.supp j) (Ws.circuit.gate j) ((gadKW r j).op a)
      (gadFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) j).card := by
  set Fs := gadFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) j
  have hpos : ∀ l (hl : l ≤ G.M), locRW r (FTIx.start Ws.supp G.N G.M j + l) =
      r.loc (FTIx.pos Ws.supp G.N G.M j (Sum.inl ⟨l, Nat.lt_succ_of_le hl⟩)) :=
    fun l hl => locRW_pos r j _ (by rw [FTIx.slotE_inl])
  have h := hC.gad (Ws.kind j) (hdom j) e (locRW r) (FTIx.start Ws.supp G.N G.M j)
    (Fs.map Fin.valEmbedding) (fun l hl => by
      rw [hpos l hl]
      exact isBlockLocal_loc_posW r j _) (fun l hl hF => by
      rw [hpos l hl]
      refine cohIdealOn_loc_posW r j _ fun hp => hF (Finset.mem_map.2 ⟨⟨l, by omega⟩, ?_, rfl⟩)
      simp only [Fs, gadFaults, mem_filter, mem_univ, true_and]
      have h := Finset.mem_map_of_mem (FTIx.emb Ws.supp G.N G.M) hp
      rwa [FTIx.emb_pos] at h) a
  rwa [card_map] at h

/-- **The EC gadget of every link acts on the block of its wire and satisfies the ECRP and
ECCP** of the code of the wire with the environments in the syndrome register, with as many
faults as faulty locations of the gadget. -/
theorem ecKW_admX (hC : G.CorrectD Wc Ws.bit dom t) (e : W × X → Eb) (k : Ws.Lk)
    (a : (ecKW r k).idx) :
    ∃ N', (ecKW r k).op a = BlockCode.place1 (Ws.lay.lblk k) N' ∧
      BlockCode.IsECx (Wc.codeE Ws.bit e) Ws.bit (Ws.lay.lblk k) t N'
        (ecFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) k).card := by
  have hpos : ∀ l (hl : l < G.N), locRW r (FTIx.ecStart Ws.supp G.N G.M k + l) =
      r.loc (FTIx.pos Ws.supp G.N G.M (Ws.lay.W.prod k)
        (Sum.inr (FTIx.segIdx Ws.supp k, ⟨l, hl⟩))) :=
    fun l hl => locRW_pos r _ _ (by rw [FTIx.slotE_inr, FTIx.ecStart]; ring)
  set w := Ws.lay.lblk k
  set a0 := FTIx.ecStart Ws.supp G.N G.M k
  set g0 : W → (X → F2) × (X → Eb) := fun c => (0, fun x => e (c, x))
  set Fs := ecFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) k
  have hloc : ∀ l (hl : l < G.N) x,
      IsBlockLocal ((locRW r (a0 + l)).op x) ({w} ×ˢ (G.ec (Ws.bit w) l).supp) := by
    intro l hl
    rw [hpos l hl]
    intro x
    have h := isBlockLocal_loc_posW r _ _ x
    rwa [slotKind_ecW, WLoc.supp_map, ← Finset.singleton_product] at h
  have hsupp : ∀ i < G.N, ∀ x, Matrix.IsSupportedOn (X := fun _ : W => (X → F2) × (X → Eb))
      (CompiledEC.gOp ((locRW r (a0 + i)).op x)) {w} := fun i hi x =>
    CompiledEC.isSupportedOn_gOp (hloc i hi x) fun y hy => (mem_product.1 hy).1
  obtain ⟨hs, p', hres⟩ := CompiledEC.res_chain w g0 (locRW r) a0 G.N hsupp G.N le_rfl a
  have hEC := hC.ec (Ws.bit w) (fun x => e (w, x)) (fun l => CompiledEC.resK w g0 (locRW r l))
    a0 (Fs.map Fin.valEmbedding) (fun l hl x => CompiledEC.isBlockLocal_res_gOp (hloc l hl x) g0)
    (fun l hl hF => by
      rw [hpos l hl]
      refine cohIdealOn_resK w g0 (KFam.CohIdealOn.of_spanLE ?_ (WLoc.spanLE_map_liftK _ _))
      have h := cohIdealOn_loc_posW r _ _ fun hp => hF (Finset.mem_map.2 ⟨⟨l, hl⟩, by
        simp only [Fs, ecFaults, mem_filter, mem_univ, true_and]
        rw [← emb_pos_ecW]
        exact Finset.mem_map_of_mem _ hp, rfl⟩)
      rwa [slotKind_ecW] at h) p'
  rw [card_map] at hEC
  exact ⟨_, (CompiledEC.eq_place1_res hs g0).trans (congrArg (BlockCode.place1 w) hres), hEC⟩

/-- **The fault-tolerant simulation `FT(C)` of the circuit by the two codes**, with the
environments of the wires carried in the syndrome registers, the initial syndrome state of the
realization, EC gadgets satisfying the ECRP and ECCP and gadgets satisfying the GPP and the GCP
up to the labels, for at most `t` faults. -/
noncomputable def simPWX (e : W × X → Eb) (t : ℕ) :
    MBSim Ws.circuit.shadow Ws.lay (fun _ : W => (X → F2) × (X → Eb)) (W → Rb × (X → Eb))
      (Fin G.N) (Fin (G.M + 1)) :=
  BlockCode.mbSimCohX (Wc.codeE Ws.bit e) Ws.bit Ws.circuit Ws.lay t (Fin G.N) (Fin (G.M + 1))
    (sigma0W r) (sigma0W_psd r) (sigma0W_trace r)

/-- **The realization of the noisy `FT(C)` given by a realization of the compiled circuit**
with block-local faults and coherently ideal locations: the gadget of a location is the
composition of its `M + 1` locations, the EC gadget of a link the composition of its `N`
locations. -/
noncomputable def simRealWX (hC : G.CorrectD Wc Ws.bit dom t) (e : W × X → Eb) :
    (simPWX r e t).Realization (F'.map (FTIx.emb Ws.supp G.N G.M)) where
  ec := ecKW r
  gad := gadKW r
  ec_adm k := ⟨isTP_ecKW r k, ecKW_admX r hC e k⟩
  gad_adm j := ⟨isTP_gadKW r j, gadKW_admD r hC e j⟩

/-- **The encoded initial state of `FT(C)` is the initial state of the compiled circuit**,
grouped by block: the encoded input with trivial syndromes, the environments as in the
realization. -/
theorem initState_simPWX (e : W × X → Eb) (t : ℕ) :
    (simPWX r e t).initState =
      r.toCohRealization.toShadow.initState.submatrix (CompiledEC.grp W X Eb).symm
        (CompiledEC.grp W X Eb).symm := by
  set v : (W → F2) × (W → Rb) → ℂ := fun p =>
    Ws.input p.1 * if p.2 = (fun w => (Ws.codes Wc w).zero) then 1 else 0 with hv
  set envC : Matrix (W → X → Eb) (W → X → Eb) ℂ :=
    Matrix.of fun u u' => r.env (fun p => u p.1 p.2) (fun p => u' p.1 p.2) with henvC
  have h1 : vecMulVec Ws.input (star Ws.input) ⊗ₖ sigma0W r =
      (vecMulVec v (star v) ⊗ₖ envC).submatrix (EnvCode.eD W (X → Eb) F2 Rb)
        (EnvCode.eD W (X → Eb) F2 Rb) := by
    have e1 : ∀ (x : W → F2) (q : W → Rb × (X → Eb)), EnvCode.eD W (X → Eb) F2 Rb (x, q) =
        ((x, fun w => (q w).1), fun w => (q w).2) := fun _ _ => rfl
    have e2 : ∀ q : W → Rb × (X → Eb),
        synEnvW W X Rb Eb q = (fun w => (q w).1, fun p => (q p.1).2 p.2) := fun _ => rfl
    ext ⟨x, q⟩ ⟨x', q'⟩
    simp only [sigma0W, kroneckerMap_apply, submatrix_apply, vecMulVec_apply, Pi.star_apply,
      star_mul', hv, henvC, Pi.single_apply, of_apply, e1, e2]
    split_ifs <;> simp [mul_comm]
  have h2 : (BlockCode.fDec (Ws.codes Wc))ᴴ * vecMulVec v (star v) *
      BlockCode.fDec (Ws.codes Wc) =
      vecMulVec ((BlockCode.fDec (Ws.codes Wc))ᴴ *ᵥ v)
        (star ((BlockCode.fDec (Ws.codes Wc))ᴴ *ᵥ v)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec,
      conjTranspose_conjTranspose]
  change (BlockCode.fDec (Wc.codeE Ws.bit e))ᴴ *
    (vecMulVec Ws.input (star Ws.input) ⊗ₖ sigma0W r) * BlockCode.fDec (Wc.codeE Ws.bit e) = _
  rw [h1, fDec_codeE, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, h2]
  rfl

/-- **The state of `FT(C)` after the first `v` locations of the circuit is the state of the
compiled circuit after its locations for them**, grouped by block. -/
theorem ftState_simRealWX (hC : G.CorrectD Wc Ws.bit dom t) (e : W × X → Eb) :
    ∀ v ≤ n + 2, (simRealWX r hC e).ftState v =
      (r.toCohRealization.toShadow.state (FTIx.start Ws.supp G.N G.M v)).submatrix
        (CompiledEC.grp W X Eb).symm (CompiledEC.grp W X Eb).symm
  | 0, _ => by
    rw [MBSim.Realization.ftState, initState_simPWX]
    simp [FTIx.start, StripCircuit.Realization.state, KFam.chain, KFam.app_one]
  | v + 1, hv => by
    have hlt : v < n + 2 := by omega
    rw [MBSim.Realization.ftState, dite_eq_left hlt, ftState_simRealWX hC e v (by omega)]
    have hcomm : (simRealWX r hC e).Comm (MBSim.outL Ws.lay ⟨v, hlt⟩) :=
      (simRealWX r hC e).comm_of_live (v := v + 1) fun k hk =>
        Ws.lay.live_of_prod_eq (mem_filter.1 hk).2
    rw [← (simRealWX r hC e).chan_listK hcomm, KFam.chan_apply, KFam.chan_apply]
    change (KFam.listComp ((FTIx.outs Ws.supp ⟨v, hlt⟩).toList.map (ecKW r))).app
      ((gadKW r ⟨v, hlt⟩).app _) = _
    rw [gadKW_app]
    have hl := app_listComp_segLW r ⟨v, hlt⟩
      ((KFam.chain (locRW r) (FTIx.start Ws.supp G.N G.M v) (G.M + 1)).app
        (r.toCohRealization.toShadow.state (FTIx.start Ws.supp G.N G.M v)))
      (FTIx.cnt Ws.supp ⟨v, hlt⟩) le_rfl
    rw [List.take_of_length_le (by rw [FTIx.length_segL]), FTIx.segL, List.reverse_reverse]
      at hl
    rw [hl, FTIx.start_succ]
    have hlen : FTIx.lenN Ws.supp G.N G.M v = (G.M + 1) + G.N * FTIx.cnt Ws.supp ⟨v, hlt⟩ := by
      simp [FTIx.lenN, hlt, FTIx.len, mul_comm]
    rw [hlen, state_addW, KFam.app_chain_add (locRW r) (FTIx.start Ws.supp G.N G.M v) (G.M + 1)
      _ (G.N * FTIx.cnt Ws.supp ⟨v, hlt⟩)]

/-- **The outcome distribution of the noisy `FT(C)` is that of the compiled circuit**:
decoding the final state of `FT(C)` and reading out the logical wires is reading out the wires
of the next level and decoding every block classically. -/
theorem out_simRealWX [DecidableEq Out] (hC : G.CorrectD Wc Ws.bit dom t) (e : W × X → Eb) :
    (simRealWX r hC e).out = r.toCohRealization.out := by
  funext o
  have hst := ftState_simRealWX r hC e (n + 2) le_rfl
  rw [FTIx.start_last] at hst
  set N := r.toCohRealization.toShadow.state (Ws.ftN G + 2)
  set g := CompiledEC.grp W X Eb
  set rdy : (W → (X → F2) × (X → Eb)) → W → F2 := fun y w => Wc.rd (Ws.bit w) (y w).1 with hrdy
  set f : (W → (X → F2) × (X → Eb)) → ℝ := fun y => (N (g.symm y) (g.symm y)).re with hf
  change ∑ x with Ws.read x = o, ∑ q, ((BlockCode.fDec (Wc.codeE Ws.bit e) *
      (simRealWX r hC e).ftState (n + 2) * (BlockCode.fDec (Wc.codeE Ws.bit e))ᴴ) (x, q)
      (x, q)).re =
    ∑ σ with Ws.read (fun w => Wc.rd (Ws.bit w) fun x => σ (w, x)) = o,
      ∑ e', (N (σ, e') (σ, e')).re
  rw [hst]
  have step1 : ∀ x, ∑ q, ((BlockCode.fDec (Wc.codeE Ws.bit e) * N.submatrix g.symm g.symm *
      (BlockCode.fDec (Wc.codeE Ws.bit e))ᴴ) (x, q) (x, q)).re =
      ∑ y with rdy y = x, f y := by
    intro x
    rw [← Complex.re_sum, sum_fDec_codeE_conj_apply, Complex.re_sum]
    rfl
  calc ∑ x with Ws.read x = o, ∑ q, ((BlockCode.fDec (Wc.codeE Ws.bit e) *
        N.submatrix g.symm g.symm * (BlockCode.fDec (Wc.codeE Ws.bit e))ᴴ) (x, q) (x, q)).re
      = ∑ x with Ws.read x = o, ∑ y with rdy y = x, f y :=
        Finset.sum_congr rfl fun x _ => step1 x
    _ = ∑ y with Ws.read (rdy y) = o, f y := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun y => Ws.read (rdy y) = o)
          (t := univ.filter fun x => Ws.read x = o) (g := rdy)
          (fun y hy => by simpa using hy)]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.filter_filter]
        refine Finset.sum_congr (Finset.filter_congr fun y _ => ?_) fun _ _ => rfl
        have hx' := (mem_filter.1 hx).2
        exact ⟨fun h => ⟨h ▸ hx', h⟩, fun h => h.2⟩
    _ = ∑ p : (W × X → F2) × (W × X → Eb),
          if Ws.read (fun w => Wc.rd (Ws.bit w) fun x => p.1 (w, x)) = o then
            (N p p).re else 0 := by
        rw [Finset.sum_filter, ← g.sum_comp]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [hf, hrdy, Equiv.symm_apply_apply]
        rfl
    _ = _ := by
        rw [Fintype.sum_prod_type, Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs <;> simp

end Real

variable {W X Rb : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Rb]
  [DecidableEq Rb] {n : ℕ} {Out : Type} [Fintype Out] [DecidableEq Out] (Ws : WSpec W n Out)
  (G : WGad W X) (Wc : WCode X Rb) {dom : Set (WLoc W)} (hG : G.WF Ws.bit dom)
  (hdom : ∀ j, Ws.kind j ∈ dom) {t : ℕ}

/-- **The compiled circuit with two codes and the circuit form one level of a tower of
circuits with coherently ideal locations** (Gottesman, Section 15.3.1, Lemma 14.5): every
realization of the compiled circuit with block-local faults confined to `F'`, the other
locations ideal up to operators diagonal in the data they read, has the outcome distribution
of such a realization of the circuit with faults confined to the bad locations of `F'`
(Procedure 14.1, at most `t` faults per exRec), if the gadgets are correct. -/
noncomputable def cohLevelD (hC : G.CorrectD Wc Ws.bit dom t) :
    CohLevel (Ws.ft G Wc hG hdom).circuit (Ws.ft G Wc hG hdom).supp Ws.circuit Ws.lay t
      (Fin G.N) (Fin (G.M + 1)) :=
  CohLevel.ofWitness (FTIx.emb Ws.supp G.N G.M) Ws.gateLocal fun {F'} r => by
    obtain ⟨f⟩ := DepthOne.nonempty_of_trace_eq_one r.real.env_trace
    exact ⟨{ Y := (X → F2) × (X → r.Eb)
             Rb := Rb × (X → r.Eb)
             P := simPWX r.real f t
             dec_local := fun _ _ hM => BlockCode.isBlockLocal_fDec_conj _ hM
             correct := BlockCode.mbSimCohX_correctL _ _ (Layout.ofUses_fedOrFresh _)
               (place1_filt_mul_sigma0W r.real f) fun j u g =>
                 (Ws.kind j).clProj_mul_fam_mem_span (Ws.ok j) u g
             real := simRealWX r.real hC f
             out_eq := out_simRealWX r.real hC f }⟩

/-- **One level reduction with two codes** (Gottesman, Section 15.3.1 with Theorems 10.4, 14.6,
eq. (14.49)): for gadgets correct for a code of the qubits and a code of the bits with at most
`t` faults, block-local noise of rate `q` on the compiled circuit, with locations outside the
fault path ideal up to operators diagonal in the data they read, is simulated by such noise of
rate `C(2 m N + M + 1, t + 1) q ^ (t + 1)` on the circuit. -/
theorem levelReduces_ftD (hC : G.CorrectD Wc Ws.bit dom t) {m : ℕ}
    (hm : ∀ j, (Ws.supp j).card ≤ m) (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (Ws.ft G Wc hG hdom).noisy Ws.noisy q
      ((2 * m * G.N + (G.M + 1)).choose (t + 1) * q ^ (t + 1)) :=
  (Ws.cohLevelD G Wc hG hdom hC).levelReduces (Ws.ft G Wc hG hdom).isClassical Ws.isClassical
    (Ws.card_exRec_ft_le G hm) I hq

/-- **The accuracy of the compiled circuit with two codes** (Gottesman, Section 15.3.1 with
Theorem 10.4, one level): for every circuit with classical wires acting on at most `m` wires
at a time, gadgets correct with at most `t` faults, and every adversarial noise of rate at
most `q` on the compiled circuit (block-local faults, the other locations ideal up to
operators diagonal in the data they read), the outcome distribution is within
`(n + 2) C(2 m N + M + 1, t + 1) q ^ (t + 1)` of the ideal one. -/
theorem statDist_le_ftD (hC : G.CorrectD Wc Ws.bit dom t) {m : ℕ}
    (hm : ∀ j, (Ws.supp j).card ≤ m) {I : Type*} [Fintype I]
    (ν : AdvNoise (Ws.ft G Wc hG hdom).noisy I) {q : ℝ} (hq : 0 ≤ q) (hν : ∀ L, ν.rate L ≤ q) :
    statDist ν.out Ws.circuit.ideal ≤
      (n + 2) * ((2 * m * G.N + (G.M + 1)).choose (t + 1) * q ^ (t + 1)) := by
  obtain ⟨ν', hout, hrate⟩ := Ws.levelReduces_ftD G Wc hG hdom hC hm I hq ν hν
  rw [← hout]
  have h := ν'.statDist_out_ideal_le_card_mul hrate
  rw [Fintype.card_fin] at h
  exact_mod_cast h

end WSpec

end HilbertMB

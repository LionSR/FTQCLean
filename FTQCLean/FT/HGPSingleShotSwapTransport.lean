/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotGatesCSS

/-!
# Relabelling the single-shot decoder, and the two sectors of a hypergraph product

The single-shot key, the distance condition and the stopped runs of the small-set-flip decoder
are invariant under relabelling the checks, the qubits and the generators. The phase-flip sector
of the hypergraph product `hgp H H` is its bit-flip sector relabelled by the swap of the two
factors (`hgpHZ_eq`, `stabZ_eq_comap`), so the hypotheses of the bit-flip sector give those of the
phase-flip sector. The threshold theorems for a pair of CSS check matrices
(`SingleShotCSS.css_circuit_blocks_gates_noisy_meas_threshold` and its companions) are
instantiated on `hgp H H` through these lemmas.

## Main statements

* `SingleShotCSS.key_submatrix`, `SingleShotCSS.mem_stabR_of_dist`,
  `SingleShotCSS.stopped_decR`: the single-shot key, the distance and stopped decoder runs are
  invariant under relabelling the checks, the qubits and the generators.
* `SingleShotCSS.hgpHZ_mul_hgpHX_transpose`: the two sectors of `hgp H H` commute.
* `SingleShotCSS.hgp_keyZ`, `SingleShotCSS.hgp_distZ`, `SingleShotCSS.hgp_stopped_decR`,
  `SingleShotCSS.hgp_stopped_decR_blocks`: the key, the distance and the relabelled stopped
  decoders of the phase-flip sector of `hgp H H`, from those of its bit-flip sector.

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Theorem 1; the hypergraph product as in
Leverrier–Tillich–Zémor, arXiv:1504.00822, §2.
-/

open Finset Matrix Relation SingleShot SingleShotBlocks

namespace SingleShotCSS

/-! ### Relabelling the single-shot decoder -/

section Reindex

variable {κ Q ι κ' Q' ι' : Type*} [Fintype κ] [Fintype Q] [Fintype κ'] [Fintype Q']
  {HX : Matrix κ Q F2} {G : ι → Finset Q} {G' : ι' → Finset Q'} (eC : κ' ≃ κ) (eQ : Q' ≃ Q)
  (eI : ι' ≃ ι) (hG : ∀ i q, q ∈ G' i ↔ eQ q ∈ G (eI i))

omit [Fintype Q] [Fintype Q'] in
include hG in
/-- A flip is small for the relabelled generators exactly when the flip is small. -/
theorem small_comp_iff (F : Q → F2) :
    SmallSetFlip.Small G' (F ∘ eQ) ↔ SmallSetFlip.Small G F := by
  unfold SmallSetFlip.Small
  refine and_congr ?_ ⟨fun ⟨i, hi⟩ => ⟨eI i, fun q hq => ?_⟩,
    fun ⟨i, hi⟩ => ⟨eI.symm i, fun q hq => ?_⟩⟩
  · rw [Ne, Ne, not_iff_not]
    constructor
    · intro h
      funext q
      simpa using congrFun h (eQ.symm q)
    · rintro rfl
      rfl
  · simpa using (hG i (eQ.symm q)).1 (hi _ (by simpa using hq))
  · rw [hG, Equiv.apply_symm_apply]
    exact hi _ hq

include hG in
/-- A flip is admissible for the relabelled checks and generators exactly when the flip is
admissible. -/
theorem adm_comp_iff {K : ℕ} (s : κ → F2) (F : Q → F2) :
    Adm (HX.submatrix eC eQ) G' K (s ∘ eC) (F ∘ eQ) ↔ Adm HX G K s F := by
  unfold Adm
  rw [small_comp_iff eQ eI hG, submatrix_mulVec_comp, ← Pi.add_comp]
  simp only [hammingNorm_comp_equiv]

include hG in
/-- **The single-shot key is invariant under relabelling** the checks, the qubits and the
generators. -/
theorem key_submatrix {S : Submodule F2 (Q → F2)} {K W : ℕ} (h : Key HX G S K W) :
    Key (HX.submatrix eC eQ) G' (stabR eQ S) K W := by
  intro x' hred hW hx0
  obtain ⟨x, rfl⟩ : ∃ x, x' = x ∘ eQ := ⟨x' ∘ eQ.symm, by funext q; simp⟩
  rw [hammingNorm_comp_equiv] at hW
  rw [submatrix_mulVec_comp] at hx0
  have hred' : Red S x := fun z hz => by
    have hz' : z ∘ eQ ∈ stabR eQ S := by
      rw [mem_stabR]
      convert hz using 1
      funext q
      simp
    have := hred _ hz'
    rwa [← Pi.add_comp, hammingNorm_comp_equiv, hammingNorm_comp_equiv] at this
  obtain ⟨F, hF, hsub, hK, hdrop⟩ := h x hred' hW fun h0 => hx0 (by rw [h0]; rfl)
  refine ⟨F ∘ eQ, (small_comp_iff eQ eI hG F).2 hF, fun q hq => hsub _ hq, ?_, ?_⟩
  · simpa only [submatrix_mulVec_comp, hammingNorm_comp_equiv] using hK
  · simpa only [← Pi.add_comp, submatrix_mulVec_comp, hammingNorm_comp_equiv] using hdrop

include hG in
/-- **Stopped runs are invariant under relabelling**: the relabelled decoder `decR` of a decoder
of stopped runs gives stopped runs of the relabelled checks and generators. -/
theorem stopped_decR {K : ℕ} {decS : (κ → F2) → (κ → F2) × (Q → F2)}
    (h : ∀ σ, ReflTransGen (Step HX G K) (σ, 0) (decS σ) ∧ Terminal HX G K (decS σ))
    (σ : κ' → F2) :
    ReflTransGen (Step (HX.submatrix eC eQ) G' K) (σ, 0) (decR eC eQ decS σ) ∧
      Terminal (HX.submatrix eC eQ) G' K (decR eC eQ decS σ) := by
  have hstep : ∀ x y, Step HX G K x y → Step (HX.submatrix eC eQ) G' K
      (x.1 ∘ eC, x.2 ∘ eQ) (y.1 ∘ eC, y.2 ∘ eQ) := by
    rintro _ _ ⟨s, C, F, hF⟩
    have := Step.flip (s ∘ eC) (C ∘ eQ) (F ∘ eQ) ((adm_comp_iff eC eQ eI hG s F).2 hF)
    rw [submatrix_mulVec_comp, ← Pi.add_comp, ← Pi.add_comp] at this
    exact this
  obtain ⟨hrun, hterm⟩ := h (σ ∘ eC.symm)
  have h0 : ((σ ∘ eC.symm) ∘ eC, (0 : Q → F2) ∘ eQ) = (σ, 0) := by
    ext k <;> simp
  refine ⟨?_, fun F' hF' => ?_⟩
  · rw [← h0]
    exact hrun.lift (fun x => (x.1 ∘ eC, x.2 ∘ eQ)) hstep
  · obtain ⟨F, rfl⟩ : ∃ F, F' = F ∘ eQ := ⟨F' ∘ eQ.symm, by funext q; simp⟩
    exact hterm F ((adm_comp_iff eC eQ eI hG (decS (σ ∘ eC.symm)).1 F).1 hF')

omit [Fintype κ] [Fintype κ'] in
/-- **The distance is invariant under relabelling**: if every vector of zero syndrome and weight
below `W` is a stabilizer, the same holds for the relabelled checks and stabilizers. -/
theorem mem_stabR_of_dist {S : Submodule F2 (Q → F2)} {W : ℕ}
    (h : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (x' : Q' → F2)
    (hx : HX.submatrix eC eQ *ᵥ x' = 0) (hW : hammingNorm x' < W) : x' ∈ stabR eQ S := by
  obtain ⟨x, rfl⟩ : ∃ x, x' = x ∘ eQ := ⟨x' ∘ eQ.symm, by funext q; simp⟩
  rw [submatrix_mulVec_comp] at hx
  rw [hammingNorm_comp_equiv] at hW
  have hx' : HX *ᵥ x = 0 := by
    funext k
    simpa using congrFun hx (eC.symm k)
  have hc : (x ∘ eQ) ∘ eQ.symm = x := by
    funext q
    simp
  rw [mem_stabR, hc]
  exact h x hx' hW

end Reindex

/-! ### The phase-flip sector of `hgp H H` -/

section HGP

open HGPSSF

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  (H : Matrix κ ι F2)

/-- The supports of the rows of `hgpHX H H`, the generators of the phase-flip sector, are the
generators `gen H` of the bit-flip sector relabelled by the swap of the two factors. -/
theorem hgp_mem_rowX_iff (k : κ × ι) (q : Qb κ ι) :
    q ∈ univ.filter (hgpHX H H k · ≠ 0) ↔
      hgpSwapEquiv κ ι κ ι q ∈ gen H (Equiv.prodComm κ ι k) := by
  simp only [gen, mem_filter, mem_univ, true_and]
  rw [hgpHX_eq_submatrix_hgpHZ]
  rfl

/-- **The two sectors of `hgp H H` commute**: `hgpHZ H H (hgpHX H H)ᵀ = 0`, the hypothesis `hcomm`
of the threshold theorems for a pair of CSS check matrices. -/
theorem hgpHZ_mul_hgpHX_transpose : hgpHZ H H * (hgpHX H H)ᵀ = 0 := by
  have := congrArg transpose (hgpHX_mul_hgpHZ_transpose H H)
  rwa [transpose_mul, transpose_transpose, transpose_zero] at this

variable {H}

/-- Every check of the phase-flip sector of `hgp H H` acts on at most `2 D` qubits when `H` has
bit and check degrees at most `D`. -/
theorem hammingNorm_row_hgpHZ_le {D : ℕ} (hcn : ∀ j, #(cn H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D)
    (g : ι × κ) : hammingNorm ((hgpHZ H H).row g) ≤ D + D :=
  card_gen_le hcn hrn g

/-- Every qubit of `hgp H H` is in at most `D` checks of the phase-flip sector when `H` has bit
and check degrees at most `D`. -/
theorem hammingNorm_col_hgpHZ_le {D : ℕ} (hcn : ∀ j, #(cn H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D)
    (q : Qb κ ι) : hammingNorm ((hgpHZ H H).col q) ≤ D := by
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
  · rw [hammingNorm_col_hgpHZ_inl]
    exact hcn j₂
  · rw [hammingNorm_col_hgpHZ_inr]
    exact hrn i₁

/-- **The single-shot key of the phase-flip sector** of `hgp H H`: the checks `hgpHZ H H`, with
the rows of `hgpHX H H` as generators and their span as stabilizers, have the key of the bit-flip
sector. -/
theorem hgp_keyZ {K W : ℕ} (hkey : Key (hgpHX H H) (gen H) (stab H) K W) :
    Key (hgpHZ H H) (fun g => univ.filter (hgpHX H H g · ≠ 0)) (stabZ H) K W := by
  rw [hgpHZ_eq, stabZ_eq_comap]
  exact key_submatrix (Equiv.prodComm ι κ) (hgpSwapEquiv κ ι κ ι) (Equiv.prodComm κ ι)
    (hgp_mem_rowX_iff H) hkey

/-- **The distance of the phase-flip sector** of `hgp H H`: if `hgp H H` has `Z`-distance at least
`W`, every vector of zero `hgpHZ H H`-syndrome and weight below `W` is in the span of the rows of
`hgpHX H H`. -/
theorem hgp_distZ {W : ℕ} (hdist : (CSSCode.hgp H H).ZDistGE W) :
    ∀ x, hgpHZ H H *ᵥ x = 0 → hammingNorm x < W → x ∈ stabZ H := by
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist
  rw [hgpHZ_eq, stabZ_eq_comap]
  exact mem_stabR_of_dist (Equiv.prodComm ι κ) (hgpSwapEquiv κ ι κ ι) hdist

/-- **Stopped runs of the phase-flip sector** of `hgp H H`: the decoder of the bit-flip sector,
relabelled by the swap of the two factors, gives stopped runs of `hgpHZ H H` with the rows of
`hgpHX H H` as generators. -/
theorem hgp_stopped_decR {K : ℕ} {decS : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)}
    (hdecS : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) K) (σ, 0) (decS σ) ∧
      Terminal (hgpHX H H) (gen H) K (decS σ)) (σ : ι × κ → F2) :
    ReflTransGen (Step (hgpHZ H H) (fun g => univ.filter (hgpHX H H g · ≠ 0)) K) (σ, 0)
        (decR (Equiv.prodComm ι κ) (hgpSwapEquiv κ ι κ ι) decS σ) ∧
      Terminal (hgpHZ H H) (fun g => univ.filter (hgpHX H H g · ≠ 0)) K
        (decR (Equiv.prodComm ι κ) (hgpSwapEquiv κ ι κ ι) decS σ) := by
  rw [hgpHZ_eq]
  exact stopped_decR (Equiv.prodComm ι κ) (hgpSwapEquiv κ ι κ ι) (Equiv.prodComm κ ι)
    (hgp_mem_rowX_iff H) hdecS σ

/-- **Stopped runs of the phase-flip sector on blocks** of `hgp H H`: the decoder of the blocks
of the bit-flip sector, relabelled in every block by the swap of the two factors, gives stopped
runs of the blocks of `hgpHZ H H` with the rows of `hgpHX H H` as generators. -/
theorem hgp_stopped_decR_blocks (β : Type*) [Fintype β] [DecidableEq β] {K : ℕ}
    {decS : (β × (κ × ι) → F2) → (β × (κ × ι) → F2) × (β × Qb κ ι → F2)}
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) K) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) K (decS σ)) (σ : β × (ι × κ) → F2) :
    ReflTransGen (Step (bdiag (hgpHZ H H)) (bgen fun g => univ.filter (hgpHX H H g · ≠ 0)) K)
        (σ, 0) (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm ι κ))
          (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv κ ι κ ι)) decS σ) ∧
      Terminal (bdiag (hgpHZ H H)) (bgen fun g => univ.filter (hgpHX H H g · ≠ 0)) K
        (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm ι κ))
          (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv κ ι κ ι)) decS σ) := by
  have hGZB : ∀ (k : β × (κ × ι)) (q : β × Qb κ ι),
      q ∈ bgen (fun g => univ.filter (hgpHX H H g · ≠ 0)) k ↔
        Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv κ ι κ ι) q ∈
          bgen (gen H) (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm κ ι) k) := fun k q => by
    simp only [mem_bgen, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id,
      hgp_mem_rowX_iff]
  rw [hgpHZ_eq, bdiag_submatrix]
  exact stopped_decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm ι κ))
    (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv κ ι κ ι))
    (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm κ ι)) hGZB hdecS σ

omit [DecidableEq κ] [DecidableEq ι] in
variable (κ ι) in
/-- The qubits and the checks of the phase-flip sector of `hgp H H` are as many as those of its
bit-flip sector. -/
theorem card_sum_prodComm :
    Fintype.card (Qb κ ι ⊕ (ι × κ)) = Fintype.card (Qb κ ι ⊕ (κ × ι)) := by
  simp only [Fintype.card_sum, Fintype.card_prod, mul_comm (Fintype.card ι)]

omit [DecidableEq κ] [DecidableEq ι] in
variable (κ ι) in
/-- The qubits and the checks of the blocks of the phase-flip sector of `hgp H H` are as many as
those of its bit-flip sector. -/
theorem card_blocks_sum_prodComm (β : Type*) [Fintype β] :
    Fintype.card ((β × Qb κ ι) ⊕ (β × (ι × κ))) = Fintype.card ((β × Qb κ ι) ⊕ (β × (κ × ι))) := by
  simp only [Fintype.card_sum, Fintype.card_prod, mul_comm (Fintype.card ι)]

end HGP

end SingleShotCSS

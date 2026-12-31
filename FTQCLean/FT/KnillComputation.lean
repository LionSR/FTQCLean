/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.KnillConcatTeleport

/-!
# Knill's `C4/C6` scheme: many teleportation steps, logical gates and a Clifford threshold

`FTQCLean.FT.KnillConcatTeleport` analyses **one** error-detecting teleportation of a block of the
concatenated `C4/C6` code (Knill, Nature 434, 39 (2005); Gottesman, Section 16.1, titled only;
book lines L8921, L13867, L15313). This file runs Knill's scheme for a whole computation: a
register of `k` level-`n` blocks, `T` time steps, each a transversal logical `CNOT` followed by
the teleportation of every block through an encoded Bell pair twisted by a logical Clifford gate,
and a final transversal readout. The Bell records are decoded by Knill's hierarchical decoder
(`C4` detection at level `1`, flagged `C6` correction above, `KnillConcat.knillCorr`) and only the
decoded **logical** correction is applied, as a Pauli frame.

## The concatenated code is CSS

* `KnillConcat.px`, `KnillConcat.pz`: the `X` and `Z` parts of a frame.
* `KnillConcat.px_mem_N`, `KnillConcat.L_px`: the normalizer `N n` of every level is closed
  under taking `X` parts, and the logical map commutes with it, by induction from `C4` and `C6`.
* `KnillConcat.cnotFrame_mem_N`, `KnillConcat.L_cnotFrame_fst`, `KnillConcat.L_cnotFrame_snd`
  (**the transversal `CNOT` is a logical gate**): the physical transversal `CNOT`
  (`PauliFrame.cnotFrame`) between two level-`n` blocks maps normalizer frames to normalizer
  frames and acts on the logical values as the transversal logical `CNOT` of the two pairs.
* `KnillConcat.exists_mem_N_L_eq`, `KnillConcat.exists_rep` (**logical representatives**): the
  logical map of every level is onto from the normalizer; a linear section `rep` exists.

## One step with decoded correction

`KnillConcat.knillOut` is the output frame of Knill's teleportation with the decoded logical
correction: the record `R` is decoded to `ℓ̂ = dec R`, and the Pauli frame applied to the second
block is `R + rep ℓ̂` instead of the whole record (`KnillConcat.knillOut_eq_edTeleport`: it is
`PauliFrame.edTeleport` followed by that extra Pauli correction, the form of `PauliFrame.knillEC`).
For a Bell pair twisted by a logical Clifford `C` (gate teleportation) the by-product of the
ideal record `ρ₀` is the logical Pauli `C (L ρ₀)`.

* `KnillConcat.knillOut_of_dec`: if the record fault decodes to `0`, the output is
  `rep (C (L l)) + a₂ + corr`: the logical frame `l` of the input is mapped by `C`, and the only
  errors left are those of the second Bell block and of the correction. **The errors of the input
  and of the Bell measurement do not survive.**

## The computation

* `KnillConcat.Gate`, `KnillConcat.Faults`, `KnillConcat.frames`: the circuit (`CNOT` between
  two blocks, or none, then a logical Clifford `C t b` on every block by gate teleportation), the
  faults of every step, and the physical frames of the run.
* `KnillConcat.recFaultAt`, `KnillConcat.errAt`: the record fault of block `b` at step `t`
  depends only on the faults: the output errors of step `t - 1` of `b` and of its `CNOT`
  partner, propagated through the transversal `CNOT` (**the overlap of consecutive extended
  rectangles**), the `CNOT` faults, the first Bell block and the Bell measurement.
* `KnillConcat.frames_eq`, `KnillConcat.dec_record_eq` (**correctness**): if every record fault
  decodes to `0`, then at every step every decoded Bell record is the ideal one and the frame of
  every block is a normalizer frame with the logical value `logi t b` of the ideal circuit plus the
  output errors of the previous step.
* `KnillConcat.dec_readout_eq`: the final transversal `Z` readout is decoded to the ideal logical
  outcome when its readout fault decodes to `0`.
* `KnillConcat.prob_fail_le`, `KnillConcat.prob_fail_le_odd` (**the threshold of Knill's
  scheme for Clifford circuits, without post-selection**): under local stochastic noise of rate
  at most `q` per location, the probability that some decoding of the run (record or readout)
  fails is at most `(T + 1) k (eb (9 q) n).1`, at most `(T + 1) k (4212 q) ^ (2 ^ K) / 117` at
  level `n = 2 K + 1` for `q ≤ 1 / 4212`. On the complementary event every decoded logical value
  is the ideal one (`KnillConcat.success_correct`).
* `KnillConcat.prob_fail_instance`: the hypotheses hold for independent noise.

## Restrictions

* The (twisted) encoded Bell pairs are ideal up to Pauli errors on their qubits, one location
  per qubit and block, as in `FTQCLean.FT.KnillConcatTeleport`; their recursive preparation is
  treated in `FTQCLean.FT.KnillRecursiveBell`.
* A logical Clifford `C` by gate teleportation is any linear map of the logical pair; the
  physical preparation of the twisted pair is not modelled beyond its Pauli errors. The
  transversal `CNOT` is physical and its faults are located.
* One transversal `CNOT` per step; the readout is in the `Z` basis (other bases by a gate
  teleportation before it). The Pauli-frame model: every block is a Pauli frame on the reference
  state evolved by the ideal logical circuit, and the random ideal records `ρ₀ t b` and readout
  outcomes `μ b` are arbitrary normalizer elements.
-/

open Finset KnillHTower PauliFrame

namespace KnillConcat

/-! ### `X` and `Z` parts -/

section Parts

variable {ι : Type*}

/-- The `X` part of a frame. -/
def px : Symp ι F2 →ₗ[F2] Symp ι F2 where
  toFun v := Symp.mk (Symp.x v) 0
  map_add' v w := by rw [map_add, ← add_zero (0 : ι → F2), ← Symp.mk_add, add_zero]
  map_smul' c v := by
    rw [map_smul, RingHom.id_apply, Symp.smul_mk, smul_zero]

/-- The `Z` part of a frame. -/
def pz : Symp ι F2 →ₗ[F2] Symp ι F2 where
  toFun v := Symp.mk 0 (Symp.z v)
  map_add' v w := by rw [map_add (Symp.z), ← add_zero (0 : ι → F2), ← Symp.mk_add, add_zero]
  map_smul' c v := by
    rw [map_smul, RingHom.id_apply, Symp.smul_mk, smul_zero]

@[simp] theorem px_inl (v : Symp ι F2) (i : ι) : px v (Sum.inl i) = v (Sum.inl i) := rfl

@[simp] theorem px_inr (v : Symp ι F2) (i : ι) : px v (Sum.inr i) = 0 := rfl

@[simp] theorem pz_inl (v : Symp ι F2) (i : ι) : pz v (Sum.inl i) = 0 := rfl

@[simp] theorem pz_inr (v : Symp ι F2) (i : ι) : pz v (Sum.inr i) = v (Sum.inr i) := rfl

theorem px_add_pz (v : Symp ι F2) : px v + pz v = v := by
  funext s
  rcases s with i | i <;> simp

theorem pz_eq (v : Symp ι F2) : pz v = v + px v := by
  funext s
  rcases s with i | i
  · change (0 : F2) = v (Sum.inl i) + v (Sum.inl i)
    exact (ZModModule.add_self _).symm
  · simp

theorem cnotFrame_eq (u v : Symp ι F2) : cnotFrame u v = (u + pz v, v + px u) := rfl

end Parts

/-! ### The concatenated code is CSS -/

/-- **A CSS top code**: its normalizer is closed under taking `X` parts, and its logical map
commutes with taking `X` parts. -/
structure TopCode.IsCSS {M A : Type} (c : TopCode M A) : Prop where
  px_mem : ∀ v ∈ c.N, px v ∈ c.N
  L_px : ∀ v, c.L (px v) = px (c.L v)

theorem cssLogical_px {ι : Type*} [Fintype ι] (xv zv : Fin 2 → ι → F2) (v : Symp ι F2) :
    cssLogical xv zv (px v) = px (cssLogical xv zv v) := by
  funext s
  rcases s with a | a
  · rfl
  · change Symp.z (px v) ⬝ᵥ xv a = 0
    change (0 : ι → F2) ⬝ᵥ xv a = 0
    exact zero_dotProduct _

theorem c4re_px (v : Symp (Fin 4 × PUnit) F2) : c4re (px v) = px (c4re v) := by
  funext s
  rcases s with i | i <;> rfl

theorem c4Top_isCSS : c4Top.IsCSS where
  px_mem v hv := by
    change c4re (px v) ∈ Symp.dual Code422.code.hat
    change c4re v ∈ Symp.dual Code422.code.hat at hv
    rw [c4re_px]
    obtain ⟨hx, -⟩ := CSSCode.mem_dual_hat_toStabCode (C := Code422.css).1 hv
    exact CSSCode.mem_dual_hat_toStabCode (C := Code422.css).2 ⟨hx, Code422.css.C_X.dual.zero_mem⟩
  L_px v := by
    change cssLogical _ _ (c4re (px v)) = px (cssLogical _ _ (c4re v))
    rw [c4re_px, cssLogical_px]

theorem c6Top_isCSS : c6Top.IsCSS where
  px_mem v hv := by
    change px v ∈ Symp.dual KnillC6.code.hat
    change v ∈ Symp.dual KnillC6.code.hat at hv
    rw [KnillC6.code, CSSCode.mem_dual_hat_toStabCode] at hv ⊢
    exact ⟨hv.1, KnillC6.css.C_X.dual.zero_mem⟩
  L_px v := cssLogical_px _ _ v

theorem top_isCSS : ∀ n, (top n).IsCSS
  | 0 => c4Top_isCSS
  | _ + 1 => c6Top_isCSS

theorem res_px {n : ℕ} (j : Lev n) (u : Symp (Pos (n + 1)) F2) : res j (px u) = px (res j u) := by
  funext s
  rcases s with i | i <;> rfl

theorem assemble_px {M A : Type} (vals : M → Symp A F2) :
    assemble (fun j => px (vals j)) = px (assemble vals) := by
  funext s
  rcases s with q | q <;> rfl

/-- **The normalizer of every level is closed under `X` parts and the logical map commutes with
them**: the concatenated `C4/C6` code is CSS. -/
theorem css_level : ∀ n, (∀ u ∈ N n, px u ∈ N n) ∧ ∀ u, L n (px u) = px (L n u)
  | 0 => ⟨fun _ _ => mem_N_zero _, fun _ => rfl⟩
  | n + 1 => by
    obtain ⟨ihN, ihL⟩ := css_level n
    have hlift : ∀ u : Symp (Pos (n + 1)) F2, lift n (px u) = px (lift n u) := by
      intro u
      rw [lift_apply, lift_apply, ← assemble_px]
      congr 1
      funext j
      rw [res_px, ihL]
    refine ⟨fun u hu => ?_, fun u => ?_⟩
    · obtain ⟨hres, htop⟩ := mem_N_succ.1 hu
      refine mem_N_succ.2 ⟨fun j => ?_, ?_⟩
      · rw [res_px]
        exact ihN _ (hres j)
      · rw [hlift]
        exact (top_isCSS n).px_mem _ htop
    · rw [L_succ, L_succ, hlift]
      exact (top_isCSS n).L_px _

theorem px_mem_N {n : ℕ} {u : Symp (Pos n) F2} (hu : u ∈ N n) : px u ∈ N n :=
  (css_level n).1 u hu

theorem L_px (n : ℕ) (u : Symp (Pos n) F2) : L n (px u) = px (L n u) :=
  (css_level n).2 u

theorem pz_mem_N {n : ℕ} {u : Symp (Pos n) F2} (hu : u ∈ N n) : pz u ∈ N n := by
  rw [pz_eq]
  exact (N n).add_mem hu (px_mem_N hu)

theorem L_pz (n : ℕ) (u : Symp (Pos n) F2) : L n (pz u) = pz (L n u) := by
  rw [pz_eq, map_add, L_px, ← pz_eq]

/-- **The transversal `CNOT` preserves the normalizer** of the concatenated code. -/
theorem cnotFrame_mem_N {n : ℕ} {u v : Symp (Pos n) F2} (hu : u ∈ N n) (hv : v ∈ N n) :
    (cnotFrame u v).1 ∈ N n ∧ (cnotFrame u v).2 ∈ N n :=
  ⟨(N n).add_mem hu (pz_mem_N hv), (N n).add_mem hv (px_mem_N hu)⟩

/-- **The transversal `CNOT` is the logical transversal `CNOT`** on the control block. -/
theorem L_cnotFrame_fst (n : ℕ) (u v : Symp (Pos n) F2) :
    L n (cnotFrame u v).1 = (cnotFrame (L n u) (L n v)).1 := by
  rw [cnotFrame_eq, cnotFrame_eq]
  simp only [map_add, L_pz]

/-- **The transversal `CNOT` is the logical transversal `CNOT`** on the target block. -/
theorem L_cnotFrame_snd (n : ℕ) (u v : Symp (Pos n) F2) :
    L n (cnotFrame u v).2 = (cnotFrame (L n u) (L n v)).2 := by
  rw [cnotFrame_eq, cnotFrame_eq]
  simp only [map_add, L_px]

/-! ### Logical representatives -/

/-- A frame with the given `X` and `Z` combinations of logical vectors. -/
def logicalComb {ι : Type*} (xv zv : Fin 2 → ι → F2) (ℓ : Symp (Fin 2) F2) : Symp ι F2 :=
  Symp.mk (Symp.x ℓ 0 • xv 0 + Symp.x ℓ 1 • xv 1) (Symp.z ℓ 0 • zv 0 + Symp.z ℓ 1 • zv 1)

theorem cssLogical_logicalComb {ι : Type*} [Fintype ι] {xv zv : Fin 2 → ι → F2}
    (hxz : ∀ a b, xv b ⬝ᵥ zv a = if a = b then 1 else 0)
    (hzx : ∀ a b, zv b ⬝ᵥ xv a = if a = b then 1 else 0) (ℓ : Symp (Fin 2) F2) :
    cssLogical xv zv (logicalComb xv zv ℓ) = ℓ := by
  funext s
  rcases s with a | a
  · change (Symp.x ℓ 0 • xv 0 + Symp.x ℓ 1 • xv 1) ⬝ᵥ zv a = ℓ (Sum.inl a)
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hxz, hxz]
    fin_cases a <;> simp
  · change (Symp.z ℓ 0 • zv 0 + Symp.z ℓ 1 • zv 1) ⬝ᵥ xv a = ℓ (Sum.inr a)
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hzx, hzx]
    fin_cases a <;> simp

theorem c4_hxz (a b : Fin 2) :
    KnillC4.logicalXVec b ⬝ᵥ KnillC4.logicalZVec a = if a = b then 1 else 0 := by
  revert a b
  decide

theorem c4_hzx (a b : Fin 2) :
    KnillC4.logicalZVec b ⬝ᵥ KnillC4.logicalXVec a = if a = b then 1 else 0 := by
  revert a b
  decide

theorem c6_hxz (a b : Fin 2) :
    KnillC6.logicalXVec b ⬝ᵥ KnillC6.logicalZVec a = if a = b then 1 else 0 := by
  revert a b
  decide

theorem c6_hzx (a b : Fin 2) :
    KnillC6.logicalZVec b ⬝ᵥ KnillC6.logicalXVec a = if a = b then 1 else 0 := by
  revert a b
  decide

/-- The logical map of `C4` is onto from its normalizer. -/
theorem c4Top_surj (ℓ : Symp (Fin 2) F2) : ∃ v ∈ c4Top.N, c4Top.L v = ℓ := by
  set w := logicalComb KnillC4.logicalXVec KnillC4.logicalZVec ℓ
  refine ⟨fun s => w (Sum.map Prod.fst Prod.fst s), ?_, ?_⟩
  · have hc : c4re (fun s => w (Sum.map Prod.fst Prod.fst s)) = w := by
      funext s
      rcases s with i | i <;> rfl
    change c4re _ ∈ Symp.dual Code422.code.hat
    rw [hc]
    refine CSSCode.mem_dual_hat_toStabCode (C := Code422.css).2 ⟨?_, ?_⟩
    · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (KnillC4.logicalXVec_mem_dual 0))
        (Submodule.smul_mem _ _ (KnillC4.logicalXVec_mem_dual 1))
    · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (KnillC4.logicalZVec_mem_dual 0))
        (Submodule.smul_mem _ _ (KnillC4.logicalZVec_mem_dual 1))
  · have hc : c4re (fun s => w (Sum.map Prod.fst Prod.fst s)) = w := by
      funext s
      rcases s with i | i <;> rfl
    change cssLogical _ _ (c4re _) = ℓ
    rw [hc]
    exact cssLogical_logicalComb c4_hxz c4_hzx ℓ

/-- The logical map of `C6` is onto from its normalizer. -/
theorem c6Top_surj (ℓ : Symp (Fin 2) F2) : ∃ v ∈ c6Top.N, c6Top.L v = ℓ := by
  refine ⟨logicalComb KnillC6.logicalXVec KnillC6.logicalZVec ℓ, ?_,
    cssLogical_logicalComb c6_hxz c6_hzx ℓ⟩
  change _ ∈ Symp.dual KnillC6.code.hat
  rw [KnillC6.code, CSSCode.mem_dual_hat_toStabCode]
  refine ⟨?_, ?_⟩
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (KnillC6.logicalXVec_mem_dual 0))
      (Submodule.smul_mem _ _ (KnillC6.logicalXVec_mem_dual 1))
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (KnillC6.logicalZVec_mem_dual 0))
      (Submodule.smul_mem _ _ (KnillC6.logicalZVec_mem_dual 1))

theorem top_surj : ∀ (n : ℕ) (ℓ : Symp (KA (n + 1)) F2), ∃ v ∈ (top n).N, (top n).L v = ℓ
  | 0, ℓ => c4Top_surj ℓ
  | _ + 1, ℓ => c6Top_surj ℓ

/-- The frame of a level-`(n + 1)` block with the sub-block frames `f j`. -/
def glue {n : ℕ} (f : Lev n → Symp (Pos n) F2) : Symp (Pos (n + 1)) F2 :=
  Sum.elim (fun q => f (head q) (Sum.inl (tail q))) (fun q => f (head q) (Sum.inr (tail q)))

@[simp] theorem res_glue {n : ℕ} (f : Lev n → Symp (Pos n) F2) (j : Lev n) :
    res j (glue f) = f j := by
  funext s
  rcases s with π | π <;> rfl

/-- **The logical map of every level is onto from the normalizer.** -/
theorem exists_mem_N_L_eq : ∀ (n : ℕ) (ℓ : Symp (KA n) F2), ∃ u ∈ N n, L n u = ℓ
  | 0, ℓ => ⟨ℓ, mem_N_zero _, rfl⟩
  | n + 1, ℓ => by
    obtain ⟨v, hv, hvℓ⟩ := top_surj n ℓ
    choose f hfN hfL using fun j : Lev n => exists_mem_N_L_eq n (blockOf v j)
    have hlift : lift n (glue f) = v := by
      rw [lift_apply]
      simp only [res_glue, hfL]
      exact assemble_blockOf v
    refine ⟨glue f, mem_N_succ.2 ⟨fun j => by rw [res_glue]; exact hfN j, by rw [hlift]; exact hv⟩,
      ?_⟩
    rw [L_succ, hlift, hvℓ]

/-- A **logical representative map** of level `n`: a linear map sending every logical frame to a
normalizer frame with that logical value. -/
def IsRep {n : ℕ} (rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2) : Prop :=
  ∀ ℓ, rep ℓ ∈ N n ∧ L n (rep ℓ) = ℓ

/-- **A linear logical representative map exists** at every level. -/
theorem exists_rep (n : ℕ) : ∃ rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2, IsRep rep := by
  have hsurj : LinearMap.range ((L n).domRestrict (N n)) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ℓ => ?_
    obtain ⟨u, hu, hL⟩ := exists_mem_N_L_eq n ℓ
    exact ⟨⟨u, hu⟩, hL⟩
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ hsurj
  refine ⟨(N n).subtype ∘ₗ g, fun ℓ => ⟨(g ℓ).property, ?_⟩⟩
  have := LinearMap.congr_fun hg ℓ
  simpa using this

/-! ### Harmless frames -/

/-- A frame is **harmless**: a normalizer element with logical value `0`. -/
def Harmless (n : ℕ) (s : Symp (Pos n) F2) : Prop := s ∈ N n ∧ L n s = 0

/-- **A harmless frame does not change the decoding.** -/
theorem dec_add_harmless (corr : ℕ → Bool) {n : ℕ} {s : Symp (Pos n) F2} (hs : Harmless n s)
    (u : Symp (Pos n) F2) : dec corr n (s + u) = dec corr n u := by
  rw [dec_add corr n hs.1, hs.2]
  cases dec corr n u <;> simp

/-! ### One step of Knill's scheme with decoded correction -/

section Step

variable {n : ℕ} (rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2)

/-- **The output frame of Knill's teleportation with the decoded logical correction**, through a
Bell pair twisted by the logical Clifford `C`: the second Bell block (frame `a₂`) carries the
by-product `C (L ρ₀)` of the ideal record `ρ₀`; the record `R` is decoded to `ℓ̂` (`0` if
flagged) and the logical correction `rep (C ℓ̂)` is applied, followed by the faults `corr` of the
correction. -/
noncomputable def knillOut (C : Symp (KA n) F2 →ₗ[F2] Symp (KA n) F2)
    (ρ₀ R a₂ corr : Symp (Pos n) F2) : Symp (Pos n) F2 :=
  a₂ + rep (C (L n ρ₀)) + rep (C ((dec knillCorr n R).getD 0)) + corr

/-- **For the untwisted pair, Knill's output is error-detecting teleportation followed by the
decoder's Pauli correction**: `PauliFrame.edTeleport` applies the whole Bell record; Knill's
decoder applies in addition `R + rep ℓ̂`, up to a harmless frame (the by-product `ρ₀` versus its
representative `rep (L ρ₀)`). -/
theorem knillOut_eq_edTeleport (hrep : IsRep rep) {e : Symp (Pos n) F2}
    (φ : KnillECFaults (concatV n) (BellBr n)) :
    ∃ s, Harmless n s ∧
      knillOut rep LinearMap.id φ.ρ₀ (edRecord (bellGadget n) e φ) φ.bell.2 φ.corr =
      (edTeleport (concatV n) (bellGadget n)).out e φ +
        (edRecord (bellGadget n) e φ + rep ((dec knillCorr n (edRecord (bellGadget n) e φ)).getD 0))
        + s := by
  have hρ : (φ.ρ₀ : Symp (Pos n) F2) ∈ N n := by
    have h : ∀ v ∈ Symp.dual (concatV n), v ∈ N n := fun v hv => by rwa [dual_concatV] at hv
    exact h _ φ.ρ₀.property
  refine ⟨rep (L n φ.ρ₀) + φ.ρ₀, ⟨(N n).add_mem (hrep _).1 hρ, by rw [map_add, (hrep _).2,
    ZModModule.add_self]⟩, ?_⟩
  simp only [knillOut, LinearMap.id_apply, edTeleport]
  set R := edRecord (bellGadget n) e φ
  change _ = φ.bell.2 + R + _ + φ.corr + _ + _
  f2_abel

/-- **One step of Knill's scheme.** If the input is the normalizer frame `l` plus an error, and
the record fault (`R` minus the ideal record `ρ₀ + l`) decodes to `0`, then the output is the
representative of the logical frame `C (L l)` plus the errors of the second Bell block and of the
correction only. -/
theorem knillOut_of_dec (C : Symp (KA n) F2 →ₗ[F2] Symp (KA n) F2)
    {ρ₀ l g : Symp (Pos n) F2} (hρ : ρ₀ ∈ N n) (hl : l ∈ N n) (hg : dec knillCorr n g = some 0)
    (a₂ corr : Symp (Pos n) F2) :
    knillOut rep C ρ₀ (ρ₀ + l + g) a₂ corr = rep (C (L n l)) + a₂ + corr := by
  have hdec : dec knillCorr n (ρ₀ + l + g) = some (L n (ρ₀ + l)) := by
    rw [add_assoc, ← add_assoc ρ₀ l g] at *
    rw [show ρ₀ + l + g = (ρ₀ + l) + g from rfl, dec_add knillCorr n ((N n).add_mem hρ hl), hg]
    simp
  simp only [knillOut, hdec, Option.getD_some, map_add]
  f2_abel

end Step

/-! ### The circuit -/

section Circuit

variable {k : ℕ}

/-- The transversal `CNOT` layer: none, or a `CNOT` from the control block `c` to the target
block `t`. -/
def layer {ι : Type*} (cn : Option (Fin k × Fin k)) (e : Fin k → Symp ι F2) : Fin k → Symp ι F2 :=
  match cn with
  | none => e
  | some (c, t) => fun b =>
    if b = c then (cnotFrame (e c) (e t)).1 else if b = t then (cnotFrame (e c) (e t)).2 else e b

/-- The faults of the transversal `CNOT` placed on its control and target blocks. -/
def inj {ι : Type*} (cn : Option (Fin k × Fin k)) (f : Symp ι F2 × Symp ι F2) :
    Fin k → Symp ι F2 :=
  match cn with
  | none => 0
  | some (c, t) => fun b => if b = c then f.1 else if b = t then f.2 else 0

theorem layer_add {ι : Type*} (cn : Option (Fin k × Fin k)) (e f : Fin k → Symp ι F2) :
    layer cn (e + f) = layer cn e + layer cn f := by
  rcases cn with _ | ⟨c, t⟩
  · rfl
  · funext b
    simp only [layer, Pi.add_apply]
    rw [cnotFrame_add]
    split_ifs <;> rfl

/-- **The `CNOT` layer maps normalizer frames to normalizer frames and acts as the logical
layer.** -/
theorem layer_N {n : ℕ} (cn : Option (Fin k × Fin k)) {e : Fin k → Symp (Pos n) F2}
    (he : ∀ b, e b ∈ N n) (b : Fin k) :
    layer cn e b ∈ N n ∧ L n (layer cn e b) = layer cn (fun b => L n (e b)) b := by
  rcases cn with _ | ⟨c, t⟩
  · exact ⟨he b, rfl⟩
  · simp only [layer]
    split_ifs
    · exact ⟨(cnotFrame_mem_N (he c) (he t)).1, L_cnotFrame_fst n _ _⟩
    · exact ⟨(cnotFrame_mem_N (he c) (he t)).2, L_cnotFrame_snd n _ _⟩
    · exact ⟨he b, rfl⟩

/-- The blocks feeding block `b` through the `CNOT` layer. -/
def nb (cn : Option (Fin k × Fin k)) (b : Fin k) : Finset (Fin k) :=
  match cn with
  | none => {b}
  | some (c, t) => if b = c ∨ b = t then {c, t} else {b}

theorem card_nb_le (cn : Option (Fin k × Fin k)) (b : Fin k) : #(nb cn b) ≤ 2 := by
  rcases cn with _ | ⟨c, t⟩
  · simp [nb]
  · simp only [nb]
    split_ifs
    · exact card_le_two
    · simp

theorem support_layer_subset {ι : Type*} [Fintype ι] (cn : Option (Fin k × Fin k))
    (e : Fin k → Symp ι F2) (b : Fin k) {x : ι} (hx : x ∈ Symp.support (layer cn e b)) :
    ∃ b' ∈ nb cn b, x ∈ Symp.support (e b') := by
  classical
  rcases cn with _ | ⟨c, t⟩
  · exact ⟨b, by simp [nb], hx⟩
  · simp only [layer] at hx
    split_ifs at hx with hc ht
    · rw [cnotFrame_eq] at hx
      rcases mem_union.1 (Symp.support_add_subset _ _ hx) with h | h
      · exact ⟨c, by simp [nb, hc], h⟩
      · refine ⟨t, by simp [nb, hc], ?_⟩
        simp only [Symp.mem_support, pz_inl, pz_inr, ne_eq, not_true_eq_false, false_or] at h ⊢
        exact Or.inr h
    · rw [cnotFrame_eq] at hx
      rcases mem_union.1 (Symp.support_add_subset _ _ hx) with h | h
      · exact ⟨t, by simp [nb, ht], h⟩
      · refine ⟨c, by simp [nb, ht], ?_⟩
        simp only [Symp.mem_support, px_inl, px_inr, ne_eq, not_true_eq_false, or_false] at h ⊢
        exact Or.inl h
    · exact ⟨b, by simp [nb, hc, ht], hx⟩

theorem support_inj_subset {ι : Type*} [Fintype ι] (cn : Option (Fin k × Fin k))
    (f : Symp ι F2 × Symp ι F2) (b : Fin k) {x : ι} (hx : x ∈ Symp.support (inj cn f b)) :
    x ∈ Symp.support f.1 ∨ x ∈ Symp.support f.2 := by
  rcases cn with _ | ⟨c, t⟩
  · simp [inj] at hx
  · simp only [inj] at hx
    split_ifs at hx
    · exact Or.inl hx
    · exact Or.inr hx
    · simp at hx

/-- **A step of the logical circuit**: a transversal `CNOT` (or none), then a logical Clifford
gate (by gate teleportation) on every block. -/
structure Gate (k n : ℕ) where
  /-- The transversal `CNOT`: control and target blocks. -/
  cn : Option (Fin k × Fin k)
  /-- The logical gate applied to each block by teleportation through a twisted Bell pair. -/
  C : Fin k → Symp (KA n) F2 →ₗ[F2] Symp (KA n) F2

/-- **The faults of a run**, indexed by the step: the input errors, the faults of the transversal
`CNOT`, the errors of the two blocks of every Bell pair, the faults of every Bell measurement and
of every correction, and the flips of the final readout. -/
structure Faults (k n : ℕ) where
  /-- The input errors. -/
  input : Fin k → Symp (Pos n) F2
  /-- The faults after the transversal `CNOT` of each step (control, target). -/
  cn : ℕ → Symp (Pos n) F2 × Symp (Pos n) F2
  /-- The errors of the first Bell block (measured). -/
  a₁ : ℕ → Fin k → Symp (Pos n) F2
  /-- The errors of the second Bell block (output). -/
  a₂ : ℕ → Fin k → Symp (Pos n) F2
  /-- The faults of the Bell measurement. -/
  meas : ℕ → Fin k → BellFaults (Pos n)
  /-- The faults of the correction. -/
  corr : ℕ → Fin k → Symp (Pos n) F2
  /-- The flips of the final transversal `Z` readout. -/
  rd : Fin k → Pos n → F2

variable {n : ℕ} (rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2) (G : ℕ → Gate k n)
  (ρ₀ : ℕ → Fin k → Symp (Pos n) F2) (l₀ : Fin k → Symp (Pos n) F2) (φ : Faults k n)

/-- The frames entering the teleportations of step `t` from the frames `e` of its start: the
transversal `CNOT` layer and its faults. -/
def pre (t : ℕ) (e : Fin k → Symp (Pos n) F2) : Fin k → Symp (Pos n) F2 :=
  layer (G t).cn e + inj (G t).cn (φ.cn t)

/-- The Bell record of block `b` at step `t`, from the frames `e` at the start of the step. -/
def record (t : ℕ) (e : Fin k → Symp (Pos n) F2) (b : Fin k) : Symp (Pos n) F2 :=
  ρ₀ t b + pre G φ t e b + φ.a₁ t b + bellFlip (φ.meas t b)

/-- **The physical frames of the run** of Knill's scheme from the initial frames `l₀ + input`. -/
noncomputable def frames : ℕ → Fin k → Symp (Pos n) F2
  | 0 => l₀ + φ.input
  | t + 1 => fun b => knillOut rep ((G t).C b) (ρ₀ t b) (record G ρ₀ φ t (frames t) b)
      (φ.a₂ t b) (φ.corr t b)

/-- **The logical frames of the ideal circuit.** -/
def logi : ℕ → Fin k → Symp (KA n) F2
  | 0 => fun b => L n (l₀ b)
  | t + 1 => fun b => (G t).C b (layer (G t).cn (logi t) b)

/-- The output errors of the steps: the input errors, then the errors of the second Bell block
and of the correction. -/
def errAt : ℕ → Fin k → Symp (Pos n) F2
  | 0 => φ.input
  | t + 1 => φ.a₂ t + φ.corr t

/-- **The record fault of block `b` at step `t`**: the output errors of the previous step
propagated through the `CNOT` layer, the `CNOT` faults, the first Bell block and the flips of the
Bell measurement. It depends only on the faults. -/
def recFaultAt (t : ℕ) (b : Fin k) : Symp (Pos n) F2 :=
  pre G φ t (errAt φ t) b + φ.a₁ t b + bellFlip (φ.meas t b)

/-- **Correctness of the run.** If the record faults of all blocks at the steps before `t` decode
to `0`, the frame of every block at step `t` is a normalizer frame with the logical value of the
ideal circuit plus the output errors of the previous step. -/
theorem frames_eq (hrep : IsRep rep) (hρ : ∀ t b, ρ₀ t b ∈ N n) (hl₀ : ∀ b, l₀ b ∈ N n) :
    ∀ t, (∀ s < t, ∀ b, dec knillCorr n (recFaultAt G φ s b) = some 0) →
      ∃ l : Fin k → Symp (Pos n) F2, (∀ b, l b ∈ N n ∧ L n (l b) = logi G l₀ t b) ∧
        frames rep G ρ₀ l₀ φ t = l + errAt φ t
  | 0, _ => ⟨l₀, fun b => ⟨hl₀ b, rfl⟩, rfl⟩
  | t + 1, h => by
    obtain ⟨l, hl, he⟩ := frames_eq hrep hρ hl₀ t fun s hs => h s (by omega)
    refine ⟨fun b => rep ((G t).C b (layer (G t).cn (logi G l₀ t) b)),
      fun b => hrep _, ?_⟩
    funext b
    have hlay := layer_N (G t).cn (fun b => (hl b).1) b
    have hrec : record G ρ₀ φ t (frames rep G ρ₀ l₀ φ t) b =
        ρ₀ t b + layer (G t).cn l b + recFaultAt G φ t b := by
      simp only [record, recFaultAt, pre, he, layer_add, Pi.add_apply]
      f2_abel
    have hL : (fun b => L n (l b)) = logi G l₀ t := funext fun b => (hl b).2
    change knillOut rep ((G t).C b) (ρ₀ t b) (record G ρ₀ φ t (frames rep G ρ₀ l₀ φ t) b)
      (φ.a₂ t b) (φ.corr t b) = _
    rw [hrec, knillOut_of_dec rep _ (hρ t b) hlay.1 (h t (by omega) b), hlay.2, hL]
    simp only [errAt, Pi.add_apply]
    abel

/-- **Every decoded Bell record is the ideal one**: if the record faults up to step `t` decode to
`0`, the decoded record of block `b` at step `t` is the logical value of the ideal record. -/
theorem dec_record_eq (hrep : IsRep rep) (hρ : ∀ t b, ρ₀ t b ∈ N n) (hl₀ : ∀ b, l₀ b ∈ N n)
    (t : ℕ) (h : ∀ s ≤ t, ∀ b, dec knillCorr n (recFaultAt G φ s b) = some 0) (b : Fin k) :
    dec knillCorr n (record G ρ₀ φ t (frames rep G ρ₀ l₀ φ t) b) =
      some (L n (ρ₀ t b) + layer (G t).cn (logi G l₀ t) b) := by
  obtain ⟨l, hl, he⟩ := frames_eq rep G ρ₀ l₀ φ hrep hρ hl₀ t fun s hs => h s hs.le
  have hlay := layer_N (G t).cn (fun b => (hl b).1) b
  have hrec : record G ρ₀ φ t (frames rep G ρ₀ l₀ φ t) b =
      (ρ₀ t b + layer (G t).cn l b) + recFaultAt G φ t b := by
    simp only [record, recFaultAt, pre, he, layer_add, Pi.add_apply]
    f2_abel
  have hL : (fun b => L n (l b)) = logi G l₀ t := funext fun b => (hl b).2
  rw [hrec, dec_add knillCorr n ((N n).add_mem (hρ t b) hlay.1), h t le_rfl b, map_add, hlay.2,
    hL]
  simp

/-- The record of the final transversal `Z` readout of block `b` from the frames `e`: the ideal
outcome `μ b` of the reference state, flipped by the `X` part of the frame and by the readout
faults. -/
def readout (μ : Fin k → Pos n → F2) (e : Fin k → Symp (Pos n) F2) (b : Fin k) :
    Symp (Pos n) F2 :=
  Symp.mk (μ b + Symp.x (e b) + φ.rd b) 0

/-- The readout fault of block `b` after `T` steps. -/
def rdFault (T : ℕ) (b : Fin k) : Symp (Pos n) F2 :=
  Symp.mk (Symp.x (errAt φ T b) + φ.rd b) 0

/-- **The decoded readout is the ideal logical outcome**: if all record faults and the readout
fault of block `b` decode to `0`, the decoded readout is the logical value of the ideal outcome
`μ b`, flipped by the `X` part of the logical frame of the ideal circuit. -/
theorem dec_readout_eq (hrep : IsRep rep) (hρ : ∀ t b, ρ₀ t b ∈ N n) (hl₀ : ∀ b, l₀ b ∈ N n)
    {μ : Fin k → Pos n → F2} (hμ : ∀ b, Symp.mk (μ b) 0 ∈ N n) (T : ℕ)
    (h : ∀ s < T, ∀ b, dec knillCorr n (recFaultAt G φ s b) = some 0) (b : Fin k)
    (hrd : dec knillCorr n (rdFault φ T b) = some 0) :
    dec knillCorr n (readout φ μ (frames rep G ρ₀ l₀ φ T) b) =
      some (L n (Symp.mk (μ b) 0) + px (logi G l₀ T b)) := by
  obtain ⟨l, hl, he⟩ := frames_eq rep G ρ₀ l₀ φ hrep hρ hl₀ T h
  have hrec : readout φ μ (frames rep G ρ₀ l₀ φ T) b =
      (Symp.mk (μ b) 0 + px (l b)) + rdFault φ T b := by
    rw [readout, rdFault, he]
    simp only [Pi.add_apply, map_add]
    change _ = Symp.mk (μ b) 0 + Symp.mk (Symp.x (l b)) 0 + _
    rw [Symp.mk_add, Symp.mk_add]
    congr 1
    abel
  rw [hrec, dec_add knillCorr n ((N n).add_mem (hμ b) (px_mem_N (hl b).1)), hrd, map_add, L_px,
    (hl b).2]
  simp

end Circuit

/-! ### Locations -/

/-- The kinds of locations of a teleportation step at one qubit of one block: the two Bell-pair
qubits, the `CNOT` and the two measurements of the Bell measurement, and the correction. -/
inductive Kind
  | bell1
  | bell2
  | gate
  | flipX
  | flipZ
  | corr
  deriving DecidableEq

instance : Fintype Kind :=
  ⟨{.bell1, .bell2, .gate, .flipX, .flipZ, .corr}, fun K => by cases K <;> simp⟩

/-- The slots of a qubit of a block: its input error, a location of step `t`, its readout. -/
abbrev Slot (T : ℕ) : Type := Unit ⊕ (Fin T × Kind) ⊕ Unit

/-- **The locations of a run** of `T` steps on `k` level-`n` blocks: the slots of every qubit of
every block, and the transversal `CNOT` of every step at every qubit position (one two-qubit
location acting on the control and the target block). -/
abbrev Loc (k n T : ℕ) : Type := (Fin k × Pos n × Slot T) ⊕ (Fin T × Pos n)

set_option synthInstance.maxSize 1024 in
instance (k n T : ℕ) : DecidableEq (Loc k n T) :=
  inferInstanceAs (DecidableEq ((Fin k × Pos n × (Unit ⊕ (Fin T × Kind) ⊕ Unit)) ⊕ (Fin T × Pos n)))

set_option synthInstance.maxSize 1024 in
instance (k n T : ℕ) : Fintype (Loc k n T) :=
  inferInstanceAs (Fintype ((Fin k × Pos n × (Unit ⊕ (Fin T × Kind) ⊕ Unit)) ⊕ (Fin T × Pos n)))

/-- The qubit position of a location. -/
def posOf {k n T : ℕ} : Loc k n T → Pos n
  | .inl (_, x, _) => x
  | .inr (_, x) => x

section Located

variable {k n : ℕ}

/-- The location of kind `K` at step `t` of qubit `x` of block `b` is faulty in the branch `φ`. -/
def KFault (φ : Faults k n) (t : ℕ) (b : Fin k) (x : Pos n) : Kind → Prop
  | .bell1 => x ∈ Symp.support (φ.a₁ t b)
  | .bell2 => x ∈ Symp.support (φ.a₂ t b)
  | .gate => x ∈ Symp.support (φ.meas t b).gateData ∪ Symp.support (φ.meas t b).gateAnc
  | .flipX => (φ.meas t b).flipX x ≠ 0
  | .flipZ => (φ.meas t b).flipZ x ≠ 0
  | .corr => x ∈ Symp.support (φ.corr t b)

/-- The location `l` is faulty in the branch `φ`. -/
def Faulty {T : ℕ} (φ : Faults k n) : Loc k n T → Prop
  | .inl (b, x, .inl _) => x ∈ Symp.support (φ.input b)
  | .inl (b, x, .inr (.inl (t, K))) => KFault φ t b x K
  | .inl (b, x, .inr (.inr _)) => φ.rd b x ≠ 0
  | .inr (t, x) => x ∈ Symp.support (φ.cn t).1 ∨ x ∈ Symp.support (φ.cn t).2

open scoped Classical in
/-- **The faulty locations of a branch.** -/
noncomputable def supp {T : ℕ} (φ : Faults k n) : Finset (Loc k n T) := univ.filter (Faulty φ)

theorem mem_supp {T : ℕ} {φ : Faults k n} {l : Loc k n T} : l ∈ supp φ ↔ Faulty φ l := by
  classical
  simp [supp]

variable {T : ℕ}

/-- The locations of the output errors of step `t - 1` of qubit `x` of block `b'` (its input
errors when `t = 0`): the second Bell qubit and the correction. -/
def prevLocs (t : ℕ) (b' : Fin k) (x : Pos n) : Finset (Loc k n T) :=
  if t = 0 then {.inl (b', x, .inl ())}
  else if h : t - 1 < T then
    {.inl (b', x, .inr (.inl (⟨t - 1, h⟩, .bell2))), .inl (b', x, .inr (.inl (⟨t - 1, h⟩, .corr)))}
  else ∅

theorem card_prevLocs_le (t : ℕ) (b' : Fin k) (x : Pos n) : #(prevLocs (T := T) t b' x) ≤ 2 := by
  unfold prevLocs
  split_ifs
  · simp
  · exact card_le_two
  · simp

theorem posOf_of_mem_prevLocs {t : ℕ} {b' : Fin k} {x : Pos n} {l : Loc k n T}
    (hl : l ∈ prevLocs t b' x) : posOf l = x := by
  unfold prevLocs at hl
  split_ifs at hl
  · rw [mem_singleton.1 hl]; rfl
  · rcases mem_insert.1 hl with h | h
    · rw [h]; rfl
    · rw [mem_singleton.1 h]; rfl
  · simp at hl

/-- **The output errors of step `t - 1` are supported on the qubits of their faulty locations.** -/
theorem support_errAt {φ : Faults k n} {t : ℕ} (ht : t ≤ T) {b' : Fin k} {x : Pos n}
    (hx : x ∈ Symp.support (errAt φ t b')) : ∃ l ∈ supp φ, l ∈ prevLocs (T := T) t b' x := by
  classical
  rcases t with _ | s
  · exact ⟨.inl (b', x, .inl ()), mem_supp.2 hx, by simp [prevLocs]⟩
  · have hs : s < T := by omega
    rcases mem_union.1 (Symp.support_add_subset _ _ hx) with h | h
    · refine ⟨.inl (b', x, .inr (.inl (⟨s, hs⟩, .bell2))), mem_supp.2 h, ?_⟩
      simp [prevLocs, hs]
    · refine ⟨.inl (b', x, .inr (.inl (⟨s, hs⟩, .corr))), mem_supp.2 h, ?_⟩
      simp [prevLocs, hs]

variable (G : ℕ → Gate k n)

/-- **The window of the decoding of block `b` at step `t`** at the qubit position `x`: the output
locations of step `t - 1` of `b` and of its `CNOT` partner, the `CNOT` of step `t`, and the first
Bell qubit and the Bell measurement of `b` at step `t`. -/
def win (t : Fin T) (b : Fin k) (x : Pos n) : Finset (Loc k n T) :=
  (nb (G t).cn b).biUnion (fun b' => prevLocs t b' x) ∪
    {.inr (t, x), .inl (b, x, .inr (.inl (t, .bell1))), .inl (b, x, .inr (.inl (t, .gate))),
      .inl (b, x, .inr (.inl (t, .flipX))), .inl (b, x, .inr (.inl (t, .flipZ)))}

/-- **Nine locations per qubit position in a window.** -/
theorem card_win_le (t : Fin T) (b : Fin k) (x : Pos n) : #(win G t b x) ≤ 9 := by
  refine (card_union_le _ _).trans ?_
  have h1 : #((nb (G t).cn b).biUnion fun b' => prevLocs (T := T) t b' x) ≤ 4 :=
    card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun b' _ => card_prevLocs_le _ _ _).trans
      (by rw [smul_eq_mul]; have := card_nb_le (G t).cn b; omega))
  have h2 : #({.inr (t, x), .inl (b, x, .inr (.inl (t, .bell1))),
      .inl (b, x, .inr (.inl (t, .gate))), .inl (b, x, .inr (.inl (t, .flipX))),
      .inl (b, x, .inr (.inl (t, .flipZ)))} : Finset (Loc k n T)) ≤ 5 := by
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact (card_insert_le _ _).trans (by simp)
  omega

theorem posOf_of_mem_win {t : Fin T} {b : Fin k} {x : Pos n} {l : Loc k n T}
    (hl : l ∈ win G t b x) : posOf l = x := by
  rcases mem_union.1 hl with h | h
  · obtain ⟨b', -, h'⟩ := mem_biUnion.1 h
    exact posOf_of_mem_prevLocs h'
  · simp only [mem_insert, mem_singleton] at h
    rcases h with h | h | h | h | h <;> (rw [h]; rfl)

/-- **The record fault of block `b` at step `t` is supported on the qubits of the faulty
locations of its window.** -/
theorem support_recFaultAt {φ : Faults k n} (t : Fin T) (b : Fin k) {x : Pos n}
    (hx : x ∈ Symp.support (recFaultAt G φ t b)) : ∃ l ∈ supp φ, l ∈ win G t b x := by
  classical
  have hwin1 : ∀ l, l ∈ supp φ → l ∈ ({.inr (t, x), .inl (b, x, .inr (.inl (t, .bell1))),
      .inl (b, x, .inr (.inl (t, .gate))), .inl (b, x, .inr (.inl (t, .flipX))),
      .inl (b, x, .inr (.inl (t, .flipZ)))} : Finset (Loc k n T)) →
      ∃ l ∈ supp φ, l ∈ win G t b x := fun l hl hl' => ⟨l, hl, mem_union_right _ hl'⟩
  rcases mem_union.1 (Symp.support_add_subset _ _ hx) with h | h
  · rcases mem_union.1 (Symp.support_add_subset _ _ h) with h | h
    · rcases mem_union.1 (Symp.support_add_subset _ _ h) with h | h
      · obtain ⟨b', hb', h'⟩ := support_layer_subset _ _ _ h
        obtain ⟨l, hl, hl'⟩ := support_errAt (T := T) t.isLt.le h'
        exact ⟨l, hl, mem_union_left _ (mem_biUnion.2 ⟨b', hb', hl'⟩)⟩
      · exact hwin1 (.inr (t, x)) (mem_supp.2 (support_inj_subset _ _ _ h)) (by simp)
    · exact hwin1 (.inl (b, x, .inr (.inl (t, .bell1)))) (mem_supp.2 h) (by simp)
  · rcases mem_support_bellFlip h with h | h | h
    · exact hwin1 (.inl (b, x, .inr (.inl (t, .gate)))) (mem_supp.2 h) (by simp)
    · exact hwin1 (.inl (b, x, .inr (.inl (t, .flipX)))) (mem_supp.2 h) (by simp)
    · exact hwin1 (.inl (b, x, .inr (.inl (t, .flipZ)))) (mem_supp.2 h) (by simp)

/-- **The window of the readout of block `b`** at the qubit position `x`: the output locations of
the last step and the readout location. -/
def rdWin (b : Fin k) (x : Pos n) : Finset (Loc k n T) :=
  prevLocs T b x ∪ {.inl (b, x, .inr (.inr ()))}

theorem card_rdWin_le (b : Fin k) (x : Pos n) : #(rdWin (T := T) b x) ≤ 3 :=
  (card_union_le _ _).trans (by have := card_prevLocs_le (T := T) T b x; simp; omega)

theorem posOf_of_mem_rdWin {b : Fin k} {x : Pos n} {l : Loc k n T} (hl : l ∈ rdWin b x) :
    posOf l = x := by
  rcases mem_union.1 hl with h | h
  · exact posOf_of_mem_prevLocs h
  · rw [mem_singleton.1 h]; rfl

/-- **The readout fault is supported on the qubits of the faulty locations of its window.** -/
theorem support_rdFault {φ : Faults k n} (b : Fin k) {x : Pos n}
    (hx : x ∈ Symp.support (rdFault φ T b)) : ∃ l ∈ supp φ, l ∈ rdWin (T := T) b x := by
  classical
  have hx' : Symp.x (errAt φ T b) x + φ.rd b x ≠ 0 := by
    simpa [rdFault, Symp.mem_support] using hx
  by_cases hr : φ.rd b x = 0
  · rw [hr, add_zero] at hx'
    obtain ⟨l, hl, hl'⟩ := support_errAt (T := T) le_rfl
      (Symp.mem_support.2 (Or.inl (by simpa using hx')))
    exact ⟨l, hl, mem_union_left _ hl'⟩
  · exact ⟨.inl (b, x, .inr (.inr ())), mem_supp.2 hr, by simp [rdWin]⟩

end Located

/-! ### Probabilities -/

section Prob

/-- **The union bound for faults in windows.** The locations `Ev` carry local stochastic faults
with rates `π`; the window `win x` of every position `x` has total rate at most `P`, and the
windows of distinct positions are disjoint. If every fault path of the event `E` meets the
window of every position of a member of `𝒲`, then `E` has probability at most
`∑ W ∈ 𝒲, P ^ #W`. -/
theorem prob_le_of_win {Ev Ps : Type*} [Fintype Ev] [DecidableEq Ev] [Finite Ps]
    {w : Finset Ev → ℝ} {π : Ev → ℝ} (hw : IsLocalStochastic w π)
    (win : Ps → Finset Ev) (hdisj : ∀ e x y, e ∈ win x → e ∈ win y → x = y) {P : ℝ}
    (hP0 : 0 ≤ P) (hP : ∀ x, ∑ e ∈ win x, π e ≤ P) (𝒲 : Finset (Finset Ps))
    (E : Finset Ev → Prop) [DecidablePred E]
    (hE : ∀ Ψ, E Ψ → ∃ W ∈ 𝒲, ∀ x ∈ W, ∃ e ∈ Ψ, e ∈ win x) :
    ∑ Ψ with E Ψ, w Ψ ≤ ∑ W ∈ 𝒲, P ^ #W := by
  classical
  have := Fintype.ofFinite Ps
  set sp : Ev → Finset Ps := fun e => univ.filter fun x => e ∈ win x
  have hm : ∀ e, #(sp e) ≤ 1 := fun e => card_le_one.2 fun x hx y hy =>
    hdisj e x y (mem_filter.1 hx).2 (mem_filter.1 hy).2
  have hP' : ∀ x, ∑ e with x ∈ sp e, π e ≤ P := fun x => by
    refine le_of_eq_of_le (sum_congr (by ext e; simp [sp]) fun _ _ => rfl) (hP x)
  have hmem : ∀ Ψ x, x ∈ eventFaultPath sp Ψ ↔ ∃ e ∈ Ψ, e ∈ win x := fun Ψ x => by
    simp [eventFaultPath, sp]
  calc ∑ Ψ with E Ψ, w Ψ
      ≤ ∑ Ψ ∈ 𝒲.biUnion (fun W => univ.filter fun Ψ => W ⊆ eventFaultPath sp Ψ), w Ψ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Ψ hΨ => ?_) fun Ψ _ _ => hw.nonneg Ψ
        obtain ⟨W, hW, hWΨ⟩ := hE Ψ (mem_filter.1 hΨ).2
        exact mem_biUnion.2 ⟨W, hW, mem_filter.2 ⟨mem_univ _, fun x hx => (hmem Ψ x).2
          (hWΨ x hx)⟩⟩
    _ ≤ ∑ W ∈ 𝒲, ∑ Ψ with W ⊆ eventFaultPath sp Ψ, w Ψ :=
        sum_biUnion_le_sum_of_nonneg _ _ _ hw.nonneg
    _ ≤ ∑ W ∈ 𝒲, P ^ #W := sum_le_sum fun W _ =>
        hw.sum_superset_eventFaultPath_le sp (m := 1) hm hP0 hP' W (j := #W) (by omega)

/-- The union bound over two finite families of events. -/
theorem sum_le_sum_of_exists₂ {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (A : Ω → Prop) [DecidablePred A] (E : I → Ω → Prop)
    [∀ i, DecidablePred (E i)] (F : J → Ω → Prop) [∀ j, DecidablePred (F j)]
    (h : ∀ ω, A ω → (∃ i, E i ω) ∨ ∃ j, F j ω) :
    ∑ ω with A ω, w ω ≤ ∑ i, ∑ ω with E i ω, w ω + ∑ j, ∑ ω with F j ω, w ω := by
  classical
  set SE := univ.biUnion fun i => univ.filter (E i)
  set SF := univ.biUnion fun j => univ.filter (F j)
  calc ∑ ω with A ω, w ω ≤ ∑ ω ∈ SE ∪ SF, w ω := by
        refine sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => hw ω
        rcases h ω (mem_filter.1 hω).2 with ⟨i, hi⟩ | ⟨j, hj⟩
        · exact mem_union_left _ (mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, hi⟩⟩)
        · exact mem_union_right _ (mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨mem_univ _, hj⟩⟩)
    _ ≤ ∑ ω ∈ SE, w ω + ∑ ω ∈ SF, w ω := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun ω _ => hw ω)
    _ ≤ ∑ i, ∑ ω with E i ω, w ω + ∑ j, ∑ ω with F j ω, w ω :=
        add_le_add (sum_biUnion_le_sum_of_nonneg _ _ _ hw) (sum_biUnion_le_sum_of_nonneg _ _ _ hw)

/-- **A decoding fails rarely**: if a frame `F Ψ` is supported on the positions whose window
meets the fault path, Knill's decoding of it fails with probability at most `(eb P n).1`. -/
theorem prob_dec_ne_le {n : ℕ} {Ev : Type*} [Fintype Ev] [DecidableEq Ev]
    {w : Finset Ev → ℝ} {π : Ev → ℝ} (hw : IsLocalStochastic w π)
    (win : Pos n → Finset Ev) (hdisj : ∀ e x y, e ∈ win x → e ∈ win y → x = y) {P : ℝ}
    (hP0 : 0 ≤ P) (hP : ∀ x, ∑ e ∈ win x, π e ≤ P) (F : Finset Ev → Symp (Pos n) F2)
    (hF : ∀ Ψ x, x ∈ Symp.support (F Ψ) → ∃ e ∈ Ψ, e ∈ win x) :
    ∑ Ψ with dec knillCorr n (F Ψ) ≠ some 0, w Ψ ≤ (eb P n).1 := by
  refine (prob_le_of_win hw win hdisj hP0 hP (wit n).1 _ fun Ψ hΨ => ?_).trans ?_
  · obtain ⟨W, hW, hWs⟩ := (dec_knill_wit n (F Ψ)).1 hΨ
    exact ⟨W, hW, fun x hx => hF Ψ x (hWs hx)⟩
  · simpa [prod_const] using (sum_wit_le hP0 n).1

variable {k n T : ℕ} (G : ℕ → Gate k n)

/-- **The run succeeds**: every record fault and every readout fault decodes to `0`. -/
def Success (T : ℕ) (φ : Faults k n) : Prop :=
  (∀ t < T, ∀ b, dec knillCorr n (recFaultAt G φ t b) = some 0) ∧
    ∀ b, dec knillCorr n (rdFault φ T b) = some 0

/-- **On a successful run every decoding is the ideal one**: every decoded Bell record has the
ideal logical value, and every decoded readout is the ideal logical outcome flipped by the known
logical frame. -/
theorem success_correct {rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2} (hrep : IsRep rep)
    {ρ₀ : ℕ → Fin k → Symp (Pos n) F2} (hρ : ∀ t b, ρ₀ t b ∈ N n)
    {l₀ : Fin k → Symp (Pos n) F2} (hl₀ : ∀ b, l₀ b ∈ N n) {μ : Fin k → Pos n → F2}
    (hμ : ∀ b, Symp.mk (μ b) 0 ∈ N n) {φ : Faults k n} (hs : Success G T φ) :
    (∀ t < T, ∀ b, dec knillCorr n (record G ρ₀ φ t (frames rep G ρ₀ l₀ φ t) b) =
      some (L n (ρ₀ t b) + layer (G t).cn (logi G l₀ t) b)) ∧
    ∀ b, dec knillCorr n (readout φ μ (frames rep G ρ₀ l₀ φ T) b) =
      some (L n (Symp.mk (μ b) 0) + px (logi G l₀ T b)) :=
  ⟨fun t ht b => dec_record_eq rep G ρ₀ l₀ φ hrep hρ hl₀ t
      (fun s hs' b => hs.1 s (by omega) b) b,
    fun b => dec_readout_eq rep G ρ₀ l₀ φ hrep hρ hl₀ hμ T hs.1 b (hs.2 b)⟩

variable {w : Finset (Loc k n T) → ℝ} {p : Loc k n T → ℝ} {q : ℝ}

open scoped Classical in
/-- **The threshold theorem of Knill's scheme for Clifford circuits, without post-selection.**
Under local stochastic noise of rate at most `q` per location, a run of `T` steps of a Clifford
circuit on `k` level-`n` blocks with a final readout fails (some record or readout fault does not
decode to `0`) with probability at most `(T + 1) k (eb (9 q) n).1`. -/
theorem prob_fail_le (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    {real : Finset (Loc k n T) → Faults k n} (hreal : PostSelected.IsRealization supp real) :
    ∑ Ψ with ¬ Success G T (real Ψ), w Ψ ≤ (T + 1) * k * (eb (9 * q) n).1 := by
  have hreal' : ∀ Ψ l, l ∈ supp (real Ψ) → l ∈ Ψ := fun Ψ l hl => hreal Ψ hl
  have hrate : ∀ s : Finset (Loc k n T), #s ≤ 9 → ∑ l ∈ s, p l ≤ 9 * q := fun s hs =>
    (sum_le_card_nsmul _ _ q fun l _ => hq l).trans (by
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hq0)
  have hrec : ∀ (t : Fin T) (b : Fin k),
      ∑ Ψ with dec knillCorr n (recFaultAt G (real Ψ) t b) ≠ some 0, w Ψ ≤ (eb (9 * q) n).1 :=
    fun t b => prob_dec_ne_le hw (win G t b) (fun l x y hx hy => (posOf_of_mem_win G hx).symm.trans
        (posOf_of_mem_win G hy)) (by positivity) (fun x => hrate _ (card_win_le G t b x))
      (fun Ψ => recFaultAt G (real Ψ) t b) fun Ψ x hx => by
        obtain ⟨l, hl, hl'⟩ := support_recFaultAt G t b hx
        exact ⟨l, hreal' Ψ l hl, hl'⟩
  have hrd : ∀ b : Fin k,
      ∑ Ψ with dec knillCorr n (rdFault (real Ψ) T b) ≠ some 0, w Ψ ≤ (eb (9 * q) n).1 :=
    fun b => prob_dec_ne_le hw (rdWin (T := T) b) (fun l x y hx hy =>
        (posOf_of_mem_rdWin hx).symm.trans (posOf_of_mem_rdWin hy)) (by positivity)
      (fun x => hrate _ ((card_rdWin_le b x).trans (by norm_num)))
      (fun Ψ => rdFault (real Ψ) T b) fun Ψ x hx => by
        obtain ⟨l, hl, hl'⟩ := support_rdFault b hx
        exact ⟨l, hreal' Ψ l hl, hl'⟩
  have hunion := sum_le_sum_of_exists₂ (w := w) hw.nonneg (fun Ψ => ¬ Success G T (real Ψ))
    (fun (tb : Fin T × Fin k) Ψ => dec knillCorr n (recFaultAt G (real Ψ) tb.1 tb.2) ≠ some 0)
    (fun b Ψ => dec knillCorr n (rdFault (real Ψ) T b) ≠ some 0) (fun Ψ hΨ => by
      simp only [Success, not_and_or, not_forall] at hΨ
      rcases hΨ with ⟨t, ht, b, hb⟩ | ⟨b, hb⟩
      · exact Or.inl ⟨(⟨t, ht⟩, b), hb⟩
      · exact Or.inr ⟨b, hb⟩)
  refine hunion.trans ?_
  rw [Fintype.sum_prod_type]
  have h1 : ∑ t : Fin T, ∑ b : Fin k,
      ∑ Ψ with dec knillCorr n (recFaultAt G (real Ψ) t b) ≠ some 0, w Ψ ≤
      T * k * (eb (9 * q) n).1 := by
    refine (sum_le_sum fun t _ => sum_le_sum fun b _ => hrec t b).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h2 : ∑ b : Fin k, ∑ Ψ with dec knillCorr n (rdFault (real Ψ) T b) ≠ some 0, w Ψ ≤
      k * (eb (9 * q) n).1 := by
    refine (sum_le_sum fun b _ => hrd b).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc _ ≤ T * k * (eb (9 * q) n).1 + k * (eb (9 * q) n).1 := add_le_add h1 h2
    _ = (T + 1) * k * (eb (9 * q) n).1 := by ring

open scoped Classical in
/-- **The threshold of Knill's scheme for Clifford circuits**: for `q ≤ 1 / 4212` per location,
at the level `2 K + 1` a run of `T` steps on `k` blocks fails with probability at most
`(T + 1) k (4212 q) ^ (2 ^ K) / 117`, which tends to `0` doubly exponentially in `K` for
`q < 1 / 4212`. -/
theorem prob_fail_le_odd (K : ℕ) {G : ℕ → Gate k (2 * K + 1)}
    {w : Finset (Loc k (2 * K + 1) T) → ℝ} {p : Loc k (2 * K + 1) T → ℝ}
    (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q) (hq1 : 4212 * q ≤ 1)
    {real : Finset (Loc k (2 * K + 1) T) → Faults k (2 * K + 1)}
    (hreal : PostSelected.IsRealization supp real) :
    ∑ Ψ with ¬ Success G T (real Ψ), w Ψ ≤ (T + 1) * k * ((4212 * q) ^ (2 ^ K) / 117) := by
  refine (prob_fail_le G hw hq hq0 hreal).trans ?_
  have h := (eb_odd_le (r := 9 * q) (by positivity) (by linarith) K).1
  rw [show (468 : ℝ) * (9 * q) = 4212 * q by ring] at h
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Prob

/-! ### The hypotheses are satisfiable -/

/-- The fault-free branch. -/
def zeroFaults (k n : ℕ) : Faults k n :=
  ⟨0, 0, 0, 0, fun _ _ => ⟨0, 0, 0, 0⟩, 0, 0⟩

theorem isRealization_zeroFaults (k n T : ℕ) :
    PostSelected.IsRealization (supp (T := T)) fun _ : Finset (Loc k n T) => zeroFaults k n := by
  intro Ψ l hl
  rw [mem_supp] at hl
  rcases l with ⟨b, x, _ | ⟨t, K⟩ | _⟩ | ⟨t, x⟩
  · simp [Faulty, zeroFaults] at hl
  · cases K <;> simp [Faulty, KFault, zeroFaults] at hl
  · simp [Faulty, zeroFaults] at hl
  · simp [Faulty, zeroFaults] at hl

open scoped Classical in
/-- **The hypotheses of `prob_fail_le_odd` are satisfiable**: independent noise of rate
`q ≤ 1 / 4212` on the locations of any circuit, and the fault-free realization. -/
theorem prob_fail_instance (K k T : ℕ) (G : ℕ → Gate k (2 * K + 1)) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : 4212 * q ≤ 1) :
    ∑ Ψ with ¬ Success G T (zeroFaults k (2 * K + 1)),
      faultWeight (fun _ : Loc k (2 * K + 1) T => q) Ψ ≤
        (T + 1) * k * ((4212 * q) ^ (2 ^ K) / 117) :=
  prob_fail_le_odd K (real := fun _ => zeroFaults k (2 * K + 1))
    (isLocalStochastic_faultWeight (fun _ => hq0) fun _ => by linarith) (fun _ => le_rfl) hq0 hq1
    (isRealization_zeroFaults k _ T)

end KnillConcat

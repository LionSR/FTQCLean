/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentInputGram
import FTQCLean.FT.Tower.CoherentReadout

/-!
# Fault runs of a prefix of the program

`FTQCLean.FT.Tower.CoherentCliffordFrames` expands the noisy evolution of the whole program into
fault runs (`QCoh.runSpan`, `QCoh.pathOp_mem_runSpan`). The proofs that follow the evolution step
by step need the span for every prefix `P` of the program: `QCoh.runSpanP` from the clear state,
`QRead.runSpanF` from an input `ξ₀`, with the steps at an ideal and at a faulty location
(`QCoh.ideal_step_runC`, `QCoh.fault_step_runC`, `QRead.ideal_step_runF`, `QRead.fault_step_runF`).
For the whole program `QRead.runSpanF D Φ ξ₀ D.prog` is `QCoh.runSpan D Φ ξ₀`
(`QRead.pathOp_mem_runSpanF`). `QIn.gensI` are the branches with Pauli faults of a prefix.

## Main statements

* `QCoh.ideal_step_runC`, `QCoh.fault_step_runC`: one location of a prefix from the clear state.
* `QRead.ideal_step_runF`, `QRead.fault_step_runF`, `QRead.pathOp_mem_runSpanF`: the same from an
  input.
* `QIn.mem_span_gensI_prod`, `QIn.exists_branch_of_mem_spanI`: the branches with Pauli faults.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Lemma 15.6.
-/

open Matrix Finset

namespace QCoh

open CSSTower HTower STower CoherentTower

section Runs

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

theorem runC_snoc (P : List (L × Op Q)) (x : L × Op Q)
    (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    runC (P ++ [x]) M = slotC x.1 (M x.1) (runC P M) :=
  runF_snoc cfg0 P x M

theorem runC_congr {P : List (L × Op Q)} {M M' : L → Bool → Matrix (Q → F2) (Q → F2) ℂ}
    (h : ∀ x ∈ P, M x.1 = M' x.1) : runC P M = runC P M' :=
  runF_congr h

end Runs

section Paths

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The span of the fault runs of the prefix `P` on `Φ`, tensored with bath vectors. -/
def runSpanP (D : STower.Circuit Out) (Φ : Finset D.L) (P : List (D.L × Op D.Q)) :
    Submodule ℂ (StateSp (Cfg D.L D.Q) H) :=
  Submodule.span ℂ {w | ∃ ξ ∈ (fun M => runC P M) '' Frames D Φ, ∃ h : H, w = tensV ξ h}

/-- An ideal location keeps the fault-run form. -/
theorem ideal_step_runC {D : STower.Circuit Out} {Φ : Finset D.L} {P : List (D.L × Op D.Q)}
    {x : D.L × Op D.Q} (hxp : x ∈ D.prog) (hxΦ : x.1 ∉ Φ) (A : H →L[ℂ] H)
    {v : StateSp (Cfg D.L D.Q) H} (hv : v ∈ runSpanP (H := H) D Φ P) :
    slotOp x.1 (idealK D x) (fun _ => A) v ∈ runSpanP (H := H) D Φ (P ++ [x]) := by
  refine map_mem_span (slotOp x.1 (idealK D x) (fun _ => A) :
    CoherentTower.Op (Cfg D.L D.Q) H).toLinearMap (fun w hw => ?_) hv
  obtain ⟨_, ⟨M, hM, rfl⟩, h, rfl⟩ := hw
  refine Submodule.subset_span ⟨runC (P ++ [x]) M, ⟨M, hM, rfl⟩, A h, ?_⟩
  change slotOp x.1 (idealK D x) (fun _ => A) (tensV (runC P M) h) = _
  rw [slotOp_tensV_const, runC_snoc, (hM x hxp).1 hxΦ]

/-- A faulty location is a combination of fault runs: its two outcomes split off with their bath
operators. -/
theorem fault_step_runC {D : STower.Circuit Out} {Φ : Finset D.L} {P : List (D.L × Op D.Q)}
    {x : D.L × Op D.Q} (hxp : x ∈ D.prog) (hx : x.1 ∉ P.map Prod.fst) (hxΦ : x.1 ∈ Φ)
    (M₁ : Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ) (hM₁ : ∀ b, IsLocalMat (opSupp x.2) (M₁ b))
    (E : Bool → H →L[ℂ] H) {v : StateSp (Cfg D.L D.Q) H} (hv : v ∈ runSpanP (H := H) D Φ P) :
    slotOp x.1 M₁ E v ∈ runSpanP (H := H) D Φ (P ++ [x]) := by
  refine map_mem_span (slotOp x.1 M₁ E : CoherentTower.Op (Cfg D.L D.Q) H).toLinearMap
    (fun w hw => ?_) hv
  obtain ⟨_, ⟨M, hM, rfl⟩, h, rfl⟩ := hw
  change slotOp x.1 M₁ E (tensV (runC P M) h) ∈ _
  rw [slotOp_tensV]
  refine Submodule.sum_mem _ fun b₀ _ => Submodule.subset_span ?_
  set M' := Function.update M x.1 (fun b => if b = b₀ then M₁ b else 0) with hM'
  refine ⟨runC (P ++ [x]) M', ⟨M', fun y hy => ⟨fun hyΦ => ?_, fun hyΦ b => ?_⟩, rfl⟩,
    E b₀ h, ?_⟩
  · have hne : y.1 ≠ x.1 := fun h => hyΦ (h ▸ hxΦ)
    rw [hM', Function.update_of_ne hne]
    exact (hM y hy).1 hyΦ
  · by_cases hyx : y.1 = x.1
    · have hyx' : y = x := List.inj_on_of_nodup_map D.nodup hy hxp hyx
      subst hyx'
      rw [hM', Function.update_self]
      split_ifs
      · exact hM₁ b
      · exact isLocalMat_zero _
    · rw [hM', Function.update_of_ne hyx]
      exact (hM y hy).2 hyΦ b
  · rw [runC_snoc, hM', Function.update_self,
      runC_congr (M' := M) fun z hz => Function.update_of_ne (ne_of_not_mem_fst hx hz) _ _]

end Paths

end QCoh

namespace QRead

open CSSTower HTower STower QCoh CoherentTower

section NoiseRuns

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The span of the fault runs on `Φ` from the input `ξ₀`, tensored with bath vectors. -/
def runSpanF (D : STower.Circuit Out) (Φ : Finset D.L) (ξ₀ : Cfg D.L D.Q → ℂ)
    (P : List (D.L × Op D.Q)) : Submodule ℂ (StateSp (Cfg D.L D.Q) H) :=
  Submodule.span ℂ {w | ∃ ξ ∈ (fun M => runF ξ₀ P M) '' Frames D Φ, ∃ h : H, w = tensV ξ h}

theorem ideal_step_runF {D : STower.Circuit Out} {Φ : Finset D.L} {ξ₀ : Cfg D.L D.Q → ℂ}
    {P : List (D.L × Op D.Q)} {x : D.L × Op D.Q} (hxp : x ∈ D.prog) (hxΦ : x.1 ∉ Φ)
    (A : H →L[ℂ] H) {v : StateSp (Cfg D.L D.Q) H} (hv : v ∈ runSpanF (H := H) D Φ ξ₀ P) :
    slotOp x.1 (idealK D x) (fun _ => A) v ∈ runSpanF (H := H) D Φ ξ₀ (P ++ [x]) := by
  refine map_mem_span (slotOp x.1 (idealK D x) (fun _ => A) :
    CoherentTower.Op (Cfg D.L D.Q) H).toLinearMap (fun w hw => ?_) hv
  obtain ⟨_, ⟨M, hM, rfl⟩, h, rfl⟩ := hw
  refine Submodule.subset_span ⟨runF ξ₀ (P ++ [x]) M, ⟨M, hM, rfl⟩, A h, ?_⟩
  change slotOp x.1 (idealK D x) (fun _ => A) (tensV (runF ξ₀ P M) h) = _
  rw [slotOp_tensV_const, runF_snoc, (hM x hxp).1 hxΦ]

theorem fault_step_runF {D : STower.Circuit Out} {Φ : Finset D.L} {ξ₀ : Cfg D.L D.Q → ℂ}
    {P : List (D.L × Op D.Q)} {x : D.L × Op D.Q} (hxp : x ∈ D.prog)
    (hx : x.1 ∉ P.map Prod.fst) (hxΦ : x.1 ∈ Φ)
    (M₁ : Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ) (hM₁ : ∀ b, IsLocalMat (opSupp x.2) (M₁ b))
    (E : Bool → H →L[ℂ] H) {v : StateSp (Cfg D.L D.Q) H}
    (hv : v ∈ runSpanF (H := H) D Φ ξ₀ P) :
    slotOp x.1 M₁ E v ∈ runSpanF (H := H) D Φ ξ₀ (P ++ [x]) := by
  refine map_mem_span (slotOp x.1 M₁ E : CoherentTower.Op (Cfg D.L D.Q) H).toLinearMap
    (fun w hw => ?_) hv
  obtain ⟨_, ⟨M, hM, rfl⟩, h, rfl⟩ := hw
  change slotOp x.1 M₁ E (tensV (runF ξ₀ P M) h) ∈ _
  rw [slotOp_tensV]
  refine Submodule.sum_mem _ fun b₀ _ => Submodule.subset_span ?_
  set M' := Function.update M x.1 (fun b => if b = b₀ then M₁ b else 0) with hM'
  refine ⟨runF ξ₀ (P ++ [x]) M', ⟨M', fun y hy => ⟨fun hyΦ => ?_, fun hyΦ b => ?_⟩, rfl⟩,
    E b₀ h, ?_⟩
  · have hne : y.1 ≠ x.1 := fun h => hyΦ (h ▸ hxΦ)
    rw [hM', Function.update_of_ne hne]
    exact (hM y hy).1 hyΦ
  · by_cases hyx : y.1 = x.1
    · have hyx' : y = x := List.inj_on_of_nodup_map D.nodup hy hxp hyx
      subst hyx'
      rw [hM', Function.update_self]
      split_ifs
      · exact hM₁ b
      · exact isLocalMat_zero _
    · rw [hM', Function.update_of_ne hyx]
      exact (hM y hy).2 hyΦ b
  · rw [runF_snoc, hM', Function.update_self,
      runF_congr (M' := M) fun z hz => Function.update_of_ne (ne_of_not_mem_fst hx hz) _ _]

/-- **Lemma 15.6 in operator form from an arbitrary input**: for coherent noise whose ideal parts
act on the bath independently of the outcome, the fault-path operator `W_Φ` maps `ξ₀ ⊗ h₀` into
the span of the fault runs on `Φ` from `ξ₀` tensored with bath vectors. -/
theorem pathOp_mem_runSpanF {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q)
    (hB : N.BathIndep) (Φ : Finset D.L) (ξ₀ : Cfg D.L D.Q → ℂ) (h₀ : H) :
    N.pathOp Φ (tensV ξ₀ h₀) ∈ runSpanF (H := H) D Φ ξ₀ D.prog :=
  pathOp_mem_runSpan N hB Φ ξ₀ h₀

end NoiseRuns

end QRead

namespace QIn

open CSSTower HTower STower QCoh CoherentTower MTower QRead

section Branches

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (β had ph dg : L → Bool) (φ₀ : (Q → F2) → ℂ)

/-- The image `K_{F, m} φ₀` of the input under the Kraus operator of a branch. -/
noncomputable def kvec (F : L → Fault) (P : List (L × Op Q)) (m : L → Bool) : (Q → F2) → ℂ :=
  skprod β had ph dg F P m *ᵥ φ₀

omit [Fintype L] in
theorem kvec_snoc (F : L → Fault) {P : List (L × Op Q)} (x : L × Op Q)
    (hx : x.1 ∉ P.map Prod.fst) (m : L → Bool) (f : Fault) (b : Bool) :
    kvec β had ph dg φ₀ (Function.update F x.1 f) (P ++ [x]) (Function.update m x.1 b) =
      skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 f b *ᵥ kvec β had ph dg φ₀ F P m := by
  simp only [kvec, skprod_snoc, Function.update_self, skprod_update _ _ _ _ _ hx,
    skprod_updateF _ _ _ _ _ hx, mulVec_mulVec]

/-- **The vectors of the Pauli-fault circuits from the input `φ₀`** after the prefix `P`. -/
def gensI (Φ : Finset L) (P : List (L × Op Q)) : Set (StateSp (Cfg L Q) H) :=
  {Ψ | ∃ (s : L → Bool) (F : L → Fault) (m : L → Bool) (h : H),
    (∀ l, l ∉ Φ → F l = 0) ∧ (∀ l, l ∉ P.map Prod.fst → s l = false) ∧
      qrec β F P m = regRec P s ∧ Ψ = vec s (kvec β had ph dg φ₀ F P m) h}

variable {β had ph dg φ₀}

theorem ideal_stepI {Φ : Finset L} {P : List (L × Op Q)} (x : L × Op Q)
    (hx : x.1 ∉ P.map Prod.fst) (hxΦ : x.1 ∉ Φ) (A : Bool → H →L[ℂ] H) {Ψ : StateSp (Cfg L Q) H}
    (hΨ : Ψ ∈ gensI β had ph dg φ₀ Φ P) :
    slotOp x.1 (fun b => skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 0 b) A Ψ ∈
      Submodule.span ℂ (gensI β had ph dg φ₀ Φ (P ++ [x])) := by
  obtain ⟨s, F, m, h, hF, hs, hrec, rfl⟩ := hΨ
  rw [slotOp_vec _ _ _ (hs x.1 hx)]
  refine Submodule.sum_mem _ fun b _ => Submodule.subset_span ?_
  have hF0 : F x.1 = 0 := hF x.1 hxΦ
  refine ⟨Function.update s x.1 b, F, Function.update m x.1 b, A b h, hF, fun l hl => ?_, ?_, ?_⟩
  · have hne : l ≠ x.1 := fun h => hl (by simp [h])
    rw [Function.update_of_ne hne]
    exact hs l fun h => hl (by simp [h])
  · rw [qrec_snoc, regRec_snoc, Function.update_self, Function.update_self, hF0,
      CSSTower.flipOf_zero,
      Bool.add_false, qrec_update _ _ hx, regRec_update hx, hrec]
  · congr 1
    have h := kvec_snoc β had ph dg φ₀ F x hx m 0 b
    rw [← hF0, Function.update_eq_self] at h
    rw [h, hF0]

theorem fault_stepI {Φ : Finset L} {P : List (L × Op Q)} (x : L × Op Q)
    (hx : x.1 ∉ P.map Prod.fst) (hxΦ : x.1 ∈ Φ) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (hM : ∀ b, IsLocalMat (opSupp x.2) (M b)) (E : Bool → H →L[ℂ] H)
    {Ψ : StateSp (Cfg L Q) H} (hΨ : Ψ ∈ gensI β had ph dg φ₀ Φ P) :
    slotOp x.1 M E Ψ ∈ Submodule.span ℂ (gensI β had ph dg φ₀ Φ (P ++ [x])) := by
  obtain ⟨s, F, m, h, hF, hs, hrec, rfl⟩ := hΨ
  rw [slotOp_vec _ _ _ (hs x.1 hx)]
  refine Submodule.sum_mem _ fun b _ => ?_
  have hspan := mem_span_skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 b (hM b)
  have h1 := Submodule.apply_mem_span_image_of_mem_span
    ((vecL (Function.update s x.1 b) (E b h)).comp (mulVecR (kvec β had ph dg φ₀ F P m))) hspan
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨N, ⟨f, b', hfb, rfl⟩, rfl⟩
  refine ⟨Function.update s x.1 b, Function.update F x.1 f, Function.update m x.1 b', E b h,
    fun l hl => ?_, fun l hl => ?_, ?_, ?_⟩
  · have hne : l ≠ x.1 := fun h => hl (h ▸ hxΦ)
    rw [Function.update_of_ne hne]
    exact hF l hl
  · have hne : l ≠ x.1 := fun h => hl (by simp [h])
    rw [Function.update_of_ne hne]
    exact hs l fun h => hl (by simp [h])
  · rw [qrec_snoc, regRec_snoc, Function.update_self, Function.update_self, Function.update_self,
      qrec_update _ _ hx, qrec_updateF _ _ hx, regRec_update hx, hrec]
    exact qupd_congr x.1 x.2 hfb _
  · change vec _ (_ *ᵥ _) _ = _
    rw [kvec_snoc β had ph dg φ₀ F x hx m f b']

/-- **The fault-path operators from an arbitrary input are combinations of Pauli-fault
circuits** (Lemma 15.6 with Theorem 10.1, from the input `φ₀`). -/
theorem mem_span_gensI_prod (Φ : Finset L) (h₀ : H) :
    ∀ (P : List (L × Op Q)), (P.map Prod.fst).Nodup →
      ∀ y : L → CoherentTower.Op (Cfg L Q) H,
      (∀ x ∈ P, (x.1 ∉ Φ → ∃ A : Bool → H →L[ℂ] H,
          y x.1 = slotOp x.1 (fun b => skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 0 b) A) ∧
        (x.1 ∈ Φ → ∃ (n : ℕ) (M : Fin n → Bool → Matrix (Q → F2) (Q → F2) ℂ)
          (E : Fin n → Bool → H →L[ℂ] H),
          (∀ i b, IsLocalMat (opSupp x.2) (M i b)) ∧ y x.1 = ∑ i, slotOp x.1 (M i) (E i))) →
      (P.map fun x => y x.1).reverse.prod (vec 0 φ₀ h₀) ∈
        Submodule.span ℂ (gensI β had ph dg φ₀ Φ P) := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro _ y _
    refine Submodule.subset_span ⟨0, 0, 0, h₀, fun _ _ => rfl, fun _ _ => rfl, rfl, ?_⟩
    rw [List.map_nil, List.reverse_nil, List.prod_nil, one_apply_eq_self]
    congr 1
    change φ₀ = (1 : Matrix (Q → F2) (Q → F2) ℂ) *ᵥ φ₀
    rw [one_mulVec]
  | append_singleton P x ih =>
    intro hnd y hy
    have hnd' : (P.map Prod.fst).Nodup := by
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).1
    have hx : x.1 ∉ P.map Prod.fst := by
      rw [List.map_append] at hnd
      intro h
      exact (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_singleton_self _) rfl
    have ih' := ih hnd' y fun z hz => hy z (List.mem_append_left _ hz)
    rw [List.map_append, List.reverse_append, List.map_singleton, List.reverse_singleton,
      List.singleton_append, List.prod_cons]
    change y x.1 ((P.map fun x => y x.1).reverse.prod _) ∈ _
    obtain ⟨hid, hfa⟩ := hy x (List.mem_append_right _ (List.mem_singleton_self _))
    by_cases hxΦ : x.1 ∈ Φ
    · obtain ⟨n, M, E, hM, hyx⟩ := hfa hxΦ
      rw [hyx]
      refine map_mem_span (∑ i, slotOp x.1 (M i) (E i) : CoherentTower.Op (Cfg L Q) H).toLinearMap
        (fun v hv => ?_) ih'
      change (∑ i, slotOp x.1 (M i) (E i)) v ∈ _
      rw [FunLike.coe_sum, Finset.sum_apply]
      exact Submodule.sum_mem _ fun i _ => fault_stepI x hx hxΦ (M i) (hM i) (E i) hv
    · obtain ⟨A, hyx⟩ := hid hxΦ
      rw [hyx]
      exact map_mem_span _ (fun v hv => ideal_stepI x hx hxΦ A hv) ih'

/-- **The support of a combination of Pauli-fault vectors from `φ₀`.** -/
theorem exists_branch_of_mem_spanI {Φ : Finset L} {P : List (L × Op Q)}
    {Ψ : StateSp (Cfg L Q) H} (hΨ : Ψ ∈ Submodule.span ℂ (gensI β had ph dg φ₀ Φ P))
    (p : Cfg L Q) (hp : Ψ p ≠ 0) :
    ∃ (F : L → Fault) (m : L → Bool), (∀ l, l ∉ Φ → F l = 0) ∧ qrec β F P m = regRec P p.1 ∧
      kvec β had ph dg φ₀ F P m p.2 ≠ 0 := by
  induction hΨ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨s, F, m, h, hF, -, hrec, rfl⟩ := hv
    rw [vec_apply] at hp
    split_ifs at hp with hps
    · refine ⟨F, m, hF, by rw [hps, hrec], fun h0 => hp ?_⟩
      rw [h0, zero_smul]
    · exact absurd rfl hp
  | zero => exact absurd rfl hp
  | add v w _ _ hv hw =>
    rw [PiLp.add_apply] at hp
    by_cases h : v p = 0
    · rw [h, zero_add] at hp
      exact hw hp
    · exact hv h
  | smul c v _ hv =>
    rw [PiLp.smul_apply] at hp
    exact hv (right_ne_zero_of_smul hp)

/-- The product of locations with idle bath maps `ξ₀ ⊗ h` to the fault run tensored with `h`. -/
theorem prod_slotOp_tensVF (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) (h : H)
    (ξ₀ : Cfg L Q → ℂ) :
    ∀ P : List (L × Op Q),
      (P.map fun x => (slotOp x.1 (M x.1) (fun _ => ContinuousLinearMap.id ℂ H) :
        CoherentTower.Op (Cfg L Q) H)).reverse.prod (tensV ξ₀ h) = tensV (runF ξ₀ P M) h := by
  intro P
  induction P using List.reverseRecOn with
  | nil => simp [runF]
  | append_singleton P x ih =>
    rw [List.map_append, List.reverse_append, List.map_singleton, List.reverse_singleton,
      List.singleton_append, List.prod_cons, mul_apply_eq_comp, ih,
      slotOp_tensV_const, ContinuousLinearMap.id_apply, runF_snoc]

end Branches

end QIn

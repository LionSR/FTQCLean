/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.HamiltonianFamily
import FTQCLean.FT.Generic.CoherentNoise.Cut
import FTQCLean.FT.Generic.CoherentNoise.Pure
import FTQCLean.FT.Hamiltonian.Model.Cut

/-!
# Hamiltonian noise on a circuit with an operator between two locations

Gottesman, Lemma 15.6 with Section 15.8.3, eqs. (15.59)-(15.61), for a circuit over any alphabet
of gates. A unitary operator `U` on the systems is inserted into the evolution of computer and bath
at a time that separates the first `k` locations from the others. The fault-path operators of this
evolution map every state of computer and bath with blank cells to states with the amplitudes of
the fault runs of the circuit with `U` before the location `k`.

The state of the systems before the first location is arbitrary; it may be entangled with the bath.

## Main definitions

* `HamNoise.blankI`: the states of systems and bath with blank cells.

## Main statements

* `HamNoise.HamModel.rest_eq_drop`: the locations after the time that separates them.
* `HamNoise.HamModel.IsStepwise.cutW_mem_tensSp_cutSpan`: **the form of the fault paths**;
  `HamNoise.HamModel.IsStepwise.cutW_mem_tensSp_cutSpan_of_mem`: the same for coupling terms that
  may act at several locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2, Lemma 15.6, Theorem 15.5, eqs. (15.59)-(15.61).
-/

open Matrix Finset
open scoped Kronecker

namespace HilbertMB

open HilbertStrip Compile QHam CoherentTower NonMarkovianModel NonMarkovianLimit

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

/-- One operator more after those of `S`. -/
theorem mulVec_mem_act {X : Type} [Fintype X] {S S' : Submodule ℂ (Matrix X X ℂ)}
    {V : Submodule ℂ (X → ℂ)} {N : Matrix X X ℂ} (h : ∀ K ∈ S, N * K ∈ S') {x : X → ℂ}
    (hx : x ∈ act S V) : N *ᵥ x ∈ act S' V := by
  have h1 : act S V ≤ (act S' V).comap N.mulVecLin := act_le.2 fun K hK y hy => by
    change N *ᵥ (K *ᵥ y) ∈ act S' V
    rw [mulVec_mulVec]
    exact mem_act (h K hK) hy
  exact h1 hx

namespace ACircuit

variable {A : Alphabet Lb} {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
  (C : ACircuit A n B M Out)

/-- **The vectors reached by the locations `pre` of the fault runs on `Φ` with the visible outcomes
`v`**, from an arbitrary initial state. -/
noncomputable def reachV (Φ : Finset (Fin (n + 2))) (v : ∀ j, A.Ov (C.prog.sh j))
    (pre : List (Fin (n + 2))) : Submodule ℂ ((B → Lb) → ℂ) :=
  act (C.prog.data.ops (· ∈ Φ) v pre C.m0) ⊤

open Classical in
/-- **The vectors reached by the locations `pre` of the fault runs with the operator `U` before the
location `k`**, for lists `pre` of at least `k` locations. -/
noncomputable def cutReachV (U : Matrix (B → Lb) (B → Lb) ℂ) (k : ℕ) (Φ : Finset (Fin (n + 2)))
    (v : ∀ j, A.Ov (C.prog.sh j)) (pre : List (Fin (n + 2))) : Submodule ℂ ((B → Lb) → ℂ) :=
  if k ≤ pre.length then
    act (C.prog.data.ops (· ∈ Φ) v (pre.drop k) (C.prog.data.memL v (pre.take k) C.m0) *
      (Submodule.span ℂ {U} * C.prog.data.ops (· ∈ Φ) v (pre.take k) C.m0)) ⊤
  else ⊥

variable {C} {Φ : Finset (Fin (n + 2))} {pre : List (Fin (n + 2))} {i : Fin (n + 2)}
  {U : Matrix (B → Lb) (B → Lb) ℂ} {k : ℕ}

theorem reachV_congr {v v' : ∀ j, A.Ov (C.prog.sh j)} (h : ∀ k ∈ pre, v k = v' k) :
    C.reachV Φ v pre = C.reachV Φ v' pre :=
  congrArg (act · ⊤) (LocData.ops_congr _ _ h _)

theorem lift_mulVec_mem_reachV (v : ∀ j, A.Ov (C.prog.sh j)) :
    ∀ L ∈ locSp (C.prog.sh i) (i ∈ Φ) (C.prog.sel i (C.prog.data.memL v pre C.m0)) (v i),
      ∀ x ∈ C.reachV Φ v pre, lift (C.prog.pos i) L *ᵥ x ∈ C.reachV Φ v (pre ++ [i]) :=
  fun _ hL _ => mulVec_mem_act fun _ hN => lift_mul_mem_ops hL hN

theorem mulVec_mem_cutReachV (h : pre.length = k) (v : ∀ j, A.Ov (C.prog.sh j))
    {x : (B → Lb) → ℂ} (hx : x ∈ C.reachV Φ v pre) : U *ᵥ x ∈ C.cutReachV U k Φ v pre := by
  rw [cutReachV, ite_eq_left h.ge, List.drop_eq_nil_of_le h.le, List.take_of_length_le h.le]
  have h1 := mem_act (Submodule.mem_span_singleton_self (R := ℂ) U) hx
  rw [reachV, act_act] at h1
  exact act_mono (one_mul _).ge le_rfl h1

theorem cutReachV_congr {v v' : ∀ j, A.Ov (C.prog.sh j)} (h : ∀ k ∈ pre, v k = v' k) :
    C.cutReachV U k Φ v pre = C.cutReachV U k Φ v' pre := by
  have h1 : ∀ i ∈ pre.take k, v i = v' i := fun i hi => h i (List.mem_of_mem_take hi)
  unfold cutReachV
  rw [LocData.memL_congr (D := C.prog.data) h1, LocData.ops_congr C.prog.data _ h1,
    LocData.ops_congr C.prog.data _ fun i hi => h i (List.mem_of_mem_drop hi)]

theorem lift_mulVec_mem_cutReachV (v : ∀ j, A.Ov (C.prog.sh j)) :
    ∀ L ∈ locSp (C.prog.sh i) (i ∈ Φ) (C.prog.sel i (C.prog.data.memL v pre C.m0)) (v i),
      ∀ x ∈ C.cutReachV U k Φ v pre,
        lift (C.prog.pos i) L *ᵥ x ∈ C.cutReachV U k Φ v (pre ++ [i]) := by
  intro L hL x hx
  by_cases hk : k ≤ pre.length
  · have hk' : k ≤ (pre ++ [i]).length := hk.trans (by simp)
    rw [cutReachV, ite_eq_left hk] at hx
    rw [cutReachV, ite_eq_left hk', List.drop_append_of_le_length hk,
      List.take_append_of_le_length hk]
    refine mulVec_mem_act (fun N hN => ?_) hx
    refine Submodule.mul_induction_on hN (fun N₂ hN₂ N₁ hN₁ => ?_) fun N₁ N₂ h₁ h₂ => ?_
    · rw [← Matrix.mul_assoc]
      refine Submodule.mul_mem_mul (lift_mul_mem_ops ?_ hN₂) hN₁
      have h1 := LocData.memL_append C.prog.data v (pre.take k) (pre.drop k) C.m0
      rw [List.take_append_drop] at h1
      exact h1 ▸ hL
    · rw [Matrix.mul_add]
      exact Submodule.add_mem _ h₁ h₂
  · rw [cutReachV, ite_eq_right hk, Submodule.mem_bot] at hx
    rw [hx, mulVec_zero]
    exact Submodule.zero_mem _

theorem cutReachV_le_cutV (hk : k ≤ n + 2) (v : ∀ j, A.Ov (C.prog.sh j)) :
    C.cutReachV U k Φ v (List.finRange (n + 2)) ≤ C.cutV U k Φ v := by
  have h : ∀ i, i ∈ Φ → i ∈ Φ ∪ C.startSet := fun i hi => mem_union_left _ hi
  rw [cutReachV, ite_eq_left (hk.trans_eq (List.length_finRange).symm)]
  refine act_mono ?_ le_rfl
  refine le_of_le_of_eq ?_ (mul_assoc _ _ _).symm
  refine mul_le_mul' (LocData.ops_mono _ h _ _ _) (mul_le_mul' ?_ (LocData.ops_mono _ h _ _ _))
  exact (mul_one _).ge.trans (mul_le_mul' le_rfl (Submodule.one_le.2 (LocData.one_mem_jn _ _ _)))

/-- **An operator on the systems between two locations**: if `U` maps the vectors `R v pre` reached
before the last locations `l` into `R' v pre`, it maps the amplitudes with the vectors `R` to those
with the vectors `R'`. -/
theorem one_kronecker_mulVec_mem_ampR {b : C.Rec} {l : List (Fin (n + 2))}
    {R R' : (∀ j, A.Ov (C.prog.sh j)) → List (Fin (n + 2)) → Submodule ℂ ((B → Lb) → ℂ)}
    (h : ∀ v pre, pre ++ l = List.finRange (n + 2) → ∀ x ∈ R v pre, U *ᵥ x ∈ R' v pre)
    {ξ : C.Rec × (B → Lb) → ℂ} (hξ : ξ ∈ C.ampR b R l) :
    ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) *ᵥ ξ ∈ C.ampR b R' l := by
  intro o
  have h1 : ∀ q, (((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) *ᵥ ξ) (o, q) =
      (U *ᵥ fun q => ξ (o, q)) q := fun q => by
    change ∑ p, _ = ∑ q', _
    rw [Fintype.sum_prod_type, sum_eq_single o (fun o' _ ho => sum_eq_zero fun q' _ => ?_)
      (by simp)]
    · exact sum_congr rfl fun q' _ => by simp [kroneckerMap_apply]
    · simp [kroneckerMap_apply, Matrix.one_apply_ne ho.symm]
  refine ⟨fun hk' q => ?_, fun pre hp => ?_⟩
  · rw [h1, show (fun q => ξ (o, q)) = 0 from funext ((hξ o).1 hk'), mulVec_zero]
    rfl
  · rw [funext h1]
    exact h _ pre hp _ ((hξ o).2 pre hp)

/-- The same for states of the systems and a bath. -/
theorem matB_one_kronecker_mem_tensSp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {b : C.Rec} {l : List (Fin (n + 2))}
    {R R' : (∀ j, A.Ov (C.prog.sh j)) → List (Fin (n + 2)) → Submodule ℂ ((B → Lb) → ℂ)}
    (h : ∀ v pre, pre ++ l = List.finRange (n + 2) → ∀ x ∈ R v pre, U *ᵥ x ∈ R' v pre)
    {Ψ : StateSp (C.Rec × (B → Lb)) H} (hΨ : Ψ ∈ tensSp H (C.ampR b R l)) :
    matB ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) 1 Ψ ∈ tensSp H (C.ampR b R' l) := by
  refine Submodule.span_induction (p := fun Ψ _ => matB _ _ Ψ ∈ tensSp H (C.ampR b R' l))
    ?_ ?_ (fun _ _ _ _ h1 h2 => ?_) (fun c _ _ h1 => ?_) hΨ
  · rintro _ ⟨ξ, hξ, h', rfl⟩
    rw [matB_tensV]
    exact tensV_mem_tensSp (one_kronecker_mulVec_mem_ampR h hξ) _
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rw [map_add]
    exact Submodule.add_mem _ h1 h2
  · rw [map_smul]
    exact Submodule.smul_mem _ c h1

end ACircuit

end Kit

end HilbertMB

namespace HamNoise

open HilbertMB HilbertMB.Kit HilbertMB.Kit.ACircuit QHam QCoh CoherentTower NonMarkovianModel
  NonMarkovianLimit

/-- **The states of systems and bath with blank cells** `b`, as an isometry. -/
noncomputable def blankI {R Y : Type} [Fintype R] [DecidableEq R] [Fintype Y] (b : R) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] : StateSp Y H →ₗᵢ[ℂ] StateSp (R × Y) H where
  toFun Ψ := WithLp.toLp 2 fun p => if p.1 = b then Ψ p.2 else 0
  map_add' Ψ Ψ' := by
    ext p
    by_cases h : p.1 = b <;> simp [h]
  map_smul' c Ψ := by
    ext p
    by_cases h : p.1 = b <;> simp [h]
  norm_map' Ψ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
      sum_eq_single b (fun o _ ho => sum_eq_zero fun q _ => ?_) (by simp)]
    · exact sum_congr rfl fun q _ => by simp
    · simp [ho]

theorem blankI_apply {R Y : Type} [Fintype R] [DecidableEq R] [Fintype Y] (b : R) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (Ψ : StateSp Y H) (p : R × Y) :
    blankI b H Ψ p = if p.1 = b then Ψ p.2 else 0 := rfl

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B Mm Out : Type}
  [Fintype B] [DecidableEq B] {C : ACircuit A n B Mm Out}

/-- A state with blank cells is a sum of products with a state of the bath. -/
theorem blankI_mem_tensSp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : C.Rec)
    (Ψ : StateSp (B → Lb) H) (Φ : Finset (Fin (n + 2))) :
    blankI b H Ψ ∈ tensSp H (C.ampR b (C.reachV Φ) (List.finRange (n + 2))) := by
  have h : blankI b H Ψ = ∑ q, tensV (Pi.single (b, q) 1 : C.Rec × (B → Lb) → ℂ) (Ψ q) := by
    ext ⟨o, q⟩
    rw [blankI_apply, WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single q (fun q' _ hq => ?_)
      (by simp)]
    · rw [tensV_apply]
      by_cases ho : o = b <;> simp [ho]
    · rw [tensV_apply, Pi.single_eq_of_ne (fun h => hq (Prod.mk.inj h).2.symm), zero_smul]
  rw [h]
  refine Submodule.sum_mem _ fun q _ => tensV_mem_tensSp (fun o => ⟨?_, fun pre hp => ?_⟩) _
  · rintro ⟨k, -, hk⟩ q'
    exact Pi.single_eq_of_ne (fun h => hk (congrFun (Prod.mk.inj h).1 k)) _
  · obtain rfl : pre = [] := by simpa using hp
    exact (one_mulVec fun q' => (Pi.single (b, q) 1 : C.Rec × (B → Lb) → ℂ) (o, q')) ▸
      mem_act (Submodule.one_le.1 le_rfl) Submodule.mem_top

namespace HamModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
  {b : C.Rec} {M : HamModel (kitData C b) H r} {c k : ℕ}

/-- **The locations after a time that separates the first `k` locations from the others.** -/
theorem rest_eq_drop (hc : ∀ i : Fin (n + 2), M.time i < c ↔ i.val < k) :
    M.rest c = (List.finRange (n + 2)).drop k := by
  change (List.finRange (n + 2)).filter (fun l => c ≤ M.time l) = _
  conv_lhs => rw [← List.take_append_drop k (List.finRange (n + 2))]
  rw [List.filter_append, List.filter_eq_nil_iff.2 fun i hi => ?_, List.nil_append,
    List.filter_eq_self.2 fun i hi => ?_]
  · have h1 := mem_drop_finRange.1 hi
    have h2 := mt (hc i).1 (not_lt.2 h1)
    exact decide_eq_true (not_lt.1 h2)
  · have h1 := (hc i).2 (mem_take_finRange.1 hi)
    simpa using h1

/-- **The form of the fault paths with an operator inserted**, for coupling terms `h` with labels
`cl` that may act at several locations: at a time `c` that separates the first `k` locations from
the others an operator `U` is inserted. If the terms with a label in `Ω` act at locations of `Φ`,
the fault-path operator of `Ω` maps every state of systems and bath with blank cells to states with
the amplitudes of the fault runs on `Φ` with `U` before the location `k`. -/
theorem IsStepwise.cutW_mem_tensSp_cutSpan_of_mem (hM : M.IsStepwise)
    (hc : ∀ i : Fin (n + 2), M.time i < c ↔ i.val < k) (hcs : c ≤ M.steps) (hk : k ≤ n + 2)
    {r' : ℕ} {h : Fin (r' + 1) → ℝ → CoherentTower.Op (kitData C b).X H}
    (hh : ∀ a, IsStepwiseContinuous (h a) M.steps) {E : Type*} [DecidableEq E]
    {cl : ℕ → Fin (r' + 1) → E} {Ω : Finset E} {Φ : Finset (Fin (n + 2))}
    (hΩ : ∀ j < M.steps, ∀ a, cl j a ∈ Ω → ∀ s ∈ Set.Ico (0 : ℝ) 1,
      h a (j + s) ∈ tensAlg H (M.badAlg Φ (M.layer j)))
    (U : Matrix (B → Lb) (B → Lb) ℂ) (Ψ : StateSp (B → Lb) H) :
    NonMarkovianLimit.cutW M.HS (fun s => matB 1 (M.HB s)) h cl M.steps c Ω
      (matB ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) 1) (blankI b H Ψ) ∈ tensSp H (C.cutSpan U k Φ) := by
  let Mh : C.HamModel H r := ⟨b, M, hM⟩
  have : Nonempty (kitData C b).X := Kit.ACircuit.HamModel.nonempty_conf C
  refine tensSp_mono (F := C.ampR b (C.cutReachV U k Φ) []) (fun ξ hξ o =>
    cutReachV_le_cutV hk _ ((hξ o).2 (List.finRange (n + 2)) (List.append_nil _))) ?_
  refine hM.cutW_mem_tensSp_of_mem (isLocal_kitData C b) hcs hh hΩ (S₁ := C.ampR b (C.reachV Φ))
    (S₂ := C.ampR b (C.cutReachV U k Φ))
    (fun pre i l hl hi ξ hξ => ?_) (fun pre i l hl hi N hN ξ hξ => ?_)
    (fun pre i l hl hi ξ hξ => ?_) (fun pre i l hl hi N hN ξ hξ => ?_)
    (fun ξ hξ o => ?_) (blankI_mem_tensSp b Ψ Φ)
  · exact Mh.idealOp_mulVec_mem_ampR Φ hl (fun _ _ h => reachV_congr h)
      lift_mulVec_mem_reachV hξ
  · exact Mh.mulVec_mem_ampR hl (fun _ _ h => reachV_congr h) lift_mulVec_mem_reachV hi hN hξ
  · exact Mh.idealOp_mulVec_mem_ampR Φ hl (fun _ _ h => cutReachV_congr h)
      lift_mulVec_mem_cutReachV hξ
  · exact Mh.mulVec_mem_ampR hl (fun _ _ h => cutReachV_congr h) lift_mulVec_mem_cutReachV hi hN
      hξ
  · rw [rest_eq_drop hc] at hξ ⊢
    refine one_kronecker_mulVec_mem_ampR (fun v pre hp x hx => mulVec_mem_cutReachV ?_ v hx) hξ o
    have h2 : pre = (List.finRange (n + 2)).take k := List.append_cancel_right
      (hp.trans (List.take_append_drop k _).symm)
    rw [h2, List.length_take, List.length_finRange, min_eq_left hk]

/-- **The form of the fault paths with an operator inserted** (Gottesman, eqs. (15.59), (15.60)):
at a time `c` that separates the first `k` locations from the others an operator `U` is inserted.
The fault-path operator of `Φ` maps every state of systems and bath with blank cells to states with
the amplitudes of the fault runs on `Φ` with `U` before the location `k`. -/
theorem IsStepwise.cutW_mem_tensSp_cutSpan (hM : M.IsStepwise)
    (hc : ∀ i : Fin (n + 2), M.time i < c ↔ i.val < k) (hcs : c ≤ M.steps) (hk : k ≤ n + 2)
    (U : Matrix (B → Lb) (B → Lb) ℂ) (Φ : Finset (Fin (n + 2))) (Ψ : StateSp (B → Lb) H) :
    M.cutW c Φ (matB ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) 1) (blankI b H Ψ) ∈
      tensSp H (C.cutSpan U k Φ) :=
  hM.cutW_mem_tensSp_cutSpan_of_mem hc hcs hk hM.hSB_stepwise (fun _ hj _ ha _ hs =>
    M.hSB_mem_badAlg (isLocal_kitData C b) (Ξ := Φ.map Function.Embedding.some)
      (fun i hi => by simpa using hi) hj ha hs) U Ψ

end HamModel

end HamNoise

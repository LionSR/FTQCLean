/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitHamiltonianModel

/-!
# Lemma 15.6 for a circuit over any alphabet of gates

Gottesman, Section 15.8.3. The evolution of a computer coupled to a bath by terms of norm at most
`η` is a sum of operators, one for every set `Φ` of locations (a fault path), such that the
operator of `Φ` performs the ideal circuit outside `Φ` and the sum over all fault paths through the
locations of `S` has norm at most `(m η) ^ |S|`, `m` the number of coupling terms of a location.
This file proves it for a Hamiltonian model of a circuit over any alphabet of gates
(`HilbertMB.Kit.ACircuit.HamModel`): the fault-path operators, applied to the initial states, are a
family `QHam.IsSpanFamily` for the amplitudes of the fault runs of the circuit, which is the
hypothesis of Lemma 15.7 for the simulations by any kit.

The amplitudes are followed one location at a time. Before the locations of a list `l` the cells of
these locations are blank, and at every record the amplitude vector is a combination of fault runs
through the locations before `l` with the outcomes of the record.

## Main definitions

* `Kit.ACircuit.ampR`, `Kit.ACircuit.ampS`: the amplitudes before the last locations.
* `Kit.ACircuit.HamModel.fam`: the fault-path operators on the initial states.

## Main statements

* `Kit.ACircuit.op_mulVec_mem_ampR`: one location.
* `Kit.ACircuit.HamModel.sum_fam_apply`: the fault-path operators sum to the evolution.
* `Kit.ACircuit.HamModel.isSpanFamily_fam`: **Lemma 15.6 for any circuit over an alphabet**, with
  the rate `m η`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.6, eqs. (15.33)-(15.42), (15.59)-(15.61).
-/

open Matrix Finset

namespace HilbertMB

open HilbertStrip Compile QHam CoherentTower NonMarkovianModel NonMarkovianLimit

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

namespace ACircuit

variable {A : Alphabet Lb} {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
  (C : ACircuit A n B M Out)

/-- **Amplitudes before the last locations `l`**, for subspaces `R v pre` of the vectors reached by
the locations `pre` with the visible outcomes `v`: the amplitude is zero at the records with a cell
of `l` that is not blank, and the slice at every record is a vector reached by the locations before
`l` with the outcomes of the record. -/
def ampR (blank : C.Rec)
    (R : (∀ j, A.Ov (C.prog.sh j)) → List (Fin (n + 2)) → Submodule ℂ ((B → Lb) → ℂ))
    (l : List (Fin (n + 2))) : Submodule ℂ (C.Rec × (B → Lb) → ℂ) where
  carrier := {ξ | ∀ o, ((∃ k ∈ l, o k ≠ blank k) → ∀ q, ξ (o, q) = 0) ∧
    ∀ pre, pre ++ l = List.finRange (n + 2) → (fun q => ξ (o, q)) ∈ R (C.visR o) pre}
  add_mem' h h' o := ⟨fun hk q => by
      rw [Pi.add_apply, (h o).1 hk q, (h' o).1 hk q, add_zero],
    fun pre hp => Submodule.add_mem _ ((h o).2 pre hp) ((h' o).2 pre hp)⟩
  zero_mem' _ := ⟨fun _ _ => rfl, fun _ _ => Submodule.zero_mem _⟩
  smul_mem' c _ h o := ⟨fun hk q => by rw [Pi.smul_apply, (h o).1 hk q, smul_zero],
    fun pre hp => Submodule.smul_mem _ c ((h o).2 pre hp)⟩

/-- **The amplitudes of the fault runs on `Φ` before the last locations `l`**: the slice at every
record is a combination of the fault runs through the locations before `l` with the outcomes of the
record. -/
noncomputable def ampS (blank : C.Rec) (Φ : Finset (Fin (n + 2))) (l : List (Fin (n + 2))) :
    Submodule ℂ (C.Rec × (B → Lb) → ℂ) :=
  C.ampR blank (fun v pre => (C.prog.data.ops (· ∈ Φ) v pre C.m0).map C.onInput) l

variable {C}

theorem ampS_nil_le_runSpan (blank : C.Rec) (Φ : Finset (Fin (n + 2))) :
    C.ampS blank Φ [] ≤ C.runSpan Φ := fun _ hξ o =>
  (hξ o).2 (List.finRange (n + 2)) (List.append_nil _)

/-- The locations before a location in the program. -/
theorem eq_take_of_append {i : Fin (n + 2)} {pre l : List (Fin (n + 2))}
    (h : pre ++ i :: l = List.finRange (n + 2)) : pre = (List.finRange (n + 2)).take i := by
  have h1 : pre.length = i := by
    have h2 : (pre ++ i :: l)[pre.length]? = some i := by simp
    rw [h, List.getElem?_eq_some_iff] at h2
    obtain ⟨h3, h4⟩ := h2
    rw [List.getElem_finRange] at h4
    exact congrArg Fin.val h4
  rw [← h, ← h1, List.take_left]

/-- The slice of a controlled operator at a location with a blank cell: its block from the blank
cell to the outcome of the record, placed on the systems of the location. -/
theorem slice_op_mulVec {time : Fin (n + 2) → ℕ} {blank : C.Rec}
    {R : (∀ j, A.Ov (C.prog.sh j)) → List (Fin (n + 2)) → Submodule ℂ ((B → Lb) → ℂ)}
    {i : Fin (n + 2)} {l : List (Fin (n + 2))} {ξ : C.Rec × (B → Lb) → ℂ}
    (hξ : ξ ∈ C.ampR blank R (i :: l)) (N : C.Rec → Matrix (C.LocSp i) (C.LocSp i) ℂ)
    (o : C.Rec) :
    (fun q => ((C.locCell time blank i).op N *ᵥ ξ) (o, q)) =
      lift (C.prog.pos i) (Matrix.of fun x y => N (C.earlier time blank i o) (o i, x) (blank i, y))
        *ᵥ fun q => ξ (Function.update o i (blank i), q) := by
  funext q
  rw [lift_mulVec, Cell.op_mulVec, Fintype.sum_prod_type, sum_eq_single (blank i)
    (fun a _ ha => sum_eq_zero fun y _ => ?_) (by simp)]
  · rfl
  · have h := (hξ (Function.update o i a)).1 ⟨i, List.mem_cons_self, by
      rwa [Function.update_self]⟩ (Function.extend (C.prog.pos i) y q)
    exact (congrArg (_ * ·) h).trans (mul_zero _)

/-- **One location of a run, for any subspaces of reached vectors.** Let `R v pre` depend only on
the outcomes at `pre`, and let the operators that the location `i`, faulty or not, may perform map
`R v pre` into `R v (pre ++ [i])`. A controlled operator at the location whose block from the blank
cell to every outcome is such an operator maps the amplitudes before the location to those after
it. -/
theorem op_mulVec_mem_ampR {time : Fin (n + 2) → ℕ} {blank : C.Rec}
    {R : (∀ j, A.Ov (C.prog.sh j)) → List (Fin (n + 2)) → Submodule ℂ ((B → Lb) → ℂ)}
    {i : Fin (n + 2)} {F : Prop} {pre l : List (Fin (n + 2))}
    (hl : pre ++ i :: l = List.finRange (n + 2))
    (hR : ∀ v v', (∀ k ∈ pre, v k = v' k) → R v pre = R v' pre)
    (hstep : ∀ v, ∀ L ∈ locSp (C.prog.sh i) F (C.prog.sel i (C.prog.data.memL v pre C.m0)) (v i),
      ∀ x ∈ R v pre, lift (C.prog.pos i) L *ᵥ x ∈ R v (pre ++ [i]))
    {N : C.Rec → Matrix (C.LocSp i) (C.LocSp i) ℂ}
    (hN : ∀ o : C.Rec, (Matrix.of fun x y => N (C.earlier time blank i o) (o i, x) (blank i, y)) ∈
      locSp (C.prog.sh i) F (C.selAt i o) (C.visR o i))
    {ξ : C.Rec × (B → Lb) → ℂ} (hξ : ξ ∈ C.ampR blank R (i :: l)) :
    (C.locCell time blank i).op N *ᵥ ξ ∈ C.ampR blank R l := by
  have hnd := List.nodup_finRange (n + 2)
  rw [← hl, List.nodup_append, List.nodup_cons] at hnd
  intro o
  refine ⟨?_, fun pre' hp => ?_⟩
  · rintro ⟨k, hk, hko⟩ q
    have hki : k ≠ i := fun e => hnd.2.1.1 (e ▸ hk)
    have h0 : (fun q => ξ (Function.update o i (blank i), q)) = 0 := funext fun q =>
      (hξ (Function.update o i (blank i))).1 ⟨k, List.mem_cons_of_mem _ hk, by
        rwa [Function.update_of_ne hki]⟩ q
    have h := congrFun (slice_op_mulVec (time := time) hξ N o) q
    rw [h0, mulVec_zero] at h
    exact h
  · have hpre : pre' = pre ++ [i] := by
      refine List.append_cancel_right (bs := l) ?_
      rw [hp, ← hl]
      simp
    have hx := (hξ (Function.update o i (blank i))).2 pre hl
    rw [hR (C.visR (Function.update o i (blank i))) (C.visR o) fun k hk =>
      congrArg (A.vis _) (Function.update_of_ne
        (fun e => hnd.2.2 k hk i List.mem_cons_self e) _ _)] at hx
    have hs : C.prog.sel i (C.prog.data.memL (C.visR o) pre C.m0) = C.selAt i o := by
      rw [eq_take_of_append hl]
      rfl
    rw [slice_op_mulVec hξ N o, hpre]
    exact hstep _ _ (hs.symm ▸ hN o) _ hx

/-- The runs through a list followed by one location. -/
theorem lift_mul_mem_ops {Φ : Finset (Fin (n + 2))} {v : ∀ j, A.Ov (C.prog.sh j)}
    {pre : List (Fin (n + 2))} {i : Fin (n + 2)} {m : M}
    {L : Matrix (Fin (A.ar (C.prog.sh i)) → Lb) (Fin (A.ar (C.prog.sh i)) → Lb) ℂ}
    (hL : L ∈ locSp (C.prog.sh i) (i ∈ Φ) (C.prog.sel i (C.prog.data.memL v pre m)) (v i))
    {N : Matrix (B → Lb) (B → Lb) ℂ} (hN : N ∈ C.prog.data.ops (· ∈ Φ) v pre m) :
    lift (C.prog.pos i) L * N ∈ C.prog.data.ops (· ∈ Φ) v (pre ++ [i]) m := by
  refine (LocData.ops_append C.prog.data (· ∈ Φ) v pre [i] m).symm ▸ Submodule.mul_mem_mul ?_ hN
  exact (congrArg (lift (C.prog.pos i) _ ∈ ·) (one_mul (Submodule.map
    (liftA (C.prog.pos i)).toLinearMap (locSp (C.prog.sh i) (i ∈ Φ)
      (C.prog.sel i (C.prog.data.memL v pre m)) (v i))))).mpr (Submodule.mem_map_of_mem hL)

/-- The vectors reached from the input state depend only on the outcomes of the locations passed. -/
theorem ops_input_congr (Φ : Finset (Fin (n + 2))) (pre : List (Fin (n + 2)))
    (v v' : ∀ j, A.Ov (C.prog.sh j)) (h : ∀ k ∈ pre, v k = v' k) :
    (C.prog.data.ops (· ∈ Φ) v pre C.m0).map C.onInput =
      (C.prog.data.ops (· ∈ Φ) v' pre C.m0).map C.onInput :=
  congrArg (Submodule.map C.onInput) (LocData.ops_congr _ _ h _)

/-- The vectors reached from the input state, after one location more. -/
theorem lift_mulVec_mem_ops_input (Φ : Finset (Fin (n + 2))) (pre : List (Fin (n + 2)))
    (i : Fin (n + 2)) (v : ∀ j, A.Ov (C.prog.sh j)) :
    ∀ L ∈ locSp (C.prog.sh i) (i ∈ Φ) (C.prog.sel i (C.prog.data.memL v pre C.m0)) (v i),
      ∀ x ∈ (C.prog.data.ops (· ∈ Φ) v pre C.m0).map C.onInput,
        lift (C.prog.pos i) L *ᵥ x ∈
          (C.prog.data.ops (· ∈ Φ) v (pre ++ [i]) C.m0).map C.onInput := by
  rintro L hL _ ⟨N, hN, rfl⟩
  exact ⟨lift (C.prog.pos i) L * N, lift_mul_mem_ops hL hN, (mulVec_mulVec _ _ _).symm⟩

namespace HamModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
  (Mh : C.HamModel H r)

/-- **The fault-path operators of the model** (`HamNoise.HamModel.W`) on the initial states. -/
noncomputable def fam (Φ : Finset (Fin (n + 2))) : H →L[ℂ] StateSp (C.Rec × (B → Lb)) H :=
  Mh.2.val.W Φ ∘L Mh.initI.toContinuousLinearMap

variable (C) in
theorem nonempty_conf : Nonempty (C.Rec × (B → Lb)) := by
  obtain ⟨q⟩ := nonempty_of_norm C.input_norm
  exact ⟨(fun j => (C.nonempty_O j).some, q)⟩

/-- **The fault-path operators sum to the evolution** from the initial states (eq. (15.33)). -/
theorem sum_fam_apply (h₀ : H) : (∑ Φ, Mh.fam Φ) h₀ = Mh.evolution (Mh.initI h₀) := by
  rw [evolution, ← Mh.2.val.sum_W, _root_.sum_apply, _root_.sum_apply]
  rfl

/-- The initial amplitudes are those of the fault runs before all locations. -/
theorem initA_mem_ampS (Φ : Finset (Fin (n + 2))) :
    Mh.initA ∈ C.ampS Mh.blank Φ (List.finRange (n + 2)) := by
  intro o
  refine ⟨?_, fun pre hp => ?_⟩
  · rintro ⟨k, -, hk⟩ q
    exact ite_eq_right fun e => hk (congrFun e k)
  · have hpre : pre = [] := by simpa using hp
    subst hpre
    by_cases ho : o = Mh.blank
    · refine ⟨1, Submodule.one_le.1 le_rfl, ?_⟩
      rw [onInput_apply, one_mulVec]
      funext q
      exact (ite_eq_left ho).symm
    · refine (show (fun q => Mh.initA (o, q)) = 0 from funext fun q => ite_eq_right ho) ▸
        Submodule.zero_mem _

section Step

variable {Mh} {R : (∀ j, A.Ov (C.prog.sh j)) → List (Fin (n + 2)) → Submodule ℂ ((B → Lb) → ℂ)}
  {i : Fin (n + 2)} {pre l : List (Fin (n + 2))}

variable (Mh) in
/-- **The ideal evolution of a location** maps the amplitudes before it to those after it. -/
theorem idealOp_mulVec_mem_ampR (Φ : Finset (Fin (n + 2)))
    (hl : pre ++ i :: l = List.finRange (n + 2))
    (hR : ∀ v v', (∀ k ∈ pre, v k = v' k) → R v pre = R v' pre)
    (hstep : ∀ v, ∀ L ∈ locSp (C.prog.sh i) (i ∈ Φ)
      (C.prog.sel i (C.prog.data.memL v pre C.m0)) (v i),
        ∀ x ∈ R v pre, lift (C.prog.pos i) L *ᵥ x ∈ R v (pre ++ [i]))
    {ξ : C.Rec × (B → Lb) → ℂ} (hξ : ξ ∈ C.ampR Mh.blank R (i :: l)) :
    Mh.2.val.idealOp i *ᵥ ξ ∈ C.ampR Mh.blank R l := by
  rw [HamNoise.HamModel.idealOp, Cell.op_mapCtl]
  refine op_mulVec_mem_ampR hl hR hstep
    (fun o => Submodule.subset_span (Or.inr ⟨o i, rfl, ?_⟩)) hξ
  ext x y
  have hs : C.selAt i (C.earlier Mh.time Mh.blank i o) = C.selAt i o :=
    Mh.causal i _ _ fun j hj => ite_eq_left hj
  rw [of_apply, hs]
  exact Mh.2.val.k_ideal i _ _ x y

variable (Mh) in
/-- **Every operator at a faulty location** maps the amplitudes before it to those after it. -/
theorem mulVec_mem_ampR {Φ : Finset (Fin (n + 2))} (hl : pre ++ i :: l = List.finRange (n + 2))
    (hR : ∀ v v', (∀ k ∈ pre, v k = v' k) → R v pre = R v' pre)
    (hstep : ∀ v, ∀ L ∈ locSp (C.prog.sh i) (i ∈ Φ)
      (C.prog.sel i (C.prog.data.memL v pre C.m0)) (v i),
        ∀ x ∈ R v pre, lift (C.prog.pos i) L *ᵥ x ∈ R v (pre ++ [i])) (hi : i ∈ Φ)
    {N : Matrix (C.Rec × (B → Lb)) (C.Rec × (B → Lb)) ℂ} (hN : N ∈ C.locAlg Mh.time Mh.blank i)
    {ξ : C.Rec × (B → Lb) → ℂ} (hξ : ξ ∈ C.ampR Mh.blank R (i :: l)) :
    N *ᵥ ξ ∈ C.ampR Mh.blank R l := by
  obtain ⟨N, rfl⟩ := hN
  exact op_mulVec_mem_ampR hl hR hstep
    (fun o => by rw [locSp_of_fault hi]; exact Submodule.mem_top) hξ

end Step

/-- **The form of the fault paths** (eq. (15.59)): the operator of `Φ` performs the ideal circuit
outside `Φ`, so its values on the initial states have the amplitudes of the fault runs on `Φ`. -/
theorem fam_mem_tensSp (Φ : Finset (Fin (n + 2))) (h₀ : H) :
    Mh.fam Φ h₀ ∈ tensSp H (C.runSpan Φ) := by
  have := nonempty_conf C
  refine tensSp_mono (ampS_nil_le_runSpan Mh.blank Φ) ?_
  refine Mh.2.property.W_mem_tensSp (HamNoise.isLocal_kitData C Mh.blank) (S := C.ampS Mh.blank)
    (fun Φ Φ' h ξ hξ o => ⟨(hξ o).1, fun pre hp => Submodule.map_mono
      (LocData.ops_mono _ (fun _ hi => h hi) _ _ _) ((hξ o).2 pre hp)⟩)
    (fun Φ pre i l hl hi ξ hξ => ?_) (fun Φ pre i l hl hi N hN ξ hξ => ?_)
    (fun Φ => tensV_mem_tensSp (Mh.initA_mem_ampS Φ) h₀) Φ
  · exact Mh.idealOp_mulVec_mem_ampR Φ hl (ops_input_congr Φ pre)
      (lift_mulVec_mem_ops_input Φ pre i) hξ
  · exact Mh.mulVec_mem_ampR hl (ops_input_congr Φ pre) (lift_mulVec_mem_ops_input Φ pre i) hi hN hξ

/-- **Lemma 15.6 for any circuit over an alphabet of gates** (Gottesman, eqs. (15.59)-(15.61)): a
Hamiltonian model with coupling terms of norm at most `η`, at most `m` of them at each location,
gives a locally bounded family of fault-path operators with the rate `m η`. -/
theorem isSpanFamily_fam {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a s‖ ≤ η)
    (hm : ∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) :
    IsSpanFamily C.runSpan Mh.fam (m * η) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  refine ⟨Mh.fam_mem_tensSp, fun S => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (prod_nonneg fun _ _ => by positivity)
    fun h₀ => ?_
  calc ‖(∑ Φ with S ⊆ Φ, Mh.fam Φ) h₀‖
      = ‖(∑ Φ with S ⊆ Φ, Mh.2.val.W Φ) (Mh.initI h₀)‖ := by
        rw [_root_.sum_apply, _root_.sum_apply]
        rfl
    _ ≤ ‖∑ Φ with S ⊆ Φ, Mh.2.val.W Φ‖ * ‖Mh.initI h₀‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (∏ i ∈ S, (m : ℝ) * η) * ‖h₀‖ := by
        rw [LinearIsometry.norm_map]
        gcongr
        refine (Mh.2.property.isRegular.isLocallyBounded_W hη S).trans
          (prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_)
        gcongr
        exact_mod_cast hm i

/-- From a normalized state of the bath the final state is normalized. -/
theorem norm_sum_fam_apply (h₀ : H) : ‖(∑ Φ, Mh.fam Φ) h₀‖ = ‖h₀‖ := by
  rw [Mh.sum_fam_apply, Mh.norm_evolution, LinearIsometry.norm_map]

end HamModel

end ACircuit

end Kit

end HilbertMB

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.GateBlock
import FTQCLean.FT.Generic.Kit.Performs

/-!
# The program of a word whose magic states are distilled just before their gates

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Sections 13.3-13.5 and 15.8.3. The blocks of the gates of a Clifford + `T` word
(`StabKit.hasBlock_word`) are followed by the measurement of the register. The program has the
qubits of the register and a number of ancillas that depends on the number of rounds of
distillation only, and the number of its locations is linear in the length of the word, with a
factor that depends on the number of rounds only. On the good fault paths it gives the outcomes of
the word with their amplitudes.

## Main statements

* `StabKit.exists_wordProgram`: **the program of a word.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.3-13.5, 15.8.2 and 15.8.3.
-/

open Finset Matrix

namespace HilbertMB

universe w

namespace StabKit

open HilbertStrip Kit KitMeas SteaneKit MemEC MemTower FProg MagicRealize DistillTower CDist

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-! ### The measurement of the register -/

/-- The vectors that vanish outside a set of basis states. -/
def supp {B : Type} (P : (B → F2) → Prop) : Submodule ℂ ((B → F2) → ℂ) where
  carrier := {x | ∀ τ, ¬ P τ → x τ = 0}
  add_mem' h h' τ hτ := by rw [Pi.add_apply, h τ hτ, h' τ hτ, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c x h τ hτ := by rw [Pi.smul_apply, h τ hτ, smul_zero]

/-- **The measurements of the qubits of the register**; the memory records the outcomes. -/
noncomputable def measData (a : ℕ) :
    LocData (alph True fun _ => ()) (κ ⊕ Fin a) (κ → F2) κ where
  sh _ := SSh.measZ
  pos j := unary (.inl j)
  sel _ _ := ()
  upd j m o := Function.update m j o

section Meas

variable {a : ℕ}

/-- A measurement without a fault and with the outcome `v`. -/
theorem act_locSp_measZ_le {B : Type} [Fintype B] [DecidableEq B] (b : B) (v : F2)
    (P : (B → F2) → Prop) : act ((locSp (A := alph True fun _ => ()) SSh.measZ False () v).map
      (liftA (unary b)).toLinearMap) (supp P) ≤ supp fun τ => P τ ∧ τ b = v := by
  refine act_locSp_le (A := alph True fun _ => ()) (σ := SSh.measZ) (p := ()) fun o ho x hx => ?_
  have h1 : Kit.lift (unary b) ((alph True fun _ : F2 => ()).gate SSh.measZ () o) =
      BlockCode.place1 b (SteaneCh.hZ o) := liftI_const_place1 b (SteaneCh.hZ o)
  have ho' : v = o := ho.symm
  subst ho'
  intro τ hτ
  refine (congrArg (fun N : Matrix (B → F2) (B → F2) ℂ => (N *ᵥ x) τ) h1).trans
    ((place1_mulVec_apply b _ x τ).trans (sum_eq_zero fun z _ => ?_))
  change (if τ b = z ∧ z = v then (1 : ℂ) else 0) * _ = 0
  split_ifs with h
  · obtain ⟨h2, rfl⟩ := h
    rw [← h2, Function.update_eq_self, hx τ fun h3 => hτ ⟨h3, h2⟩, mul_zero]
  · exact zero_mul _

/-- **Measurements without faults** leave the basis states with their outcomes. -/
theorem act_ops_measData_le (v : κ → F2) : ∀ (l : List κ) (m) (P : (κ ⊕ Fin a → F2) → Prop),
    act ((measData (κ := κ) a).ops (fun _ => False) v l m) (supp P) ≤
      supp fun τ => P τ ∧ ∀ j ∈ l, τ (.inl j) = v j
  | [], m, P => by
    refine (act_one _).le.trans fun x hx τ hτ => hx τ fun h => hτ ⟨h, fun j hj => ?_⟩
    exact absurd hj List.not_mem_nil
  | j :: l, m, P => by
    have h1 := act_locSp_measZ_le (.inl j) (v j) P
    have h2 := act_ops_measData_le v l (Function.update m j (v j))
      fun τ => P τ ∧ τ (.inl j) = v j
    refine (act_mono (LocData.ops_cons (measData (κ := κ) a) _ v j l m).le le_rfl).trans
      ((act_mul_le h1 h2).trans fun x hx τ hτ => hx τ fun h => hτ ⟨h.1.1, fun i hi => ?_⟩)
    rcases List.mem_cons.1 hi with rfl | hi
    · exact h.1.2
    · exact h.2 i hi

omit [Fintype κ] in
/-- **The memory after the measurements** holds the outcomes. -/
theorem memL_measData (v : κ → F2) (j : κ) : ∀ (l : List κ) (m : κ → F2), (j ∈ l ∨ m j = v j) →
    (measData (κ := κ) a).memL v l m j = v j
  | [], _, h => h.resolve_left List.not_mem_nil
  | i :: l, m, h => by
    refine memL_measData v j l (Function.update m i (v i)) ?_
    by_cases hi : j = i
    · subst hi
      exact .inr (Function.update_self _ _ _)
    · rw [Function.update_of_ne hi]
      exact h.imp_left fun h => (List.mem_cons.1 h).resolve_left hi

end Meas

/-! ### The program -/

/-- **The amplitude of the fault paths in another numbering of the locations.** -/
theorem ampLE_equiv {L L' : Type} [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']
    (f : L' ≃ L) {𝒢 : Set (Finset L)} {ρ : L → ℝ} (h0 : ∀ l, 0 ≤ ρ l) {e : ℝ}
    (h : AmpLE.{w} 𝒢 ρ e) :
    AmpLE.{w} {Φ : Finset L' | Φ.map f.toEmbedding ∈ 𝒢} (fun l => ρ (f l)) e := by
  have h1 := h.extend f.symm.toEmbedding (X := ∅) (ρ' := fun l => ρ (f l))
    (fun _ hx => absurd hx (notMem_empty _)) (fun l => h0 _)
    (fun l => congrArg ρ (f.apply_symm_apply l))
  rw [prod_empty, one_mul, add_sub_cancel_left] at h1
  refine Eq.mp (congrArg (fun 𝒢' : Set (Finset L') => AmpLE.{w} 𝒢' _ e) ?_) h1
  refine Set.ext fun Φ => (and_iff_right (disjoint_empty_right Φ)).trans
    (iff_of_eq (congrArg (· ∈ 𝒢) (Finset.ext fun l => ?_)))
  rw [mem_filter, mem_map_equiv]
  exact and_iff_right (mem_univ _)

/-- **The program of a Clifford + `T` word with magic states that are distilled just before their
gates** (Gottesman, Sections 13.3-13.5 and 15.8.3): the qubits of the register and `a` ancillas, for
`r` rounds of distillation; the number of its locations is linear in the length of the word. On the
good fault paths it gives the outcomes of the word on `|0…0⟩` with their amplitudes. The other fault
paths have the given total amplitude, `q` being the rate of the ordinary locations and `ω` that of
the preparations of the raw magic states. -/
theorem exists_wordProgram (gl : List (RGate κ)) {r a : ℕ} (ha : locU r 1 2 ≤ a) :
    ∃ s : KSpec (alph True fun _ => ()) (κ → F2), Fintype.card s.B = Fintype.card κ + a ∧
      s.n + 2 ≤ 2 + gl.length * (2 * locU r 1 2) + Fintype.card κ ∧
      ∃ 𝒢, s.Performs (wordVec gl) 𝒢 ∧ ∀ {q ω : ℝ}, 0 ≤ q → 0 ≤ ω →
        AmpLE.{w} 𝒢 (fun j => if isInj (s.circ.prog.sh j) = true then ω else q)
          ((1 + q) ^ (s.n + 2) * (1 + QHam.malCost r ω) ^ gl.length - 1) := by
  classical
  have ha0 : 0 < a := lt_of_lt_of_le (by unfold locU; omega) ha
  have : Nonempty (κ ⊕ Fin a) := ⟨.inr ⟨0, ha0⟩⟩
  obtain ⟨I, M, _, _, _, _, m0, D, l, 𝒢, hn, hl, h2, hc, hg, -, hA⟩ := hasBlock_word.{w} ha gl
  let D' := D.both (measData (κ := κ) a)
  let l' : List (I ⊕ κ) := l.map .inl ++ (univ : Finset κ).toList.map .inr
  have hn' : l'.Nodup := LocData.nodup_both hn (nodup_toList _)
  have hl' : ∀ x, x ∈ l' := LocData.mem_both hl fun i => mem_toList.2 (mem_univ i)
  have h2' : 2 ≤ Fintype.card (I ⊕ κ) := by
    rw [Fintype.card_sum]
    exact h2.trans (Nat.le_add_right _ _)
  obtain ⟨T, hT⟩ : ∃ T : I ⊕ κ → ℕ, timeList T h2' (fun _ => True) = l' :=
    ⟨_, timeList_idxOf hn' hl' h2'⟩
  let E := timeEnum T h2'
  have hE : (List.finRange (Fintype.card (I ⊕ κ) - 2 + 2)).map E = l' :=
    (map_timeEnum T h2').trans hT
  let 𝒢' : Set (Finset (I ⊕ κ)) := {Φ | Φ.toLeft ∈ 𝒢 ∧ Φ.toRight ∈ ({∅} : Set (Finset κ))}
  let s : KSpec (alph True fun _ => ()) (κ → F2) :=
    KSpec.timed D' T h2' (m0, 0) fun m _ => m.2
  have hsn : s.n + 2 = Fintype.card I + Fintype.card κ :=
    (Nat.sub_add_cancel h2').trans Fintype.card_sum
  refine ⟨s, ?_, ?_, {Φ | Φ.map E.toEmbedding ∈ 𝒢'}, ?_, fun {q ω} hq hω => ?_⟩
  · exact Fintype.card_sum.trans (congrArg _ (Fintype.card_fin a))
  · rw [hsn]
    exact Nat.add_le_add_right hc _
  · choose U hU hU' using fun o => exists_isometry_mulVec_ket0
      (regInp_norm (reg := (Sum.inl : κ → κ ⊕ Fin a)) Sum.inl_injective (wordIn_norm gl o))
    have hU0 : (1 - ∑ o, wordVec gl o • U o) *ᵥ (Pi.single 0 1) = 0 := by
      have h3 : (Pi.single 0 1 : (κ ⊕ Fin a → F2) → ℂ) =
          ∑ o, wordVec gl o • regInp (Sum.inl : κ → κ ⊕ Fin a) (wordIn gl o) := by
        rw [← regInp_sum, ← ket0_eq_sum, regInp_ket0]
      rw [sub_mulVec, one_mulVec, sum_mulVec, sub_eq_zero]
      refine h3.trans (sum_congr rfl fun o _ => ?_)
      rw [smul_mulVec, hU']
    have hU1 : ∀ o, U o *ᵥ Pi.single default 1 = regInp Sum.inl (wordIn gl o) := fun o =>
      (congrArg (U o *ᵥ ·) ket0_eq_single.symm).trans (hU' o)
    rw [ket0_eq_single] at hU0
    refine ⟨U, hU, hU0, fun Φ hΦ o v N hN τ hτ' => ?_⟩
    · have hτ : (N *ᵥ regInp Sum.inl (wordIn gl o)) τ ≠ 0 := fun h => hτ' <|
        (congrArg (fun x => (N *ᵥ x) τ) (hU1 o)).trans h
      -- the outcomes of the locations of the blocks
      let v' : ∀ x, (alph True fun _ : F2 => ()).Ov (D'.sh x) :=
        Equiv.piCongrLeft (fun x => (alph True fun _ : F2 => ()).Ov (D'.sh x)) E v
      have hv : v = fun i => v' (E i) :=
        funext fun i => (Equiv.piCongrLeft_apply_apply
          (fun x => (alph True fun _ : F2 => ()).Ov (D'.sh x)) E v i).symm
      have h3 : N ∈ D'.ops (· ∈ Φ.map E.toEmbedding) v' l' (m0, 0) := by
        rw [hv] at hN
        have h4 := (D'.ops_comap E (F := (· ∈ Φ.map E.toEmbedding))
          (F' := (· ∈ Φ)) (fun i => (mem_map' E.toEmbedding).symm) v' _ (m0, 0)).le hN
        exact (congrArg (fun l => N ∈ D'.ops (· ∈ Φ.map E.toEmbedding) v' l (m0, 0))
          hE).mp h4
      have h4 : D'.memL v' l' (m0, 0) = s.circ.prog.data.memL v (List.finRange (s.n + 2))
          s.circ.m0 := by
        conv_rhs => rw [hv]
        exact ((D'.memL_comap E v' _ (m0, 0)).trans (congrArg (D'.memL v' · (m0, 0)) hE)).symm
      have h5 : N *ᵥ regInp Sum.inl (wordIn gl o) ∈ supp fun τ => τ ∘ Sum.inl = o ∧
          ∀ j ∈ (univ : Finset κ).toList, τ (.inl j) = v' (.inr j) := by
        refine LocData.act_ops_both (E' := prodSub Sum.inl (wordMat gl *ᵥ wordIn gl o))
          (E := prodSub Sum.inl (wordIn gl o)) ?_ ?_ (mem_act h3 (regInp_mem_prodSub _ _))
        · refine (act_mono (LocData.ops_congr_fault D _ _ _ fun i _ => ?_).le le_rfl).trans
            (hg _ hΦ.1 _ _)
          exact mem_toLeft.symm
        · have h6 : prodSub (Sum.inl : κ → κ ⊕ Fin a) (wordMat gl *ᵥ wordIn gl o) ≤
              supp fun τ => τ ∘ Sum.inl = o := by
            rw [wordMat_mulVec_wordIn]
            rintro _ ⟨u, rfl⟩ τ hτ
            change (Pi.single o 1 : (κ → F2) → ℂ) (τ ∘ Sum.inl) * _ = 0
            rw [Pi.single_eq_of_ne hτ, zero_mul]
          refine (act_mono (LocData.ops_congr_fault (measData a) _ _ _ fun i _ => ?_).le h6).trans
            (act_ops_measData_le _ _ _ _)
          refine iff_of_false (fun h => ?_) not_false
          have h7 : i ∈ (Φ.map E.toEmbedding).toRight := mem_toRight.2 h
          rw [show (Φ.map E.toEmbedding).toRight = ∅ from hΦ.2] at h7
          exact notMem_empty _ h7
      have h6 := by_contra fun h => hτ (h5 τ h)
      change (s.circ.prog.data.memL v (List.finRange (s.n + 2)) s.circ.m0).2 = o
      rw [← h4]
      refine funext fun j => ?_
      have hj : j ∈ (univ : Finset κ).toList := mem_toList.2 (mem_univ j)
      rw [LocData.memL_both]
      refine (memL_measData _ j _ _ (.inl hj)).trans ((h6.2 j hj).symm.trans ?_)
      exact congrFun h6.1 j
  · have h3 : AmpLE.{w} ({∅} : Set (Finset κ))
        (fun j => if isInj ((measData (κ := κ) a).sh j) = true then ω else q)
          ((1 + q) ^ Fintype.card κ - 1) := by
      refine Eq.mp (congrArg _ ?_) (ampLE_empty.{w} _)
      exact congrArg (· - 1) ((prod_congr rfl fun j _ => congrArg (1 + ·)
        (ite_eq_right Bool.false_ne_true)).trans (prod_const _))
    have h4 := (hA hq hω).sum h3 (fun _ => rate_nonneg hq hω _) (fun _ => rate_nonneg hq hω _)
      (sub_nonneg.2 (one_le_pow₀ (by linarith)))
    have h5 : (fun x => if isInj (D'.sh x) = true then ω else q) =
        Sum.elim (fun i => if isInj (D.sh i) = true then ω else q)
          fun i => if isInj ((measData (κ := κ) a).sh i) = true then ω else q := by
      funext x
      cases x <;> rfl
    rw [← h5] at h4
    have h6 := ampLE_equiv E (fun _ => rate_nonneg hq hω _) h4
    have h7 : (1 + ((1 + q) ^ Fintype.card I * (1 + QHam.malCost r ω) ^ gl.length - 1)) *
        (1 + ((1 + q) ^ Fintype.card κ - 1)) - 1 =
          (1 + q) ^ (s.n + 2) * (1 + QHam.malCost r ω) ^ gl.length - 1 := by
      rw [hsn, pow_add]
      ring
    rw [h7] at h6
    exact h6

end StabKit

end HilbertMB

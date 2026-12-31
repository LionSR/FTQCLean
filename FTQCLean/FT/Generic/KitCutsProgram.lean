/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitCutsPerforms
import FTQCLean.FT.Generic.KitCutsWord
import FTQCLean.FT.Generic.KitWordProgram

/-!
# The program of a word with measurements and controlled gates

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Definition 10.1
(items 4 and 5), Sections 13.3-13.5 and 15.8.3. The letters of a word are Clifford + `T` gates,
measurements at any time, and phase gates controlled by earlier outcomes. In its program the block
of a gate distills the magic states of the gate and applies it (`StabKit.HasBlock`). A measurement
is one location, after a wait location, before which there is a cut. A controlled gate is one
location. The program uses the qubits of the word and a number of ancillas that depends on the
number of rounds of distillation only: a measured qubit is used again.

## Main definitions

* `Kit.LocData.cons`: one location before others that read the same memory.
* `StabKit.CutsRun`, `StabKit.HasCuts`: a program with given runs, with an operator at every cut.

## Main statements

* `StabKit.hasCuts_word`: the program of a word.
* `StabKit.exists_cutsProgram`: **this program as a circuit** from `|0…0⟩` that gives the outcomes
  of the word with their amplitudes.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1, Sections 13.3-13.5, 15.8.2 and 15.8.3.
-/

open Finset Matrix

namespace HilbertMB

universe w

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}

/-- A span of operators that map `E` into `J`. -/
theorem act_span_le {X : Type} [Fintype X] {s : Set (Matrix X X ℂ)} {E J : Submodule ℂ (X → ℂ)}
    (h : ∀ N ∈ s, ∀ x ∈ E, N *ᵥ x ∈ J) : act (Submodule.span ℂ s) E ≤ J :=
  act_le.2 fun _ hN x hx => (Submodule.span_le
    (p := J.comap ((Matrix.mulVecBilin ℂ ℂ).flip x))).2 (fun N hN => h N hN x hx) hN

namespace LocData

theorem getElem?_map_append {I₁ I₂ : Type} (l₁ : List I₁) {l₂ : List I₂} {j : ℕ} {i : I₂}
    (h : l₂[j]? = some i) :
    (l₁.map Sum.inl ++ l₂.map Sum.inr : List (I₁ ⊕ I₂))[l₁.length + j]? = some (.inr i) := by
  have h1 : (l₁.map Sum.inl : List (I₁ ⊕ I₂)).length = l₁.length := List.length_map _
  rw [List.getElem?_append_right (h1.trans_le (Nat.le_add_right _ _)), h1, Nat.add_sub_cancel_left,
    List.getElem?_map, h]
  rfl

variable {V Mm I M₁ M₂ I₁ I₂ : Type}

/-- **One location before others** that read the same memory. -/
def cons (D : LocData A V Mm I) (σ : A.Sh) (pos : Fin (A.ar σ) ↪ V) (sel : Mm → A.P σ)
    (upd : Mm → A.Ov σ → Mm) : LocData A V Mm (Unit ⊕ I) where
  sh := Sum.elim (fun _ => σ) D.sh
  pos := Sum.rec (fun _ => pos) D.pos
  sel := Sum.rec (fun _ => sel) D.sel
  upd := Sum.rec (fun _ => upd) D.upd

variable [Fintype V] [DecidableEq V]

/-- **The runs through locations before the first cut**, and then through the others. -/
theorem act_cutsOps_append_le (D : LocData A V Mm I) {F : I → Prop} {v : ∀ i, A.Ov (D.sh i)}
    {l₁ l₂ : List I} {cs : List (ℕ × Matrix (V → Lb) (V → Lb) ℂ)} {m : Mm}
    {E E' J : Submodule ℂ ((V → Lb) → ℂ)} (h₁ : act (D.ops F v l₁ m) E ≤ E')
    (h₂ : act (D.cutsOps F v l₂ 0 cs (D.memL v l₁ m)) E' ≤ J) :
    act (D.cutsOps F v (l₁ ++ l₂) 0 (cs.map fun c => (l₁.length + c.1, c.2)) m) E ≤ J := by
  have h3 : ((l₁ ++ l₂).take l₁.length).drop 0 = l₁ := by
    rw [List.drop_zero, List.take_left']
    rfl
  have h4 : (l₁ ++ l₂).drop l₁.length = l₂ := List.drop_left' rfl
  refine (act_mono (D.cutsOps_eq_mul_ops F v (l₁ ++ l₂) (Nat.zero_le l₁.length) (fun c hc => ?_)
    m).le le_rfl).trans (act_mul_le (W := E') ?_ ?_)
  · rw [List.head?_map, Option.mem_def, Option.map_eq_some_iff] at hc
    obtain ⟨c₀, -, rfl⟩ := hc
    exact Nat.le_add_right _ _
  · rw [h3]
    exact h₁
  · refine (act_mono (D.cutsOps_shift F v (l₁ ++ l₂) l₁.length cs 0 _).le le_rfl).trans ?_
    rw [h3, h4]
    exact h₂

omit [Fintype V] [DecidableEq V] in
/-- The memory after one location and others. -/
theorem memL_cons (D : LocData A V Mm I) {σ : A.Sh} {pos : Fin (A.ar σ) ↪ V} {sel : Mm → A.P σ}
    {upd : Mm → A.Ov σ → Mm} (v : ∀ i, A.Ov ((D.cons σ pos sel upd).sh i)) (l : List I) (m : Mm) :
    (D.cons σ pos sel upd).memL v ([()].map .inl ++ l.map .inr) m =
      D.memL (fun i => v (.inr i)) l (upd m (v (.inl ()))) := by
  rw [memL_append]
  exact ((D.cons σ pos sel upd).memL_comap .inr v l _).symm

/-- The runs through one location and others, with operators at several cuts of the others. -/
theorem act_cutsOps_cons_le (D : LocData A V Mm I) {σ : A.Sh} {pos : Fin (A.ar σ) ↪ V}
    {sel : Mm → A.P σ} {upd : Mm → A.Ov σ → Mm} {F : Unit ⊕ I → Prop}
    {v : ∀ i, A.Ov ((D.cons σ pos sel upd).sh i)} {l : List I}
    {cs : List (ℕ × Matrix (V → Lb) (V → Lb) ℂ)} {m : Mm} {E E' J : Submodule ℂ ((V → Lb) → ℂ)}
    (h₁ : act ((locSp σ (F (.inl ())) (sel m) (v (.inl ()))).map (liftA pos).toLinearMap) E ≤ E')
    (h₂ : act (D.cutsOps (fun i => F (.inr i)) (fun i => v (.inr i)) l 0 cs
      (upd m (v (.inl ())))) E' ≤ J) :
    act ((D.cons σ pos sel upd).cutsOps F v ([()].map .inl ++ l.map .inr) 0
      (cs.map fun c => (1 + c.1, c.2)) m) E ≤ J := by
  refine (D.cons σ pos sel upd).act_cutsOps_append_le (l₁ := [()].map .inl) (E' := E') ?_ ?_
  · exact act_mul_le (S := (1 : Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ))) h₁ (act_one _).le
  · refine (act_mono ?_ le_rfl).trans h₂
    exact ((D.cons σ pos sel upd).cutsOps_comap .inr (F := F) (F' := fun i => F (.inr i))
      (fun _ => Iff.rfl) v l 0 cs (upd m (v (.inl ())))).symm.le

/-- The runs through the second one of two families, with operators at several cuts. -/
theorem cutsOps_both_inr (D₁ : LocData A V M₁ I₁) (D₂ : LocData A V M₂ I₂) (F : I₁ ⊕ I₂ → Prop)
    (v : ∀ i, A.Ov ((D₁.both D₂).sh i)) (L : List I₂)
    (cs : List (ℕ × Matrix (V → Lb) (V → Lb) ℂ)) : ∀ (p : ℕ) (m : M₁ × M₂),
      (D₁.both D₂).cutsOps F v (L.map .inr) p cs m =
        D₂.cutsOps (fun i => F (.inr i)) (fun i => v (.inr i)) L p cs m.2 := by
  induction cs with
  | nil =>
    intro p m
    rw [cutsOps_nil, ← List.map_drop]
    exact D₁.ops_both_inr D₂ F v _ m
  | cons c cs ih =>
    intro p m
    have hl : ((L.map (Sum.inr : I₂ → I₁ ⊕ I₂)).take c.1).drop p =
        ((L.take c.1).drop p).map .inr := by
      rw [List.map_drop, List.map_take]
    have hj : ((D₁.both D₂).jn F ((L.map .inr).drop c.1) :
        Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ)) =
          D₂.jn (fun i => F (.inr i)) (L.drop c.1) := by
      rw [← List.map_drop]
      exact ((D₁.both D₂).jn_comap .inr (fun _ => Iff.rfl) _).symm
    rw [cutsOps_cons, hl]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) ((ih c.1 _).trans (congrArg
      (fun m => D₂.cutsOps (fun i => F (.inr i)) (fun i => v (.inr i)) L c.1 cs m.2)
        (D₁.memL_both_inr D₂ v _ m))) (congrArg (Submodule.span ℂ {c.2} * ·) hj))
          (D₁.ops_both_inr D₂ F v _ m)

/-- The runs through two families of locations one after the other, with operators at several cuts
of the second one. -/
theorem act_cutsOps_both_le (D₁ : LocData A V M₁ I₁) (D₂ : LocData A V M₂ I₂) {F : I₁ ⊕ I₂ → Prop}
    {v : ∀ i, A.Ov ((D₁.both D₂).sh i)} {l₁ : List I₁} {l₂ : List I₂}
    {cs : List (ℕ × Matrix (V → Lb) (V → Lb) ℂ)} {m : M₁ × M₂}
    {E E' J : Submodule ℂ ((V → Lb) → ℂ)}
    (h₁ : act (D₁.ops (fun i => F (.inl i)) (fun i => v (.inl i)) l₁ m.1) E ≤ E')
    (h₂ : act (D₂.cutsOps (fun i => F (.inr i)) (fun i => v (.inr i)) l₂ 0 cs m.2) E' ≤ J) :
    act ((D₁.both D₂).cutsOps F v (l₁.map .inl ++ l₂.map .inr) 0
      (cs.map fun c => (l₁.length + c.1, c.2)) m) E ≤ J := by
  have h : act ((D₁.both D₂).cutsOps F v (l₁.map .inl ++ l₂.map .inr) 0
      (cs.map fun c => ((l₁.map (Sum.inl : I₁ → I₁ ⊕ I₂)).length + c.1, c.2)) m) E ≤ J := by
    refine (D₁.both D₂).act_cutsOps_append_le (E' := E') ?_ ?_
    · rw [ops_both_inl]
      exact h₁
    · rw [memL_both_inl, cutsOps_both_inr]
      exact h₂
  rwa [List.length_map] at h

end LocData

end Kit

namespace StabKit

open HilbertStrip Kit KitMeas SteaneKit MemEC MemTower FProg MagicRealize DistillTower CDist CRec

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-! ### Operators on the register and on the ancillas -/

section Reg

variable {α : Type} [Fintype α] [DecidableEq α]

/-- An operator on the register. -/
theorem lift_inl_mulVec_mem {N : Matrix (κ → F2) (κ → F2) ℂ} {ψ : (κ → F2) → ℂ}
    {X : (κ ⊕ α → F2) → ℂ} (hX : X ∈ prodSub Sum.inl ψ) :
    Kit.lift (.inl : κ ↪ κ ⊕ α) N *ᵥ X ∈ prodSub Sum.inl (N *ᵥ ψ) := by
  obtain ⟨u, rfl⟩ := hX
  refine ⟨u, funext fun σ => ?_⟩
  rw [Kit.lift_mulVec]
  refine Eq.trans (sum_congr rfl fun y _ => ?_) (sum_mul univ (fun y => N (σ ∘ Sum.inl) y * ψ y)
    (u fun q => σ q.val)).symm
  have h1 : Function.extend (.inl : κ ↪ κ ⊕ α) y σ ∘ Sum.inl = y :=
    funext fun k => (Function.Embedding.inl : κ ↪ κ ⊕ α).injective.extend_apply y σ k
  have h2 : (fun q : {q : κ ⊕ α // ¬ ∃ i, Sum.inl i = q} =>
      Function.extend (.inl : κ ↪ κ ⊕ α) y σ q.val) = fun q => σ q.val :=
    funext fun q => Function.extend_apply' _ _ _ q.property
  rw [h1, h2]
  exact (mul_assoc _ _ _).symm

omit [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α] in
theorem prodSub_smul_le (c : ℂ) (ψ : (κ → F2) → ℂ) :
    prodSub (Sum.inl : κ → κ ⊕ α) (c • ψ) ≤ prodSub Sum.inl ψ := by
  rintro _ ⟨u, rfl⟩
  refine ⟨c • u, funext fun σ => ?_⟩
  change c * ψ _ * u _ = ψ _ * (c * u _)
  ring

/-- **A product of operators on the ancillas** keeps the state of the register. -/
theorem piKron_mulVec_mem {f : κ ⊕ α → Matrix F2 F2 ℂ} (hf : ∀ b, f (.inl b) = 1)
    {ψ : (κ → F2) → ℂ} {X : (κ ⊕ α → F2) → ℂ} (hX : X ∈ prodSub Sum.inl ψ) :
    piKron f *ᵥ X ∈ prodSub Sum.inl ψ := by
  obtain ⟨u, rfl⟩ := hX
  refine Set.mem_of_eq_of_mem ?_ (mem_prodSub (reg := (Sum.inl : κ → κ ⊕ α)) (φ := ψ)
    (w := fun τ => ∑ z : α → F2, (∏ j, f (.inr j) (τ (.inr j)) (z j)) *
      u fun b => Sum.elim (τ ∘ Sum.inl) z b.val) fun τ τ' h => ?_)
  · funext τ
    have h1 : ∀ (y : κ → F2) (z : α → F2), piKron f τ (Sum.elim y z) =
        (if τ ∘ Sum.inl = y then 1 else 0) * ∏ j, f (.inr j) (τ (.inr j)) (z j) := fun y z => by
      rw [piKron_apply, Fintype.prod_sum_type]
      refine congrArg (· * _) ?_
      split_ifs with hy
      · refine prod_eq_one fun k _ => ?_
        rw [hf, ← hy]
        exact Matrix.one_apply_eq _
      · obtain ⟨k, hk⟩ := Function.ne_iff.1 hy
        refine prod_eq_zero (mem_univ k) ?_
        rw [hf]
        exact Matrix.one_apply_ne hk
    have h2 : (piKron f *ᵥ fun τ => ψ (τ ∘ Sum.inl) * u fun q => τ q.val) τ =
        ∑ y : κ → F2, ∑ z : α → F2, piKron f τ (Sum.elim y z) *
          (ψ y * u fun q => Sum.elim y z q.val) := by
      rw [← Fintype.sum_prod_type']
      exact ((Equiv.sumArrowEquivProdArrow κ α F2).symm.sum_comp _).symm
    refine h2.trans ((sum_eq_single (τ ∘ Sum.inl) (fun y _ hy => ?_)
      fun h => absurd (mem_univ _) h).trans ?_)
    · exact sum_eq_zero fun z _ => by rw [h1, ite_eq_right (Ne.symm hy), zero_mul, zero_mul]
    · rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [h1, ite_eq_left rfl, one_mul]
      exact mul_left_comm _ _ _
  · refine sum_congr rfl fun z _ => congrArg₂ (· * ·) (prod_congr rfl fun j _ => ?_)
      (congrArg u (funext fun b => ?_))
    · rw [h _ fun i => Sum.inl_ne_inr]
    · obtain ⟨b | j, hb⟩ := b
      · exact absurd ⟨b, rfl⟩ hb
      · rfl

/-- **A location on the register without a fault.** -/
theorem act_locSp_inl_le {σ : (alph True fun _ : F2 => ()).Sh}
    {pos : Fin ((alph True fun _ : F2 => ()).ar σ) ↪ κ} {p : (alph True fun _ : F2 => ()).P σ}
    {w : (alph True fun _ : F2 => ()).Ov σ} {ψ φ : (κ → F2) → ℂ}
    (h : ∀ o, (alph True fun _ : F2 => ()).vis σ o = w →
      ∃ c : ℂ, Kit.lift pos ((alph True fun _ : F2 => ()).gate σ p o) *ᵥ ψ = c • φ) :
    act ((locSp σ False p w).map (liftA (pos.trans (.inl : κ ↪ κ ⊕ α))).toLinearMap)
      (prodSub Sum.inl ψ) ≤ prodSub Sum.inl φ :=
  act_locSp_le fun o ho x hx => by
    obtain ⟨c, hc⟩ := h o ho
    have h1 := lift_inl_mulVec_mem (N := Kit.lift pos ((alph True fun _ : F2 => ()).gate σ p o)) hx
    rw [hc] at h1
    have h2 := Kit.lift_trans pos (.inl : κ ↪ κ ⊕ α) ((alph True fun _ : F2 => ()).gate σ p o)
    rw [h2]
    exact prodSub_smul_le c φ h1

end Reg

/-- **An operator on the register** beside `a` ancillas. -/
noncomputable def onReg (a : ℕ) : Matrix (κ → F2) (κ → F2) ℂ →ₐ[ℂ]
    Matrix (κ ⊕ Fin a → F2) (κ ⊕ Fin a → F2) ℂ := liftA .inl

/-! ### Programs with cuts -/

variable {S : Type}

variable (κ S) in
/-- The final states for given outcomes, with operators at the cuts: functions of the records before
the program, the operators, the records after the program and the initial state. -/
abbrev RunMap : Type := (S → F2) → List (Matrix (κ → F2) (κ → F2) ℂ) → (S → F2) →
  ((κ → F2) → ℂ) → (κ → F2) → ℂ

/-- **The locations `D` in the order `l`, with cuts at the positions `ks`, have the runs `R`** on
the register, beside `a` ancillas in any state. The memory holds the records, which `rd` reads; the
program changes only the records `W`. The first location after a cut is a Pauli location. The good
fault paths `𝒢` have no fault on the register, and the other ones have the total amplitude
`(1 + q) ^ N (1 + QHam.malCost r ω) ^ k - 1`, `N` being the number of the locations. -/
structure CutsRun {I M : Type} [Fintype I] [DecidableEq I] (R : RunMap κ S) (W : List S)
    (n a r k : ℕ) (ini : (S → F2) → M) (rd : M → S → F2)
    (D : LocData (alph True fun _ => ()) (κ ⊕ Fin a) M I) (l : List I) (ks : List ℕ)
    (𝒢 : Set (Finset I)) : Prop where
  rd_ini : ∀ ρ, rd (ini ρ) = ρ
  nodup : l.Nodup
  mem : ∀ i, i ∈ l
  length : ks.length = n
  sorted : ks.Pairwise (· ≤ ·)
  pauli : ∀ j ∈ ks, ∃ i, l[j]? = some i ∧ D.sh i = SSh.pauli
  anc : ∀ Φ ∈ 𝒢, ∀ i ∈ Φ, ∀ c (b : κ), D.pos i c ≠ .inl b
  keep : ∀ v ρ s, s ∉ W → rd (D.memL v l (ini ρ)) s = ρ s
  run : ∀ Φ ∈ 𝒢, ∀ v ρ Us ψ, Us.length = n →
    act (D.cutsOps (· ∈ Φ) v l 0 (ks.zip (Us.map (onReg a))) (ini ρ)) (prodSub Sum.inl ψ) ≤
      prodSub Sum.inl (R ρ Us (rd (D.memL v l (ini ρ))) ψ)
  amp : ∀ {q ω : ℝ}, 0 ≤ q → 0 ≤ ω →
    AmpLE.{w} 𝒢 (fun i => if isInj (D.sh i) = true then ω else q)
      ((1 + q) ^ Fintype.card I * (1 + QHam.malCost r ω) ^ k - 1)

/-- **There is a program with the runs `R`**, with `n` cuts, `a` ancillas and at most `K` locations;
if `b` holds, its first location is a Pauli location. -/
def HasCuts (b : Prop) (R : RunMap κ S) (W : List S) (n a r k K : ℕ) : Prop :=
  ∃ (I M : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype M) (_ : DecidableEq M)
    (ini : (S → F2) → M) (rd : M → S → F2)
    (D : LocData (alph True fun _ => ()) (κ ⊕ Fin a) M I) (l : List I) (ks : List ℕ)
    (𝒢 : Set (Finset I)), Fintype.card I ≤ K ∧ (b → ∃ i, l[0]? = some i ∧ D.sh i = SSh.pauli) ∧
      CutsRun.{w} R W n a r k ini rd D l ks 𝒢

theorem HasCuts.mono {b : Prop} {R : RunMap κ S} {W : List S} {n a r k k' K K' : ℕ}
    (h : HasCuts.{w} b R W n a r k K) (hk : k ≤ k') (hK : K ≤ K') :
    HasCuts.{w} False R W n a r k' K' := by
  obtain ⟨I, M, _, _, _, _, ini, rd, D, l, ks, 𝒢, h1, -, h⟩ := h
  refine ⟨I, M, inferInstance, inferInstance, inferInstance, inferInstance, ini, rd, D, l, ks, 𝒢,
    h1.trans hK, False.elim, { h with amp := fun {q ω} hq hω E _ _ W hW => ?_ }⟩
  refine (h.amp hq hω E W hW).trans (sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ ?_) _)
  · exact pow_le_pow_right₀ (by linarith [QHam.malCost_nonneg r hω]) hk
  · positivity

/-- **The empty program.** -/
theorem hasCuts_nil [Finite S] (a r : ℕ) :
    HasCuts.{w} False (fun _ _ _ ψ => ψ : RunMap κ S) [] 0 a r 0 0 := by
  classical
  have := Fintype.ofFinite S
  refine ⟨Empty, S → F2, inferInstance, inferInstance, inferInstance, inferInstance, id, id,
    ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, [], [], Set.univ, le_rfl,
    False.elim, ⟨fun _ => rfl, List.nodup_nil, fun i => i.elim, rfl, .nil,
      fun _ h => absurd h List.not_mem_nil, fun _ _ i => i.elim, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ => (act_one _).le, fun {q ω} hq hω => ampLE_univ _ ?_⟩⟩
  exact sub_nonneg.2 (one_le_blockCost hq hω _ _ _)

/-- **A block before a program** (`StabKit.HasBlock`), on the same ancillas. -/
theorem CutsRun.block {I M I₁ M₁ : Type} [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁]
    {R : RunMap κ S} {W : List S} {n a r k k₁ : ℕ} {ini : (S → F2) → M} {rd : M → S → F2}
    {D : LocData (alph True fun _ => ()) (κ ⊕ Fin a) M I} {l : List I} {ks : List ℕ}
    {𝒢 : Set (Finset I)} (h : CutsRun.{w} R W n a r k ini rd D l ks 𝒢)
    {U : Matrix (κ → F2) (κ → F2) ℂ} {m0 : M₁}
    {D₁ : LocData (alph True fun _ => ()) (κ ⊕ Fin a) M₁ I₁} {l₁ : List I₁} {𝒢₁ : Set (Finset I₁)}
    (hn : l₁.Nodup) (hl : ∀ i, i ∈ l₁)
    (hg : ∀ Φ ∈ 𝒢₁, ∀ v ψ, act (D₁.ops (· ∈ Φ) v l₁ m0) (prodSub Sum.inl ψ) ≤
      prodSub Sum.inl (U *ᵥ ψ)) (hf : ∀ Φ ∈ 𝒢₁, ∀ i ∈ Φ, ∀ c (b : κ), D₁.pos i c ≠ .inl b)
    (hA : ∀ {q ω : ℝ}, 0 ≤ q → 0 ≤ ω →
      AmpLE.{w} 𝒢₁ (fun i => if isInj (D₁.sh i) = true then ω else q)
        ((1 + q) ^ Fintype.card I₁ * (1 + QHam.malCost r ω) ^ k₁ - 1)) :
    CutsRun.{w} (fun ρ Us r' ψ => R ρ Us r' (U *ᵥ ψ)) W n a r (k₁ + k) (fun ρ => (m0, ini ρ))
      (fun m => rd m.2) (D₁.both D) (l₁.map .inl ++ l.map .inr) (ks.map (l₁.length + ·))
      {Φ | Φ.toLeft ∈ 𝒢₁ ∧ Φ.toRight ∈ 𝒢} where
  rd_ini := h.rd_ini
  nodup := LocData.nodup_both hn h.nodup
  mem := LocData.mem_both hl h.mem
  length := (List.length_map _).trans h.length
  sorted := List.pairwise_map.2 (h.sorted.imp fun h => Nat.add_le_add_left h _)
  pauli j hj := by
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hj
    obtain ⟨i, h1, h2⟩ := h.pauli j' hj'
    exact ⟨.inr i, LocData.getElem?_map_append l₁ h1, h2⟩
  anc Φ hΦ i hi := by
    rcases i with i | i
    · exact hf _ hΦ.1 i (mem_toLeft.2 hi)
    · exact h.anc _ hΦ.2 i (mem_toRight.2 hi)
  keep v ρ s hs := by
    rw [LocData.memL_both]
    exact h.keep _ ρ s hs
  run Φ hΦ v ρ Us ψ hUs := by
    have hz : (ks.map (l₁.length + ·)).zip (Us.map (onReg a)) =
        (ks.zip (Us.map (onReg a))).map fun c => (l₁.length + c.1, c.2) := List.zip_map_left
    rw [LocData.memL_both, hz]
    refine LocData.act_cutsOps_both_le D₁ D (E' := prodSub Sum.inl (U *ᵥ ψ)) ?_ ?_
    · refine (act_mono (LocData.ops_congr_fault D₁ _ _ _ fun i _ => ?_).le le_rfl).trans
        (hg _ hΦ.1 _ ψ)
      exact mem_toLeft.symm
    · refine (act_mono (LocData.cutsOps_mono D (fun i => ?_) _ _ _ _ _) le_rfl).trans
        (h.run _ hΦ.2 _ ρ Us (U *ᵥ ψ) hUs)
      exact mem_toRight.2
  amp {q ω} hq hω := by
    have h3 := (hA hq hω).sum (h.amp hq hω) (fun _ => rate_nonneg hq hω _)
      (fun _ => rate_nonneg hq hω _) (sub_nonneg.2 (one_le_blockCost hq hω _ _ _))
    have h4 : (fun x => if isInj ((D₁.both D).sh x) = true then ω else q) =
        Sum.elim (fun i => if isInj (D₁.sh i) = true then ω else q)
          fun i => if isInj (D.sh i) = true then ω else q := by
      funext x
      cases x <;> rfl
    rw [h4]
    refine Eq.mp (congrArg _ ?_) h3
    rw [Fintype.card_sum, pow_add, pow_add]
    ring

theorem HasBlock.cuts {b : Prop} {U : Matrix (κ → F2) (κ → F2) ℂ} {R : RunMap κ S} {W : List S}
    {n a r k k' K K' : ℕ} (h : HasBlock.{w} U a r k K) (h' : HasCuts.{w} b R W n a r k' K') :
    HasCuts.{w} False (fun ρ Us r' ψ => R ρ Us r' (U *ᵥ ψ)) W n a r (k + k') (K + K') := by
  obtain ⟨I₁, M₁, _, _, _, _, m0, D₁, l₁, 𝒢₁, hn, hl, -, hc, hg, hf, hA⟩ := h
  obtain ⟨I, M, _, _, _, _, ini, rd, D, l, ks, 𝒢, hK, -, h⟩ := h'
  refine ⟨I₁ ⊕ I, M₁ × M, inferInstance, inferInstance, inferInstance, inferInstance, _, _, _, _, _,
    _, ?_, False.elim, h.block hn hl hg hf hA⟩
  rw [Fintype.card_sum]
  exact Nat.add_le_add hc hK

/-- **One location on the register before a program**: `g` changes the records, and `T` is the
operation on the state of the register. -/
theorem HasCuts.cons {b : Prop} {R R' : RunMap κ S} {W W' : List S} {n a r k K : ℕ}
    (h : HasCuts.{w} b R W n a r k K) {σ : (alph True fun _ : F2 => ()).Sh}
    (hσ : isInj σ = false) (pos : Fin ((alph True fun _ : F2 => ()).ar σ) ↪ κ)
    (sel : (S → F2) → (alph True fun _ : F2 => ()).P σ)
    (g : (S → F2) → (alph True fun _ : F2 => ()).Ov σ → S → F2)
    (T : (S → F2) → (alph True fun _ : F2 => ()).Ov σ → ((κ → F2) → ℂ) → (κ → F2) → ℂ)
    (hT : ∀ ρ w ψ o, (alph True fun _ : F2 => ()).vis σ o = w →
      ∃ c : ℂ, Kit.lift pos ((alph True fun _ : F2 => ()).gate σ (sel ρ) o) *ᵥ ψ = c • T ρ w ψ)
    (hW : ∀ s, s ∉ W' → s ∉ W ∧ ∀ ρ w, g ρ w s = ρ s)
    (hR : ∀ ρ w Us r' ψ, (∀ s, s ∉ W → r' s = g ρ w s) →
      R (g ρ w) Us r' (T ρ w ψ) = R' ρ Us r' ψ) :
    HasCuts.{w} (σ = SSh.pauli) R' W' n a r k (K + 1) := by
  classical
  obtain ⟨I, M, _, _, _, _, ini, rd, D, l, ks, 𝒢, hK, -, h⟩ := h
  let D' := D.cons σ (pos.trans .inl) (fun m => sel (rd m)) fun m w => ini (g (rd m) w)
  have hm : ∀ v ρ, D'.memL v ([()].map .inl ++ l.map .inr) (ini ρ) =
      D.memL (fun i => v (.inr i)) l (ini (g ρ (v (.inl ())))) := fun v ρ =>
    (LocData.memL_cons D v l (ini ρ)).trans (congrArg (fun ρ' =>
      D.memL (fun i => v (.inr i)) l (ini (g ρ' (v (.inl ()))))) (h.rd_ini ρ))
  refine ⟨Unit ⊕ I, M, inferInstance, inferInstance, inferInstance, inferInstance, ini, rd, D',
    [()].map .inl ++ l.map .inr, ks.map ([()].length + ·),
    {Φ | Φ.toLeft ∈ ({∅} : Set (Finset Unit)) ∧ Φ.toRight ∈ 𝒢}, ?_, fun hs => ⟨.inl (), rfl, hs⟩,
    ⟨h.rd_ini, LocData.nodup_both (List.nodup_singleton ()) h.nodup,
      LocData.mem_both (fun _ => List.mem_singleton.2 rfl) h.mem,
      (List.length_map _).trans h.length,
      List.pairwise_map.2 (h.sorted.imp fun h => Nat.add_le_add_left h _), fun j hj => ?_,
      fun Φ hΦ i hi => ?_, fun v ρ s hs => ?_, fun Φ hΦ v ρ Us ψ hUs => ?_,
      fun {q ω} hq hω => ?_⟩⟩
  · rw [Fintype.card_sum, Fintype.card_unit, add_comm]
    exact Nat.add_le_add_right hK 1
  · obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hj
    obtain ⟨i, h1, h2⟩ := h.pauli j' hj'
    exact ⟨.inr i, LocData.getElem?_map_append [()] h1, h2⟩
  · rcases i with i | i
    · have h2 : i ∈ Φ.toLeft := mem_toLeft.2 hi
      rw [show Φ.toLeft = ∅ from hΦ.1] at h2
      exact absurd h2 (notMem_empty _)
    · exact h.anc _ hΦ.2 i (mem_toRight.2 hi)
  · rw [hm]
    exact (h.keep _ _ s (hW s hs).1).trans ((hW s hs).2 ρ _)
  · have hF : (Sum.inl () : Unit ⊕ I) ∉ Φ := fun hi => by
      have h2 : () ∈ Φ.toLeft := mem_toLeft.2 hi
      rw [show Φ.toLeft = ∅ from hΦ.1] at h2
      exact notMem_empty _ h2
    have hz : (ks.map ([()].length + ·)).zip (Us.map (onReg a)) =
        (ks.zip (Us.map (onReg a))).map fun c => (1 + c.1, c.2) := List.zip_map_left
    have h3 := h.run _ hΦ.2 (fun i => v (.inr i)) (g ρ (v (.inl ()))) Us (T ρ (v (.inl ())) ψ) hUs
    rw [hR ρ (v (.inl ())) Us (rd (D.memL (fun i => v (.inr i)) l (ini (g ρ (v (.inl ())))))) ψ
      fun s hs => h.keep _ _ s hs] at h3
    rw [hm, hz]
    refine LocData.act_cutsOps_cons_le D (E' := prodSub Sum.inl (T ρ (v (.inl ())) ψ)) ?_ ?_
    · rw [h.rd_ini]
      exact (act_mono (Submodule.map_mono (locSp_mono hF _ _)) le_rfl).trans
        (act_locSp_inl_le (hT ρ _ ψ))
    · rw [h.rd_ini]
      refine (act_mono (LocData.cutsOps_mono D (fun i => ?_) _ _ _ _ _) le_rfl).trans h3
      exact mem_toRight.2
  · have h3 : AmpLE.{w} ({∅} : Set (Finset Unit))
        (fun _ => if isInj σ = true then ω else q) ((1 + q) ^ Fintype.card Unit - 1) := by
      refine Eq.mp (congrArg _ ?_) (ampLE_empty.{w} _)
      exact congrArg (· - 1) ((prod_congr rfl fun j _ => congrArg (1 + ·)
        (ite_eq_right (by rw [hσ]; exact Bool.false_ne_true))).trans (prod_const _))
    have h4 := h3.sum (h.amp hq hω) (fun _ => rate_nonneg hq hω _) (fun _ => rate_nonneg hq hω _)
      (sub_nonneg.2 (one_le_blockCost hq hω _ _ _))
    have h5 : (fun x => if isInj (D'.sh x) = true then ω else q) =
        Sum.elim (fun _ => if isInj σ = true then ω else q)
          fun i => if isInj (D.sh i) = true then ω else q := by
      funext x
      cases x <;> rfl
    rw [h5]
    refine Eq.mp (congrArg _ ?_) h4
    rw [Fintype.card_sum, pow_add]
    ring

/-- The runs with one more operator, before the program. -/
def cutRuns (R : RunMap κ S) : RunMap κ S
  | _, [], _, _ => 0
  | ρ, U :: Us, r', ψ => R ρ Us r' (U *ᵥ ψ)

/-- **A cut before a program** whose first location is a Pauli location. -/
theorem HasCuts.cut {R : RunMap κ S} {W : List S} {n a r k K : ℕ}
    (h : HasCuts.{w} True R W n a r k K) : HasCuts.{w} False (cutRuns R) W (n + 1) a r k K := by
  obtain ⟨I, M, _, _, _, _, ini, rd, D, l, ks, 𝒢, hK, h0, h⟩ := h
  refine ⟨I, M, inferInstance, inferInstance, inferInstance, inferInstance, ini, rd, D, l, 0 :: ks,
    𝒢, hK, False.elim, ⟨h.rd_ini, h.nodup, h.mem, congrArg (· + 1) h.length,
      List.pairwise_cons.2 ⟨fun _ _ => Nat.zero_le _, h.sorted⟩, fun j hj => ?_, h.anc, h.keep,
      fun Φ hΦ v ρ Us ψ hUs => ?_, h.amp⟩⟩
  · rcases List.mem_cons.1 hj with rfl | hj
    · exact h0 trivial
    · exact h.pauli j hj
  · rcases Us with _ | ⟨U, Us⟩
    · exact absurd hUs.symm (Nat.succ_ne_zero _)
    refine act_mul_le (T := (1 : Submodule ℂ (Matrix (κ ⊕ Fin a → F2) (κ ⊕ Fin a → F2) ℂ)))
      (S := D.cutsOps (· ∈ Φ) v l 0 (ks.zip (Us.map (onReg a))) (ini ρ) *
        (Submodule.span ℂ {onReg a U} * D.jn (· ∈ Φ) l)) (W := prodSub Sum.inl ψ) (act_one _).le ?_
    refine act_mul_le (W := prodSub Sum.inl (U *ᵥ ψ)) (act_mul_le (W := prodSub Sum.inl ψ)
      (act_span_le ?_) (act_span_le ?_))
      (h.run Φ hΦ v ρ Us (U *ᵥ ψ) (Nat.succ_injective hUs))
    · rintro _ ⟨f, hf, rfl⟩ x hx
      refine piKron_mulVec_mem (fun b => by_contra fun hb => ?_) hx
      obtain ⟨i, h1, h2⟩ := hf _ hb
      have h4 := List.find?_some (show l.find? _ = some i from h1)
      obtain ⟨c, -, h3⟩ := mem_map.1 (of_decide_eq_true h4)
      exact h.anc Φ hΦ i h2 c b h3
    · rintro _ rfl x hx
      exact lift_inl_mulVec_mem hx

/-! ### The program of a word -/

variable [Fintype S] [DecidableEq S]

omit [Fintype S] [DecidableEq S] in
/-- The projection of a qubit onto a basis state. -/
theorem place1_hZ_mulVec (q : κ) (w : F2) (ψ : (κ → F2) → ℂ) :
    BlockCode.place1 q (SteaneCh.hZ w) *ᵥ ψ = zpart q w ψ := by
  refine funext fun x => (place1_mulVec_apply q _ ψ x).trans ?_
  refine (sum_eq_single (x q) (fun z _ hz => ?_) fun h => absurd (mem_univ _) h).trans ?_
  · change (if x q = z ∧ z = w then (1 : ℂ) else 0) * _ = 0
    rw [ite_eq_right fun h => hz h.1.symm, zero_mul]
  · change (if x q = x q ∧ x q = w then (1 : ℂ) else 0) * ψ _ = if x q = w then ψ x else 0
    rw [Function.update_eq_self, if_congr (and_iff_right rfl) rfl rfl, ite_mul, one_mul, zero_mul]

omit [Fintype S] in
/-- **A measurement before a program**: a wait location, before which there is a cut, and the
measurement. -/
theorem HasCuts.meas {b : Prop} {q : κ} {s : S} {c : List (BStep κ S)} {n a r k K : ℕ}
    (h : HasCuts.{w} b (runWith c) (slots c) n a r k K) (hs : s ∉ slots c) :
    HasCuts.{w} False (runWith (.meas q s :: c)) (s :: slots c) (n + 1) a r k (K + 2) := by
  have h1 := h.cons (R' := fun ρ Us r' ψ => runWith c (Function.update ρ s (r' s)) Us r'
      (zpart q (r' s) ψ)) (W' := s :: slots c) (σ := SSh.measZ) rfl (unary q) (fun _ => ())
    (fun ρ o => Function.update ρ s o) (fun _ o ψ => zpart q o ψ) (fun ρ w ψ o ho => ⟨1, ?_⟩)
    (fun s' hs' => ⟨fun h' => hs' (List.mem_cons_of_mem _ h'), fun ρ w =>
      Function.update_of_ne (fun e => hs' (List.mem_cons.2 (.inl e))) _ _⟩)
    fun ρ w Us r' ψ hr => by
      have h2 : r' s = w := (hr s hs).trans (Function.update_self _ _ _)
      rw [h2]
  · have h2 := h1.cons (R' := fun ρ Us r' ψ => runWith c (Function.update ρ s (r' s)) Us r'
        (zpart q (r' s) ψ)) (W' := s :: slots c) (σ := SSh.pauli) rfl (unary q)
      (fun _ => ((0 : F2), (0 : F2))) (fun ρ _ => ρ) (fun _ _ ψ => ψ) (fun ρ w ψ o _ => ⟨1, ?_⟩)
      (fun s' hs' => ⟨hs', fun _ _ => rfl⟩) fun ρ w Us r' ψ _ => rfl
    · have h3 : HasCuts.{w} True (fun ρ Us r' ψ => runWith c (Function.update ρ s (r' s)) Us r'
          (zpart q (r' s) ψ) : RunMap κ S) (s :: slots c) n a r k (K + 1 + 1) :=
        Eq.mp (congrArg (HasCuts.{w} · _ _ n a r k (K + 1 + 1)) (eq_true rfl)) h2
      refine Eq.mp (congrArg (HasCuts.{w} False · _ (n + 1) a r k (K + 2)) ?_) h3.cut
      funext ρ Us r' ψ
      cases Us <;> rfl
    · rw [one_smul]
      exact (congrArg (fun N => liftA (Lb := F2) (unary q) N *ᵥ ψ) (gate_pauli_one o)).trans
        ((congrArg (· *ᵥ ψ) (map_one _)).trans (one_mulVec ψ))
  · have hw : w = o := ho.symm
    subst hw
    rw [one_smul]
    have h2 : Kit.lift (unary q) ((alph True fun _ : F2 => ()).gate SSh.measZ () w) =
      BlockCode.place1 q (SteaneCh.hZ w) := liftI_const_place1 q (SteaneCh.hZ w)
    exact (congrArg (· *ᵥ ψ) h2).trans (place1_hZ_mulVec q w ψ)

omit [Fintype S] [DecidableEq S] in
/-- The phase gate is a multiple of the operator of the phase location. -/
theorem place1_phaseM_one (q : κ) : ∃ c : ℂ,
    BlockCode.place1 q (phaseM 1) = c • STower.sgate false q := by
  refine ⟨(Complex.exp (-(Real.pi / 4 * Complex.I)))⁻¹, ?_⟩
  have e : STower.sgate false q =
      Complex.exp (-(Real.pi / 4 * Complex.I)) • BlockCode.place1 q (phaseM 1) := by
    rw [STower.sgate, ite_eq_right Bool.false_ne_true, Clifford.phaseGate, Clifford.rot,
      rot_pi_div_four_eq, ← BlockCode.place1_smul]
    rfl
  rw [e, smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul]

omit [Fintype S] [DecidableEq S] in
/-- **A phase gate controlled by the records before a program.** -/
theorem HasCuts.sgate {b : Prop} {R : RunMap κ S} {W : List S} {n a r k K : ℕ}
    (h : HasCuts.{w} b R W n a r k K) (q : κ) (f : (S → F2) → Bool) :
    HasCuts.{w} False (fun ρ Us r' ψ => R ρ Us r' ((if f ρ then STower.sgate false q else 1) *ᵥ ψ))
      W n a r k (K + 1) := by
  refine (h.cons (σ := SSh.phase) rfl (unary q) (fun ρ => (if f ρ then 1 else 0 : ZMod 4))
    (fun ρ _ => ρ) (fun ρ _ ψ => (if f ρ then STower.sgate false q else 1) *ᵥ ψ)
    (fun ρ w ψ o _ => ?_) (fun s hs => ⟨hs, fun _ _ => rfl⟩) fun ρ w Us r' ψ _ => rfl).mono le_rfl
      le_rfl
  have h2 : ∀ j : ZMod 4, Kit.lift (unary q) ((alph True fun _ : F2 => ()).gate SSh.phase j o) =
    BlockCode.place1 q (phaseM j) := fun j => liftI_const_place1 q (phaseM j)
  split_ifs with hf
  · obtain ⟨c, hc⟩ := place1_phaseM_one q
    exact ⟨c, (congrArg (· *ᵥ ψ) ((h2 1).trans hc)).trans (smul_mulVec _ _ _)⟩
  · refine ⟨1, (congrArg (· *ᵥ ψ) ((h2 0).trans ?_)).trans (one_smul ℂ _).symm⟩
    have h0 : phaseM 0 = 1 := by
      rw [phaseM, ← diagonal_one]
      congr 1
      funext x
      rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> simp
    rw [h0, BlockCode.place1_one]

omit [Fintype S] in
/-- **The program of a word** with measurements and controlled gates, whose magic states are
distilled just before their gates (Gottesman, Definition 10.1, Sections 13.3-13.5 and 15.8.3). -/
theorem hasCuts_word [Finite S] {a r : ℕ} (ha : locU r 1 2 ≤ a) : ∀ g : List (ALetter κ S),
    (slots (bword g)).Nodup → HasCuts.{w} False (runWith (bword g)) (slots (bword g))
      (slots (bword g)).length a r g.length (g.length * (2 * locU r 1 2))
  | [], _ => by
    rw [List.length_nil, Nat.zero_mul]
    exact hasCuts_nil a r
  | x :: g, hs => by
    have hU : 1 ≤ locU r 1 2 := by
      unfold locU
      omega
    have hl : (x :: g).length * (2 * locU r 1 2) =
        g.length * (2 * locU r 1 2) + 2 * locU r 1 2 := by
      rw [List.length_cons, Nat.succ_mul]
    cases x with
    | gate x =>
      exact ((hasBlock_gate x r ha).cuts (hasCuts_word ha g hs)).mono (by
        rw [List.length_cons, add_comm]) (by rw [hl, add_comm])
    | meas q s =>
      obtain ⟨hs₁, hs₂⟩ : s ∉ slots (bword g) ∧ (slots (bword g)).Nodup := List.nodup_cons.1 hs
      exact ((hasCuts_word ha g hs₂).meas hs₁).mono (Nat.le_succ _) (by omega)
    | sc q f =>
      exact ((hasCuts_word ha g hs).sgate q f).mono (Nat.le_succ _) (by omega)

/-- **The program of a word with measurements and controlled gates as a circuit** (Gottesman,
Definition 10.1, Sections 13.3-13.5 and 15.8.3): the qubits of the word and `a` ancillas, for `r`
rounds of distillation; the number of its locations is linear in the length of the word. On the good
fault paths it gives the outcomes `o` of the word on `|0…0⟩` with the amplitudes `c o`, with an
operator before every measurement. The other fault paths have the given total amplitude, `q` being
the rate of the ordinary locations and `ω` that of the preparations of the raw magic states. -/
theorem exists_cutsProgram {g : List (ALetter κ S)} (hs : (slots (bword g)).Nodup)
    {u : (S → F2) → List (Matrix (κ → F2) (κ → F2) ℂ)} {c : (S → F2) → ℂ}
    (hu : IsResolution.{w} (bword g) 0 (Pi.single 0 1) u c) {r a : ℕ} (ha : locU r 1 2 ≤ a) :
    ∃ (s : KSpec (alph True fun _ => ()) (OutC (bword g))) (ks : List ℕ)
      (u' : OutC (bword g) → List (Matrix (s.B → F2) (s.B → F2) ℂ))
      (𝒢 : Set (Finset (Fin (s.n + 2)))), Fintype.card s.B = Fintype.card κ + a ∧
        s.n + 2 ≤ 2 + g.length * (2 * locU r 1 2) ∧ ks.Pairwise (· ≤ ·) ∧
        (∀ j ∈ ks, ∃ i : Fin (s.n + 2), i.val = j ∧ s.circ.prog.sh i = SSh.pauli) ∧
        s.PerformsCuts.{w} ks u' (fun o => c o.val) 𝒢 ∧ ∀ {q ω : ℝ}, 0 ≤ q → 0 ≤ ω →
          AmpLE.{w} 𝒢 (fun j => if isInj (s.circ.prog.sh j) = true then ω else q)
            ((1 + q) ^ (s.n + 2) * (1 + QHam.malCost r ω) ^ g.length - 1) := by
  classical
  have ha0 : 0 < a := lt_of_lt_of_le (by unfold locU; omega) ha
  have : Nonempty (κ ⊕ Fin a) := ⟨.inr ⟨0, ha0⟩⟩
  obtain ⟨I₁, M₁, _, _, _, _, m0, D₁, l₁, 𝒢₁, hn, hl, h2, hc, hg, hf, hA⟩ :=
    hasBlock_one.{w} (κ := κ) ha0 r
  obtain ⟨I₂, M₂, _, _, _, _, ini₂, rd₂, D₂, l₂, ks₂, 𝒢₂, hK, -, h₂⟩ := hasCuts_word.{w} ha g hs
  have h := h₂.block hn hl hg hf hA
  have hcard : 2 ≤ Fintype.card (I₁ ⊕ I₂) := by
    rw [Fintype.card_sum]
    exact h2.trans (Nat.le_add_right _ _)
  have hcard' : Fintype.card (I₁ ⊕ I₂) ≤ 2 + g.length * (2 * locU r 1 2) := by
    rw [Fintype.card_sum]
    exact Nat.add_le_add hc hK
  clear hn hl hg hf hA h₂
  generalize D₁.both D₂ = D at h
  generalize (l₁.map .inl ++ l₂.map .inr : List (I₁ ⊕ I₂)) = l at h
  generalize ks₂.map (l₁.length + ·) = ks at h
  generalize {Φ : Finset (I₁ ⊕ I₂) | Φ.toLeft ∈ 𝒢₁ ∧ Φ.toRight ∈ 𝒢₂} = 𝒢 at h
  generalize (fun ρ => (m0, ini₂ ρ) : (S → F2) → M₁ × M₂) = ini at h
  generalize (fun m => rd₂ m.2 : M₁ × M₂ → S → F2) = rd at h
  obtain ⟨T, hT⟩ : ∃ T : I₁ ⊕ I₂ → ℕ, timeList T hcard (fun _ => True) = l :=
    ⟨_, timeList_idxOf h.nodup h.mem hcard⟩
  let E := timeEnum T hcard
  have hE : (List.finRange (Fintype.card (I₁ ⊕ I₂) - 2 + 2)).map E = l :=
    (map_timeEnum T hcard).trans hT
  let s : KSpec (alph True fun _ => ()) (OutC (bword g)) :=
    KSpec.timed D T hcard (ini 0) fun m _ => outC _ (rd m)
  have hsn : s.n + 2 = Fintype.card (I₁ ⊕ I₂) := Nat.sub_add_cancel hcard
  -- the runs from `|0…0⟩`
  have key : ∀ Φ : Finset (Fin (s.n + 2)), Φ.map E.toEmbedding ∈ 𝒢 → ∀ v, ∃ r' : S → F2,
      (∀ x, x ∉ slots (bword g) → r' x = 0) ∧
      (∀ y, s.circ.read (s.circ.prog.data.memL v (List.finRange (s.n + 2)) s.circ.m0) y =
        outC _ r') ∧
      ∀ Us, Us.length = (slots (bword g)).length → ∀ N ∈ s.circ.prog.data.cutsOps (· ∈ Φ) v
        (List.finRange (s.n + 2)) 0 (ks.zip (Us.map (onReg a))) s.circ.m0,
          N *ᵥ Pi.single default 1 ∈ prodSub Sum.inl (runWith (bword g) 0 Us r' (Pi.single 0 1)) :=
            by
    intro Φ hΦ v
    let v' : ∀ x, (alph True fun _ : F2 => ()).Ov (D.sh x) :=
      Equiv.piCongrLeft (fun x => (alph True fun _ : F2 => ()).Ov (D.sh x)) E v
    have hv : v = fun i => v' (E i) :=
      funext fun i => (Equiv.piCongrLeft_apply_apply
        (fun x => (alph True fun _ : F2 => ()).Ov (D.sh x)) E v i).symm
    have h4 : s.circ.prog.data.memL v (List.finRange (s.n + 2)) s.circ.m0 =
        D.memL v' l (ini 0) := by
      conv_lhs => rw [hv]
      exact (D.memL_comap E v' _ (ini 0)).trans (congrArg (D.memL v' · (ini 0)) hE)
    refine ⟨rd (D.memL v' l (ini 0)), fun x hx => h.keep v' 0 x hx, fun y => ?_,
      fun Us hUs N hN => ?_⟩
    · exact congrArg (fun m => outC (bword g) (rd m)) h4
    · have h3 : N ∈ D.cutsOps (· ∈ Φ.map E.toEmbedding) v' l 0 (ks.zip (Us.map (onReg a)))
          (ini 0) := by
        rw [hv] at hN
        have h5 := (D.cutsOps_comap E (F := (· ∈ Φ.map E.toEmbedding)) (F' := (· ∈ Φ))
          (fun i => (mem_map' E.toEmbedding).symm) v' _ 0 (ks.zip (Us.map (onReg a))) (ini 0)).le hN
        exact (congrArg (fun l => N ∈ D.cutsOps (· ∈ Φ.map E.toEmbedding) v' l 0
          (ks.zip (Us.map (onReg a))) (ini 0)) hE).mp h5
      have h5 : (Pi.single default 1 : (κ ⊕ Fin a → F2) → ℂ) ∈ prodSub Sum.inl (Pi.single 0 1) := by
        rw [← ket0_eq_single, ← regInp_ket0 (Sum.inl : κ → κ ⊕ Fin a)]
        exact regInp_mem_prodSub _ _
      have h6 := h.run _ hΦ v' 0 Us (Pi.single 0 1) hUs (mem_act h3 h5)
      rwa [one_mulVec] at h6
  refine ⟨s, ks, fun o => (u o.val).map (onReg a), {Φ | Φ.map E.toEmbedding ∈ 𝒢}, ?_, ?_, h.sorted,
    fun j hj => ?_, ⟨fun o => ?_, fun o U hU => ?_, fun Φ hΦ => ?_, fun Φ hΦ o v N hN τ hτ => ?_⟩,
    fun {q ω} hq hω => ?_⟩
  · exact Fintype.card_sum.trans (congrArg _ (Fintype.card_fin a))
  · rw [hsn]
    exact hcard'
  · obtain ⟨i, h1, h2⟩ := h.pauli j hj
    rw [← hE, List.getElem?_map, Option.map_eq_some_iff] at h1
    obtain ⟨i', h3, h4⟩ := h1
    obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.1 h3
    refine ⟨i', ?_, (congrArg D.sh h4).trans h2⟩
    rw [← h6, List.getElem_finRange]
    rfl
  · exact (List.length_map _).trans ((hu.length _).trans h.length.symm)
  · obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.1 hU
    have h1 : (Kit.lift (.inl : κ ↪ κ ⊕ Fin a) U₀)ᴴ * Kit.lift (.inl : κ ↪ κ ⊕ Fin a) U₀ = 1 := by
      rw [Kit.lift_conjTranspose, ← Kit.lift_mul, hu.isometry _ U₀ hU₀]
      exact Kit.lift_one _
    exact h1
  · have h1 : Resolves.{w} (slots (bword g)).length
        (fun Us => ∀ r', runWith (bword g) 0 Us r' (Pi.single 0 1) = 0)
          (fun o : OutC (bword g) => u o.val)
          fun o => c o.val := fun E _ _ G hG h0 =>
      (hu.resolves E G hG h0).trans (sum_outC (bword g) (f := fun r => c r • G (u r))
        fun r hr x hx => hu.support r (fun h => hr (by rw [h, zero_smul])) x hx).symm
    rw [h.length]
    refine h1.map (onReg a).toLinearMap (map_one (onReg a)) fun Us hUs hZ v N hN => ?_
    obtain ⟨r', -, -, h2⟩ := key Φ hΦ v
    have h3 := h2 Us hUs N hN
    rw [hZ] at h3
    obtain ⟨w, hw⟩ := h3
    exact hw.trans (funext fun τ => zero_mul _)
  · obtain ⟨r', h1, h2, h3⟩ := key Φ hΦ v
    have h4 := h3 _ (hu.length _) N hN
    have h5 : r' = o.val := by_contra fun hne => hτ (by
      rw [hu.outcome o.val r' o.property h1 hne] at h4
      obtain ⟨w, hw⟩ := h4
      exact (congrFun hw τ).trans (zero_mul _))
    refine (h2 _).trans (Subtype.ext (funext fun x => ?_))
    change (if x ∈ slots (bword g) then r' x else 0) = o.val x
    split_ifs with hx
    · rw [h5]
    · exact (o.property x hx).symm
  · have h6 := ampLE_equiv E (fun _ => rate_nonneg hq hω _) (h.amp hq hω)
    rw [Nat.zero_add] at h6
    exact (congrArg (fun N : ℕ => AmpLE.{w} {Φ : Finset (Fin (s.n + 2)) | Φ.map E.toEmbedding ∈ 𝒢}
      (fun j => if isInj (s.circ.prog.sh j) = true then ω else q)
        ((1 + q) ^ N * (1 + QHam.malCost r ω) ^ g.length - 1)) hsn).mpr h6

end StabKit

end HilbertMB

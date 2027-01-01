/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Cuts.Waits
import FTQCLean.FT.Generic.Kit.Performs

/-!
# Theorem 15.5 for a program with measurements between its gates

Gottesman, Theorem 15.5 with Lemma 15.7 (Sections 15.8.2 and 15.8.3), as in
`FTQCLean.FT.Generic.Kit.Performs`, for operators at several cuts. Let the runs of a program from
`|0…0⟩` with the list `u o` of operators before the locations `ks` give the outcome `o`, and let the
runs without operators be the superposition of these runs with the coefficients `c o`, for every
fault path of a family `𝒢` (`Kit.KSpec.PerformsCuts`). Then a simulation of the program by the
gadgets of a code, with the preparation of its qubits, gives the outcome `o` with a probability near
`‖c o‖ ^ 2`.

## Main definitions

* `Kit.KSpec.PerformsCuts`: a program that gives its outcomes with given amplitudes, with operators
  at several cuts.

## Main statements

* `Kit.KSpec.block_mem_cutsOps`: the runs of a circuit on registers with one system each.
* `Kit.KSpec.act_cutsOps_after_le`: the runs after fixed locations that prepare a state.
* `StabKit.cutsClose_of_performs`: **the outcome distribution of a simulation.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2, Theorem 15.5, Lemmas 15.6 and 15.7.
-/

open Finset Matrix

namespace HilbertMB

universe w

namespace Kit

open HilbertStrip CMCircuit Compile

/-! ### Superpositions of lists of operators -/

/-- **The superposition of the runs with the lists `u o`** for the images of the operators under a
linear map that preserves the identity. -/
theorem Resolves.map {X Y Out : Type} [DecidableEq X] [DecidableEq Y] [Fintype Out] {r : ℕ}
    {Z : List (Matrix X X ℂ) → Prop} {Z' : List (Matrix Y Y ℂ) → Prop}
    {u : Out → List (Matrix X X ℂ)} {c : Out → ℂ} (h : Resolves.{w} r Z u c)
    (f : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (hf : f 1 = 1)
    (hZ : ∀ Us, Us.length = r → Z Us → Z' (Us.map f)) :
    Resolves.{w} r Z' (fun o => (u o).map f) c := by
  intro E _ _ G hG h0
  have h1 := h E (fun Us => G (Us.map f)) (fun P Q hPQ => ?_) fun Us hUs hZs =>
    h0 _ (by rw [List.length_map, hUs]) (hZ Us hUs hZs)
  · simp only [List.map_replicate, hf] at h1
    exact h1
  · have h2 := hG (P.map f) (Q.map f) (by rw [List.length_map, List.length_map, hPQ])
    constructor
    · intro U U'
      simp only [List.map_append, List.map_cons, map_add]
      exact h2.map_add _ _
    · intro a U
      simp only [List.map_append, List.map_cons, map_smul]
      exact h2.map_smul _ _

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}

/-! ### Lists of locations -/

namespace LocData

variable {V Mm I : Type} [Fintype V] [DecidableEq V] (D : LocData A V Mm I) (F : I → Prop)
  (v : ∀ i, A.Ov (D.sh i))

theorem drop_take_append_drop {α : Type} {p a : ℕ} (h : p ≤ a) (L : List α) :
    (L.take a).drop p ++ L.drop a = L.drop p := by
  rw [List.drop_take, ← Nat.add_sub_cancel' h, ← List.drop_drop, Nat.add_sub_cancel_left]
  exact List.take_append_drop _ _

/-- **The runs with operators at several cuts from the position `p` on**, split at a position `a`
before the cuts. -/
theorem cutsOps_eq_mul_ops (L : List I) {p a : ℕ} (hpa : p ≤ a)
    {cs : List (ℕ × Matrix (V → Lb) (V → Lb) ℂ)} (hcs : ∀ c ∈ cs.head?, a ≤ c.1) (m : Mm) :
    D.cutsOps F v L p cs m = D.cutsOps F v L a cs (D.memL v ((L.take a).drop p) m) *
      D.ops F v ((L.take a).drop p) m := by
  cases cs with
  | nil => exact D.ops_of_append F v (drop_take_append_drop hpa L) m
  | cons c cs =>
    have hc : a ≤ c.1 := hcs c rfl
    have h1 : (L.take a).drop p ++ (L.take c.1).drop a = (L.take c.1).drop p := by
      have h := drop_take_append_drop hpa (L.take c.1)
      rwa [List.take_take, min_eq_left hc] at h
    rw [cutsOps_cons, cutsOps_cons, D.ops_of_append F v h1, D.memL_of_append v h1]
    exact (mul_assoc _ _ _).symm

/-- The cuts of the rest of a list. -/
theorem cutsOps_shift (L : List I) (a : ℕ) (cs : List (ℕ × Matrix (V → Lb) (V → Lb) ℂ)) :
    ∀ (p : ℕ) (m : Mm), D.cutsOps F v L (a + p) (cs.map fun c => (a + c.1, c.2)) m =
      D.cutsOps F v (L.drop a) p cs m := by
  have hd : ∀ p, L.drop (a + p) = (L.drop a).drop p := fun p => List.drop_drop.symm
  have ht : ∀ c p, (L.take (a + c)).drop (a + p) = ((L.drop a).take c).drop p := fun c p => by
    rw [List.drop_take, List.drop_take, Nat.add_sub_add_left, hd]
  induction cs with
  | nil =>
    intro p m
    exact congrArg (fun l => D.ops F v l m) (hd p)
  | cons c cs ih =>
    intro p m
    rw [List.map_cons, cutsOps_cons, cutsOps_cons, ht, hd, ih]

end LocData

/-! ### Registers with one system -/

section Injective

variable [Inhabited Lb] {lam : Type} [Fintype lam] [DecidableEq lam] {V Out : Type} [Fintype V]
  [DecidableEq V]

theorem block_mem_mul {L L' U : Type} [Fintype L] [Fintype L'] [Finite U] [DecidableEq L]
    [DecidableEq L'] (φ : L' ≃ L × U) {S T : Submodule ℂ (Matrix L' L' ℂ)}
    {S' T' : Submodule ℂ (Matrix L L ℂ)} (hS : ∀ N ∈ S, ∀ z z', block φ N z z' ∈ S')
    (hT : ∀ N ∈ T, ∀ z z', block φ N z z' ∈ T') :
    ∀ N ∈ S * T, ∀ z z', block φ N z z' ∈ S' * T' := by
  have := Fintype.ofFinite U
  intro N hN z z'
  induction hN using Submodule.mul_induction_on' with
  | mem_mul_mem N₁ h₁ N₂ h₂ =>
    rw [block_mul]
    exact Submodule.sum_mem _ fun z'' _ => Submodule.mul_mem_mul (hS _ h₁ _ _) (hT _ h₂ _ _)
  | add N _ N' _ h h' => exact Submodule.add_mem _ h h'

omit [Fintype Lb] [DecidableEq Lb] [Fintype lam] [Fintype V] in
/-- The configuration of the register of the system `b`, if this is its only system. -/
theorem splitAt_symm_apply_self {B : Type} [Fintype B] (e : B ↪ V × lam)
    (he : Function.Injective fun b => (e b).1) (σ : B → Lb) (z : Free e → Lb) (b : B) :
    (splitAt e Lb).symm (σ, z) (e b).1 =
      Function.update ((splitAt e Lb).symm (fun _ => default, z) (e b).1) (e b).2 (σ b) := by
  funext j
  by_cases hj : j = (e b).2
  · subst hj
    rw [Function.update_self]
    exact congrFun (congrArg Prod.fst ((splitAt e Lb).apply_symm_apply (σ, z))) b
  · rw [Function.update_of_ne hj]
    let p : Free e := ⟨((e b).1, j), fun b' hb' => hj (by
      have h1 : (e b').1 = (e b).1 := by rw [hb']
      obtain rfl : b' = b := he h1
      exact (congrArg Prod.snd hb').symm)⟩
    exact (congrFun (congrArg Prod.snd ((splitAt e Lb).apply_symm_apply (σ, z))) p).trans
      (congrFun (congrArg Prod.snd ((splitAt e Lb).apply_symm_apply (fun _ => default, z))) p).symm

namespace KSpec

variable (s : KSpec A Out) (e : s.B ↪ V × lam) (he : Function.Injective fun b => (e b).1)

include he in
omit [Fintype V] in
/-- The first location on the register of a system. -/
theorem nxt_place [Finite V] (l : List (Fin (s.n + 2))) (b : s.B) :
    (s.circ.prog.place e).data.nxt l (e b).1 = s.circ.prog.data.nxt l b := by
  classical
  have := Fintype.ofFinite V
  refine congrArg (List.find? · l) (funext fun i => decide_eq_decide.2 ?_)
  refine ⟨fun h => ?_, fun h => (s.mem_blk_place_iff e).2 ⟨b, h, rfl⟩⟩
  obtain ⟨b', h1, h2⟩ := (s.mem_blk_place_iff e).1 h
  exact he h2 ▸ h1

include he in
/-- **The blocks of the operators before the faulty locations** on registers with one system. -/
theorem block_mem_jn {F : Fin (s.n + 2) → Prop} (l : List (Fin (s.n + 2))) :
    ∀ N ∈ ((s.circ.prog.place e).data.jn F l :
      Submodule ℂ (Matrix (V → lam → Lb) (V → lam → Lb) ℂ)), ∀ z z',
        block (splitAt e Lb) N z z' ∈ s.circ.prog.data.jn F l := by
  classical
  intro N hN z z'
  induction hN using Submodule.span_induction with
  | mem N hN =>
    obtain ⟨f, hf, rfl⟩ := hN
    let r : (Free e → Lb) → s.B → lam → Lb := fun z b =>
      (splitAt e Lb).symm (fun _ => default, z) (e b).1
    let g : s.B → Matrix Lb Lb ℂ := fun b a a' => f (e b).1
      (Function.update (r z b) (e b).2 a) (Function.update (r z' b) (e b).2 a')
    have hr : ∀ (σ : s.B → Lb) z b, (splitAt e Lb).symm (σ, z) (e b).1 =
        Function.update (r z b) (e b).2 (σ b) := fun σ z b => splitAt_symm_apply_self e he σ z b
    -- the registers without a system
    let R : Finset V := univ.map ⟨fun b => (e b).1, he⟩
    let c : ℂ := ∏ v ∈ univ \ R, f v ((splitAt e Lb).symm (fun _ => default, z) v)
      ((splitAt e Lb).symm (fun _ => default, z') v)
    have hentry : ∀ σ τ : s.B → Lb, block (splitAt e Lb) (piKron f) z z' σ τ =
        c * piKron g σ τ := fun σ τ => by
      change piKron f _ _ = _
      rw [piKron_apply, piKron_apply, ← prod_sdiff (subset_univ R), prod_map]
      refine congrArg₂ (· * ·) (prod_congr rfl fun v hv => ?_) (prod_congr rfl fun b _ => ?_)
      · have h1 : ∀ (σ : s.B → Lb) z, (splitAt e Lb).symm (σ, z) v =
            (splitAt e Lb).symm (fun _ => default, z) v := fun σ z =>
          splitAt_symm_congr e (fun b hb => absurd (mem_map.2 ⟨b, mem_univ b, hb⟩)
            (mem_sdiff.1 hv).2) fun _ _ => rfl
        exact congrArg₂ (f v) (h1 σ z) (h1 τ z')
      · exact congrArg₂ (f (e b).1) (hr σ z b) (hr τ z' b)
    by_cases H : ∀ b, f (e b).1 = 1 → g b = 1
    · have h1 : block (splitAt e Lb) (piKron f) z z' = c • piKron g := by
        ext σ τ
        exact hentry σ τ
      rw [h1]
      refine Submodule.smul_mem _ c (Submodule.subset_span ⟨g, fun b hb => ?_, rfl⟩)
      obtain ⟨i, h2, h3⟩ := hf (e b).1 fun h => hb (H b h)
      exact ⟨i, (s.nxt_place e he l b).symm.trans h2, h3⟩
    · push Not at H
      obtain ⟨b, h1, h2⟩ := H
      have h3 : g b = 0 := by
        ext a a'
        change f (e b).1 _ _ = 0
        rw [h1, Matrix.one_apply_ne]
        intro h3
        refine h2 ?_
        ext a₁ a₂
        change f (e b).1 _ _ = _
        have h4 : ∀ a₂, Function.update (r z' b) (e b).2 a₂ =
            Function.update (r z b) (e b).2 a₂ := fun a₂ => by
          have h5 := congrArg (Function.update · (e b).2 a₂) h3
          simp only [Function.update_idem] at h5
          exact h5.symm
        rw [h1, h4, Matrix.one_apply, Matrix.one_apply]
        exact if_congr (Function.update_injective _ _).eq_iff rfl rfl
      have h4 : block (splitAt e Lb) (piKron f) z z' = 0 := by
        ext σ τ
        rw [hentry, piKron_apply, prod_eq_zero (mem_univ b) (by rw [h3]; rfl), mul_zero]
        rfl
      rw [h4]
      exact Submodule.zero_mem _
  | zero => exact Submodule.zero_mem _
  | add N N' _ _ h h' => exact Submodule.add_mem _ h h'
  | smul a N _ h => exact Submodule.smul_mem _ a h

include he in
/-- **The blocks of the operators of the runs with operators at several cuts** through a circuit on
registers with one system in every register are runs through the given circuit. -/
theorem block_mem_cutsOps {F : Fin (s.n + 2) → Prop} (v : ∀ i, A.Ov (s.circ.prog.sh i))
    (L : List (Fin (s.n + 2))) (cs : List (ℕ × Matrix (s.B → Lb) (s.B → Lb) ℂ)) :
    ∀ (p : ℕ) (m : s.M), ∀ N ∈ (s.circ.prog.place e).data.cutsOps F v L p
      (cs.map fun c => (c.1, idleOp (splitAt e Lb) c.2)) m, ∀ z z',
        block (splitAt e Lb) N z z' ∈ s.circ.prog.data.cutsOps F v L p cs m := by
  classical
  induction cs with
  | nil => exact fun p m => s.block_mem_ops_of_injective e he v _ m
  | cons c cs ih =>
    intro p m
    refine block_mem_mul _ (block_mem_mul _ (ih c.1 _) (block_mem_mul _ (fun K hK z z' => ?_)
      (s.block_mem_jn e he _))) (s.block_mem_ops_of_injective e he v _ m)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hK
    have h3 : block (splitAt e Lb) (a • idleOp (splitAt e Lb) c.2) z z' =
        a • block (splitAt e Lb) (idleOp (splitAt e Lb) c.2) z z' := rfl
    rw [h3, block_idleOp]
    split_ifs
    · exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self c.2)
    · rw [smul_zero]
      exact Submodule.zero_mem _

end KSpec

end Injective

namespace KSpec

variable {Out : Type}

/-! ### Fixed locations before the circuit -/

section After

variable {s : KSpec A Out} {a : ℕ} {q : Fin a → Σ σ : A.Sh, (Fin (A.ar σ) ↪ s.B) × A.P σ}

/-- **The runs of the circuit after fixed locations** that prepare a multiple of `ψ₀` from every
state, with operators at several cuts of the circuit. -/
theorem act_cutsOps_after_le {N k : ℕ} (hNk : N ≤ k) (hka : k ≤ a) {ψ₀ : (s.B → Lb) → ℂ}
    (hprep : ∀ v m, act ((s.after q).circ.prog.data.ops (fun _ => False) v
      (((List.finRange (a + s.n + 2)).take k).drop N) m) ⊤ ≤ Submodule.span ℂ {ψ₀})
    (hid : ∀ j : Fin a, k ≤ j.val → ∀ w, (locSp (q j).1 False (q j).2.2 w).map
      (liftA (q j).2.1).toLinearMap ≤ (1 : Submodule ℂ (Matrix (s.B → Lb) (s.B → Lb) ℂ)))
    {F : Fin (a + s.n + 2) → Prop} (hF : ∀ i, N ≤ i.val → i.val < a → ¬ F i)
    {G : Fin (s.n + 2) → Prop} (hG : ∀ i, F ((locE a s.n).symm (.inr i)) → G i)
    (w : ∀ x, A.Ov ((s.circ.prog.data.before q).sh x))
    (cs : List (ℕ × Matrix (s.B → Lb) (s.B → Lb) ℂ)) :
    act ((s.after q).circ.prog.data.cutsOps F (fun i => w (locE a s.n i))
      (List.finRange (a + s.n + 2)) 0 (cs.map fun c => (a + c.1, c.2)) s.circ.m0) ⊤ ≤
      act (s.circ.prog.data.cutsOps G (fun i => w (.inr i)) (List.finRange (s.n + 2)) 0 cs
        s.circ.m0) (Submodule.span ℂ {ψ₀}) := by
  set P := (s.after q).circ.prog with hP
  set L := List.finRange (a + s.n + 2) with hL
  set v₀ : ∀ i, A.Ov (P.sh i) := fun i => w (locE a s.n i) with hv₀
  let D' := s.circ.prog.data.before q
  have hmid : ∀ {k' N' : ℕ} {i : Fin (a + s.n + 2)}, i ∈ (L.take k').drop N' →
      N' ≤ i.val ∧ i.val < k' := mem_drop_take_finRange.1
  -- the fixed locations
  have h1 : ∀ m, act (P.data.ops F v₀ ((L.take a).drop 0) m) ⊤ ≤ Submodule.span ℂ {ψ₀} := by
    intro m
    have h2 : (L.take N ++ (L.take k).drop N) ++ (L.take a).drop k = (L.take a).drop 0 := by
      have h3 : L.take N ++ (L.take k).drop N = L.take k := by
        have h := List.take_append_drop N (L.take k)
        rwa [List.take_take, min_eq_left hNk] at h
      have h4 : L.take k ++ (L.take a).drop k = L.take a := by
        have h := List.take_append_drop k (L.take a)
        rwa [List.take_take, min_eq_left hka] at h
      rw [h3, h4, List.drop_zero]
    refine (act_mono (P.data.ops_of_append F v₀ h2 m).le le_rfl).trans
      (act_mul_le (W := Submodule.span ℂ {ψ₀}) ?_ ?_)
    · refine (act_mono (P.data.ops_append F v₀ _ _ m).le le_rfl).trans
        (act_mul_le (W := ⊤) le_top ?_)
      refine (act_mono (LocData.ops_congr_fault _ _ _ _ fun i hi => ?_).le le_rfl).trans
        (hprep v₀ _)
      exact iff_of_false (hF i (hmid hi).1 ((hmid hi).2.trans_le hka)) not_false
    · refine (act_mono (LocData.ops_le_one _ _ _ _ _ fun i hi m => ?_) le_rfl).trans_eq
        (act_one _)
      have key : ∀ (x : Fin a ⊕ Fin (s.n + 2)) (j : Fin a), x = .inl j → k ≤ j.val → ∀ w,
          (locSp (D'.sh x) False (D'.sel x m) w).map (liftA (D'.pos x)).toLinearMap ≤
            (1 : Submodule ℂ (Matrix (s.B → Lb) (s.B → Lb) ℂ)) := by
        rintro _ j rfl hj w
        exact hid j hj w
      refine (Submodule.map_mono (locSp_mono (hF i (hNk.trans (hmid hi).1) (hmid hi).2) _ _)).trans
        (key _ _ (exists_locE_eq_inl (hmid hi).2) (hmid hi).1 _)
  -- the circuit
  have h2 : P.data.cutsOps F v₀ L a (cs.map fun c => (a + c.1, c.2)) s.circ.m0 ≤
      s.circ.prog.data.cutsOps G (fun i => w (.inr i)) (List.finRange (s.n + 2)) 0 cs
        s.circ.m0 := by
    refine (P.data.cutsOps_shift F v₀ L a cs 0 s.circ.m0).trans_le ?_
    refine (D'.cutsOps_comap (locE a s.n) (F := fun x => F ((locE a s.n).symm x))
      (fun i => by rw [Equiv.symm_apply_apply]) w _ _ _ _).trans_le ?_
    refine (congrArg (fun l => D'.cutsOps (fun x => F ((locE a s.n).symm x)) w l 0 cs s.circ.m0)
      (map_locE_drop a s.n)).trans_le ?_
    refine (D'.cutsOps_comap .inr (F' := fun i => F ((locE a s.n).symm (.inr i)))
      (fun _ => Iff.rfl) w _ _ _ _).symm.trans_le ?_
    exact s.circ.prog.data.cutsOps_mono hG _ _ _ _ _
  have h3 : P.data.memL v₀ ((L.take a).drop 0) s.circ.m0 = s.circ.m0 := memL_after v₀ _
  refine (act_mono (P.data.cutsOps_eq_mul_ops F v₀ L (Nat.zero_le a) (fun c hc => ?_)
    s.circ.m0).le le_rfl).trans (act_mul_le (h1 _) (act_mono ?_ le_rfl))
  · rw [List.head?_map, Option.mem_def, Option.map_eq_some_iff] at hc
    obtain ⟨c₀, -, rfl⟩ := hc
    exact Nat.le_add_right _ _
  · exact (congrArg (P.data.cutsOps F v₀ L a (cs.map fun c => (a + c.1, c.2))) h3).trans_le h2

end After

variable [Inhabited Lb] [Fintype Out]

/-- **The program gives the outcomes `o` with the amplitudes `c o`** on the fault paths `𝒢`, with
operators before the locations `ks`: the runs from `|0…0⟩` with the operators `u o` give the outcome
`o`, and the runs without operators are the superposition of these runs with the coefficients
`c o`. -/
structure PerformsCuts (s : KSpec A Out) (ks : List ℕ)
    (u : Out → List (Matrix (s.B → Lb) (s.B → Lb) ℂ)) (c : Out → ℂ)
    (𝒢 : Set (Finset (Fin (s.n + 2)))) : Prop where
  length : ∀ o, (u o).length = ks.length
  isometry : ∀ o, ∀ U ∈ u o, Uᴴ * U = 1
  resolves : ∀ Φ ∈ 𝒢, Resolves.{w} ks.length (fun Us => ∀ v, ∀ N ∈ s.circ.prog.data.cutsOps
    (· ∈ Φ) v (List.finRange (s.n + 2)) 0 (ks.zip Us) s.circ.m0, N *ᵥ Pi.single default 1 = 0) u c
  outcome : ∀ Φ ∈ 𝒢, ∀ o v, ∀ N ∈ s.circ.prog.data.cutsOps (· ∈ Φ) v (List.finRange (s.n + 2)) 0
    (ks.zip (u o)) s.circ.m0, ∀ τ, (N *ᵥ Pi.single default 1) τ ≠ 0 →
      s.circ.read (s.circ.prog.data.memL v (List.finRange (s.n + 2)) s.circ.m0)
        (fun b => A.rdL (τ b)) = o

end KSpec

end Kit

namespace StabKit

open HilbertStrip CMCircuit Kit KitMeas SteaneKit MemTower FProg MagicRealize QHam QCoh
  CoherentTower NonMarkovianModel Compile DistillTower CDist

variable {Out : Type}

section Init

variable {s : KSpec (alph True fun _ => ()) Out} {k L : ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {e : s.B ↪ V × Lam k L} {𝒢 : Set (Finset (Fin (s.n + 2)))}

/-- The operator on the qubits of the registers. -/
noncomputable def regOp (e : s.B ↪ V × Lam k L) : Matrix (s.B → F2) (s.B → F2) ℂ →ₗ[ℂ]
    Matrix (V → Lam k L → F2) (V → Lam k L → F2) ℂ where
  toFun := idleOp (splitAt e F2)
  map_add' N N' := by
    ext x y
    simp only [idleOp, submatrix_apply, kroneckerMap_apply, Matrix.add_apply, add_mul]
  map_smul' a N := by
    ext x y
    simp only [idleOp, submatrix_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
      mul_assoc, RingHom.id_apply]

/-- The position of the location `k` of the program in the circuit with the preparation of the
qubits and with the wait locations. -/
noncomputable def initCut (e : s.B ↪ V × Lam k L) (j : ℕ) : ℕ :=
  (towPlace (initSpec (fun _ => ()) s) L e).wcut (3 * Fintype.card s.B + j)

/-- The part of a fault path in the program. -/
noncomputable def progPart (Φ : Finset (Fin ((waitPlace (initSpec (fun _ => ()) s) e).n + 2))) :
    Finset (Fin (s.n + 2)) :=
  KSpec.tail (KSpec.pull (towPlace (initSpec (fun _ => ()) s) L e).word Φ)

/-- **The fault runs of the program with the preparation of its qubits and with wait locations** on
a good fault path, with operators at several cuts of the program: at every basis state of the free
places they are vectors obtained from `|0…0⟩` by fault runs of the program with these operators. -/
theorem slice_mem_of_waitGood (he : Function.Injective fun b => (e b).1)
    {Φ : Finset (Fin ((waitPlace (initSpec (fun _ => ()) s) e).n + 2))}
    (hΦ : Φ ∈ waitGood (s := initSpec (fun _ => ()) s) (e := e) (initGood s 𝒢))
    (o : (waitPlace (initSpec (fun _ => ()) s) e).circ.Rec) :
    ∃ v : ∀ i, (alph True fun _ => ()).Ov (s.circ.prog.sh i),
      (∀ y : V → Lam k L → F2, (waitPlace (initSpec (fun _ => ()) s) e).circ.readR (o, y) =
        s.circ.read (s.circ.prog.data.memL v (List.finRange (s.n + 2)) s.circ.m0)
          fun b => (alph True fun _ => ()).rdL (y (e b).1 (e b).2)) ∧
      ∀ (ks : List ℕ) (Us : List (Matrix (s.B → F2) (s.B → F2) ℂ)),
        ∀ ξ ∈ (waitPlace (initSpec (fun _ => ()) s) e).circ.cutsSpan
          ((ks.map (initCut e)).zip (Us.map (regOp e))) Φ, ∀ z,
            slice (splitAt e F2) z (fun y => ξ (o, y)) ∈
              act (s.circ.prog.data.cutsOps (· ∈ progPart Φ) v (List.finRange (s.n + 2)) 0
                (ks.zip Us) s.circ.m0) (Submodule.span ℂ {Pi.single 0 1}) := by
  classical
  have hN : 0 < Fintype.card s.B := Fintype.card_pos
  obtain ⟨o₁, h1, h2⟩ := KSpec.exists_slice_cuts_mix (s := towPlace (initSpec (fun _ => ()) s) L e)
    (KSpec.word_symm_strictMono _) (fun _ => locSp_regWait_le_one _ _)
    (KSpec.exists_word_symm_lt (map_regWait _)) hΦ.1 o
  let Φ₁ := KSpec.pull (towPlace (initSpec (fun _ => ()) s) L e).word Φ
  have hΦ₁ : Φ₁ ∈ initGood s 𝒢 := hΦ.2
  let q := initQ (u := True) (fun _ : F2 => ()) s.B
  let D' := s.circ.prog.data.before q
  let v₀ : ∀ i, (alph True fun _ : F2 => ()).Ov ((initSpec (fun _ => ()) s).circ.prog.sh i) :=
    ((initSpec (fun _ => ()) s).place e).circ.visR o₁
  let w : ∀ x, (alph True fun _ : F2 => ()).Ov (D'.sh x) :=
    Equiv.piCongrLeft (fun x => (alph True fun _ : F2 => ()).Ov (D'.sh x))
      (KSpec.locE (3 * Fintype.card s.B) s.n) v₀
  have hv₀ : v₀ = fun i => w (KSpec.locE (3 * Fintype.card s.B) s.n i) := funext fun i =>
    (Equiv.piCongrLeft_apply_apply (fun x => (alph True fun _ : F2 => ()).Ov (D'.sh x))
      (KSpec.locE (3 * Fintype.card s.B) s.n) v₀ i).symm
  refine ⟨fun i => w (.inr i), fun y => ?_, fun ks Us ξ hξ z => ?_⟩
  · refine (h1 y).trans ?_
    have h3 : (initSpec (fun _ => ()) s).circ.prog.data.memL v₀
        (List.finRange (3 * Fintype.card s.B + s.n + 2)) s.circ.m0 =
          s.circ.prog.data.memL (fun i => w (.inr i)) (List.finRange (s.n + 2)) s.circ.m0 := by
      refine ((initSpec (fun _ => ()) s).circ.prog.data.memL_of_append v₀
        (List.take_append_drop (3 * Fintype.card s.B) _) _).trans ?_
      refine (congrArg _ (KSpec.memL_after v₀ _)).trans ?_
      rw [hv₀]
      refine (D'.memL_comap (KSpec.locE (3 * Fintype.card s.B) s.n) w _ _).trans ?_
      exact (congrArg (D'.memL w · s.circ.m0) (KSpec.map_locE_drop _ s.n)).trans
        (D'.memL_comap .inr w _ _).symm
    exact congrArg (fun m => s.circ.read m fun b => (alph True fun _ : F2 => ()).rdL
      (y (e b).1 (e b).2)) h3
  · let cs : List (ℕ × Matrix (s.B → F2) (s.B → F2) ℂ) :=
      (ks.zip Us).map fun c => (3 * Fintype.card s.B + c.1, c.2)
    have h9 : ∀ (ks : List ℕ) (Us : List (Matrix (s.B → F2) (s.B → F2) ℂ)),
        List.Forall₂ (fun c' c =>
          KSpec.SamePos (towPlace (initSpec (fun _ => ()) s) L e).word c'.1 c.1 ∧ c'.2 = c.2)
            ((ks.map (initCut e)).zip (Us.map (regOp e)))
            (((ks.zip Us).map fun c => (3 * Fintype.card s.B + c.1, c.2)).map fun c =>
              (c.1, idleOp (splitAt e F2) c.2)) := fun ks => by
      induction ks with
      | nil => exact fun _ => .nil
      | cons k ks ih =>
        rintro (_ | ⟨U, Us⟩)
        · exact .nil
        · exact .cons ⟨fun i => KSpec.word_symm_lt_wcut _ _ i, rfl⟩ (ih Us)
    have h3 := h2 (h9 ks Us) ξ hξ o₁
    simp only [ite_true] at h3
    have h4 : ∀ i : Fin (3 * Fintype.card s.B + s.n + 2), Fintype.card s.B ≤ i.val →
        i.val < 3 * Fintype.card s.B →
          i ∉ Φ₁ ∪ ((initSpec (fun _ => ()) s).place e).circ.startSet := fun i h5 h6 h => by
      rcases mem_union.1 h with h | h
      · exact disjoint_left.1 hΦ₁.1 h (mem_filter.2 ⟨mem_univ i, h5, h6⟩)
      · obtain ⟨v, hv⟩ := (mem_filter.1 h).2
        have h7 := (nxt_initSpec (s := s) (rdL := fun _ => ()) (c := 0) (by omega) (by omega)
          (i := i) (v := v) (by rwa [Nat.zero_mul])).1
        omega
    have h5 := (act_sliceSub_le (splitAt e F2)
      (KSpec.block_mem_cutsOps (initSpec (fun _ => ()) s) e he
        (F := (· ∈ Φ₁ ∪ ((initSpec (fun _ => ()) s).place e).circ.startSet)) v₀ _ cs 0 _) ⊤)
      ((act_mono le_rfl fun y _ => (mem_sliceSub _).2 fun _ => Submodule.mem_top) h3)
    have h6 := (mem_sliceSub _).1 h5 z
    rw [hv₀] at h6
    refine KSpec.act_cutsOps_after_le (s := s) (q := q) (N := Fintype.card s.B)
      (Nat.le_mul_of_pos_left _ two_pos) (Nat.mul_le_mul_right _ (by omega))
      (act_ops_initSpec_le s) locSp_initQ_le_one h4 (fun i hi => ?_) w (ks.zip Us) h6
    refine KSpec.mem_tail.2 ((mem_union.1 hi).resolve_right fun h => ?_)
    obtain ⟨v, hv⟩ := (mem_filter.1 h).2
    have h7 := (nxt_initSpec (s := s) (rdL := fun _ => ()) (c := 0) (by omega) (by omega)
      (v := v) (by rwa [Nat.zero_mul])).1
    rw [KSpec.val_locE_symm_inr] at h7
    omega

/-- **The first locations on the registers** from the beginning and from the location `j` of the
program on are Pauli locations, if `j` is one: every other register in use waits in this time
step. -/
theorem firstIn_initCut (e : s.B ↪ V × Lam k L) {j : Fin (s.n + 2)}
    (hj : s.circ.prog.sh j = SSh.pauli) :
    (waitPlace (initSpec (fun _ => ()) s) e).circ.FirstIn (towPauli k True (L + 1))
      (initCut e j.val) := by
  classical
  have hN : 0 < Fintype.card s.B := Fintype.card_pos
  refine KSpec.firstIn_withWaits (s := towPlace (initSpec (fun _ => ()) s) L e) (map_regWait _)
    (Q := towPauli k True (L + 1)) (fun _ => rfl)
    (k := (KSpec.locE (3 * Fintype.card s.B) s.n).symm (.inr j)) ?_ fun i v hv => ?_
  · exact (sh_initSpec_inr s j).trans hj
  · obtain ⟨i', h1, -⟩ := ((initSpec (fun _ => ()) s).place e).circ.exists_nxt_le
      (Nat.zero_le i.val) hv
    have h2 := (nxt_initSpec (s := s) (rdL := fun _ => ()) (c := 0) (by omega) (by omega)
      (v := v) (by rwa [Nat.zero_mul])).1
    refine ⟨i', Fin.lt_def.2 ?_, (nxt_eq_some_iff.1 h1).2.1⟩
    rw [KSpec.val_locE_symm_inr]
    omega

/-- **The program on registers in time steps**, with cuts between them. -/
theorem inStepsCuts_waitPlace (e : s.B ↪ V × Lam k L) {ks : List ℕ}
    (hks : ks.Pairwise (· ≤ ·)) :
    (waitPlace (initSpec (fun _ => ()) s) e).InStepsCuts (ks.map (initCut e))
      ((initSpec (fun _ => ()) s).n + 2) := by
  have h := KSpec.inStepsCuts_withWaits (s := towPlace (initSpec (fun _ => ()) s) L e)
    (w := regWait (e (Classical.arbitrary s.B)).2) (map_regWait _)
    (ks := ks.map fun j => 3 * Fintype.card s.B + j)
    (List.pairwise_map.2 (hks.imp fun h => Nat.add_le_add_left h _))
  rw [List.map_map] at h
  exact h

end Init

/-! ### The simulation -/

/-- **The outcome distribution of a simulation of a program with measurements between its gates**
(Gottesman, Theorem 15.5, eqs. (15.97)-(15.104)): `s` gives its outcomes with the amplitudes `c`,
with operators before the locations `ks`, and `s'` simulates it, on registers with one qubit each,
for the rate `ω` at the preparations of the raw magic states and `q` at the other locations. -/
theorem cutsClose_of_performs [Fintype Out] [DecidableEq Out] {Lb' : Type} [Fintype Lb']
    [DecidableEq Lb'] {A' : Alphabet Lb'} {s : KSpec (alph True fun _ => ()) Out} {ks : List ℕ}
    {u : Out → List (Matrix (s.B → F2) (s.B → F2) ℂ)} {c : Out → ℂ}
    (hc : ∑ o, ‖c o‖ ^ 2 = 1) {𝒢 : Set (Finset (Fin (s.n + 2)))}
    (hs : s.PerformsCuts.{w} ks u c 𝒢) {s' : KSpec A' Out} {ks' : List ℕ} {k L : ℕ} {V : Type}
    [Fintype V] [DecidableEq V] {e : s.B ↪ V × Lam k L}
    (he : Function.Injective fun b => (e b).1) {p q ω y x ε : ℝ}
    (h : s'.CutsSim.{w} ks' (fun _ => p) (waitPlace (initSpec (fun _ => ()) s) e)
      (ks.map (initCut e)) fun j => if towInj k True (L + 1)
        ((waitPlace (initSpec (fun _ => ()) s) e).circ.prog.sh j) = true then ω else q)
    (hq : 0 ≤ q) (hω : 0 ≤ ω) (hy : 1 ≤ y)
    (hA : AmpLE.{w} 𝒢 (fun j => if isInj (s.circ.prog.sh j) = true then ω else q)
      ((1 + q) ^ (s.n + 2) * y - 1))
    (hxe : (1 + q) ^ ((3 * Fintype.card s.B + (s.n + 2)) * Fintype.card s.B +
      (2 * Fintype.card s.B + (s.n + 2))) * y - 1 = x) (hx : x * (2 + 3 * x) ≤ ε) :
    s'.circ.CutsClose.{w} ks' p (fun o => ‖c o‖ ^ 2) ε := by
  have h1 : ∀ N : ℕ, 1 ≤ (1 + q) ^ N * y := fun N =>
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hy
  have hA1 := ampLE_initSpec.{w} hq hω (sub_nonneg.2 (h1 _)) hA
  rw [add_sub_cancel, ← mul_assoc (_ ^ _) (_ ^ _), ← pow_add] at hA1
  have hA2 := ampLE_waitPlace.{w} (s := initSpec (fun _ => ()) s) (e := e) hω hq
    (sub_nonneg.2 (h1 _)) hA1
  have h2 : ((initSpec (fun _ : F2 => ()) s).n + 2) * Fintype.card (initSpec (fun _ => ()) s).B =
    (3 * Fintype.card s.B + (s.n + 2)) * Fintype.card s.B := rfl
  rw [add_sub_cancel, ← mul_assoc (_ ^ _) (_ ^ _), ← pow_add, h2, hxe] at hA2
  have h4 := h.cutsClose hA2 (u := fun o => (u o).map (regOp e))
    (fun o => (List.length_map _).trans ((hs.length o).trans (List.length_map _).symm))
    (fun o U hU => by
      obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.1 hU
      exact idleOp_isometry (splitAt e F2) (hs.isometry o U₀ hU₀)) hc
    (fun Φ hΦ => ?_) (fun o Φ hΦ ξ hξ p hp => ?_)
  · exact h4.of_statDist_le fun P hP => hP.trans hx
  · refine Eq.mpr (congrArg (fun n => Resolves n _ _ _) (List.length_map _)) ?_
    refine (hs.resolves (progPart Φ) hΦ.2.2).map (regOp e) (idleOp_one (splitAt e F2))
      fun Us _ hUs ξ hξ => funext fun ⟨o, y⟩ => ?_
    obtain ⟨v, -, h5⟩ := slice_mem_of_waitGood he hΦ o
    have h6 : act (s.circ.prog.data.cutsOps (· ∈ progPart Φ) v (List.finRange (s.n + 2)) 0
        (ks.zip Us) s.circ.m0) (Submodule.span ℂ {Pi.single 0 1}) ≤ ⊥ :=
          act_le.2 fun N hN x hx => by
      obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [mulVec_smul, ket0_eq_single, hUs v N hN, smul_zero]
      exact Submodule.zero_mem _
    exact (slice_split (splitAt e F2) (fun y => ξ (o, y)) y).symm.trans
      (congrFun ((Submodule.mem_bot ℂ).1 (h6 (h5 ks Us ξ hξ (splitAt e F2 y).2)))
        (splitAt e F2 y).1)
  · obtain ⟨o', y⟩ := p
    obtain ⟨v, hv, h5⟩ := slice_mem_of_waitGood he hΦ o'
    have h6 : act (s.circ.prog.data.cutsOps (· ∈ progPart Φ) v (List.finRange (s.n + 2)) 0
        (ks.zip (u o)) s.circ.m0) (Submodule.span ℂ {Pi.single 0 1}) ≤ (LinearMap.proj (R := ℂ)
          (φ := fun _ => ℂ) fun b => y (e b).1 (e b).2).ker := by
      refine act_le.2 fun N hN x hx => ?_
      obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [LinearMap.mem_ker, mulVec_smul, map_smul, LinearMap.proj_apply]
      refine smul_eq_zero_of_right _ (by_contra fun h7 => hp ((hv y).trans ?_))
      exact hs.outcome _ hΦ.2.2 o v N hN _ (by rwa [← ket0_eq_single])
    exact (slice_split (splitAt e F2) (fun y => ξ (o', y)) y).symm.trans
      (h6 (h5 ks (u o) ξ hξ (splitAt e F2 y).2))

end StabKit

end HilbertMB

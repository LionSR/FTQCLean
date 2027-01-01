/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Compiled.AmplitudeClasses
import FTQCLean.FT.Generic.Scheduling.Prefix
import FTQCLean.FT.Generic.CoherentNoise.CutDecoder

/-!
# A circuit with wait locations between its own

Gottesman, Definition 10.1 with Section 15.8.3. Wait locations are inserted between the locations of
a circuit `s` over an alphabet of gates (`Kit.KSpec.mix`), each after a location of `s` on the same
system. On the fault paths without faults at the wait locations the fault runs of the new circuit,
from an arbitrary initial state and with an operator before one of the locations of `s`, are fault
runs of `s`. So the outcomes on these fault paths are those of `s`, and the total amplitude of the
other fault paths grows by a factor for every wait location.

## Main statements

* `Kit.KSpec.eq_zero_of_mix`, `Kit.KSpec.eq_zero_of_mix_of_readR_ne`: the fault runs of the circuit
  with wait locations vanish, or give the outcome `o`, if those of the circuit do.
* `Kit.KSpec.FirstIn.mix`: the first locations on the systems.
* `Kit.KSpec.ampLE_mix`: the total amplitude of the bad fault paths.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 15.8.3, eqs. (15.59), (15.60).
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

open HilbertStrip CMCircuit Compile

universe w

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}

/-! ### Lists of locations -/

namespace LocData

variable {V Mm I J : Type} (D : LocData A V Mm I)
  (q : J → Σ σ : A.Sh, (Fin (A.ar σ) ↪ V) × A.P σ) (v : ∀ x, A.Ov ((D.before q).sh x))

theorem memL_before : ∀ (l : List (J ⊕ I)) (m : Mm),
    (D.before q).memL v l m = D.memL (fun i => v (.inr i)) (l.filterMap Sum.getRight?) m
  | [], _ => rfl
  | .inl _ :: l, m => memL_before l m
  | .inr i :: l, m => memL_before l (D.upd i m (v (.inr i)))

variable [Fintype V] [DecidableEq V] {F : J ⊕ I → Prop} {G : I → Prop}

/-- **The runs through a list in which the fixed locations are multiples of the identity** are runs
through the other locations. -/
theorem ops_before_le (hq : ∀ j w, (locSp (q j).1 False (q j).2.2 w).map
      (liftA (q j).2.1).toLinearMap ≤ (1 : Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ)))
    (hF : ∀ j, ¬ F (.inl j)) (hG : ∀ i, F (.inr i) → G i) : ∀ (l : List (J ⊕ I)) (m : Mm),
      (D.before q).ops F v l m ≤
        D.ops G (fun i => v (.inr i)) (l.filterMap Sum.getRight?) m
  | [], _ => le_rfl
  | .inl j :: l, m => by
    refine (mul_le_mul' (ops_before_le hq hF hG l m) ?_).trans_eq (mul_one _)
    refine (Submodule.map_mono (locSp_mono (fun h => hF j h) _ _)).trans (hq j (v (.inl j)))
  | .inr i :: l, m =>
    mul_le_mul' (ops_before_le hq hF hG l _) (Submodule.map_mono (locSp_mono (hG i) _ _))

omit [Fintype V] in
/-- A fault at the first location of the list on a system is one at the first location of the
circuit. -/
theorem Hits.of_before (hF : ∀ j, ¬ F (.inl j)) (hG : ∀ i, F (.inr i) → G i) {b : V} :
    ∀ {l : List (J ⊕ I)}, (D.before q).Hits F l b → D.Hits G (l.filterMap Sum.getRight?) b
  | [], ⟨_, h, _⟩ => by cases h
  | .inl j :: l, ⟨x, h, hx⟩ => by
    by_cases hb : b ∈ univ.map ((D.before q).pos (.inl j))
    · rw [nxt_cons_of_mem _ hb] at h
      exact absurd (Option.some_injective _ h ▸ hx) (hF j)
    · rw [nxt_cons_of_notMem _ hb] at h
      exact of_before hF hG (l := l) ⟨x, h, hx⟩
  | .inr i :: l, ⟨x, h, hx⟩ => by
    by_cases hb : b ∈ univ.map ((D.before q).pos (.inr i))
    · rw [nxt_cons_of_mem _ hb] at h
      exact ⟨i, D.nxt_cons_of_mem hb _, hG i (Option.some_injective _ h ▸ hx)⟩
    · rw [nxt_cons_of_notMem _ hb] at h
      obtain ⟨i', h1, h2⟩ := of_before hF hG (l := l) ⟨x, h, hx⟩
      exact ⟨i', (D.nxt_cons_of_notMem hb _).trans h1, h2⟩

theorem jn_before_le (hF : ∀ j, ¬ F (.inl j)) (hG : ∀ i, F (.inr i) → G i) (l : List (J ⊕ I)) :
    ((D.before q).jn F l : Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ)) ≤
      D.jn G (l.filterMap Sum.getRight?) :=
  Submodule.span_mono fun _ ⟨f, hf, hN⟩ => ⟨f, fun b hb => Hits.of_before D q hF hG (hf b hb), hN⟩

/-- **The runs with an operator between two lists**, without the fixed locations. -/
theorem cutOps_before_le (hq : ∀ j w, (locSp (q j).1 False (q j).2.2 w).map
      (liftA (q j).2.1).toLinearMap ≤ (1 : Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ)))
    (hF : ∀ j, ¬ F (.inl j)) (hG : ∀ i, F (.inr i) → G i) (U : Matrix (V → Lb) (V → Lb) ℂ)
    (l₁ l₂ : List (J ⊕ I)) (m : Mm) :
    (D.before q).cutOps F v U l₁ l₂ m ≤ D.cutOps G (fun i => v (.inr i)) U
      (l₁.filterMap Sum.getRight?) (l₂.filterMap Sum.getRight?) m := by
  unfold cutOps
  rw [memL_before]
  exact mul_le_mul' (mul_le_mul' (ops_before_le D q v hq hF hG _ _)
    (mul_le_mul' le_rfl (jn_before_le D q hF hG _))) (ops_before_le D q v hq hF hG _ _)

end LocData

/-! ### The circuit with the wait locations -/

namespace KSpec

variable {Out J : Type} {s : KSpec A Out} {q : J → Σ σ : A.Sh, (Fin (A.ar σ) ↪ s.B) × A.P σ}
  {n' : ℕ} {E : Fin (n' + 2) ≃ J ⊕ Fin (s.n + 2)}

/-- The locations of the circuit in a part of the list. -/
theorem filterMap_map_eq (hE : ∀ i j, i < j → E.symm (.inr i) < E.symm (.inr j))
    {l' : List (Fin (n' + 2))} {l : List (Fin (s.n + 2))} (h' : l'.Pairwise (· < ·))
    (h : l.Pairwise (· < ·)) (hl : ∀ i, E.symm (.inr i) ∈ l' ↔ i ∈ l) :
    (l'.map E).filterMap Sum.getRight? = l := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ h fun i => ?_
  · rw [List.filterMap_map]
    refine h'.filterMap _ fun x y hxy i hi j hj => ?_
    have h1 : ∀ {x i}, (Sum.getRight? ∘ E) x = some i → x = E.symm (.inr i) := fun h =>
      (Equiv.eq_symm_apply _).2 (Sum.getRight?_eq_some_iff.1 h)
    rw [h1 hi, h1 hj] at hxy
    rcases lt_trichotomy i j with h2 | h2 | h2
    · exact h2
    · exact absurd hxy (h2 ▸ lt_irrefl _)
    · exact absurd hxy (hE j i h2).asymm
  · rw [List.mem_filterMap, ← hl]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rwa [← Sum.getRight?_eq_some_iff.1 h, Equiv.symm_apply_apply]
    · exact fun h => ⟨.inr i, List.mem_map.2 ⟨_, h, Equiv.apply_symm_apply _ _⟩, rfl⟩

/-- The locations of the circuit in a fault path. -/
def pull (E : Fin (n' + 2) ≃ J ⊕ Fin (s.n + 2)) (Φ : Finset (Fin (n' + 2))) :
    Finset (Fin (s.n + 2)) :=
  univ.filter fun i => E.symm (.inr i) ∈ Φ

variable (hE : ∀ i j, i < j → E.symm (.inr i) < E.symm (.inr j))
  (hb : ∀ j, ∀ b ∈ univ.map (q j).2.1, ∃ i, E.symm (.inr i) < E.symm (.inl j) ∧
    b ∈ s.circ.prog.blk i)

theorem mem_blk_mix {x : Fin (n' + 2)} {y : J ⊕ Fin (s.n + 2)} (h : E x = y) {b : s.B} :
    b ∈ (s.mix q E).circ.blk x ↔ b ∈ univ.map ((s.circ.prog.data.before q).pos y) := by
  subst h
  exact Iff.rfl

theorem mem_blk_mix_inr {i : Fin (s.n + 2)} {b : s.B} :
    b ∈ (s.mix q E).circ.blk (E.symm (.inr i)) ↔ b ∈ s.circ.blk i :=
  mem_blk_mix (E.apply_symm_apply _)

theorem mem_blk_mix_inl {j : J} {b : s.B} :
    b ∈ (s.mix q E).circ.blk (E.symm (.inl j)) ↔ b ∈ univ.map (q j).2.1 :=
  mem_blk_mix (E.apply_symm_apply _)

include hE hb in
/-- The first location on a system is a location of the circuit, the first one there. -/
theorem nxt_zero_mix {b : s.B} {x : Fin (n' + 2)} (h : (s.mix q E).circ.nxt 0 b = some x) :
    ∃ i, x = E.symm (.inr i) ∧ s.circ.nxt 0 b = some i := by
  obtain ⟨-, h1, h2⟩ := nxt_eq_some_iff.1 h
  obtain ⟨y, rfl⟩ := E.symm.surjective x
  cases y with
  | inl j =>
    obtain ⟨i, h3, h4⟩ := hb j b (mem_blk_mix_inl.1 h1)
    exact absurd (mem_blk_mix_inr.2 h4) (h2 _ (Nat.zero_le _) h3)
  | inr i =>
    refine ⟨i, rfl, nxt_eq_some_iff.2 ⟨Nat.zero_le _, mem_blk_mix_inr.1 h1,
      fun i' _ h3 h4 => ?_⟩⟩
    exact absurd (mem_blk_mix_inr.2 h4) (h2 _ (Nat.zero_le _) (hE _ _ h3))

include hE in
/-- **The first locations on the systems have shapes in `Q`**, if the wait locations have and if
those of the circuit have. -/
theorem FirstIn.mix {Q : A.Sh → Prop} (hQ : ∀ j, Q (q j).1) {k k' : ℕ}
    (hk : ∀ i, (E.symm (.inr i)).val < k' ↔ i.val < k) (h : s.circ.FirstIn Q k) :
    (s.mix q E).circ.FirstIn Q k' := by
  intro b x hx
  obtain ⟨h0, h1, h2⟩ := nxt_eq_some_iff.1 hx
  obtain ⟨y, rfl⟩ := E.symm.surjective x
  change Q ((s.circ.prog.data.before q).sh (E (E.symm y)))
  rw [Equiv.apply_symm_apply]
  cases y with
  | inl j => exact hQ j
  | inr i =>
    refine h b i (nxt_eq_some_iff.2 ⟨not_lt.1 fun h3 => ?_,
      mem_blk_mix_inr.1 h1, fun i' h3 h4 h5 => ?_⟩)
    · exact absurd ((hk i).2 h3) (not_lt.2 h0)
    · exact absurd (mem_blk_mix_inr.2 h5)
        (h2 _ (not_lt.1 fun h6 => absurd ((hk i').1 h6) (not_lt.2 h3)) (hE _ _ h4))

variable (hq : ∀ j w, (locSp (q j).1 False (q j).2.2 w).map
    (liftA (q j).2.1).toLinearMap ≤ (1 : Submodule ℂ (Matrix (s.B → Lb) (s.B → Lb) ℂ)))
  {k k' : ℕ} (hk : ∀ i, (E.symm (.inr i)).val < k' ↔ i.val < k)
  {Φ : Finset (Fin (n' + 2))} (hΦ : ∀ j, E.symm (.inl j) ∉ Φ) {U : Matrix (s.B → Lb) (s.B → Lb) ℂ}

include hE hb hq hk hΦ in
/-- **The fault runs of the circuit with wait locations** on a fault path without faults at the wait
locations, at every record, are fault runs of the circuit with the same readout. -/
theorem exists_slice_mix (o' : (s.mix q E).circ.Rec) :
    ∃ o : s.circ.Rec, (∀ x, (s.mix q E).circ.readR (o', x) = s.circ.readR (o, x)) ∧
      ∀ ξ ∈ (s.mix q E).circ.cutSpan U k' Φ,
        (fun x : s.circ.Rec × (s.B → Lb) => if x.1 = o then ξ (o', x.2) else 0) ∈
          s.circ.cutSpan U k (pull E Φ) := by
  classical
  let D' := s.circ.prog.data.before q
  let v₀ := (s.mix q E).circ.visR o'
  let w : ∀ x, A.Ov (D'.sh x) := Equiv.piCongrLeft (fun x => A.Ov (D'.sh x)) E v₀
  have hw : v₀ = fun i => w (E i) :=
    funext fun i => (Equiv.piCongrLeft_apply_apply (fun x => A.Ov (D'.sh x)) E v₀ i).symm
  let v : ∀ i, A.Ov (s.circ.prog.sh i) := fun i => w (.inr i)
  let o : s.circ.Rec := fun i => A.rep _ (v i)
  have ho : s.circ.visR o = v := funext fun i => A.vis_rep _ (v i)
  have hp : ∀ n, (List.finRange n).Pairwise (· < ·) := fun n => List.pairwise_lt_finRange n
  refine ⟨o, fun x => ?_, fun ξ hξ => ?_⟩
  · have h1 : (s.mix q E).circ.prog.data.memL v₀ (List.finRange (n' + 2)) s.circ.m0 =
        s.circ.prog.data.memL v (List.finRange (s.n + 2)) s.circ.m0 := by
      rw [hw]
      refine (D'.memL_comap E w _ _).trans ?_
      rw [LocData.memL_before, filterMap_map_eq hE (hp _) (hp _) fun i => by simp]
    change s.circ.read ((s.mix q E).circ.prog.data.memL v₀ (List.finRange (n' + 2)) s.circ.m0) _ =
      s.circ.read (s.circ.prog.data.memL (s.circ.visR o) _ _) _
    rw [h1, ho]
    rfl
  · rw [ACircuit.mem_cutSpan]
    intro o₂
    by_cases h2 : o₂ = o
    · subst h2
      simp only [ite_true]
      refine act_mono ?_ le_rfl (hξ o')
      rw [ho]
      change (D'.comap E).cutOps _ v₀ U _ _ _ ≤ _
      rw [hw]
      refine (D'.cutOps_comap E (F := fun x => E.symm x ∈ Φ ∪ (s.mix q E).circ.startSet)
        (fun i => by rw [Equiv.symm_apply_apply]; exact Iff.rfl) w U _ _ _).trans_le ?_
      refine (LocData.cutOps_before_le _ q w hq (G := (· ∈ pull E Φ ∪ s.circ.startSet))
        (fun j hj => ?_) (fun i hi => ?_) U _ _ _).trans_eq ?_
      · refine (mem_union.1 hj).elim (hΦ j) fun h => ?_
        obtain ⟨b, h⟩ := (mem_filter.1 h).2
        obtain ⟨i, h, -⟩ := nxt_zero_mix hE hb h
        exact Sum.inl_ne_inr (E.symm.injective h)
      · refine (mem_union.1 hi).elim
          (fun h => mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)) fun h => ?_
        obtain ⟨b, h⟩ := (mem_filter.1 h).2
        obtain ⟨i', h, h'⟩ := nxt_zero_mix hE hb h
        obtain rfl := Sum.inr_injective (E.symm.injective h)
        exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, b, h'⟩)
      · exact congrArg₂ (fun l₁ l₂ => s.circ.prog.data.cutOps
            (· ∈ pull E Φ ∪ s.circ.startSet) v U l₁ l₂ s.circ.m0)
          (filterMap_map_eq hE ((hp _).sublist (List.take_sublist _ _))
            ((hp _).sublist (List.take_sublist _ _)) fun i =>
              mem_take_finRange.trans ((hk i).trans mem_take_finRange.symm))
          (filterMap_map_eq hE ((hp _).sublist (List.drop_sublist _ _))
            ((hp _).sublist (List.drop_sublist _ _)) fun i =>
              mem_drop_finRange.trans ((not_lt.symm.trans (not_congr (hk i))).trans
                (not_lt.trans mem_drop_finRange.symm)))
    · simp only [h2, ite_false]
      exact Submodule.zero_mem _

include hE hb hq hk hΦ in
/-- **The fault runs with wait locations vanish** if those of the circuit do. -/
theorem eq_zero_of_mix (h : ∀ ξ ∈ s.circ.cutSpan U k (pull E Φ), ξ = 0)
    {ξ : (s.mix q E).circ.Rec × (s.B → Lb) → ℂ} (hξ : ξ ∈ (s.mix q E).circ.cutSpan U k' Φ) :
    ξ = 0 := by
  funext ⟨o', x⟩
  obtain ⟨o, -, h1⟩ := exists_slice_mix hE hb hq hk hΦ (U := U) o'
  exact (ite_eq_left rfl).symm.trans (congrFun (h _ (h1 ξ hξ)) (o, x))

include hE hb hq hk hΦ in
/-- **The fault runs with wait locations give the outcome `out`** if those of the circuit do. -/
theorem eq_zero_of_mix_of_readR_ne {out : Out}
    (h : ∀ ξ ∈ s.circ.cutSpan U k (pull E Φ), ∀ p, s.circ.readR p ≠ out → ξ p = 0)
    {ξ : (s.mix q E).circ.Rec × (s.B → Lb) → ℂ} (hξ : ξ ∈ (s.mix q E).circ.cutSpan U k' Φ)
    (p) (hp : (s.mix q E).circ.readR p ≠ out) : ξ p = 0 := by
  obtain ⟨o', x⟩ := p
  obtain ⟨o, h0, h1⟩ := exists_slice_mix hE hb hq hk hΦ (U := U) o'
  exact (ite_eq_left rfl).symm.trans (h _ (h1 ξ hξ) (o, x) (by rwa [← h0]))

/-- **The total amplitude of the bad fault paths with `c` wait locations** of the rate `r`: the
fault paths with a fault at a wait location, or whose part in the circuit is outside `𝒢`. -/
theorem ampLE_mix [Fintype J] {𝒢 : Set (Finset (Fin (s.n + 2)))} {ρ : A.Sh → ℝ} (hρ : ∀ σ, 0 ≤ ρ σ)
    {r e : ℝ} (hr : ∀ j, ρ (q j).1 ≤ r) {c : ℕ} (hc : Fintype.card J ≤ c) (hr0 : 0 ≤ r)
    (he : 0 ≤ e) (h : AmpLE.{w} 𝒢 (fun i => ρ (s.circ.prog.sh i)) e) :
    AmpLE.{w} {Φ | (∀ j, E.symm (.inl j) ∉ Φ) ∧ pull E Φ ∈ 𝒢}
      (fun i => ρ ((s.mix q E).circ.prog.sh i)) ((1 + r) ^ c * (1 + e) - 1) := by
  classical
  let f : Fin (s.n + 2) ↪ Fin (n' + 2) := Function.Embedding.inr.trans E.symm.toEmbedding
  let g : J ↪ Fin (n' + 2) := Function.Embedding.inl.trans E.symm.toEmbedding
  have hsh : ∀ y, (s.mix q E).circ.prog.sh (E.symm y) = (s.circ.prog.data.before q).sh y := by
    intro y
    change (s.circ.prog.data.before q).sh (E (E.symm y)) = _
    rw [Equiv.apply_symm_apply]
  have h1 := h.extend f (X := univ.map g) (ρ' := fun i => ρ ((s.mix q E).circ.prog.sh i))
    (fun x hx l hl => by
      obtain ⟨j, -, rfl⟩ := mem_map.1 hx
      exact Sum.inr_ne_inl (E.symm.injective hl))
    (fun _ => hρ _) (fun l => congrArg ρ (hsh (.inr l)))
  have h3 : {Φ : Finset (Fin (n' + 2)) | (∀ j, E.symm (.inl j) ∉ Φ) ∧ pull E Φ ∈ 𝒢} =
      {Φ | Disjoint Φ (univ.map g) ∧ (univ.filter fun l => f l ∈ Φ) ∈ 𝒢} :=
    Set.ext fun Φ => and_congr_left fun _ => by simp [disjoint_right, g]
  rw [h3]
  intro V _ _ W hW
  refine (h1 V W hW).trans (sub_le_sub_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) 1)
  rw [prod_map]
  refine (prod_le_prod₀ (fun j _ => by linarith [hρ ((s.mix q E).circ.prog.sh (g j))])
    fun j _ => ?_).trans ((prod_const (1 + r)).le.trans (pow_le_pow_right₀ (by linarith) hc))
  have h4 : ρ ((s.mix q E).circ.prog.sh (g j)) = ρ (q j).1 := congrArg ρ (hsh (.inl j))
  linarith [hr j]

end KSpec

end Kit

end HilbertMB

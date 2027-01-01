/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.CutDecoder

/-!
# Lemma 15.7 with logical operators at several cuts of a circuit

Gottesman, Section 15.8.3. A circuit with measurements between its gates branches at every
measurement, and the operator that selects one branch depends on the outcome. Here a list of
operators is inserted before a list of locations of a circuit, instead of one operator before one
location (`Kit.ACircuit.cutSpan`). The fault runs with the operators `U₁, …, U_r` before the
locations `k₁ ≤ … ≤ k_r` are the products `N_r U_r X_r ⋯ N₁ U₁ X₁ N₀`: `N_i` a fault run of the
locations from `k_i` to `k_{i+1}`, and `X_i` a product of operators on the systems whose first
location after `k_i` is faulty. Lemma 15.7 holds for them, one level at a time.

## Main definitions

* `Kit.LocData.cutsOps`: **the fault runs through a list with operators at several cuts.**
* `Kit.ACircuit.cutsSpan`: the amplitude vectors of the fault runs of a circuit with operators at
  several cuts, from an arbitrary initial state.

## Main statements

* `Kit.LocData.mul_piKron_mem_jn_mul_ops`: operators before a list move to its faulty locations, or
  past it.
* `Kit.maps_cuts`: the simulation across several logical operators.
* `Kit.isSpanDecoder_runDec_cuts`: **the decoder of one level**, with logical operators at several
  cuts.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Theorem 15.5, Lemma 15.7, eqs. (15.55)-(15.63).
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip Compile QHam

namespace Kit

/-! ### Fault runs with operators at several cuts -/

namespace LocData

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {V Mm I : Type}
  [Fintype V] [DecidableEq V] (D : LocData A V Mm I)

omit [Fintype V] in
theorem hits_cons_of_notMem {F : I → Prop} {i : I} {b : V} (h : b ∉ univ.map (D.pos i))
    (l : List I) : D.Hits F (i :: l) b ↔ D.Hits F l b := by
  unfold Hits
  rw [D.nxt_cons_of_notMem h]

/-- **Products of operators on the systems whose next location is faulty** are closed under
products. -/
theorem jn_mul_piKron_mem (F : I → Prop) (l : List I) {X : Matrix (V → Lb) (V → Lb) ℂ}
    (hX : X ∈ D.jn F l) {f : V → Matrix Lb Lb ℂ} (hf : ∀ b, f b ≠ 1 → D.Hits F l b) :
    X * piKron f ∈ D.jn F l := by
  have h : D.jn F l ≤ (D.jn F l).comap (LinearMap.mulRight ℂ (piKron f)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    refine Submodule.subset_span ⟨fun b => g b * f b, fun b hb => ?_, piKron_mul g f⟩
    by_cases h : g b = 1
    · exact hf b fun h' => hb (by
        change g b * f b = 1
        rw [h, h', Matrix.mul_one])
    · exact hg b h
  exact h hX

/-- **Operators before a list of locations move to its faulty locations or past it**: a fault run
through `l`, after a product of operators on the systems whose first location in `l ++ l'` is
faulty, is a fault run through `l` followed by such a product for `l'`. -/
theorem mul_piKron_mem_jn_mul_ops (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) (l l' : List I) (m : Mm)
    {N : Matrix (V → Lb) (V → Lb) ℂ} (hN : N ∈ D.ops F v l m) {f : V → Matrix Lb Lb ℂ}
    (hf : ∀ b, f b ≠ 1 → D.Hits F (l ++ l') b) :
    N * piKron f ∈ D.jn F l' * D.ops F v l m := by
  induction l generalizing m N f with
  | nil =>
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hN
    rw [Algebra.commutes]
    exact Submodule.mul_mem_mul (Submodule.subset_span ⟨f, hf, rfl⟩) hN
  | cons i l ih =>
    rw [ops_cons] at hN ⊢
    induction hN using Submodule.mul_induction_on' with
    | add N _ N' _ h h' =>
      rw [Matrix.add_mul]
      exact Submodule.add_mem _ h h'
    | mem_mul_mem N₂ hN₂ N₁ hN₁ =>
      obtain ⟨N₀, hN₀, rfl⟩ := hN₁
      change N₂ * lift (D.pos i) N₀ * piKron f ∈ _
      rw [Matrix.mul_assoc, lift_mul_piKron, ← Matrix.mul_assoc, ← mul_assoc]
      refine Submodule.mul_mem_mul (ih _ hN₂ fun b hb => ?_) ⟨_, ?_, rfl⟩
      · have hbi : b ∉ univ.map (D.pos i) := fun h => hb (ite_eq_left h)
        rw [ite_eq_right hbi] at hb
        exact (D.hits_cons_of_notMem hbi _).1 (hf b hb)
      · by_cases hi : F i
        · rw [locSp_of_fault hi]
          trivial
        · have h : (fun a => f (D.pos i a)) = fun _ => 1 := funext fun a => by
            by_contra hb
            obtain ⟨i', h1, h2⟩ := hf _ hb
            rw [List.cons_append, D.nxt_cons_of_mem (mem_map_of_mem _ (mem_univ a))] at h1
            exact hi (Option.some_injective _ h1 ▸ h2)
          rw [h, piKron_one, Matrix.mul_one]
          exact hN₀

/-- **The fault runs through the list `L` from the position `p` on, with operators at several
cuts**: for each pair `(k, U)` the operator `U` before the position `k`, and before `U` a product of
operators on the systems whose first location from `k` on is faulty. -/
noncomputable def cutsOps (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) (L : List I) :
    ℕ → List (ℕ × Matrix (V → Lb) (V → Lb) ℂ) → Mm → Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ)
  | p, [], m => D.ops F v (L.drop p) m
  | p, c :: cs, m => cutsOps F v L c.1 cs (D.memL v ((L.take c.1).drop p) m) *
      (Submodule.span ℂ {c.2} * D.jn F (L.drop c.1)) * D.ops F v ((L.take c.1).drop p) m

theorem cutsOps_nil (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) (L : List I) (p : ℕ) (m : Mm) :
    D.cutsOps F v L p [] m = D.ops F v (L.drop p) m := rfl

theorem cutsOps_cons (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) (L : List I) (p : ℕ)
    (c : ℕ × Matrix (V → Lb) (V → Lb) ℂ) (cs : List (ℕ × Matrix (V → Lb) (V → Lb) ℂ)) (m : Mm) :
    D.cutsOps F v L p (c :: cs) m =
      D.cutsOps F v L c.1 cs (D.memL v ((L.take c.1).drop p) m) *
        (Submodule.span ℂ {c.2} * D.jn F (L.drop c.1)) * D.ops F v ((L.take c.1).drop p) m := rfl

/-- One cut. -/
theorem cutsOps_singleton (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) (L : List I) (k : ℕ)
    (U : Matrix (V → Lb) (V → Lb) ℂ) (m : Mm) :
    D.cutsOps F v L 0 [(k, U)] m = D.cutOps F v U (L.take k) (L.drop k) m := rfl

theorem cutsOps_mono {F G : I → Prop} (h : ∀ i, F i → G i) (v : ∀ i, A.Ov (D.sh i)) (L : List I)
    (p : ℕ) (cs : List (ℕ × Matrix (V → Lb) (V → Lb) ℂ)) (m : Mm) :
    D.cutsOps F v L p cs m ≤ D.cutsOps G v L p cs m := by
  induction cs generalizing p m with
  | nil => exact D.ops_mono h _ _ _
  | cons c cs ih =>
    exact mul_le_mul' (mul_le_mul' (ih _ _) (mul_le_mul' le_rfl (D.jn_mono h _)))
      (D.ops_mono h _ _ _)

/-- **The runs do not depend on the names of the locations.** -/
theorem cutsOps_comap {I' : Type} (e : I' → I) {F : I → Prop} {F' : I' → Prop}
    (hF : ∀ i, F' i ↔ F (e i)) (v : ∀ i, A.Ov (D.sh i)) (L : List I') (p : ℕ)
    (cs : List (ℕ × Matrix (V → Lb) (V → Lb) ℂ)) (m : Mm) :
    (D.comap e).cutsOps F' (fun i => v (e i)) L p cs m = D.cutsOps F v (L.map e) p cs m := by
  induction cs generalizing p m with
  | nil => exact (D.ops_comap e hF v _ m).trans (by rw [List.map_drop]; rfl)
  | cons c cs ih =>
    have hl : ((L.take c.1).drop p).map e = ((L.map e).take c.1).drop p := by
      rw [List.map_drop, List.map_take]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ((ih _ _).trans (congrArg _ ?_))
      (congrArg (Submodule.span ℂ {c.2} * ·) ?_)) ?_
    · rw [D.memL_comap, hl]
    · rw [D.jn_comap e hF, List.map_drop]
    · rw [← hl]
      exact D.ops_comap e hF v _ m

/-- **The runs with operators at several cuts absorb the operators before the faulty
locations.** -/
theorem mul_piKron_mem_cutsOps (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) (L : List I) {p : ℕ}
    {cs : List (ℕ × Matrix (V → Lb) (V → Lb) ℂ)} (hcs : ∀ c ∈ cs.head?, p ≤ c.1) (m : Mm)
    {N : Matrix (V → Lb) (V → Lb) ℂ} (hN : N ∈ D.cutsOps F v L p cs m) {f : V → Matrix Lb Lb ℂ}
    (hf : ∀ b, f b ≠ 1 → D.Hits F (L.drop p) b) : N * piKron f ∈ D.cutsOps F v L p cs m := by
  cases cs with
  | nil => exact D.mul_piKron_mem_ops F v _ m hN hf
  | cons c cs =>
    have hc : p ≤ c.1 := hcs c rfl
    have hL : (L.take c.1).drop p ++ L.drop c.1 = L.drop p := by
      conv_rhs => rw [← List.take_append_drop c.1 L]
      rcases le_or_gt p (L.take c.1).length with h | h
      · rw [List.drop_append_of_le_length h]
      · have h1 : L.length < c.1 := by
          by_contra h2
          rw [List.length_take, min_eq_left (not_lt.1 h2)] at h
          exact h.not_ge hc
        rw [List.drop_eq_nil_of_le h1.le, List.append_nil, List.append_nil]
    rw [cutsOps_cons] at hN ⊢
    induction hN using Submodule.mul_induction_on' with
    | add N _ N' _ h h' =>
      rw [Matrix.add_mul]
      exact Submodule.add_mem _ h h'
    | mem_mul_mem N₂ hN₂ N₁ hN₁ =>
      rw [Matrix.mul_assoc]
      have h1 := D.mul_piKron_mem_jn_mul_ops F v ((L.take c.1).drop p) (L.drop c.1) m hN₁
        (f := f) (by rwa [hL])
      have h2 := Submodule.mul_mem_mul hN₂ h1
      rw [← mul_assoc, mul_assoc (D.cutsOps F v L c.1 cs _), mul_assoc (Submodule.span ℂ _)] at h2
      refine (mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)) le_rfl :
        _ ≤ D.cutsOps F v L c.1 cs _ * (Submodule.span ℂ {c.2} * D.jn F (L.drop c.1)) * _) h2
      refine Submodule.mul_le.2 fun X hX Y hY => ?_
      induction hY using Submodule.span_induction with
      | mem Y hY =>
        obtain ⟨g, hg, rfl⟩ := hY
        exact D.jn_mul_piKron_mem F _ hX hg
      | zero =>
        rw [Matrix.mul_zero]
        exact Submodule.zero_mem _
      | add Y Y' _ _ hY hY' =>
        rw [Matrix.mul_add]
        exact Submodule.add_mem _ hY hY'
      | smul a Y _ hY =>
        rw [Matrix.mul_smul]
        exact Submodule.smul_mem _ a hY

end LocData

namespace ACircuit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B M Out : Type}
  [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)

/-- **The vectors reached by the fault runs on `Φ` with the visible outcomes `v` and the operators
`cs` at several cuts**, from an arbitrary initial state; the first locations on the systems are
faulty. -/
noncomputable def cutsV (cs : List (ℕ × Matrix (B → Lb) (B → Lb) ℂ)) (Φ : Finset (Fin (n + 2)))
    (v : ∀ j, A.Ov (C.prog.sh j)) : Submodule ℂ ((B → Lb) → ℂ) :=
  act (C.prog.data.cutsOps (· ∈ Φ ∪ C.startSet) v (List.finRange (n + 2)) 0 cs C.m0) ⊤

/-- **The amplitude vectors of the fault runs on `Φ` with operators at several cuts**, from an
arbitrary initial state: for each pair `(k, U)` of the list, the operator `U` before the location
`k`. -/
noncomputable def cutsSpan (cs : List (ℕ × Matrix (B → Lb) (B → Lb) ℂ))
    (Φ : Finset (Fin (n + 2))) : Submodule ℂ (C.Rec × (B → Lb) → ℂ) where
  carrier := {ξ | ∀ o, (fun q => ξ (o, q)) ∈ C.cutsV cs Φ (C.visR o)}
  add_mem' h h' o := Submodule.add_mem _ (h o) (h' o)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ h o := Submodule.smul_mem _ c (h o)

theorem mem_cutsSpan {cs : List (ℕ × Matrix (B → Lb) (B → Lb) ℂ)} {Φ : Finset (Fin (n + 2))}
    {ξ : C.Rec × (B → Lb) → ℂ} :
    ξ ∈ C.cutsSpan cs Φ ↔ ∀ o, (fun q => ξ (o, q)) ∈ C.cutsV cs Φ (C.visR o) := Iff.rfl

/-- One cut. -/
theorem cutsSpan_singleton (k : ℕ) (U : Matrix (B → Lb) (B → Lb) ℂ) (Φ : Finset (Fin (n + 2))) :
    C.cutsSpan [(k, U)] Φ = C.cutSpan U k Φ := rfl

end ACircuit

/-! ### Lemma 15.7 for one level -/

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]

variable (K : Kit A' A W Sc Rb) {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
  (C : ACircuit A' n B M Out)

/-- The operators at several cuts, one level down. -/
noncomputable def cutsPos (cs : List (ℕ × Matrix (B → Lb') (B → Lb') ℂ)) :
    List (ℕ × Matrix (B × W → Lb) (B × W → Lb) ℂ) :=
  cs.map fun c => (K.cutPos C c.1, K.logOp c.2)

theorem drop_cutPos' (k : ℕ) :
    (K.allL C).drop (K.cutPos C k) = aft K C k := by
  rw [← K.map_locE C, K.map_locE_eq C k, cutPos, List.drop_left]

theorem take_cutPos' (k : ℕ) :
    (K.allL C).take (K.cutPos C k) =
      ((List.finRange (n + 2)).take k).flatMap (K.segL C) := by
  rw [← K.map_locE C, K.map_locE_eq C k, cutPos, List.take_left]

theorem drop_take_cutPos {p k : ℕ} (h : p ≤ k) :
    ((K.allL C).take (K.cutPos C k)).drop (K.cutPos C p) =
      (((List.finRange (n + 2)).take k).drop p).flatMap (K.segL C) := by
  rw [take_cutPos', cutPos]
  conv_lhs => rw [← List.take_append_drop p ((List.finRange (n + 2)).take k)]
  rw [List.take_take, min_eq_left h, List.flatMap_append, List.drop_left]

theorem cutPos_mono : Monotone (K.cutPos C) := fun p k h => by
  unfold cutPos
  rw [← List.take_append_drop p ((List.finRange (n + 2)).take k), List.take_take, min_eq_left h,
    List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

variable [DecidableEq Out] [Inhabited Lb] {K C} {t : ℕ} {F' : Finset (Fin (K.nc C + 2))}
  {D : Finset (Fin (n + 2))} (hD : Covers K C t F' D) (hec : K.ECFT t)
  (hK : ∀ j p, j ∉ D → K.GadFTAt t (C.prog.sh j) p ∨
    #(gF K C F' j) = 0 ∧ K.GadFT0 t (C.prog.sh j) p) {Q : A.Sh → Prop}

include hD hec hK in
/-- **The simulation across several logical operators**, from the location `p` to the end. -/
theorem maps_cuts (v : ∀ x, A.Ov ((K.cdata C).sh x))
    (cs : List (ℕ × Matrix (B → Lb') (B → Lb') ℂ)) :
    ∀ (p : ℕ) (m : M × (B → Sc)) (V : Submodule ℂ ((B → Lb') → ℂ)), p ≤ n + 2 →
      List.IsChain (· ≤ ·) (p :: cs.map Prod.fst) →
      (∀ c ∈ cs, c.1 ≤ n + 2 ∧ C.FirstIn (K.Idle Q) c.1) →
      Maps K.code ((K.cdata C).cutsOps (Fc K C F') v (K.allL C) (K.cutPos C p)
          (K.cutsPos C cs) m)
        (Inv K.code V (Pk C D p) (Rk K C F' D p))
        (Inv K.code (act (C.prog.data.cutsOps (· ∈ D) (K.dvis C v) (List.finRange (n + 2)) p cs
          m.1) V) (Pk C D (n + 2)) (Rk K C F' D (n + 2))) := by
  induction cs with
  | nil =>
    intro p m V hp _ _
    have h := maps_range hD hec hK v V m p (n + 2 - p) (by omega)
    rw [List.take_of_length_le (by simp), Nat.add_sub_cancel' hp] at h
    rw [cutsPos, List.map_nil, LocData.cutsOps_nil, K.drop_cutPos' C p]
    exact h
  | cons c cs ih =>
    intro p m V hp hch hcs
    rw [List.map_cons, List.isChain_cons_cons] at hch
    obtain ⟨hk, hQ⟩ := hcs c List.mem_cons_self
    have h1 := maps_range hD hec hK v V m p (c.1 - p) (by omega)
    rw [Nat.add_sub_cancel' hch.1, ← List.drop_take] at h1
    have h2 := ih c.1 ((K.cdata C).memL v (((List.finRange (n + 2)).take c.1).drop p |>.flatMap
      (K.segL C)) m) (act (Submodule.span ℂ {c.2} * C.prog.data.jn (· ∈ D)
        ((List.finRange (n + 2)).drop c.1)) (act (C.prog.data.ops (· ∈ D) (K.dvis C v)
          (((List.finRange (n + 2)).take c.1).drop p) m.1) V)) hk hch.2
            fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
    rw [memL_flatMap_segL_fst] at h2
    have h3 := Maps.mul (maps_cut hD hK hQ c.2 (fun N hN f hf =>
      (K.cdata C).mul_piKron_mem_cutsOps _ v _ (by
        intro c' hc'
        rw [cutsPos, List.head?_map, Option.mem_def, Option.map_eq_some_iff] at hc'
        obtain ⟨c₀, hc₀, rfl⟩ := hc'
        refine K.cutPos_mono C ?_
        cases cs with
        | nil => cases hc₀
        | cons c₁ cs =>
          obtain rfl := Option.some_injective _ hc₀
          rw [List.map_cons, List.isChain_cons_cons] at hch
          exact hch.2.1) _ hN (by rwa [K.drop_cutPos' C])) h2) h1
    rw [act_act, act_act] at h3
    rw [cutsPos, List.map_cons, LocData.cutsOps_cons, K.drop_take_cutPos C hch.1,
      K.drop_cutPos' C]
    exact h3

include hD hec hK in
/-- **Lemma 15.7 for one level, with logical operators at several cuts** (Gottesman, Section
15.8.3): from an arbitrary initial state, a fault run of the compiled circuit on `F'` with the
logical operators before the segments of the locations of the cuts is, in decoded coordinates and
for every value `s` of the syndromes, a fault run of `C` on `D` with the operators at the cuts, if
the first locations after each cut have shapes that idle. -/
theorem slice_mem_cutsOps {cs : List (ℕ × Matrix (B → Lb') (B → Lb') ℂ)}
    (hch : (cs.map Prod.fst).Pairwise (· ≤ ·))
    (hcs : ∀ c ∈ cs, c.1 ≤ n + 2 ∧ C.FirstIn (K.Idle Q) c.1)
    {w : ∀ x, A.Ov ((K.compile C).prog.sh x)} (hst : C.startSet ⊆ D) {ξ : (B × W → Lb) → ℂ}
    (hξ : ξ ∈ act ((K.compile C).prog.data.cutsOps (· ∈ F') w (List.finRange (K.nc C + 2)) 0
      (K.cutsPos C cs) (K.compile C).m0) ⊤) (s : B → Rb) :
    (fun l => (gd K.code (Equiv.refl (B × W)) *ᵥ ξ) (l, s)) ∈
      act (C.prog.data.cutsOps (· ∈ D) (dvisC w) (List.finRange (n + 2)) 0 cs C.m0) ⊤ := by
  have h := (K.cdata C).cutsOps_comap (K.locE C) (F := Fc K C F') (F' := (· ∈ F'))
    (fun x => by rw [Fc, Equiv.symm_apply_apply]) (toC w) (List.finRange (K.nc C + 2)) 0
    (K.cutsPos C cs) (C.m0, fun _ => K.s0)
  rw [K.map_locE C, funext (toC_locE w)] at h
  have h3 := maps_cuts hD hec hK (toC w) cs 0 (C.m0, fun _ => K.s0) ⊤ (Nat.zero_le _)
    (List.isChain_iff_pairwise.2 (List.pairwise_cons.2 ⟨fun _ _ => Nat.zero_le _, hch⟩)) hcs
  have h0 : K.cutPos C 0 = 0 := by
    rw [cutPos, List.take_zero, List.flatMap_nil, List.length_nil]
  rw [h0] at h3
  have h4 : ∀ N ∈ (K.compile C).prog.data.cutsOps (· ∈ F') w (List.finRange (K.nc C + 2)) 0
      (K.cutsPos C cs) (K.compile C).m0, ∀ x,
      (fun l => (gd K.code (Equiv.refl (B × W)) *ᵥ (N *ᵥ x)) (l, s)) ∈
        act (C.prog.data.cutsOps (· ∈ D) (dvisC w) (List.finRange (n + 2)) 0 cs C.m0) ⊤ := by
    intro N hN x
    have h4 := slice_mem_of_mem_inv (fun b ⟨u, hu, _⟩ => absurd u.isLt hu.1.not_gt)
      (h3 N (h.le hN) _ (mem_inv_top hst (gd K.code (Equiv.refl (B × W)) *ᵥ x))) s
    have h5 : bdec K.code N *ᵥ (gd K.code (Equiv.refl (B × W)) *ᵥ x) =
        gd K.code (Equiv.refl (B × W)) *ᵥ (N *ᵥ x) := by
      rw [mulVec_mulVec, mulVec_mulVec, bdec, Matrix.mul_assoc, gd_isometry, Matrix.mul_one]
    rw [h5] at h4
    exact h4
  exact (act_le (J := (act _ ⊤).comap ({
    toFun := fun ξ l => (gd K.code (Equiv.refl (B × W)) *ᵥ ξ) (l, s)
    map_add' := fun ξ ξ' => funext fun l => congrFun (mulVec_add _ ξ ξ') (l, s)
    map_smul' := fun c ξ => funext fun l => congrFun (mulVec_smul _ c ξ) (l, s) } :
      ((B × W → Lb) → ℂ) →ₗ[ℂ] (B → Lb') → ℂ))).2 (fun N hN x _ => h4 N hN x) hξ

variable {fr' : A'.Sh → Bool}

omit [DecidableEq Out] in
/-- **The decoder of one level, with logical operators at several cuts** (Gottesman, Section 15.8.3
with Section 13.5). Let the kit be fault tolerant with the fragile shapes `fr'` for a code
correcting `t` errors, the gadgets of the fragile shapes having at least `t + 1` locations, and let
the first locations of `C` on every block, from the beginning and from each cut on, have shapes that
idle. The decoder `runDec` maps the fault runs of the compiled circuit on a fault path, from an
arbitrary initial state and with the logical operators at the cuts, to such fault runs of `C` on its
bad locations with the operators at the cuts. -/
theorem isSpanDecoder_runDec_cuts (hK : K.IsFTF t fr')
    (hsz : ∀ σ, fr' σ = true → t + 1 ≤ K.ng σ + 2) (h0 : C.FirstIn (K.Idle Q) 0)
    {cs : List (ℕ × Matrix (B → Lb') (B → Lb') ℂ)} (hch : (cs.map Prod.fst).Pairwise (· ≤ ·))
    (hcs : ∀ c ∈ cs, c.1 ≤ n + 2 ∧ C.FirstIn (K.Idle Q) c.1) :
    IsSpanDecoder ((K.compile C).cutsSpan (K.cutsPos C cs)) (C.cutsSpan cs)
      (K.badF C fr' t) (K.compile C).readR C.readR ((K.compile C).Rec × (B → Rb))
        (K.runDec C) where
  isRec := isRecDecoder_runDec
  mem Φ ξ hξ := by
    classical
    obtain ⟨Φ', h1, h2, h3⟩ := exists_superset_badF (C := C) hsz Φ
    have hS := fun x => exists_of_mem_startSet (K := K) (C := C) h0 (x := x)
    have hD := covers_union (covers_bd K C t Φ') hS
    have hG : ∀ j p, j ∉ Bd K C t Φ' ∪ C.startSet → K.GadFTAt t (C.prog.sh j) p ∨
        #(gF K C (Φ' ∪ (K.compile C).startSet) j) = 0 ∧ K.GadFT0 t (C.prog.sh j) p := by
      intro j p hj
      rw [mem_union, not_or] at hj
      cases hf : fr' (C.prog.sh j)
      · exact Or.inl (hK.gad _ hf p)
      · exact Or.inr ⟨by rw [gF_union_of_notMem hS hj.2, h3 j hf hj.1], hK.gad0 _ hf p⟩
    rintro ⟨o', s⟩ o
    by_cases ho : o = K.decR C o'
    · have h := slice_mem_cutsOps hD hK.ec hG hch hcs subset_union_right (act_mono
        (LocData.cutsOps_mono _ (fun i hi => union_subset_union_left h1 hi) _ _ _ _ _) le_rfl
          (hξ o')) s
      rw [h2, ← visR_decR, ← ho] at h
      exact (congrArg (· ∈ _) (funext fun l => ite_eq_left ho)).mpr h
    · exact (congrArg (· ∈ _) (funext fun l => ite_eq_right ho)).mpr (Submodule.zero_mem _)

end Kit

end HilbertMB

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Lemma157CutTower

/-!
# Lemma 15.7 at a cut: the decoded state between two time steps

Gottesman, Section 15.8.3, Lemma 15.7 and Theorem 15.5. The decoder of `Lemma157CutDecoder` maps
the fault runs of the whole simulation to fault runs of the circuit. The same decoder maps the
states of the simulation after the gadgets of the first `k` locations, before the others have
started, to the states of the circuit after its first `k` locations: on the blocks whose next
location is bad, an operator stays before that location, and on the blocks whose next location is
good and idles, the pending faults act on the syndromes alone.

## Main definitions

* `Kit.LocData.prefOps`: the runs through the first locations, followed by operators on the systems
  whose next location is faulty.
* `Kit.ACircuit.prefSpan`: the amplitude vectors of these runs of a circuit.

## Main statements

* `Kit.slice_mem_prefOps`: a run of the simulation through the gadgets of the first `k` locations
  decodes to a run of the circuit through its first `k` locations.
* `Kit.isSpanDecoder_runDec_pref`: **the decoder of one level maps the runs of the simulation before
  a cut to the runs of the circuit before it.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Theorem 15.5, Lemma 15.7, eq. (15.94); Section 13.5.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip Compile QHam

namespace Kit

/-- **An operator on the first factor** of a vector on a product. -/
def actFst {Y J : Type} [Fintype Y] (N : Matrix Y Y ℂ) (Z : Y × J → ℂ) : Y × J → ℂ :=
  fun q => (N *ᵥ fun y => Z (y, q.2)) q.1

theorem one_kronecker_mulVec_apply {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (N : Matrix Y Y ℂ) (ξ : X × Y → ℂ) (x : X) (y : Y) :
    (((1 : Matrix X X ℂ) ⊗ₖ N) *ᵥ ξ) (x, y) = (N *ᵥ fun y' => ξ (x, y')) y := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single x (fun b _ hb => Finset.sum_eq_zero fun _ _ => ite_eq_right (Ne.symm hb))
    (fun h => absurd (Finset.mem_univ x) h)]
  exact Finset.sum_congr rfl fun _ _ => ite_eq_left rfl

theorem kronecker_one_mulVec_apply {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (N : Matrix X X ℂ) (ξ : X × Y → ℂ) (x : X) (y : Y) :
    ((N ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ ξ) (x, y) = (N *ᵥ fun x' => ξ (x', y)) x := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single y (fun b _ hb => ite_eq_right (Ne.symm hb))
    (fun h => absurd (Finset.mem_univ y) h)]
  exact ite_eq_left rfl

/-- **Decoders that intertwine operators compose.** -/
theorem compDec_actFst {X Y Z J₁ J₂ : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {D₁ : (X → ℂ) →ₗ[ℂ] (Y × J₁ → ℂ)} {D₂ : (Y → ℂ) →ₗ[ℂ] (Z × J₂ → ℂ)}
    {N₀ : Matrix X X ℂ} {N₁ : Matrix Y Y ℂ} {N₂ : Matrix Z Z ℂ}
    (h₁ : ∀ ξ, D₁ (N₀ *ᵥ ξ) = actFst N₁ (D₁ ξ)) (h₂ : ∀ ζ, D₂ (N₁ *ᵥ ζ) = actFst N₂ (D₂ ζ))
    (ξ : X → ℂ) : compDec D₁ D₂ (N₀ *ᵥ ξ) = actFst N₂ (compDec D₁ D₂ ξ) := by
  funext q
  have e : (fun y => D₁ (N₀ *ᵥ ξ) (y, q.2.2)) = N₁ *ᵥ fun y => D₁ ξ (y, q.2.2) := by
    rw [h₁]
    rfl
  rw [compDec_apply, e, h₂]
  rfl

section Level

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

namespace LocData

variable {A : Alphabet Lb} {V Mm I : Type} [DecidableEq V] [Fintype V] (D : LocData A V Mm I)

/-- **The fault runs through the list `l₁`, followed by a product of operators on the systems whose
first location in `l₂` is faulty.** -/
noncomputable def prefOps (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) (l₁ l₂ : List I) (m : Mm) :
    Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ) :=
  D.jn F l₂ * D.ops F v l₁ m

theorem prefOps_mono {F G : I → Prop} (h : ∀ i, F i → G i) (v : ∀ i, A.Ov (D.sh i))
    (l₁ l₂ : List I) (m : Mm) : D.prefOps F v l₁ l₂ m ≤ D.prefOps G v l₁ l₂ m :=
  mul_le_mul' (D.jn_mono h _) (D.ops_mono h _ _ _)

/-- **The runs do not depend on the names of the locations.** -/
theorem prefOps_comap {I' : Type} (e : I' → I) {F : I → Prop} {F' : I' → Prop}
    (hF : ∀ i, F' i ↔ F (e i)) (v : ∀ i, A.Ov (D.sh i)) (l₁ l₂ : List I') (m : Mm) :
    (D.comap e).prefOps F' (fun i => v (e i)) l₁ l₂ m = D.prefOps F v (l₁.map e) (l₂.map e) m := by
  unfold prefOps
  rw [D.ops_comap e hF, D.jn_comap e hF]

end LocData

namespace ACircuit

variable {A : Alphabet Lb} {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
  (C : ACircuit A n B M Out)

/-- **The vectors reached by the fault runs on `Φ` of the first `k` locations with the visible
outcomes `v`**, from an arbitrary initial state, followed by operators on the systems whose next
location is faulty; the first locations on the systems are faulty. -/
noncomputable def prefV (k : ℕ) (Φ : Finset (Fin (n + 2))) (v : ∀ j, A.Ov (C.prog.sh j)) :
    Submodule ℂ ((B → Lb) → ℂ) :=
  act (C.prog.data.prefOps (· ∈ Φ ∪ C.startSet) v ((List.finRange (n + 2)).take k)
    ((List.finRange (n + 2)).drop k) C.m0) ⊤

/-- **The amplitude vectors of the fault runs on `Φ` of the first `k` locations**, from an arbitrary
initial state. -/
noncomputable def prefSpan (k : ℕ) (Φ : Finset (Fin (n + 2))) :
    Submodule ℂ (C.Rec × (B → Lb) → ℂ) where
  carrier := {ξ | ∀ o, (fun q => ξ (o, q)) ∈ C.prefV k Φ (C.visR o)}
  add_mem' h h' o := Submodule.add_mem _ (h o) (h' o)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ h o := Submodule.smul_mem _ c (h o)

theorem mem_prefSpan {k : ℕ} {Φ : Finset (Fin (n + 2))} {ξ : C.Rec × (B → Lb) → ℂ} :
    ξ ∈ C.prefSpan k Φ ↔ ∀ o, (fun q => ξ (o, q)) ∈ C.prefV k Φ (C.visR o) := Iff.rfl

end ACircuit

section OneLevel

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {A : Alphabet Lb}
  {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]
  {K : Kit A' A W Sc Rb} {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
  {C : ACircuit A' n B M Out}

variable [DecidableEq Out] [Inhabited Lb] {t : ℕ} {F' : Finset (Fin (K.nc C + 2))}
  {D : Finset (Fin (n + 2))} (hD : Covers K C t F' D) (hec : K.ECFT t)
  (hK : ∀ j p, j ∉ D → K.GadFTAt t (C.prog.sh j) p ∨
    #(gF K C F' j) = 0 ∧ K.GadFT0 t (C.prog.sh j) p) {Q : A.Sh → Prop}

include hD hK in
/-- **Operators before the good locations after a cut leave the logical part alone**: on a state of
the simulation, their slices at every value of the syndromes lie in the logical states, after an
operator on the blocks whose next location is bad. -/
theorem slice_bdec_mem_of_idle {k : ℕ} {f : B × W → Matrix Lb Lb ℂ}
    (hf : ∀ x, f x ≠ 1 → (K.cdata C).Hits (Fc K C F') (aft K C k) x) (S : Finset B)
    (hS : ∀ b ∈ S, ∃ u, FU C k b u ∧ u ∉ D ∧ K.Idle Q (C.prog.sh u))
    {V : Submodule ℂ ((B → Lb') → ℂ)} {y : (B → Lb') × (B → Rb) → ℂ}
    (hy : y ∈ Inv K.code V (Pk C D k) (Rk K C F' D k)) (s : B → Rb) :
    (fun l => (bdec K.code (piKron (blkPart S f)) *ᵥ y) (l, s)) ∈
      act (C.prog.data.jn (· ∈ D) ((List.finRange (n + 2)).drop k)) V := by
  let φ : ((B → Lb') × (B → Rb) → ℂ) →ₗ[ℂ] ((B → Lb') → ℂ) :=
    { toFun := fun x l => (bdec K.code (piKron (blkPart S f)) *ᵥ x) (l, s)
      map_add' := fun x x' => funext fun l => congrFun (mulVec_add _ x x') (l, s)
      map_smul' := fun c x => funext fun l => congrFun (mulVec_smul _ c x) (l, s) }
  have h : Inv K.code V (Pk C D k) (Rk K C F' D k) ≤
      (act (C.prog.data.jn (· ∈ D) ((List.finRange (n + 2)).drop k)) V).comap φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, v, u, hg, hv, hu, rfl⟩
    obtain ⟨u', h3, -⟩ := exists_passes_of_idle hD hK hf hu S hS
    change (fun l => (bdec K.code (piKron (blkPart S f)) *ᵥ
      OperatorQEC.tensorVec (piKron g *ᵥ v) u) (l, s)) ∈
      act (C.prog.data.jn (· ∈ D) ((List.finRange (n + 2)).drop k)) V
    rw [h3]
    have h4 : (fun l => OperatorQEC.tensorVec (piKron g *ᵥ v) u' (l, s)) = u' s • (piKron g *ᵥ v) :=
      funext fun l => by simp [OperatorQEC.tensorVec, mul_comm]
    rw [h4]
    refine Submodule.smul_mem _ _ (mem_act (Submodule.subset_span ⟨g, fun b hb => ?_, rfl⟩) hv)
    obtain ⟨u, hu, huD⟩ := by_contra fun h => hb (hg b h)
    exact ⟨u, nxt_eq_some_iff.2 hu, huD⟩
  exact h hy

include hD hK in
/-- **Operators on the blocks whose next location after a cut is faulty**, on a state of the
simulation: their slices at every value of the syndromes lie in the logical states, after an
operator on the blocks whose next location is bad. -/
theorem slice_bdec_jn_mem {k : ℕ} (hQ : ∀ b u, C.nxt k b = some u → K.Idle Q (C.prog.sh u))
    {Z : Matrix (B × W → Lb) (B × W → Lb) ℂ} (hZ : Z ∈ (K.cdata C).jn (Fc K C F') (aft K C k))
    {V : Submodule ℂ ((B → Lb') → ℂ)} {y : (B → Lb') × (B → Rb) → ℂ}
    (hy : y ∈ Inv K.code V (Pk C D k) (Rk K C F' D k)) (s : B → Rb) :
    (fun l => (bdec K.code Z *ᵥ y) (l, s)) ∈
      act (C.prog.data.jn (· ∈ D) ((List.finRange (n + 2)).drop k)) V := by
  classical
  unfold LocData.jn at hZ
  induction hZ using Submodule.span_induction with
  | mem Z hZ =>
    obtain ⟨f, hf, rfl⟩ := hZ
    set P : Finset B := univ.filter (Pk C D k) with hP
    set G : Finset B := univ.filter fun b => ∃ u, FU C k b u ∧ u ∉ D ∧ K.Idle Q (C.prog.sh u)
    -- there is no operator on the blocks on which no location acts
    have hPG : blkPart Pᶜ f = blkPart G f := funext fun ⟨b, w⟩ => by
      unfold blkPart
      cases hu : C.nxt k b with
      | none =>
        have h1 : f (b, w) = 1 := by
          by_contra h
          obtain ⟨i, hi, -⟩ := hf _ h
          rw [aft, K.nxt_flatMap_segL_eq_none C hu w] at hi
          cases hi
        simp [h1]
      | some u =>
        have hu' := nxt_eq_some_iff.1 hu
        refine if_congr ?_ rfl rfl
        rw [mem_compl, mem_filter, mem_filter]
        exact ⟨fun h => ⟨mem_univ _, u, hu', fun hD => h ⟨mem_univ _, u, hu', hD⟩, hQ b u hu⟩,
          fun ⟨_, u', h1, h2, _⟩ ⟨_, u'', h3, h4⟩ => h2 (h1.unique h3 ▸ h4)⟩
    have hy' := mem_inv_of_bad (K := K) (F' := F') f P (fun b hb => (mem_filter.1 hb).2) hy
    rw [piKron_eq_blkPart P f, hPG, bdec_mul, ← mulVec_mulVec]
    exact slice_bdec_mem_of_idle hD hK hf G (fun b hb => (mem_filter.1 hb).2) hy' s
  | zero =>
    rw [bdec, Matrix.mul_zero, Matrix.zero_mul, zero_mulVec]
    exact Submodule.zero_mem _
  | add Z Z' _ _ h h' =>
    have e : bdec K.code (Z + Z') = bdec K.code Z + bdec K.code Z' := by
      simp only [bdec, Matrix.mul_add, Matrix.add_mul]
    rw [e, Matrix.add_mulVec]
    exact Submodule.add_mem _ h h'
  | smul a Z _ h =>
    rw [bdec, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec]
    exact Submodule.smul_mem _ a h

include hD hec hK in
/-- **Lemma 15.7 for one level, before a cut** (Gottesman, Section 15.8.3): from an arbitrary
initial state, a fault run on `F'` of the gadgets of the first `k` locations, followed by operators
on the blocks whose next location is faulty, is, in decoded coordinates and for every value `s` of
the syndromes, a fault run of the first `k` locations of `C` on `D`, if the first locations after
the cut have shapes that idle. -/
theorem slice_mem_prefOps {k : ℕ} (hk : k ≤ n + 2) (hQ : C.FirstIn (K.Idle Q) k)
    {w : ∀ x, A.Ov ((K.compile C).prog.sh x)} (hst : C.startSet ⊆ D) {ξ : (B × W → Lb) → ℂ}
    (hξ : ξ ∈ act ((K.compile C).prog.data.prefOps (· ∈ F') w
      ((List.finRange (K.nc C + 2)).take (K.cutPos C k))
      ((List.finRange (K.nc C + 2)).drop (K.cutPos C k)) (K.compile C).m0) ⊤) (s : B → Rb) :
    (fun l => (gd K.code (Equiv.refl (B × W)) *ᵥ ξ) (l, s)) ∈
      act (C.prog.data.prefOps (· ∈ D) (dvisC w) ((List.finRange (n + 2)).take k)
        ((List.finRange (n + 2)).drop k) C.m0) ⊤ := by
  have h := (K.cdata C).prefOps_comap (K.locE C) (F := Fc K C F') (F' := (· ∈ F'))
    (fun x => by rw [Fc, Equiv.symm_apply_apply]) (toC w)
    ((List.finRange (K.nc C + 2)).take (K.cutPos C k))
    ((List.finRange (K.nc C + 2)).drop (K.cutPos C k)) (C.m0, fun _ => K.s0)
  rw [K.take_cutPos C k, K.drop_cutPos C k, funext (toC_locE w)] at h
  have h1 := maps_range hD hec hK (toC w) ⊤ (C.m0, fun _ => K.s0) 0 k (by omega)
  rw [List.drop_zero, zero_add] at h1
  have hb : ∀ (N : Matrix (B × W → Lb) (B × W → Lb) ℂ) (x : (B × W → Lb) → ℂ),
      bdec K.code N *ᵥ (gd K.code (Equiv.refl (B × W)) *ᵥ x) =
        gd K.code (Equiv.refl (B × W)) *ᵥ (N *ᵥ x) := fun N x => by
    rw [mulVec_mulVec, mulVec_mulVec, bdec, Matrix.mul_assoc, gd_isometry, Matrix.mul_one]
  have h4 : ∀ N ∈ (K.compile C).prog.data.prefOps (· ∈ F') w
      ((List.finRange (K.nc C + 2)).take (K.cutPos C k))
      ((List.finRange (K.nc C + 2)).drop (K.cutPos C k)) (K.compile C).m0, ∀ x,
      (fun l => (gd K.code (Equiv.refl (B × W)) *ᵥ (N *ᵥ x)) (l, s)) ∈
        act (C.prog.data.prefOps (· ∈ D) (dvisC w) ((List.finRange (n + 2)).take k)
          ((List.finRange (n + 2)).drop k) C.m0) ⊤ := by
    intro N hN x
    have hN' := h.le hN
    clear hN
    unfold LocData.prefOps at hN'
    induction hN' using Submodule.mul_induction_on' with
    | mem_mul_mem Z hZ N₁ hN₁ =>
      rw [← hb, bdec_mul, ← mulVec_mulVec]
      have hy := h1 N₁ hN₁ _ (mem_inv_top hst (gd K.code (Equiv.refl (B × W)) *ᵥ x))
      have h5 := slice_bdec_jn_mem hD hK (fun b u hu => hQ b u hu) hZ hy s
      rw [act_act] at h5
      exact h5
    | add N _ N' _ h h' =>
      rw [Matrix.add_mulVec, mulVec_add]
      exact Submodule.add_mem _ h h'
  exact (act_le (J := (act _ ⊤).comap ({
    toFun := fun ξ l => (gd K.code (Equiv.refl (B × W)) *ᵥ ξ) (l, s)
    map_add' := fun ξ ξ' => funext fun l => congrFun (mulVec_add _ ξ ξ') (l, s)
    map_smul' := fun c ξ => funext fun l => congrFun (mulVec_smul _ c ξ) (l, s) } :
      ((B × W → Lb) → ℂ) →ₗ[ℂ] (B → Lb') → ℂ))).2 (fun N hN x _ => h4 N hN x) hξ

end OneLevel

section Decoder

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {A : Alphabet Lb}
  {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]
  {K : Kit A' A W Sc Rb} {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
  {C : ACircuit A' n B M Out} [DecidableEq Out] [Inhabited Lb] {t : ℕ} {fr' : A'.Sh → Bool}
  {Q : A.Sh → Prop}

omit [DecidableEq Out] in
/-- **Lemma 15.7 for one level, before a cut** (Gottesman, Section 15.8.3 with Section 13.5). Let
the kit be fault tolerant with the fragile shapes `fr'` for a code correcting `t` errors, the
gadgets of the fragile shapes having at least `t + 1` locations, and let the first locations of `C`
on every block, from the beginning and from the location `k` on, have shapes that idle. The decoder
`runDec` maps the fault runs on a fault path of the gadgets of the first `k` locations, from an
arbitrary initial state, to such fault runs of the first `k` locations of `C` on its bad
locations. -/
theorem isSpanDecoder_runDec_pref (hK : K.IsFTF t fr')
    (hsz : ∀ σ, fr' σ = true → t + 1 ≤ K.ng σ + 2) {k : ℕ} (hk : k ≤ n + 2)
    (h0 : C.FirstIn (K.Idle Q) 0) (hQ : C.FirstIn (K.Idle Q) k) :
    IsSpanDecoder ((K.compile C).prefSpan (K.cutPos C k)) (C.prefSpan k)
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
    · have h := slice_mem_prefOps hD hK.ec hG hk hQ subset_union_right (act_mono
        (LocData.prefOps_mono _ (fun i hi => union_subset_union_left h1 hi) _ _ _ _) le_rfl
          (hξ o')) s
      rw [h2, ← visR_decR, ← ho] at h
      exact (congrArg (· ∈ _) (funext fun l => ite_eq_left ho)).mpr h
    · exact (congrArg (· ∈ _) (funext fun l => ite_eq_right ho)).mpr (Submodule.zero_mem _)

omit [DecidableEq Out] [Inhabited Lb] in
/-- **The decoder writes the decoded record**: it maps a record of the simulation to its decoded
record. -/
theorem isRecDecoder_runDec_rec : IsRecDecoder (fun p => K.decR C p.1) Prod.fst (K.runDec C) := by
  refine ⟨sum_star_runDec, ?_⟩
  rintro ⟨o₁, σ⟩ ⟨⟨o, l⟩, ⟨o', s⟩⟩ h
  rw [runDec_apply] at h
  have ho : o = K.decR C o' := by
    by_contra hne
    exact h (ite_eq_right hne)
  rw [ite_eq_left ho] at h
  have ho' : o' = o₁ := by
    by_contra hne
    refine h ?_
    have h0 : (fun σ' => (Pi.single (o₁, σ) 1 : (K.compile C).Rec × (B × W → Lb) → ℂ) (o', σ')) =
        0 := funext fun σ' => Pi.single_eq_of_ne (fun e => hne (congrArg Prod.fst e)) _
    rw [h0, mulVec_zero]
    rfl
  subst ho'
  exact ho

omit [DecidableEq Out] [Inhabited Lb] in
/-- **The decoder intertwines a logical operator with its operator on the systems of the
blocks.** -/
theorem runDec_logOp (U : Matrix (B → Lb') (B → Lb') ℂ) (ξ : (K.compile C).Rec × (B × W → Lb) → ℂ) :
    K.runDec C (((1 : Matrix (K.compile C).Rec (K.compile C).Rec ℂ) ⊗ₖ K.logOp U) *ᵥ ξ) =
      actFst ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) (K.runDec C ξ) := by
  funext ⟨⟨o, l⟩, ⟨o', s⟩⟩
  have e1 : (fun σ => (((1 : Matrix (K.compile C).Rec (K.compile C).Rec ℂ) ⊗ₖ K.logOp U) *ᵥ ξ)
      (o', σ)) = K.logOp U *ᵥ fun σ => ξ (o', σ) :=
    funext fun σ => one_kronecker_mulVec_apply _ _ _ _
  have e2 : ∀ x : (B × W → Lb) → ℂ, gd K.code (Equiv.refl (B × W)) *ᵥ (K.logOp U *ᵥ x) =
      (U ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) *ᵥ (gd K.code (Equiv.refl (B × W)) *ᵥ x) := by
    intro x
    rw [mulVec_mulVec, mulVec_mulVec, logOp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gd_unitary,
      Matrix.one_mul]
  rw [runDec_apply, e1, e2]
  change _ = (((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) *ᵥ fun y => K.runDec C ξ (y, (o', s))) (o, l)
  rw [one_kronecker_mulVec_apply]
  split_ifs with ho
  · rw [kronecker_one_mulVec_apply]
    refine congrArg (fun z => (U *ᵥ z) l) (funext fun l' => ?_)
    rw [runDec_apply, ite_eq_left ho]
  · have e3 : (fun l' => K.runDec C ξ ((o, l'), (o', s))) = 0 :=
      funext fun l' => by rw [runDec_apply, ite_eq_right ho]; rfl
    rw [e3, mulVec_zero]
    rfl

end Decoder

end Level

section Seq

variable {Lb : ℕ → Type} [∀ m, Fintype (Lb m)] [∀ m, DecidableEq (Lb m)]
  {A : ∀ m, Alphabet (Lb m)} {W Sc Rb : ℕ → Type} [∀ m, Fintype (W m)] [∀ m, DecidableEq (W m)]
  [∀ m, Fintype (Rb m)] [∀ m, DecidableEq (Rb m)] [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)]
  [∀ m, DecidableEq (Sc m)] {Out : Type}
  (K : ∀ m, Kit (A (m + 1)) (A m) (W m) (Sc m) (Rb m))

/-- **The decoded record of the circuit**, from a record of its simulation by `L` levels. -/
noncomputable def decRSeq : ∀ L (s : KSpec (A L) Out), (levSeq K L s).circ.Rec → s.circ.Rec
  | 0, _, o => o
  | L + 1, s, o => (K L).decR s.circ (decRSeq L ((K L).ftSpec s) o)

variable {K} {fr : ∀ m, (A m).Sh → Bool} {t : ℕ}

/-- **One decoder of the simulation for the whole run and for the run before a cut** (Gottesman,
Lemma 15.7 and eq. (15.94), with Section 13.5). The shapes `Q` idle at every level. The decoder
maps the fault runs of the simulation with a logical operator inserted before the location `k`, and
the fault runs of the gadgets of the first `k` locations, to such fault runs of the circuit on the
bad locations, if the first locations of the circuit on its systems, from the beginning and from
the location `k` on, have shapes in `Q`. It writes the decoded record and intertwines every logical
operator with its operator on the physical systems. -/
theorem exists_seqDec_cut_pref [∀ m, Inhabited (Lb m)]
    (hK : ∀ m, (K m).IsFTF t (fr (m + 1)))
    (hsz : ∀ m σ, fr (m + 1) σ = true → t + 1 ≤ (K m).ng σ + 2) {Q : ∀ m, (A m).Sh → Prop}
    (hQ : ∀ m σ, Q (m + 1) σ → (K m).Idle (Q m) σ) :
    ∀ L (s : KSpec (A L) Out), ∃ (J : Type) (_ : Fintype J)
      (Dec : ((levSeq K L s).circ.Rec × ((levSeq K L s).B → Lb 0) → ℂ) →ₗ[ℂ]
        ((s.circ.Rec × (s.B → Lb L)) × J → ℂ)),
      (∀ (U : Matrix (s.B → Lb L) (s.B → Lb L) ℂ) (k : ℕ), k ≤ s.n + 2 →
        s.circ.FirstIn (Q L) 0 → s.circ.FirstIn (Q L) k →
          IsSpanDecoder ((levSeq K L s).circ.cutSpan (logSeq K L s U) (cutSeq K L s k))
            (s.circ.cutSpan U k) (badSeqF K fr t L s) (levSeq K L s).circ.readR s.circ.readR J
              Dec) ∧
      (∀ k : ℕ, k ≤ s.n + 2 → s.circ.FirstIn (Q L) 0 → s.circ.FirstIn (Q L) k →
          IsSpanDecoder ((levSeq K L s).circ.prefSpan (cutSeq K L s k))
            (s.circ.prefSpan k) (badSeqF K fr t L s) (levSeq K L s).circ.readR s.circ.readR J
              Dec) ∧
      IsRecDecoder (fun p => decRSeq K L s p.1) Prod.fst Dec ∧
      ∀ (U : Matrix (s.B → Lb L) (s.B → Lb L) ℂ) ξ,
        Dec (((1 : Matrix (levSeq K L s).circ.Rec (levSeq K L s).circ.Rec ℂ) ⊗ₖ
          logSeq K L s U) *ᵥ ξ) = actFst ((1 : Matrix s.circ.Rec s.circ.Rec ℂ) ⊗ₖ U) (Dec ξ)
  | 0, _ => ⟨Unit, inferInstance, idDec _, fun _ _ _ _ _ => IsSpanDecoder.refl _ _,
      fun _ _ _ _ => IsSpanDecoder.refl _ _, (IsSpanDecoder.refl (L := Unit)
        (fun _ => (⊥ : Submodule ℂ (_ → ℂ))) Prod.fst).isRec, fun _ _ => rfl⟩
  | L + 1, s => by
    classical
    obtain ⟨J, hJ, Dec, hcut, hpref, hrec, hlog⟩ :=
      exists_seqDec_cut_pref hK hsz hQ L ((K L).ftSpec s)
    refine ⟨(((K L).compile s.circ).Rec × (s.B → Rb L)) × J, inferInstance,
      compDec Dec ((K L).runDec s.circ), fun U k hk h0 hk' => ?_, fun k hk h0 hk' => ?_,
      hrec.comp ((K L).decR s.circ) (fun _ => rfl) isRecDecoder_runDec_rec,
      fun U ξ => compDec_actFst (hlog _) (runDec_logOp U) ξ⟩
    · have h0' : s.circ.FirstIn ((K L).Idle (Q L)) 0 := fun b j hj => hQ L _ (h0 b j hj)
      have hk'' : s.circ.FirstIn ((K L).Idle (Q L)) k := fun b j hj => hQ L _ (hk' b j hj)
      have h1 := firstIn_compile h0'
      rw [cutPos, List.take_zero, List.flatMap_nil, List.length_nil] at h1
      exact (hcut _ _ ((K L).cutPos_le s.circ k) h1 (firstIn_compile hk'')).comp
        (isSpanDecoder_runDec_cut (hK L) (hsz L) hk h0' hk'' U)
    · have h0' : s.circ.FirstIn ((K L).Idle (Q L)) 0 := fun b j hj => hQ L _ (h0 b j hj)
      have hk'' : s.circ.FirstIn ((K L).Idle (Q L)) k := fun b j hj => hQ L _ (hk' b j hj)
      have h1 := firstIn_compile h0'
      rw [cutPos, List.take_zero, List.flatMap_nil, List.length_nil] at h1
      exact (hpref _ ((K L).cutPos_le s.circ k) h1 (firstIn_compile hk'')).comp
        (isSpanDecoder_runDec_pref (hK L) (hsz L) hk h0' hk'')

end Seq

end Kit

end HilbertMB

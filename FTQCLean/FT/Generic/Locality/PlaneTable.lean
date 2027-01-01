/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.OfMeas
import FTQCLean.FT.Generic.Locality.PlanePath
import FTQCLean.FT.Generic.Locality.RouteTable

/-!
# Gadget tables on a square grid (Section 15.2.2)

The gadgets of a table are routed along the paths of ancillas of `KitPlane.exists_path`. If the
blocks of every gadget are at given positions of a connected set of the grid of blocks, every
location of the routed table acts on one qubit or on two neighbours of the square grid. With the
directions as labels the table is placed.

A kit with measurements for a code of one qubit needs gadgets for two neighbouring blocks only. Its
routed table replaces a circuit with gates between neighbours by such a circuit, so it can be
concatenated with itself.

## Main definitions

* `Kit.planeTable`: the gadget table routed on the square grid.
* `Kit.planeKit`: the routed table of a kit with measurements, with directions as labels.

## Main statements

* `Kit.exists_tag_placed_planeTable`: the routed table is placed.
* `Kit.planeKit_isFTF`, `Kit.planeKit_fragLocal`, `Kit.planeKit_inTimeSteps`, `Kit.planeKit_placed`:
  **the routed kit is a fault-tolerant, self-similar kit with gates between neighbours only**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.2.2, Figure 15.2; Definitions 10.1, 10.5.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip Geometry

/-! ### Locations on neighbours -/

namespace KitPlane

open Kit KitMeas KitRoute MemTower SteaneKit

section Loc

variable {V W Bc : Type} {st : W → ℕ × ℕ}

/-- A location acts on one qubit or on two neighbours. -/
def LocNbr (st : W → ℕ × ℕ) (k : MLoc W Bc) : Prop :=
  ∀ x y, k = .cnot x y → GridAdj (st x) (st y)

/-- **The systems of a location on neighbours have the relative positions of a direction.** -/
theorem exists_dir_posOf {u : Prop} {l : ℕ} {k : MLoc W Bc} (h : InjOK u (opOf l k))
    (h' : CxNe (opOf l k)) (hk : LocNbr st k) :
    ∃ (d : Fin 4) (o : ℕ × ℕ), ∀ a, st (posOf (opOf l k) h h' a) = o + dirPos d a.val := by
  cases k with
  | cnot x y =>
    obtain ⟨d, o, h1, h2⟩ := exists_dirPos (hk x y rfl)
    refine ⟨d, o, fun a => ?_⟩
    match a with
    | (0 : Fin 2) => exact h1
    | (1 : Fin 2) => exact h2
  | idle x => exact ⟨0, st x, fun a => match a with | (0 : Fin 1) => rfl⟩
  | had x => exact ⟨0, st x, fun a => match a with | (0 : Fin 1) => rfl⟩
  | prep0 x => exact ⟨0, st x, fun a => match a with | (0 : Fin 1) => rfl⟩
  | prepT x => exact ⟨0, st x, fun a => match a with | (0 : Fin 1) => rfl⟩
  | phase x j => exact ⟨0, st x, fun a => match a with | (0 : Fin 1) => rfl⟩
  | cphase c x j => exact ⟨0, st x, fun a => match a with | (0 : Fin 1) => rfl⟩
  | meas x => exact ⟨0, st x, fun a => match a with | (0 : Fin 1) => rfl⟩
  | pauli x f g => exact ⟨0, st x, fun a => match a with | (0 : Fin 1) => rfl⟩

/-- Wait locations do not change the neighbours. -/
theorem locNbr_fill [DecidableEq W] {C : Type} [DecidableEq C] [Fintype C] {p : W → C} {rep : C → W}
    {D : ℕ} {P : List (MLoc W Bc)} (h : ∀ k ∈ P, LocNbr st k) :
    ∀ k ∈ KitWait.fill p rep D P, LocNbr st k := fun k hk x y hxy => by
  rcases KitWait.mem_fill hk with ⟨a, rfl⟩ | ⟨k₀, h₀, rfl⟩
  · exact nomatch hxy
  · refine h k₀ h₀ x y ?_
    cases k₀ with
    | cnot a b => exact hxy
    | _ => exact nomatch hxy

/-- **The locations of a routed list act on neighbours** if the paths run through neighbours. -/
theorem locNbr_route {ι : V ↪ W} {path : V → V → List W} {D : ℕ}
    (hc : ∀ a b, (ι b :: path a b ++ [ι a]).IsChain fun u v => GridAdj (st u) (st v))
    (P : List (MLoc V Bc)) : ∀ k ∈ route ι path D P, LocNbr st k := fun k hk x y hxy => by
  rcases mem_route hk with ⟨a, rfl⟩ | ⟨k₀, -, hc₀, rfl⟩ | ⟨a, b, x', y', -, rfl, hi⟩
  · exact nomatch hxy
  · cases k₀ with
    | cnot a b => exact absurd rfl (hc₀ a b)
    | _ => exact nomatch hxy
  · cases hxy
    have h1 := (hc a b).infix hi
    exact Geometry.GridAdj.symm (List.isChain_cons_cons.1 h1).1

end Loc

/-! ### The paths of a table -/

section Paths

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {m : ℕ} (e : V ≃ Fin m)

/-- **A path of ancillas between two qubits of a connected set of blocks.** -/
noncomputable def pathB {B : Type} {bs : B → ℕ × ℕ}
    (hconn : ∀ b b', Relation.ReflTransGen (fun b b' => GridAdj (bs b) (bs b')) b b')
    (x y : B × V) : List (B × (V ⊕ V × Fin 3)) := (exists_path (e := e) hconn x y).choose

omit [Fintype V] [DecidableEq V] in
/-- The path consists of different ancillas. -/
theorem pathB_spec {B : Type} {bs : B → ℕ × ℕ}
    (hconn : ∀ b b', Relation.ReflTransGen (fun b b' => GridAdj (bs b) (bs b')) b b')
    (x y : B × V) : (pathB e hconn x y).Nodup ∧
      ∀ z ∈ pathB e hconn x y, z ∉ Set.range (dataEmb B V (V × Fin 3)) := by
  obtain ⟨h1, h2, -⟩ := (exists_path (e := e) hconn x y).choose_spec
  refine ⟨h1, fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := h2 z hz
  obtain ⟨b, w⟩ := z
  obtain rfl : w = .inr a := ha
  exact inr_notMem_range b a

omit [Fintype V] [DecidableEq V] in
/-- The path runs through neighbours. -/
theorem isChain_pathB {B : Type} {bs : B → ℕ × ℕ}
    (hconn : ∀ b b', Relation.ReflTransGen (fun b b' => GridAdj (bs b) (bs b')) b b')
    (x y : B × V) : (dataEmb B V (V × Fin 3) y :: pathB e hconn x y ++
      [dataEmb B V (V × Fin 3) x]).IsChain
        fun u v => GridAdj (wireSite e bs u) (wireSite e bs v) :=
  (exists_path (e := e) hconn x y).choose_spec.2.2

omit [DecidableEq V] in
/-- The length of the path. -/
theorem length_pathB_le {B : Type} [Fintype B] {bs : B → ℕ × ℕ}
    (hconn : ∀ b b', Relation.ReflTransGen (fun b b' => GridAdj (bs b) (bs b')) b b')
    (x y : B × V) :
    (pathB e hconn x y).length ≤ Fintype.card B * Fintype.card (V ⊕ V × Fin 3) := by
  classical
  exact (pathB_spec e hconn x y).1.length_le_card.trans_eq (Fintype.card_prod _ _)

/-- One block is connected. -/
theorem conn_unit (b b' : Unit) : Relation.ReflTransGen
    (fun _ _ : Unit => GridAdj ((0, 0) : ℕ × ℕ) (0, 0)) b b' := .refl

/-- **A path of ancillas between two qubits of a block.** -/
noncomputable def path1 (a b : V) : List (V ⊕ V × Fin 3) :=
  (pathB e conn_unit ((), a) ((), b)).map Prod.snd

omit [Fintype V] [DecidableEq V] in
/-- The path in a block consists of different ancillas. -/
theorem path1_spec (a b : V) : (path1 e a b).Nodup ∧
    ∀ z ∈ path1 e a b, z ∉ Set.range (Function.Embedding.inl : V ↪ V ⊕ V × Fin 3) := by
  obtain ⟨h1, h2⟩ := pathB_spec e conn_unit ((), a) ((), b)
  refine ⟨h1.map fun x y h => Prod.ext rfl h, fun z hz => ?_⟩
  obtain ⟨⟨⟨⟩, w⟩, hw, rfl⟩ := List.mem_map.1 hz
  rintro ⟨v, hv⟩
  exact h2 _ hw ⟨((), v), Prod.ext rfl hv⟩

omit [Fintype V] [DecidableEq V] in
/-- The path in a block runs through neighbours. -/
theorem isChain_path1 (a b : V) : ((Function.Embedding.inl : V ↪ V ⊕ V × Fin 3) b ::
    path1 e a b ++ [(Function.Embedding.inl : V ↪ V ⊕ V × Fin 3) a]).IsChain
      fun u v => GridAdj (cellSite e u) (cellSite e v) := by
  have h := isChain_pathB e conn_unit ((), a) ((), b)
  have h1 : ∀ w, wireSite e (fun _ : Unit => (0, 0)) w = cellSite e w.2 := fun w => by
    simp [wireSite, blockSite]
  simp only [h1] at h
  have h2 := List.isChain_map_of_isChain (S := fun u v => GridAdj (cellSite e u)
    (cellSite e v)) Prod.snd (fun _ _ h => h) h
  rwa [List.map_append, List.map_cons] at h2

omit [DecidableEq V] in
/-- The length of the path in a block. -/
theorem length_path1_le (a b : V) :
    (path1 e a b).length ≤ Fintype.card (V ⊕ V × Fin 3) := by
  have h := length_pathB_le e conn_unit ((), a) ((), b)
  rwa [Fintype.card_unit, Nat.one_mul, ← List.length_map (f := Prod.snd)] at h

end Paths

end KitPlane

/-! ### The table -/

namespace Kit

open KitMeas KitRoute KitCode KitPlane KitWait SteaneKit

section Table

variable {A' : Alphabet F2} {V Rq : Type} [Fintype V] [DecidableEq V] [Fintype Rq] [DecidableEq Rq]
  {t : ℕ} {u : Prop} {Rd : Type} (rdL : F2 → Rd) (Cq : BlockCode (V → F2) F2 Rq)
  (rdW : (V → Rd) → A'.Rd) (hrd : ∀ l s σ, Cq.D (l, s) σ ≠ 0 → rdW (rdL ∘ σ) = A'.rdL l) {L : ℕ}
  (hL1 : 1 ≤ L) {ecP : List (MLoc V Empty)} (hec : Fits u ecP)
  {sh : ∀ σ : A'.Sh, List (MLoc (Fin (A'.ar σ) × V) (Fin 2))} (hsh : ∀ σ, Fits u (sh σ))
  (par : ∀ σ, A'.P σ → Fin 2 → F2) (lab : ∀ σ, (ℕ → F2) → A'.O σ) (h0 : ∀ σ, 0 < A'.ar σ)
  (amax : ℕ) (har : ∀ σ, A'.ar σ ≤ amax) [Nonempty V] {m : ℕ} (e : V ≃ Fin m)
  {bs : ∀ σ, Fin (A'.ar σ) → ℕ × ℕ}
  (hconn : ∀ σ c c', Relation.ReflTransGen (fun c c' => GridAdj (bs σ c) (bs σ c')) c c')

/-- The number of locations of a routed location. -/
def planeD (V : Type) [Fintype V] (amax : ℕ) : ℕ :=
  4 * (amax * Fintype.card (V ⊕ V × Fin 3)) + 2

/-- **The gadget table routed on the square grid** (Gottesman, Section 15.2.2): the blocks of the
gadget of a shape `σ` are at the positions `bs σ` of the grid of blocks, which are connected. -/
noncomputable def planeTable : Kit A' (alph u rdL) (V ⊕ V × Fin 3)
    (Fin (amax * waitLen (planeD V amax * L) (Fintype.card (V ⊕ V × Fin 3))) → F2)
      (Rq × (V × Fin 3 → F2)) :=
  routeTable rdL Cq rdW hrd hL1 hec hsh par lab h0 amax har (path1_spec e)
    (fun σ => pathB_spec e (hconn σ)) (D := planeD V amax) (Nat.le_add_left 1 _)

/-- **The routed table is placed** with directions as labels. -/
theorem exists_tag_placed_planeTable :
    ∃ te tg, ((planeTable rdL Cq rdW hrd hL1 hec hsh par lab h0 amax har e hconn).tag te tg).Placed
      bs (dirBs (alph u rdL)) (2 * m) 2 (cellSite e) := by
  refine exists_tag_placed _ (cellSite_injective e) (cellSite_lt e) (fun i => ?_) fun σ i => ?_
  · exact exists_dir_posOf _ (cxNe_getL (fits_fill (fits_route (path1_spec e) hec)) _ i)
      (locNbr_fill (locNbr_route (isChain_path1 e) _) _ (getL_mem _ _))
  · exact exists_dir_posOf (st := wireSite e (bs σ)) _
      (cxNe_getL (fits_fill (fits_route (pathB_spec e (hconn σ)) (hsh σ))) _ i)
      (locNbr_fill (locNbr_route (isChain_pathB e (hconn σ)) _) _ (getL_mem _ _))

variable (ha : 1 ≤ amax)

include ha in
omit [DecidableEq V] in
/-- The room for the paths in a block. -/
theorem path1_le_planeD (a b : V) : 4 * (path1 e a b).length + 2 ≤ planeD V amax := by
  classical
  have h1 := length_path1_le e a b
  have h2 := Nat.le_mul_of_pos_left (Fintype.card (V ⊕ V × Fin 3)) ha
  rw [planeD]
  omega

include har in
omit [DecidableEq V] in
/-- The room for the paths in the blocks of a gadget. -/
theorem pathB_le_planeD (σ : A'.Sh) (a b : Fin (A'.ar σ) × V) :
    4 * (pathB e (hconn σ) a b).length + 2 ≤ planeD V amax := by
  classical
  have h1 := length_pathB_le e (hconn σ) a b
  have h2 := Nat.mul_le_mul_right (Fintype.card (V ⊕ V × Fin 3)) (har σ)
  rw [Fintype.card_fin] at h1
  rw [planeD]
  omega

variable {pass : ℕ → Rq → Prop} [∀ r x, Decidable (pass r x)]
  (hf : ∀ r, Cq.filt r = diagonal fun x => if pass r x then 1 else 0)
  (hm : ∀ r r' x, r ≤ r' → pass r x → pass r' x) {fr : A'.Sh → Bool}

include hf hm ha in
/-- **The table routed on the square grid is fault tolerant** (Gottesman, Section 15.2.2 and
Definition 10.5), under the conditions of `Kit.routeTable_isFTF`. -/
theorem planeTable_isFTF
    (hw : ∀ {B : Type} [Fintype B] [DecidableEq B] (r : B → ℕ) (F : Finset V),
      (∀ b, r b + #F ≤ t) → ∀ ρ : B → Rq, (∀ b, pass (r b) (ρ b)) →
        ∀ M : Matrix (B × V → F2) (B × V → F2) ℂ,
          Matrix.IsSupportedOn (X := fun _ : B × V => F2) M (univ ×ˢ F) →
            M * encCol Cq ρ ∈ outs Cq pass (fun b => r b + #F) {1})
    (hL : ∀ σ, (sh σ).length ≤ L)
    (hg : ∀ (σ : A'.Sh) (q : A'.P σ) (r : Fin (A'.ar σ) → ℕ) (s : ℕ), (fr σ = true → s = 0) →
      ∑ b, r b + s ≤ t → ∀ ρ : Fin (A'.ar σ) → Rq, (∀ b, pass (r b) (ρ b)) → ∀ (r' : ℕ → F2)
        (M : Matrix (Fin (A'.ar σ) × V → F2) (Fin (A'.ar σ) × V → F2) ℂ),
          MRun id (par σ q) 0 (sh σ) s 0 r' M → M * encCol Cq ρ ∈
            outs Cq pass (fun _ => ∑ b, r b + s) {A'.gate σ q (lab σ r')})
    (heL : ecP.length ≤ L)
    (he : ∀ s ≤ t, ∀ (r' : ℕ → F2) (M : Matrix (V → F2) (V → F2) ℂ), MRun id 0 0 ecP s 0 r' M →
      ∀ ρ, M * enc1 Cq ρ ∈ outs1 Cq pass s Set.univ ∧
        ∀ r, r + s ≤ t → pass r ρ → M * enc1 Cq ρ ∈ outs1 Cq pass s {1}) :
    (planeTable rdL Cq rdW hrd hL1 hec hsh par lab h0 amax har e hconn).IsFTF t fr :=
  routeTable_isFTF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf hm (path1_le_planeD amax e ha)
    (pathB_le_planeD amax har e hconn) ha hw hL hg heL he

/-- **The magic state is prepared at most once in a gadget** of the table routed on the square grid,
and only in the gadgets of the fragile shapes. -/
theorem planeTable_fragLocal (he : ∀ a, .prepT a ∉ ecP)
    (hs : ∀ σ, fr σ = false → ∀ a, .prepT a ∉ sh σ)
    (h1 : ∀ σ {i j : ℕ} {a b : Fin (A'.ar σ) × V}, (sh σ)[i]? = some (.prepT a) →
      (sh σ)[j]? = some (.prepT b) → i = j) :
    (planeTable rdL Cq rdW hrd hL1 hec hsh par lab h0 amax har e hconn).FragLocal fr isInj :=
  routeTable_fragLocal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pathB_le_planeD amax har e hconn) he hs h1

include ha in
/-- **The gadgets of the table routed on the square grid run in time steps with every qubit in a
location** (Gottesman, Definition 10.1). -/
theorem planeTable_inTimeSteps (hL : ∀ σ, (sh σ).length ≤ L) :
    (planeTable rdL Cq rdW hrd hL1 hec hsh par lab h0 amax har e hconn).InTimeSteps id :=
  routeTable_inTimeSteps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pathB_le_planeD amax har e hconn) ha hL

end Table

/-! ### The kits with measurements -/

section Meas

/-- The blocks of a location between neighbours are connected. -/
theorem conn_dirBs {u : Prop} {Rd : Type} {rdL : F2 → Rd} (σ : ((alph u rdL).tag (Fin 4)).Sh)
    (c c' : Fin (((alph u rdL).tag (Fin 4)).ar σ)) : Relation.ReflTransGen
      (fun c c' => GridAdj (dirBs (alph u rdL) σ c) (dirBs (alph u rdL) σ c')) c c' := by
  by_cases h : c = c'
  · rw [h]
  · refine .single ?_
    have h1 : c.val < 2 := c.isLt.trans_le (ar_le_two σ.1)
    have h2 : c'.val < 2 := c'.isLt.trans_le (ar_le_two σ.1)
    have h3 : c.val ≠ c'.val := fun h' => h (Fin.ext h')
    simp only [dirBs]
    generalize σ.2 = d
    generalize c.val = a at h1 h3
    generalize c'.val = b at h2 h3
    fin_cases d <;> simp only [dirPos, GridAdj, true_and] <;> omega

variable {t : ℕ} (K : MeasKit t) (u : Prop) {Rd : Type} (rdL : F2 → Rd)
  (rdW : (K.A → Rd) → Rd) (hrd : ∀ l s σ, K.code.D (l, s) σ ≠ 0 → rdW (rdL ∘ σ) = rdL l)
  [Nonempty K.A]

/-- The gadget table of a kit with measurements routed on the square grid, for gadgets on two
neighbouring blocks. -/
noncomputable def planeMeas : Kit ((alph u rdL).tag (Fin 4)) (alph u rdL) (K.A ⊕ K.A × Fin 3)
    (Fin (2 * waitLen (planeD K.A 2 * (2 * K.L)) (Fintype.card (K.A ⊕ K.A × Fin 3))) → F2)
      (K.Rq × (K.A × Fin 3 → F2)) :=
  planeTable (A' := (alph u rdL).tag (Fin 4)) rdL K.code rdW hrd (L := 2 * K.L) (one_le_length K)
    (fits_ecP K u) (sh := fun σ => shP (u := u) K σ.1) (fun σ => shP_fits K σ.1)
    (fun σ => par σ.1) (fun σ => lab K σ.1) (fun σ => ar_pos σ.1) 2 (fun σ => ar_le_two σ.1)
    (Fintype.equivFin K.A) conn_dirBs

/-- **The routed kit** (Gottesman, Section 15.2.2, Figure 15.2): the gadget table of a kit with
measurements for a code of one qubit, routed on the square grid. The input and the output are
circuits with gates between neighbours, the labels of the locations being the directions. -/
noncomputable def planeKit : Kit ((alph u rdL).tag (Fin 4)) ((alph u rdL).tag (Fin 4))
    (K.A ⊕ K.A × Fin 3)
      (Fin (2 * waitLen (planeD K.A 2 * (2 * K.L)) (Fintype.card (K.A ⊕ K.A × Fin 3))) → F2)
        (K.Rq × (K.A × Fin 3 → F2)) :=
  (planeMeas K u rdL rdW hrd).tag (exists_tag_placed_planeTable _ _ _ _ _ _ _ _ _ _ _ _ _ _).choose
    (exists_tag_placed_planeTable _ _ _ _ _ _ _ _ _ _ _ _ _ _).choose_spec.choose

/-- **The routed kit is placed on the square grid**: every location of its gadgets acts on
neighbours. -/
theorem planeKit_placed : (planeKit K u rdL rdW hrd).Placed (dirBs (alph u rdL))
    (dirBs (alph u rdL)) (2 * Fintype.card K.A) 2 (cellSite (Fintype.equivFin K.A)) :=
  (exists_tag_placed_planeTable _ _ _ _ _ _ _ _ _ _ _ _ _ _).choose_spec.choose_spec

/-- **The routed kit is fault tolerant** (Gottesman, Definition 10.5), the gadget of the magic state
being correct without faults. -/
theorem planeKit_isFTF : (planeKit K u rdL rdW hrd).IsFTF t fun σ => isInj σ.1 := by
  refine IsFTF.tag (planeTable_isFTF _ _ _ _ _ _ _ _ _ _ _ _ _ _ one_le_two K.filt_eq K.pass_mono
    K.waits (fun σ => length_shP_le K σ.1) (fun σ q r s hT hs ρ hρ r' M h => ?_)
    (K.ecP_length.trans (by omega)) (K.ec_sim 0))
  exact shP_sim K σ.1 q r s hT hs ρ hρ r' M (by rwa [Prod.map_id])

/-- **The magic state is prepared at most once in a gadget of the routed kit**, and only in its own
gadget. -/
theorem planeKit_fragLocal : (planeKit K u rdL rdW hrd).FragLocal (fun σ => isInj σ.1)
    fun σ => isInj σ.1 :=
  FragLocal.tag (planeTable_fragLocal _ _ _ _ _ _ _ _ _ _ _ _ _ _ K.ecP_prepT
    (fun σ => prepT_notMem_shP K σ.1) fun σ => shP_unique K σ.1)

/-- **The gadgets of the routed kit run in time steps with every qubit in a location** (Gottesman,
Definition 10.1). -/
theorem planeKit_inTimeSteps : (planeKit K u rdL rdW hrd).InTimeSteps id :=
  InTimeSteps.tag (planeTable_inTimeSteps _ _ _ _ _ _ _ _ _ _ _ _ _ _ one_le_two
    fun σ => length_shP_le K σ.1)

end Meas

end Kit

end HilbertMB

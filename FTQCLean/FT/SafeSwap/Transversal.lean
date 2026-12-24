/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GeneralCode.CSSProtocol
import FTQCLean.FT.SafeSwap.Route

/-!
# Transversal gates between two blocks with nearest-neighbour gates, by safe SWAPs

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 15.2.1 and 15.2.2: blocks of a code are stored side by side on a line, and a transversal
gate between two of them is done by moving the qubits next to each other with safe SWAPs.

The nearest-neighbour gadget of `FTQCLean.FT.SafeSwap.Route` is applied to the transversal gate
gadget: one two-qubit gate `M i` for every position `i` of the code, between the qubits `i` of the
blocks `b₁` and `b₂`. With wait locations it satisfies the gate propagation and correctness
properties (Proposition 11.1): every location lies in one position, so `s` faulty locations change
the gates of at most `s` positions (`isFTWithWaits_transversal`). So the gate has a fault-tolerant
realization on two lines of qubits offset by half a site (`transversal_strip`), for every code and
every arrangement of the blocks on the line, in particular the transversal `CNOT` of every CSS code
(`transversalCX_strip`), and on two rows of the square lattice (`transversal_grid`).

## Main definitions

* `blocksIn`, `blocksOut`: the qubits of the blocks on the columns given by a bijection `col`.
* `transversalGates`: the gates of a transversal two-block gate.

## Main statements

* `isFTWithWaits_transversal`: a transversal two-block gate with wait locations is fault tolerant.
* `transversal_strip`, `transversal_grid`, `transversalCX_strip`: **fault-tolerant transversal gates
  with nearest-neighbour gates**, for arbitrary faults, also with a persistent environment.
-/

open Finset Matrix NearestNeighbor PersistentEnv
open QCode (transversalOp transversalOp_apply transversalOp_mul transversalOp_one blockEnc)

namespace SafeSwap

variable {B ι : Type} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι] {m : ℕ}

/-! ### Blocks on a line of qubits -/

/-- The configuration of the blocks, the qubit `i` of the block `b` being at the column
`col (b, i)`. -/
def blocksEquiv (col : B × ι ≃ Fin m) : (Fin m → F2) ≃ (B → ι → F2) :=
  (col.symm.arrowCongr (Equiv.refl F2)).trans (Equiv.curry B ι F2)

omit [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι] in
theorem blocksEquiv_apply (col : B × ι ≃ Fin m) (x : Fin m → F2) (b : B) (i : ι) :
    blocksEquiv col x b i = x (col (b, i)) :=
  rfl

/-- **The input map of the blocks**: their qubits put at their columns. -/
def blocksIn (col : B × ι ≃ Fin m) : Matrix (Fin m → F2) (B → ι → F2) ℂ :=
  (1 : Matrix (B → ι → F2) (B → ι → F2) ℂ).submatrix (blocksEquiv col) id

/-- **The output map of the blocks**: their qubits read at their columns. -/
def blocksOut (col : B × ι ≃ Fin m) : Matrix (B → ι → F2) (Fin m → F2) ℂ :=
  (1 : Matrix (B → ι → F2) (B → ι → F2) ℂ).submatrix id (blocksEquiv col)

/-- The operators on the line of qubits as operators on the blocks. -/
noncomputable def onBlocks (col : B × ι ≃ Fin m) :
    Matrix (Fin m → F2) (Fin m → F2) ℂ ≃ₐ[ℂ] Matrix (B → ι → F2) (B → ι → F2) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (blocksEquiv col)

theorem onBlocks_apply (col : B × ι ≃ Fin m) (M : Matrix (Fin m → F2) (Fin m → F2) ℂ)
    (σ τ : B → ι → F2) :
    onBlocks col M σ τ = M ((blocksEquiv col).symm σ) ((blocksEquiv col).symm τ) :=
  rfl

theorem blocksOut_mul_mul_blocksIn (col : B × ι ≃ Fin m)
    (M : Matrix (Fin m → F2) (Fin m → F2) ℂ) :
    blocksOut col * M * blocksIn col = onBlocks col M := by
  rw [blocksOut, blocksIn, Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
  rfl

/-- The columns of the position `i` of the blocks. -/
def position (col : B × ι ≃ Fin m) (i : ι) : Finset (Fin m) :=
  Finset.univ.filter fun w => (col.symm w).2 = i

/-- A configuration of the qubits at the position `i`, zero elsewhere. -/
def atPosition (col : B × ι ≃ Fin m) (i : ι) (p : B → F2) (w : Fin m) : F2 :=
  if (col.symm w).2 = i then p (col.symm w).1 else 0

/-- **An operator on the qubits at one position is transversal**, the identity at the other
positions. -/
theorem onBlocks_of_isSupportedOn (col : B × ι ≃ Fin m) {i : ι}
    {M : Matrix (Fin m → F2) (Fin m → F2) ℂ} (hM : M.IsSupportedOn (position col i)) :
    onBlocks col M = transversalOp (X := fun _ : ι => F2) (Function.update (fun _ => 1) i
      (Matrix.of fun p q => M (atPosition col i p) (atPosition col i q))) := by
  have hz : ∀ (σ : B → ι → F2) (w : Fin m),
      (blocksEquiv col).symm σ w = σ (col.symm w).1 (col.symm w).2 := fun σ w => rfl
  ext σ τ
  rw [onBlocks_apply, transversalOp_apply]
  by_cases h : ∀ j, j ≠ i → (fun b => σ b j) = fun b => τ b j
  · rw [Finset.prod_eq_single i (fun j _ hj => ?_) fun h' => absurd (Finset.mem_univ i) h',
      Function.update_self, of_apply]
    · refine hM.2 _ _ _ _ (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_) fun w hw => ?_
      · rw [hz, atPosition, ite_eq_left (Finset.mem_filter.mp hw).2, (Finset.mem_filter.mp hw).2]
      · rw [hz, atPosition, ite_eq_left (Finset.mem_filter.mp hw).2, (Finset.mem_filter.mp hw).2]
      · rw [hz, hz]
        exact congrFun (h _ fun h' => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h'⟩)) _
      · have h' : (col.symm w).2 ≠ i := fun h' =>
          hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h'⟩)
        rw [atPosition, atPosition, ite_eq_right h', ite_eq_right h']
    · rw [Function.update_of_ne hj, Matrix.one_apply, ite_eq_left (h j hj)]
  · push Not at h
    obtain ⟨j, hj, hne⟩ := h
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
      rw [Function.update_of_ne hj, Matrix.one_apply, ite_eq_right hne])]
    refine hM.apply_eq_zero (v := col (b, j)) (fun h' => hj ?_) ?_
    · have := (Finset.mem_filter.mp h').2
      rwa [Equiv.symm_apply_apply] at this
    · rw [hz, hz, Equiv.symm_apply_apply]
      exact hb

/-- A gate on two qubits is supported on them. -/
theorem isSupportedOn_twoSite {Q : Type*} [Fintype Q] [DecidableEq Q] (u v : Q)
    (G : Matrix (F2 × F2) (F2 × F2) ℂ) : (twoSite u v G).IsSupportedOn {u, v} := by
  refine ⟨fun σ τ ⟨w, hw, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    rw [twoSite, of_apply, ite_eq_right fun h => hne (h w hw.1 hw.2)]
  · have hu : u ∈ ({u, v} : Finset Q) := Finset.mem_insert_self _ _
    have hv : v ∈ ({u, v} : Finset Q) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    have hn : ∀ k, k ≠ u → k ≠ v → k ∉ ({u, v} : Finset Q) := fun k h1 h2 => by simp [h1, h2]
    rw [twoSite, of_apply, of_apply, ite_eq_left fun k hk hk' => h3 k (hn k hk hk'),
      ite_eq_left fun k hk hk' => h4 k (hn k hk hk'), h1 u hu, h1 v hv, h2 u hu, h2 v hv]

/-- **A gate between the qubits `i` of two blocks is transversal**, with the gate on the two blocks
at the position `i`. -/
theorem onBlocks_twoSite (col : B × ι ≃ Fin m) (b₁ b₂ : B) (i : ι)
    (G : Matrix (F2 × F2) (F2 × F2) ℂ) :
    onBlocks col (twoSite (col (b₁, i)) (col (b₂, i)) G) =
      transversalOp (X := fun _ : ι => F2)
        (Function.update (fun _ => 1) i (twoSite b₁ b₂ G)) := by
  rw [onBlocks_of_isSupportedOn col (i := i) ((isSupportedOn_twoSite _ _ G).mono ?_)]
  · congr 2
    ext p q
    simp only [of_apply, twoSite, atPosition, Equiv.symm_apply_apply, ite_true]
    refine if_congr ⟨fun h b hb hb' => ?_, fun h w hw hw' => ?_⟩ rfl rfl
    · have := h (col (b, i)) (fun h' => hb (congrArg Prod.fst (col.injective h')))
        fun h' => hb' (congrArg Prod.fst (col.injective h'))
      simpa using this
    · by_cases hi : (col.symm w).2 = i
      · rw [ite_eq_left hi, ite_eq_left hi]
        refine h _ (fun h' => hw ?_) fun h' => hw' ?_
        · rw [← h', ← hi, Prod.mk.eta, Equiv.apply_symm_apply]
        · rw [← h', ← hi, Prod.mk.eta, Equiv.apply_symm_apply]
      · rw [ite_eq_right hi, ite_eq_right hi]
  · intro w hw
    rw [Finset.mem_insert, Finset.mem_singleton] at hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
    rcases hw with rfl | rfl <;> rw [Equiv.symm_apply_apply]

/-! ### Transversal gates with wait locations -/

/-- **The gates of a transversal gate between the blocks `b₁` and `b₂`**, the gate `M i` on the
qubits `i` of the two blocks, for the positions `i` of the list `ord`, in this order. -/
def transversalGates (col : B × ι ≃ Fin m) (b₁ b₂ : B) (M : ι → Matrix (F2 × F2) (F2 × F2) ℂ)
    (ord : List ι) : List (Gate2 (Fin m)) :=
  ord.map fun i => ⟨col (b₁, i), col (b₂, i), M i⟩

/-- The positions of a location seen from the data. -/
def positions (col : B × ι ≃ Fin m) : Seen (Fin m) → Finset ι
  | Sum.inl o => o.toFinset.image fun w => (col.symm w).2
  | Sum.inr g => {(col.symm g.a).2}

omit [Fintype B] [DecidableEq B] [Fintype ι] in
theorem card_positions_le (col : B × ι ≃ Fin m) : ∀ s : Seen (Fin m), #(positions col s) ≤ 1
  | Sum.inl none => by simp [positions]
  | Sum.inl (some w) => by simp [positions]
  | Sum.inr g => by simp [positions]

/-- The gate of a location seen from the data at the position `i`. -/
def gateAt (col : B × ι ≃ Fin m) (b₁ b₂ : B) : Seen (Fin m) → ι → Matrix (B → F2) (B → F2) ℂ
  | Sum.inl _, _ => 1
  | Sum.inr g, i => if i = (col.symm g.a).2 then twoSite b₁ b₂ g.G else 1

/-- An ideal location of a transversal gate is a transversal operator. -/
theorem onBlocks_seenGate (col : B × ι ≃ Fin m) (b₁ b₂ : B)
    {M : ι → Matrix (F2 × F2) (F2 × F2) ℂ} {ord : List ι} : ∀ {s : Seen (Fin m)},
    (∀ g, s = Sum.inr g → g ∈ transversalGates col b₁ b₂ M ord) →
    onBlocks col (seenGate s) =
      transversalOp (X := fun _ : ι => F2) (gateAt col b₁ b₂ s)
  | Sum.inl _, _ => (map_one (onBlocks col)).trans transversalOp_one.symm
  | Sum.inr g, hs => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp (hs g rfl)
    refine (onBlocks_twoSite col b₁ b₂ j (M j)).trans (congrArg _ (funext fun i => ?_))
    simp only [gateAt, Equiv.symm_apply_apply, Function.update_apply]

/-- **One location of a transversal gate with a Pauli fault on its qubits** is a transversal
operator, up to a scalar, with the ideal gate at every position other than its own. -/
theorem exists_onBlocks_location (col : B × ι ≃ Fin m) (b₁ b₂ : B)
    {M : ι → Matrix (F2 × F2) (F2 × F2) ℂ} {ord : List ι} {s : Seen (Fin m)}
    (hs : ∀ g, s = Sum.inr g → g ∈ transversalGates col b₁ b₂ M ord) {P : Pauli (Fin m)}
    (hP : P.support ⊆ seenSupp s) :
    ∃ (c : ℂ) (W : ι → Matrix (B → F2) (B → F2) ℂ),
      onBlocks col (Pauli.toMatrix P * seenGate s) =
        c • transversalOp (X := fun _ : ι => F2) W ∧
      ∀ i ∉ positions col s, W i = gateAt col b₁ b₂ s i := by
  have hPS := (Pauli.isSupportedOn_toMatrix P).mono hP
  rcases s with (_ | w) | g
  · obtain ⟨c, hc⟩ := (hPS.mono (by simp [seenSupp])).exists_eq_smul_one_of_empty
    refine ⟨c, fun _ => 1, ?_, fun _ _ => rfl⟩
    rw [hc, show seenGate (Sum.inl none : Seen (Fin m)) = 1 from rfl, Matrix.mul_one, map_smul,
      map_one, transversalOp_one]
  · have h := onBlocks_of_isSupportedOn col (i := (col.symm w).2) (hPS.mono fun x hx => by
      rw [show x = w by simpa [seenSupp] using hx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    exact ⟨1, _, (congrArg (onBlocks col) (Matrix.mul_one _)).trans (h.trans (one_smul _ _).symm),
      fun i hi => Function.update_of_ne (fun h => hi (by simp [positions, h])) _ _⟩
  · obtain ⟨j, -, hj⟩ := List.mem_map.mp (hs g rfl)
    have h := onBlocks_of_isSupportedOn col (i := j) (hPS.mono fun x hx => by
      have hx' : x = col (b₁, j) ∨ x = col (b₂, j) := by simpa [← hj, seenSupp] using hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hx' with rfl | rfl <;> rw [Equiv.symm_apply_apply])
    refine ⟨1, _, ((map_mul (onBlocks col) _ _).trans (congrArg₂ (· * ·) h
      (onBlocks_seenGate col b₁ b₂ hs))).trans ((transversalOp_mul _ _).trans (one_smul _ _).symm),
      fun i hi => ?_⟩
    have hij : i ≠ j := by simpa [← hj, positions] using hi
    rw [Function.update_of_ne hij, Matrix.one_mul]

/-- Products of transversal operators up to scalars. -/
theorem prod_ofFn_smul_transversalOp : ∀ {n : ℕ} (c : Fin n → ℂ)
    (W : Fin n → ι → Matrix (B → F2) (B → F2) ℂ), ∃ c' : ℂ,
    (List.ofFn fun k => c k • transversalOp (X := fun _ : ι => F2) (W k)).prod =
      c' • transversalOp (X := fun _ : ι => F2) fun i => (List.ofFn fun k => W k i).prod
  | 0, _, _ => ⟨1, by simp⟩
  | n + 1, c, W => by
    obtain ⟨c', h⟩ := prod_ofFn_smul_transversalOp (fun k => c k.succ) fun k => W k.succ
    refine ⟨c 0 * c', ?_⟩
    rw [List.ofFn_succ, List.prod_cons, h, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      transversalOp_mul]
    simp only [List.ofFn_succ, List.prod_cons]

omit [Fintype ι] in
/-- The gates at a position `i` multiply to the one gate of this position. -/
theorem prod_map_ite {R : Type*} [Monoid R] (f : ι → R) (i : ι) : ∀ {l : List ι}, l.Nodup →
    (l.map fun j => if i = j then f j else 1).prod = if i ∈ l then f i else 1
  | [], _ => by simp
  | j :: l, h => by
    rw [List.map_cons, List.prod_cons, prod_map_ite f i (List.nodup_cons.mp h).2]
    by_cases hij : i = j
    · subst hij
      simp [(List.nodup_cons.mp h).1]
    · simp [hij]

omit [Fintype ι] in
/-- The gates seen at a position are those of the gadget without its wait locations. -/
theorem prod_map_gateAt (col : B × ι ≃ Fin m) (b₁ b₂ : B) (i : ι) : ∀ l : List (Seen (Fin m)),
    (l.map fun s => gateAt col b₁ b₂ s i).prod =
      ((l.filterMap Sum.getRight?).map fun g => gateAt col b₁ b₂ (Sum.inr g) i).prod
  | [] => rfl
  | Sum.inl o :: l => by
    rw [List.map_cons, List.prod_cons, prod_map_gateAt col b₁ b₂ i l]
    exact Matrix.one_mul _
  | Sum.inr g :: l => by
    rw [List.map_cons, List.prod_cons, prod_map_gateAt col b₁ b₂ i l]
    rfl

variable {t : ℕ} {L : Type} [Fintype L] [DecidableEq L] [Nonempty L]
  {C : QCode (ι → F2)}

/-- **A transversal gate between two blocks with wait locations is fault tolerant**
(Proposition 11.1): with `s` faulty locations, gates or waits, it satisfies the multi-block gate
propagation and correctness properties for its logical gate `U`. -/
theorem isFTWithWaits_transversal (D : C.IdealDecoder t L) (col : B × ι ≃ Fin m) (b₁ b₂ : B)
    {M : ι → Matrix (F2 × F2) (F2 × F2) ℂ}
    (hM : ∀ i, (twoSite b₁ b₂ (M i))ᴴ * twoSite b₁ b₂ (M i) = 1) {U : Matrix (B → L) (B → L) ℂ}
    (hU : transversalOp (X := fun _ : ι => F2) (fun i => twoSite b₁ b₂ (M i)) *
      blockEnc D.enc B = blockEnc D.enc B * U) {ord : List ι} (hnd : ord.Nodup)
    (hord : ∀ i, i ∈ ord) :
    IsFTWithWaits (transversalGates col b₁ b₂ M ord) (blocksIn col) (blocksOut col)
      (D.ftBlockGateSpace B U) := by
  intro n s hs Φ P hP
  have hmem : ∀ k g, s k = Sum.inr g → g ∈ transversalGates col b₁ b₂ M ord := by
    intro k g hk
    rw [← hs, List.mem_filterMap]
    exact ⟨s k, List.mem_ofFn.mpr ⟨k, rfl⟩, by rw [hk]; rfl⟩
  have hloc : ∀ k, ∃ (c : ℂ) (W : ι → Matrix (B → F2) (B → F2) ℂ),
      onBlocks col (Pauli.toMatrix (P k) * seenGate (s k)) =
        c • transversalOp (X := fun _ : ι => F2) W ∧
      ∀ i, (k ∈ Φ → i ∉ positions col (s k)) → W i = gateAt col b₁ b₂ (s k) i := by
    intro k
    by_cases hk : k ∈ Φ
    · obtain ⟨c, W, h1, h2⟩ := exists_onBlocks_location col b₁ b₂ (hmem k) (hP.1 k hk)
      exact ⟨c, W, h1, fun i hi => h2 i (hi hk)⟩
    · refine ⟨1, _, ?_, fun i _ => rfl⟩
      rw [hP.2 k hk, map_one, Matrix.one_mul, one_smul]
      exact onBlocks_seenGate col b₁ b₂ (hmem k)
  choose c W hW₁ hW₂ using hloc
  obtain ⟨c', hc'⟩ := prod_ofFn_smul_transversalOp (fun k => c (Fin.rev k)) fun k => W (Fin.rev k)
  set I := Φ.biUnion fun k => positions col (s k)
  have hI : #I ≤ #Φ := (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun k _ =>
    card_positions_le col (s k)).trans (by simp))
  have hW : ∀ i ∉ I, (List.ofFn fun k => W (Fin.rev k) i).prod = twoSite b₁ b₂ (M i) := by
    intro i hi
    have h1 : ∀ k, W (Fin.rev k) i = gateAt col b₁ b₂ (s (Fin.rev k)) i := fun k =>
      hW₂ _ i fun hk hik => hi (Finset.mem_biUnion.mpr ⟨_, hk, hik⟩)
    have h2 : (List.ofFn fun k => W (Fin.rev k) i) =
        (List.ofFn s).reverse.map fun x => gateAt col b₁ b₂ x i := by
      rw [show (fun k => W (Fin.rev k) i) = _ from funext h1]
      refine List.ext_getElem (by simp) fun a ha _ => ?_
      rw [List.getElem_ofFn, List.getElem_map, List.getElem_reverse, List.getElem_ofFn]
      congr 2
      refine Fin.ext ?_
      have hn : (List.ofFn s).length = n := List.length_ofFn
      change n - (a + 1) = (List.ofFn s).length - 1 - a
      omega
    have h3 : (fun j : ι => gateAt col b₁ b₂ (Sum.inr ⟨col (b₁, j), col (b₂, j), M j⟩) i) =
        fun j => if i = j then twoSite b₁ b₂ (M j) else 1 := by
      funext j
      simp only [gateAt, Equiv.symm_apply_apply]
    rw [h2, prod_map_gateAt, List.filterMap_reverse, hs, transversalGates, ← List.map_reverse,
      List.map_map]
    refine (congrArg (fun f => (ord.reverse.map f).prod) h3).trans ?_
    rw [prod_map_ite _ i (List.nodup_reverse.mpr hnd), ite_eq_left (List.mem_reverse.mpr (hord i))]
  have hop : (seenGadget s (blocksIn col) (blocksOut col)).toLocGadget.pauliBranch P =
      c' • transversalOp (X := fun _ : ι => F2) fun i =>
        (List.ofFn fun k => W (Fin.rev k) i).prod := by
    change blocksOut col * stepProd (fun k => seenGate (s k)) (fun k => Pauli.toMatrix (P k)) *
      blocksIn col = _
    rw [blocksOut_mul_mul_blocksIn, stepProd_apply, map_list_prod, List.map_ofFn, ← hc']
    congr 2
    funext k
    exact hW₁ _
  rw [hop]
  refine Submodule.smul_mem _ _ (D.mem_ftBlockGateSpace.mpr ?_)
  have h2 : (fun i => (List.ofFn fun k => W (Fin.rev k) i).prod) = fun i =>
      ((List.ofFn fun k => W (Fin.rev k) i).prod * (twoSite b₁ b₂ (M i))ᴴ) *
        twoSite b₁ b₂ (M i) := by
    funext i
    rw [Matrix.mul_assoc, hM, Matrix.mul_one]
  rw [h2]
  exact D.transversal_isFTBlockGate hM hU hI fun i hi => by
    rw [hW i hi]
    exact mul_eq_one_comm.mp (hM i)

/-- **Fault-tolerant transversal gates with nearest-neighbour gates on two lines of qubits**
(Sections 15.2.1 and 15.2.2, Figure 15.1a). Let the blocks `B` of a code be stored on a line of `m`
qubits, in any arrangement `col`, with a second line of ancillas offset by half a site. The
transversal gate `⨂ i, M i` between two blocks, implementing the logical gate `U`, is done by
SWAPs through triangles and the gates `M i` on neighbours, in at most `6 m n` locations for a code
of length `n`. With any wait locations inserted, and `s` faulty locations, the circuit satisfies the
multi-block gate propagation and correctness properties for `U` (eqs. (10.12), (10.14)), for
arbitrary faults, also with a persistent environment, and for every state of the ancillas. -/
theorem transversal_strip (D : C.IdealDecoder t L) (col : B × ι ≃ Fin m) (b₁ b₂ : B)
    {M : ι → Matrix (F2 × F2) (F2 × F2) ℂ}
    (hM : ∀ i, (twoSite b₁ b₂ (M i))ᴴ * twoSite b₁ b₂ (M i) = 1) {U : Matrix (B → L) (B → L) ℂ}
    (hU : transversalOp (X := fun _ : ι => F2) (fun i => twoSite b₁ b₂ (M i)) *
      blockEnc D.enc B = blockEnc D.enc B * U) :
    ∃ l₀ : List (Step (Fin m × Bool)), (∀ s ∈ l₀, StepAdj OnStrip s) ∧
      l₀.length ≤ 6 * m * Fintype.card ι ∧ ∀ l, dropWaits l = l₀ → ∀ φ χ,
        Tolerates (onLines l (blocksIn col) (blocksOut col) φ χ) (D.ftBlockGateSpace B U) := by
  obtain ⟨h1, h2, h3⟩ := strip_gadget (isFTWithWaits_transversal D col b₁ b₂ hM hU
    (Finset.univ : Finset ι).nodup_toList fun i => Finset.mem_toList.mpr (Finset.mem_univ i))
  refine ⟨_, h1, h2.trans (le_of_eq ?_), h3⟩
  rw [transversalGates, List.length_map, Finset.length_toList, Finset.card_univ]

/-- **Fault-tolerant transversal gates with nearest-neighbour gates on two rows of the square
lattice** (Section 15.2.1, Figure 15.1b): as `transversal_strip`, with at most `8 m n` locations. -/
theorem transversal_grid (D : C.IdealDecoder t L) (col : B × ι ≃ Fin m) (b₁ b₂ : B)
    {M : ι → Matrix (F2 × F2) (F2 × F2) ℂ}
    (hM : ∀ i, (twoSite b₁ b₂ (M i))ᴴ * twoSite b₁ b₂ (M i) = 1) {U : Matrix (B → L) (B → L) ℂ}
    (hU : transversalOp (X := fun _ : ι => F2) (fun i => twoSite b₁ b₂ (M i)) *
      blockEnc D.enc B = blockEnc D.enc B * U) :
    ∃ l₀ : List (Step (Fin m × Bool)), (∀ s ∈ l₀, StepAdj OnGrid s) ∧
      l₀.length ≤ 8 * m * Fintype.card ι ∧ ∀ l, dropWaits l = l₀ → ∀ φ χ,
        Tolerates (onLines l (blocksIn col) (blocksOut col) φ χ) (D.ftBlockGateSpace B U) := by
  obtain ⟨h1, h2, h3⟩ := grid_gadget (isFTWithWaits_transversal D col b₁ b₂ hM hU
    (Finset.univ : Finset ι).nodup_toList fun i => Finset.mem_toList.mpr (Finset.mem_univ i))
  refine ⟨_, h1, h2.trans (le_of_eq ?_), h3⟩
  rw [transversalGates, List.length_map, Finset.length_toList, Finset.card_univ]

/-! ### The transversal `CNOT` of a CSS code -/

/-- The `CNOT` gate as a two-qubit matrix. -/
def cnot4 : Matrix (F2 × F2) (F2 × F2) ℂ :=
  Matrix.of fun x y => if x = (y.1, y.2 + y.1) then 1 else 0

/-- The `CNOT` between two qubits of a register of blocks is the two-qubit gate on them. -/
theorem twoSite_cnot4 {b₁ b₂ : B} (hb : b₁ ≠ b₂) :
    twoSite b₁ b₂ cnot4 = HilbertMB.Stab.blkCX b₁ b₂ F2 := by
  ext x y
  rw [twoSite, HilbertMB.Stab.blkCX, of_apply, of_apply, cnot4, of_apply, ← ite_and]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩ rfl rfl
  · rw [Prod.mk.injEq] at h2
    funext k
    by_cases hk : k = b₂
    · rw [hk, HilbertMB.Stab.blkCXBits, Function.update_self]
      exact h2.2
    · rw [HilbertMB.Stab.blkCXBits, Function.update_of_ne hk]
      by_cases hk' : k = b₁
      · rw [hk']
        exact h2.1
      · exact h1 k hk' hk
  · subst h
    refine ⟨fun k _ hk => Function.update_of_ne hk _ _, ?_⟩
    rw [HilbertMB.Stab.blkCXBits, Function.update_self, Function.update_of_ne hb]

/-- **The transversal `CNOT` of every CSS code with nearest-neighbour gates on two lines of qubits
is a fault-tolerant two-block gate** (Sections 11.3, 15.2.1 and 15.2.2): for every CSS frame of
least weight and distance at least `2 t + 1`, blocks stored in any arrangement on the line, `s`
faulty locations, arbitrary faults, also with a persistent environment. -/
theorem transversalCX_strip {lam κ : Type} [Fintype lam] [DecidableEq lam] [Fintype κ]
    [DecidableEq κ] {C : CSSCode ι} (F : C.toStabCode.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (hd : C.toStabCode.DistGE (2 * t + 1)) {u v : lam → ι → F2}
    (hu : ∀ j, F.xbar j = Pauli.ofX (u j)) (hv : ∀ j, F.zbar j = Pauli.ofZ (v j))
    (col : B × ι ≃ Fin m) {b₁ b₂ : B} (hb : b₁ ≠ b₂) :
    ∃ l₀ : List (Step (Fin m × Bool)), (∀ s ∈ l₀, StepAdj OnStrip s) ∧
      l₀.length ≤ 6 * m * Fintype.card ι ∧ ∀ l, dropWaits l = l₀ → ∀ φ χ,
        Tolerates (onLines l (blocksIn col) (blocksOut col) φ χ)
          ((F.toIdealDecoder z hMin hd).ftBlockGateSpace B
            (HilbertMB.Stab.blkCX b₁ b₂ (lam → F2))) := by
  refine transversal_strip (F.toIdealDecoder z hMin hd) col b₁ b₂ (M := fun _ => cnot4)
    (fun _ => ?_) ?_
  · rw [twoSite_cnot4 hb]
    exact HilbertMB.Stab.blkCX_unitary PauliFrame.f2_add_self hb
  · rw [twoSite_cnot4 hb]
    exact CSSProtocol.transversalOp_blkCX_mul_encoder hu hv z hb

end SafeSwap

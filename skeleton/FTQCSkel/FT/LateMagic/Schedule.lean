/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CompiledDistilled
import FTQCLean.FT.Hamiltonian.OverheadRounds
import FTQCLean.FT.Universal.LinCons
import FTQCLean.FT.Universal.Polylog
import FTQCSkel.FT.LateMagic.Composite

/-!
# The schedule on which every magic state enters when it is needed

Gottesman, Theorem 15.5 (p. 309) and Theorem 14.7 count the locations of the simulation, waiting
steps included (Definition 10.1). Two schedules are constructed here.

* `LateMagic.compSched`: from a schedule of a consumer, a schedule of its composite with the
  factories. Every step of the consumer is given `|F| + 2` steps: the input waits of the raw
  states of the magic qubits first used at that step, their factories, then the locations of
  the consumer. A raw magic state is not in the computer before the step of its consumer.
* `LateMagic.wordSched`: a schedule of the consumer of a word of `k` gates on `m` qubits. The
  three locations of the gate `i` are at the steps `4 i + 1`, `4 i + 2`, `4 i + 3`, the final
  measurements at the step `4 k + 1`, and every preparation and every input wait of a magic
  qubit one step before the first other location on its qubit.
* `LateMagic.wordT`: the number of locations of the word circuit along its schedule, waiting
  steps included; at most `(4 k + 2) (m + 2) + 4 k + 2 m` (`LateMagic.wordT_le`).
* `LateMagic.card_level0_le`, `LateMagic.card_wlev_zero_le`: the level `0` has at most
  `800 · 15 ^ (2 r) · wordT` locations with `r` rounds of distillation.
* `LateMagic.exists_rounds_level_late`: the rounds and the level in closed form, with the size
  `K V log (2 + V / δ) ^ 29` linear in the number `V` of locations of the word circuit.

**Scope restriction (register waits):** a bound `K (k + 2 m) polylog` is not available when
`m > 1`: a register qubit that waits while gates act on other qubits is in a location at every
step, so the scheduled word circuit itself has up to `4 k m` locations.
-/

open Matrix Finset

namespace LateMagic

open CSSTower HTower STower ATower MTower MInj QCoh QHam DistillTower CDist MagicRealize

/-- A program in which every label occurs exactly once has as many locations as labels. -/
theorem length_eq_card {L Q : Type} [Fintype L] {P : List (L × Op Q)}
    (hn : (P.map Prod.fst).Nodup) (hc : ∀ l, l ∈ P.map Prod.fst) :
    P.length = Fintype.card L := by
  classical
  have h1 := List.toFinset_card_of_nodup hn
  rw [List.length_map] at h1
  rw [← h1, eq_univ_of_forall fun l => List.mem_toFinset.mpr (hc l), card_univ]

/-- A qubit of a location moved along an injective map is the image of a qubit of the
location. -/
theorem exists_of_mem_opSupp_map {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    {f : Q₁ → Q₂} (hf : Function.Injective f) {op : Op Q₁} {q' : Q₂}
    (h : q' ∈ opSupp (op.map f hf)) : ∃ q ∈ opSupp op, f q = q' := by
  cases op <;> simp only [Op.map, opSupp, Finset.mem_insert, Finset.mem_singleton] at h ⊢ <;>
    aesop

/-- The positions of the labels of a factory increase along its program. -/
theorem pairwise_idxOf (F : Fac) : F.prog.Pairwise fun e e' =>
    (F.prog.map Prod.fst).idxOf e.1 < (F.prog.map Prod.fst).idxOf e'.1 := by
  have h : (F.prog.map Prod.fst).Pairwise fun a b =>
      (F.prog.map Prod.fst).idxOf a < (F.prog.map Prod.fst).idxOf b :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      rw [F.nodup.idxOf_getElem, F.nodup.idxOf_getElem]
      exact hij
  rw [List.pairwise_map] at h
  exact h

/-- The position of a label of a factory is smaller than the length of its program. -/
theorem idxOf_lt_length (F : Fac) (l : F.L) : (F.prog.map Prod.fst).idxOf l < F.prog.length := by
  simpa using List.idxOf_lt_length_of_mem (F.complete l)

/-- **In a factory, a label of smaller rank is listed earlier.** -/
theorem idxOf_lt_of_rk_lt (F : Fac) {j l : F.L} (h : F.rk j < F.rk l) :
    (F.prog.map Prod.fst).idxOf j < (F.prog.map Prod.fst).idxOf l := by
  have hs : (F.prog.map Prod.fst).Pairwise fun a b => F.rk a ≤ F.rk b :=
    List.pairwise_map.mpr F.sorted
  have hj := List.idxOf_lt_length_of_mem (F.complete j)
  have hl := List.idxOf_lt_length_of_mem (F.complete l)
  rcases lt_trichotomy ((F.prog.map Prod.fst).idxOf j) ((F.prog.map Prod.fst).idxOf l) with
    h' | h' | h'
  · exact h'
  · rw [List.idxOf_inj (F.complete j)] at h'
    subst h'
    exact absurd h (lt_irrefl _)
  · have := List.pairwise_iff_getElem.mp hs _ _ hl hj h'
    rw [List.getElem_idxOf, List.getElem_idxOf] at this
    omega

section Count

variable {L Q : Type} [Fintype L] [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
/-- A location acts on at most two qubits. -/
theorem card_opSupp_le (op : Op Q) : #(opSupp op) ≤ 2 := by
  cases op with
  | cnot a c _ => exact (card_insert_le _ _).trans (by simp)
  | _ => simp [opSupp]

omit [Fintype L] [Fintype Q] in
/-- Aliveness of a qubit depends on the locations of a program, not on their order. -/
theorem alive_of_perm {P P' : List (L × Op Q)} (hp : P'.Perm P) {τ : L → ℕ} {j : ℕ} {q : Q}
    (h : Alive P' τ j q) : Alive P τ j q := by
  obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := h
  unfold Alive
  exact ⟨⟨x, hp.mem_iff.mp hx, h1⟩, y, hp.mem_iff.mp hy, h2⟩

/-- **The alive cells of a scheduled program** lie in a set of at most two pairs (step, qubit)
per location and one per waiting cell. -/
theorem exists_alive_cover (P : List (L × Op Q)) (τ : L → ℕ) :
    ∃ T : Finset (ℕ × Q), (∀ j q, Alive P τ j q → (j, q) ∈ T) ∧
      #T ≤ 2 * P.length + Fintype.card (WCell P τ) := by
  classical
  refine ⟨(P.toFinset.biUnion fun x => (opSupp x.2).image fun q => (τ x.1, q)) ∪
    (univ : Finset (WCell P τ)).image fun c => ((c.val.1 : ℕ), c.val.2), fun j q h => ?_, ?_⟩
  · by_cases hb : Busy P τ j q
    · obtain ⟨x, hx, rfl, hq⟩ := hb
      exact mem_union_left _ (mem_biUnion.mpr ⟨x, List.mem_toFinset.mpr hx,
        mem_image_of_mem _ hq⟩)
    · have hj : j < wsteps τ := by
        obtain ⟨-, y, -, -, hy⟩ := h
        exact lt_of_le_of_lt hy (lt_wsteps τ y.1)
      exact mem_union_right _ (mem_image.mpr ⟨⟨(⟨j, hj⟩, q), h, hb⟩, mem_univ _, rfl⟩)
  · refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans_eq card_univ))
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun x _ =>
      card_image_le.trans (card_opSupp_le x.2)).trans ?_)
    rw [smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left 2 (List.toFinset_card_le P)

/-- **The locations and the waiting cells of a program are at most as many as the pairs
(step, qubit) of a set containing its alive cells**, if two locations on a common qubit are at
different steps. -/
theorem card_add_card_wcell_le {P : List (L × Op Q)} {τ : L → ℕ}
    (hn : (P.map Prod.fst).Nodup) (hc : ∀ l, l ∈ P.map Prod.fst)
    (hτ : ∀ x ∈ P, ∀ y ∈ P, ¬ Disjoint (opSupp x.2) (opSupp y.2) → τ x.1 = τ y.1 → x = y)
    (T : Finset (ℕ × Q)) (hT : ∀ j q, Alive P τ j q → (j, q) ∈ T) :
    Fintype.card L + Fintype.card (WCell P τ) ≤ #T := by
  classical
  have hne : ∀ op : Op Q, (opSupp op).Nonempty := fun op => by cases op <;> simp [opSupp]
  let f : L × Op Q → ℕ × Q := fun x => (τ x.1, (hne x.2).choose)
  have hf : ∀ x, (f x).2 ∈ opSupp x.2 := fun x => (hne x.2).choose_spec
  let B := P.toFinset.image f
  let C := (univ : Finset (WCell P τ)).image fun c => ((c.val.1 : ℕ), c.val.2)
  have hinj : Set.InjOn f P.toFinset := by
    intro x hx y hy h
    refine hτ x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
      (Finset.not_disjoint_iff.mpr ⟨_, hf x, ?_⟩) (congrArg Prod.fst h)
    rw [show (f x).2 = (f y).2 from congrArg Prod.snd h]
    exact hf y
  have hB : #B = Fintype.card L := by
    rw [card_image_of_injOn hinj, List.toFinset_card_of_nodup (List.Nodup.of_map _ hn),
      length_eq_card hn hc]
  have hCi : Function.Injective fun c : WCell P τ => ((c.val.1 : ℕ), c.val.2) := by
    intro c c' h
    have h1 : (c.val.1 : ℕ) = c'.val.1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Subtype.ext (Prod.ext (Fin.ext h1) h2)
  have hC : #C = Fintype.card (WCell P τ) := by
    rw [card_image_of_injective _ hCi, card_univ]
  have hBC : Disjoint B C := by
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨c, -, hcx⟩ := mem_image.mp hb
    have h2 : c.val.2 = (f x).2 := congrArg Prod.snd hcx
    refine c.property.2 ?_
    unfold Busy
    refine ⟨x, List.mem_toFinset.mp hx, (congrArg Prod.fst hcx).symm, ?_⟩
    rw [h2]
    exact hf x
  rw [← hB, ← hC, ← card_union_of_disjoint hBC]
  refine card_le_card fun a ha => ?_
  rcases mem_union.mp ha with ha | ha
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    have hx' := List.mem_toFinset.mp hx
    refine hT _ _ ?_
    unfold Alive
    exact ⟨⟨x, hx', hf x, le_rfl⟩, x, hx', hf x, le_rfl⟩
  · obtain ⟨c, -, rfl⟩ := mem_image.mp ha
    exact hT _ _ c.property.1

end Count

/-- A multiple `W a` at most `j` gives `a ≤ j / W`. -/
theorem window_le_div {W a j : ℕ} (hW : 0 < W) (h : W * a ≤ j) : a ≤ j / W :=
  (Nat.le_div_iff_mul_le hW).mpr (by rwa [mul_comm])

/-- A step `j` before the end `W a + W` of a window gives `j / W ≤ a`. -/
theorem div_le_window {W a j : ℕ} (hW : 0 < W) (h : j < W * a + W) : j / W ≤ a := by
  have : j / W < a + 1 :=
    (Nat.div_lt_iff_lt_mul hW).mpr (by rw [add_mul, one_mul, mul_comm]; exact h)
  omega

open scoped Classical in
/-- The qubits of a factory: those of its locations and its input qubits. -/
noncomputable def facQ (F : Fac) : Finset F.Q :=
  (F.prog.toFinset.biUnion fun e => opSupp e.2) ∪ univ.image F.leaf

/-- A factory has at most `2 |F| + |leaves|` qubits in `facQ`. -/
theorem card_facQ_le (F : Fac) : #(facQ F) ≤ 2 * Fintype.card F.L + Fintype.card F.Lv := by
  classical
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans_eq card_univ))
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun e _ => card_opSupp_le e.2).trans ?_)
  rw [smul_eq_mul, mul_comm, ← length_eq_card F.nodup F.complete]
  exact Nat.mul_le_mul_left 2 (List.toFinset_card_le _)

/-- A qubit of a location of a factory is in `facQ`. -/
theorem mem_facQ_of_mem (F : Fac) {e : F.L × Op F.Q} (he : e ∈ F.prog) {q : F.Q}
    (hq : q ∈ opSupp e.2) : q ∈ facQ F := by
  classical
  exact mem_union_left _ (mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, hq⟩)

/-- An input qubit of a factory is in `facQ`. -/
theorem leaf_mem_facQ (F : Fac) (v : F.Lv) : F.leaf v ∈ facQ F := by
  classical
  exact mem_union_right _ (mem_image_of_mem _ (mem_univ v))

section Composite

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out)
  (M : MInj.MagicIn A Rm) (F : Fac)

/-- **The time steps of the composite** from time steps `t` of the consumer: the step `j` of
the consumer becomes the window `(|F| + 2) j`, …, `(|F| + 2) j + |F| + 1`; the input waits of
the raw states of a magic qubit are at the first step of the window of its first location, its
factory at the next `|F|` steps, one location per step, the consumer at the last step. -/
noncomputable def compTime (t : A.C.L → ℕ) : (DistillTower.compW A M F).C.L → ℕ :=
  Sum.elim (fun x : Rm × F.Lv => (F.prog.length + 2) * t (M.wl x.1))
    (Sum.elim
      (fun x : Rm × F.L =>
        (F.prog.length + 2) * t (M.wl x.1) + 1 + (F.prog.map Prod.fst).idxOf x.2)
      fun l : A.C.L => (F.prog.length + 2) * t l + (F.prog.length + 1))

omit [Fintype Rm] [DecidableEq Rm] in
/-- A qubit of the factory of `r` on the consumer is its output, the magic qubit `M.ι r`. -/
theorem gr_eq_inl {r : Rm} {q : F.Q} {q' : A.C.Q} (h : gr A M F r q = .inl q') :
    q = F.out ∧ q' = M.ι r := by
  unfold gr at h
  split_ifs at h with hq
  exact ⟨hq, (Sum.inl_injective h).symm⟩

omit [Fintype Rm] [DecidableEq Rm] in
/-- A qubit of the factory of `r` outside the consumer is a qubit of that factory. -/
theorem gr_eq_inr {r r' : Rm} {q q' : F.Q} (h : gr A M F r q = .inr (r', q')) :
    r' = r ∧ q' = q := by
  unfold gr at h
  split_ifs at h with hq
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr_injective h)
  exact ⟨h1.symm, h2.symm⟩

omit [Fintype Rm] [DecidableEq Rm] in
variable {A M} in
/-- **The first location on a magic qubit precedes every location on it** along a schedule. -/
theorem time_wl_le (S : Sched A) {r : Rm} {e : A.C.L × Op A.C.Q} (he : e ∈ A.C.prog)
    (hq : M.ι r ∈ opSupp e.2) : S.t (M.wl r) ≤ S.t e.1 := by
  obtain ⟨P1, P2, hP, h1⟩ := M.first r
  have hs : IsSched A.C.prog S.t := S.sched
  unfold IsSched at hs
  rw [hP] at he hs
  rcases List.mem_append.mp he with he | he
  · exact absurd ((mem_opSupp_iff_mem_supp _ _).mp hq) (h1 e he)
  · rcases List.mem_cons.mp he with rfl | he
    · exact le_rfl
    · have h2 := List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1
      exact (h2.1 e he (Finset.not_disjoint_iff.mpr ⟨M.ι r, Finset.mem_singleton_self _, hq⟩)).le

omit [DecidableEq Rm] in
/-- The locations of the composite program: a location of the factory of a magic qubit, or a
location of the consumer. -/
theorem mem_compProg {x : ((Rm × F.L) ⊕ A.C.L) × Op (A.C.Q ⊕ (Rm × F.Q))}
    (hx : x ∈ compProg A M F) :
    (∃ r, ∃ e ∈ F.prog, x = (.inl (r, e.1), e.2.map (gr A M F r) (gr_injective A M F r))) ∨
      ∃ e ∈ A.C.prog, x = (.inr e.1, e.2.map Sum.inl Sum.inl_injective) := by
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨k, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact Or.inl ⟨_, e, he, rfl⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact Or.inr ⟨e, he, rfl⟩

/-- **A factory precedes the locations of the consumer on its output.** -/
theorem compTime_fac_lt_cons (S : Sched A) {r : Rm} {e : F.L × Op F.Q}
    {e' : A.C.L × Op A.C.Q} (he' : e' ∈ A.C.prog)
    (hd : ¬ Disjoint (opSupp (e.2.map (gr A M F r) (gr_injective A M F r)))
      (opSupp (e'.2.map Sum.inl Sum.inl_injective))) :
    compTime A M F S.t (.inr (.inl (r, e.1))) < compTime A M F S.t (.inr (.inr e'.1)) := by
  obtain ⟨q', h1, h2⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨q, -, rfl⟩ := exists_of_mem_opSupp_map _ h1
  obtain ⟨q₁, hq₁, e1⟩ := exists_of_mem_opSupp_map _ h2
  obtain ⟨-, rfl⟩ := gr_eq_inl A M F e1.symm
  have ht := Nat.mul_le_mul_left (F.prog.length + 2) (time_wl_le S he' hq₁)
  have hi := idxOf_lt_length F e.1
  change (F.prog.length + 2) * S.t (M.wl r) + 1 + (F.prog.map Prod.fst).idxOf e.1 <
    (F.prog.length + 2) * S.t e'.1 + (F.prog.length + 1)
  omega

/-- The composite program, without its input waits, is scheduled. -/
theorem isSched_compProg (S : Sched A) : (compProg A M F).Pairwise fun x y =>
    ¬ Disjoint (opSupp x.2) (opSupp y.2) →
      compTime A M F S.t (.inr x.1) < compTime A M F S.t (.inr y.1) := by
  rw [compProg, List.pairwise_append]
  refine ⟨List.pairwise_flatMap.mpr ⟨fun k _ => ?_, ?_⟩, ?_, ?_⟩
  · rw [facBlk, List.pairwise_map]
    refine (pairwise_idxOf F).imp fun {e e'} h _ => ?_
    change (F.prog.length + 2) * S.t (M.wl (eR.symm k)) + 1 + (F.prog.map Prod.fst).idxOf e.1 <
      (F.prog.length + 2) * S.t (M.wl (eR.symm k)) + 1 + (F.prog.map Prod.fst).idxOf e'.1
    omega
  · refine (List.pairwise_lt_finRange _).imp fun {k k'} hkk x hx y hy hd => absurd ?_ hd
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e', -, rfl⟩ := List.mem_map.mp hy
    refine Finset.disjoint_left.mpr fun q h1 h2 => hkk.ne ?_
    obtain ⟨q₁, -, rfl⟩ := exists_of_mem_opSupp_map (gr_injective A M F _) h1
    obtain ⟨q₂, -, e2⟩ := exists_of_mem_opSupp_map (gr_injective A M F _) h2
    exact (eR (Rm := Rm)).symm.injective (gr_eq_imp A M F e2).symm
  · rw [consBlk, List.pairwise_map]
    refine List.Pairwise.imp (fun {e e'} h hd => ?_) S.sched
    have h' : S.t e.1 < S.t e'.1 := h fun hd' => hd (Finset.disjoint_left.mpr fun q h1 h2 => by
      obtain ⟨q₁, hq₁, rfl⟩ := exists_of_mem_opSupp_map Sum.inl_injective h1
      obtain ⟨q₂, hq₂, e2⟩ := exists_of_mem_opSupp_map Sum.inl_injective h2
      obtain rfl := Sum.inl_injective e2
      exact Finset.disjoint_left.mp hd' hq₁ hq₂)
    have := Nat.mul_lt_mul_of_pos_left h' (show 0 < F.prog.length + 2 by omega)
    change (F.prog.length + 2) * S.t e.1 + (F.prog.length + 1) <
      (F.prog.length + 2) * S.t e'.1 + (F.prog.length + 1)
    omega
  · intro x hx y hy hd
    obtain ⟨k, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hy
    exact compTime_fac_lt_cons A M F S he' hd

/-- **The composite is scheduled** if the consumer is: an input wait precedes its factory, a
factory the first location of the consumer on its output, which precedes the others. -/
theorem isSched_compTime (S : Sched A) :
    IsSched (DistillTower.compW A M F).C.prog (compTime A M F S.t) := by
  unfold IsSched
  refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_,
    List.pairwise_map.mpr (isSched_compProg A M F S), ?_⟩
  · change ((univ : Finset (Rm × F.Lv)).toList.map fun y => (y, Op.wait (leafQ A M F y))).Pairwise _
    refine List.pairwise_map.mpr ((Finset.nodup_toList _).imp fun {y y'} hne hd => absurd ?_ hd)
    exact Finset.disjoint_singleton.mpr fun h => hne (leafQ_injective A M F h)
  · intro x hx z hz hd
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hw
    obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hz
    obtain ⟨q', h1, h2⟩ := Finset.not_disjoint_iff.mp hd
    rw [Finset.mem_singleton.mp h1] at h2
    rcases mem_compProg A M F hx' with ⟨r, e, he, rfl⟩ | ⟨e', he', rfl⟩
    · obtain ⟨q, -, e2⟩ := exists_of_mem_opSupp_map (gr_injective A M F r) h2
      obtain rfl := gr_eq_imp A M F e2
      change (F.prog.length + 2) * S.t (M.wl y.1) <
        (F.prog.length + 2) * S.t (M.wl y.1) + 1 + (F.prog.map Prod.fst).idxOf e.1
      omega
    · obtain ⟨q₁, hq₁, e1⟩ := exists_of_mem_opSupp_map Sum.inl_injective h2
      obtain ⟨-, rfl⟩ := gr_eq_inl A M F e1.symm
      have ht := Nat.mul_le_mul_left (F.prog.length + 2) (time_wl_le S he' hq₁)
      change (F.prog.length + 2) * S.t (M.wl y.1) <
        (F.prog.length + 2) * S.t e'.1 + (F.prog.length + 1)
      omega

/-- **The flags of the composite depend on the records of the earlier steps only.** -/
theorem flags_compTime (S : Sched A) (κ κ' : (DistillTower.compW A M F).C.L → Bool)
    (s : (DistillTower.compW A M F).C.L)
    (h : ∀ j, compTime A M F S.t j < compTime A M F S.t s → κ j = κ' j) :
    (DistillTower.compW A M F).had κ s = (DistillTower.compW A M F).had κ' s ∧
      (DistillTower.compW A M F).ph κ s = (DistillTower.compW A M F).ph κ' s := by
  rcases s with y | ⟨r, l⟩ | l
  · exact ⟨rfl, rfl⟩
  · refine ⟨rfl, ?_⟩
    change F.ph (fun l' => κ (.inr (.inl (r, l')))) l = F.ph (fun l' => κ' (.inr (.inl (r, l')))) l
    refine F.flags _ _ l fun j hj => h (.inr (.inl (r, j))) ?_
    have := idxOf_lt_of_rk_lt F hj
    change (F.prog.length + 2) * S.t (M.wl r) + 1 + (F.prog.map Prod.fst).idxOf j <
      (F.prog.length + 2) * S.t (M.wl r) + 1 + (F.prog.map Prod.fst).idxOf l
    omega
  · refine S.flags (fun j => κ (.inr (.inr j))) (fun j => κ' (.inr (.inr j))) l fun j hj =>
      h (.inr (.inr j)) ?_
    have := Nat.mul_lt_mul_of_pos_left hj (show 0 < F.prog.length + 2 by omega)
    change (F.prog.length + 2) * S.t j + (F.prog.length + 1) <
      (F.prog.length + 2) * S.t l + (F.prog.length + 1)
    omega

/-- **The schedule of the composite** from a schedule of the consumer. -/
noncomputable def compSched (S : Sched A) : Sched (DistillTower.compW A M F) where
  t := compTime A M F S.t
  sched := isSched_compTime A M F S
  flags := flags_compTime A M F S

omit [Fintype Rm] [DecidableEq Rm] in
/-- The first location on a magic qubit is a wait on it. -/
theorem wl_mem (r : Rm) : (M.wl r, Op.wait (M.ι r)) ∈ A.C.prog := by
  obtain ⟨P1, P2, hP, -⟩ := M.first r
  rw [hP]
  simp

/-- The locations of the composite with its input waits: an input wait, a location of a factory,
or a location of the consumer. -/
theorem mem_compW_prog
    {x : (DistillTower.compW A M F).C.L × Op (DistillTower.compW A M F).C.Q}
    (hx : x ∈ (DistillTower.compW A M F).C.prog) :
    (∃ y : Rm × F.Lv, x = (.inl y, .wait (leafQ A M F y))) ∨
      (∃ r, ∃ e ∈ F.prog,
        x = (.inr (.inl (r, e.1)), e.2.map (gr A M F r) (gr_injective A M F r))) ∨
        ∃ e ∈ A.C.prog, x = (.inr (.inr e.1), e.2.map Sum.inl Sum.inl_injective) := by
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hw
    exact Or.inl ⟨y, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    rcases mem_compProg A M F hz with ⟨r, e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact Or.inr (Or.inl ⟨r, e, he, rfl⟩)
    · exact Or.inr (Or.inr ⟨e, he, rfl⟩)

/-- **A location of the composite on a qubit of the consumer lies in the window of a location
of the consumer on that qubit.** -/
theorem exists_window_inl (S : Sched A)
    {x : (DistillTower.compW A M F).C.L × Op (DistillTower.compW A M F).C.Q}
    (hx : x ∈ (DistillTower.compW A M F).C.prog) {q : A.C.Q}
    (hq : (.inl q : (DistillTower.compW A M F).C.Q) ∈ opSupp x.2) :
    ∃ e ∈ A.C.prog, q ∈ opSupp e.2 ∧
      (F.prog.length + 2) * S.t e.1 ≤ compTime A M F S.t x.1 ∧
        compTime A M F S.t x.1 < (F.prog.length + 2) * S.t e.1 + (F.prog.length + 2) := by
  rcases mem_compW_prog A M F hx with ⟨y, rfl⟩ | ⟨r, e, -, rfl⟩ | ⟨e, he, rfl⟩
  · obtain ⟨-, rfl⟩ := gr_eq_inl A M F (Finset.mem_singleton.mp hq).symm
    refine ⟨_, wl_mem A M y.1, Finset.mem_singleton_self _, ?_⟩
    change (F.prog.length + 2) * S.t (M.wl y.1) ≤ (F.prog.length + 2) * S.t (M.wl y.1) ∧
      (F.prog.length + 2) * S.t (M.wl y.1) <
        (F.prog.length + 2) * S.t (M.wl y.1) + (F.prog.length + 2)
    omega
  · obtain ⟨q', -, e1⟩ := exists_of_mem_opSupp_map (gr_injective A M F r) hq
    obtain ⟨-, rfl⟩ := gr_eq_inl A M F e1
    refine ⟨_, wl_mem A M r, Finset.mem_singleton_self _, ?_⟩
    have := idxOf_lt_length F e.1
    change (F.prog.length + 2) * S.t (M.wl r) ≤
        (F.prog.length + 2) * S.t (M.wl r) + 1 + (F.prog.map Prod.fst).idxOf e.1 ∧
      (F.prog.length + 2) * S.t (M.wl r) + 1 + (F.prog.map Prod.fst).idxOf e.1 <
        (F.prog.length + 2) * S.t (M.wl r) + (F.prog.length + 2)
    omega
  · obtain ⟨q', hq', e1⟩ := exists_of_mem_opSupp_map Sum.inl_injective hq
    obtain rfl := Sum.inl_injective e1
    refine ⟨e, he, hq', ?_⟩
    change (F.prog.length + 2) * S.t e.1 ≤ (F.prog.length + 2) * S.t e.1 + (F.prog.length + 1) ∧
      (F.prog.length + 2) * S.t e.1 + (F.prog.length + 1) <
        (F.prog.length + 2) * S.t e.1 + (F.prog.length + 2)
    omega

/-- **A location of the composite on a qubit of the factory of `r` lies in the window of the
first location on `M.ι r`**, and the qubit is in `facQ`. -/
theorem window_inr (S : Sched A)
    {x : (DistillTower.compW A M F).C.L × Op (DistillTower.compW A M F).C.Q}
    (hx : x ∈ (DistillTower.compW A M F).C.prog) {r : Rm} {q : F.Q}
    (hq : (.inr (r, q) : (DistillTower.compW A M F).C.Q) ∈ opSupp x.2) :
    q ∈ facQ F ∧ (F.prog.length + 2) * S.t (M.wl r) ≤ compTime A M F S.t x.1 ∧
      compTime A M F S.t x.1 < (F.prog.length + 2) * S.t (M.wl r) + (F.prog.length + 2) := by
  rcases mem_compW_prog A M F hx with ⟨y, rfl⟩ | ⟨r', e, he, rfl⟩ | ⟨e, -, rfl⟩
  · obtain ⟨rfl, rfl⟩ := gr_eq_inr A M F (Finset.mem_singleton.mp hq).symm
    refine ⟨leaf_mem_facQ F y.2, ?_⟩
    change (F.prog.length + 2) * S.t (M.wl y.1) ≤ (F.prog.length + 2) * S.t (M.wl y.1) ∧
      (F.prog.length + 2) * S.t (M.wl y.1) <
        (F.prog.length + 2) * S.t (M.wl y.1) + (F.prog.length + 2)
    omega
  · obtain ⟨q', hq', e1⟩ := exists_of_mem_opSupp_map (gr_injective A M F r') hq
    obtain ⟨rfl, rfl⟩ := gr_eq_inr A M F e1
    have := idxOf_lt_length F e.1
    refine ⟨mem_facQ_of_mem F he hq', ?_⟩
    change (F.prog.length + 2) * S.t (M.wl r) ≤
        (F.prog.length + 2) * S.t (M.wl r) + 1 + (F.prog.map Prod.fst).idxOf e.1 ∧
      (F.prog.length + 2) * S.t (M.wl r) + 1 + (F.prog.map Prod.fst).idxOf e.1 <
        (F.prog.length + 2) * S.t (M.wl r) + (F.prog.length + 2)
    omega
  · obtain ⟨q', -, e1⟩ := exists_of_mem_opSupp_map Sum.inl_injective hq
    exact absurd e1 Sum.inl_ne_inr

/-- **The size of the level `0`**: the composite along its schedule, waiting steps included,
has at most `(2 D + 3) V + K (D + 1) (2 |F| + |leaves|)` locations, `D = |F| + 1`, `V` the
number of locations of the consumer along its schedule, waiting steps included, and `K` the
number of magic qubits. -/
theorem card_level0_le (S : Sched A) :
    Fintype.card (jlevelW (compMagic A M F (compSched A M F S)) 0).B.L ≤
      (2 * (F.prog.length + 1) + 3) * Fintype.card (wfill A.C S.t).L +
        Fintype.card Rm * ((F.prog.length + 2) *
          (2 * Fintype.card F.L + Fintype.card F.Lv)) := by
  classical
  obtain ⟨SA, hSA, hSAc⟩ := exists_alive_cover A.C.prog S.t
  have hW : 0 < F.prog.length + 2 := by omega
  let Sc : Finset (ℕ × (A.C.Q ⊕ (Rm × F.Q))) := SA.biUnion fun c =>
    (range (F.prog.length + 2)).image fun i => ((F.prog.length + 2) * c.1 + i, Sum.inl c.2)
  let Sf : Finset (ℕ × (A.C.Q ⊕ (Rm × F.Q))) :=
    ((univ : Finset Rm) ×ˢ (facQ F ×ˢ range (F.prog.length + 2))).image fun p =>
      ((F.prog.length + 2) * S.t (M.wl p.1) + p.2.2, Sum.inr (p.1, p.2.1))
  have hcov : ∀ j (q : (DistillTower.compW A M F).C.Q),
      Alive (DistillTower.compW A M F).C.prog (compTime A M F S.t) j q → (j, q) ∈ Sc ∪ Sf := by
    rintro j (q | ⟨r, q⟩) ⟨⟨x, hx, hqx, hxj⟩, y, hy, hqy, hyj⟩
    · obtain ⟨e, he, hqe, h1, -⟩ := exists_window_inl A M F S hx hqx
      obtain ⟨e', he', hqe', -, h2⟩ := exists_window_inl A M F S hy hqy
      have hc : Alive A.C.prog S.t (j / (F.prog.length + 2)) q := by
        unfold Alive
        exact ⟨⟨e, he, hqe, window_le_div hW (h1.trans hxj)⟩, e', he', hqe',
          div_le_window hW (lt_of_le_of_lt hyj h2)⟩
      exact mem_union_left _ (mem_biUnion.mpr ⟨(j / (F.prog.length + 2), q), hSA _ _ hc,
        mem_image.mpr ⟨j % (F.prog.length + 2), mem_range.mpr (Nat.mod_lt _ hW),
          Prod.ext (Nat.div_add_mod j (F.prog.length + 2)) rfl⟩⟩)
    · obtain ⟨hqT, h1, -⟩ := window_inr A M F S hx hqx
      obtain ⟨-, -, h2⟩ := window_inr A M F S hy hqy
      exact mem_union_right _ (mem_image.mpr ⟨(r, q, j - (F.prog.length + 2) * S.t (M.wl r)),
        mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨hqT, mem_range.mpr (by dsimp only; omega)⟩⟩,
        Prod.ext (by dsimp only; omega) rfl⟩)
  have hP := sortT_perm (compTime A M F S.t) (DistillTower.compW A M F).C.prog
  have key := card_add_card_wcell_le
    ((hP.map Prod.fst).nodup_iff.mpr (DistillTower.compW A M F).C.nodup)
    (fun l => (hP.map Prod.fst).mem_iff.mpr ((DistillTower.compW A M F).C.complete l))
    (fun x hx y hy hd ht => (isSched_compTime A M F S).eq_of_time_eq (hP.mem_iff.mp hx)
      (hP.mem_iff.mp hy) hd ht)
    (Sc ∪ Sf) fun j q h => hcov j q (alive_of_perm hP h)
  have hSc : #Sc ≤ #SA * (F.prog.length + 2) :=
    card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun c _ =>
      card_image_le.trans (card_range _).le).trans_eq (smul_eq_mul _ _))
  have hSf : #Sf ≤ Fintype.card Rm * (#(facQ F) * (F.prog.length + 2)) :=
    card_image_le.trans (le_of_eq (by rw [card_product, card_product, card_univ, card_range]))
  have hV : Fintype.card (wfill A.C S.t).L =
      Fintype.card A.C.L + Fintype.card (WCell A.C.prog S.t) := by
    change Fintype.card (A.C.L ⊕ WCell A.C.prog S.t) = _
    exact Fintype.card_sum
  have hA := length_eq_card A.C.nodup A.C.complete
  have e1 : #SA * (F.prog.length + 2) ≤ (2 * (F.prog.length + 1) + 3) *
      (Fintype.card A.C.L + Fintype.card (WCell A.C.prog S.t)) := by
    have h : #SA ≤ 2 * (Fintype.card A.C.L + Fintype.card (WCell A.C.prog S.t)) := by omega
    have := Nat.mul_le_mul_right (F.prog.length + 2) h
    nlinarith
  have e2 : Fintype.card Rm * (#(facQ F) * (F.prog.length + 2)) ≤ Fintype.card Rm *
      ((F.prog.length + 2) * (2 * Fintype.card F.L + Fintype.card F.Lv)) :=
    Nat.mul_le_mul_left _ (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (card_facQ_le F))
  change Fintype.card ((DistillTower.compW A M F).C.L ⊕ WCell (sortT (compTime A M F S.t)
    (DistillTower.compW A M F).C.prog) (compTime A M F S.t)) ≤ _
  rw [Fintype.card_sum, hV]
  exact (key.trans (card_union_le _ _)).trans ((Nat.add_le_add hSc hSf).trans
    (Nat.add_le_add e1 e2))

end Composite

section Word

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → RGate ι)

/-- The time steps of the gates and of the final measurements of a word. -/
def mainTime : Fin k × Fin 3 ⊕ ι → ℕ :=
  Sum.elim (fun x => 4 * x.1.val + x.2.val + 1) fun _ => 4 * k + 1

/-- The step before the first location of the gates and final measurements on the qubit `z`
(`0` if there is none). -/
noncomputable def preTime (z : ι ⊕ Fin k) : ℕ :=
  ((circ g).C.prog.filterMap fun x =>
    if z ∈ opSupp x.2 then some (mainTime x.1) else none).min?.getD 1 - 1

/-- **The time steps of the consumer of a word**: the gates one location per step, the final
measurements together, every preparation and every input wait of a magic qubit one step before
the first other location on its qubit. -/
noncomputable def wordTime : (ccirc g).C.L → ℕ :=
  Sum.elim (fun i : TIdx g => preTime g (tQ g i))
    (Sum.elim (fun x : ι ⊕ CIdx g => preTime g (pQ g x)) mainTime)

omit [Fintype ι] [DecidableEq ι] in
/-- A gate or final measurement is at the step `1` or later. -/
theorem one_le_mainTime (y : Fin k × Fin 3 ⊕ ι) : 1 ≤ mainTime (ι := ι) (k := k) y := by
  rcases y with ⟨i, j⟩ | q <;> simp [mainTime]

omit [Fintype ι] [DecidableEq ι] in
/-- The gates and the final measurements are at the step `4 k + 1` or before. -/
theorem mainTime_le (y : Fin k × Fin 3 ⊕ ι) : mainTime (ι := ι) (k := k) y ≤ 4 * k + 1 := by
  rcases y with ⟨i, j⟩ | q
  · have := i.isLt
    have := j.isLt
    simp only [mainTime, Sum.elim_inl]
    omega
  · simp [mainTime]

/-- The steps of the locations on the qubit `z` have a least element if there is one. -/
theorem exists_min?_eq {z : ι ⊕ Fin k} {x : (Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k)}
    (hx : x ∈ (circ g).C.prog) (hz : z ∈ opSupp x.2) :
    ∃ m, ((circ g).C.prog.filterMap fun x =>
      if z ∈ opSupp x.2 then some (mainTime x.1) else none).min? = some m ∧ m ≤ mainTime x.1 := by
  have hm : mainTime x.1 ∈ (circ g).C.prog.filterMap fun x =>
      if z ∈ opSupp x.2 then some (mainTime x.1) else none :=
    List.mem_filterMap.mpr ⟨x, hx, by simp [hz]⟩
  obtain ⟨m, hm'⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_mem hm)
  exact ⟨m, hm', (List.min?_eq_some_iff.mp hm').2 _ hm⟩

/-- **The step before the first location on a qubit precedes every location on it.** -/
theorem preTime_lt {z : ι ⊕ Fin k} {x : (Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k)}
    (hx : x ∈ (circ g).C.prog) (hz : z ∈ opSupp x.2) : preTime g z < mainTime x.1 := by
  obtain ⟨m, hm, hle⟩ := exists_min?_eq g hx hz
  rw [preTime, hm, Option.getD_some]
  have := one_le_mainTime x.1
  omega

/-- The step before the first location on a qubit is one step before a location on it. -/
theorem exists_preTime_add_one {z : ι ⊕ Fin k} {x : (Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k)}
    (hx : x ∈ (circ g).C.prog) (hz : z ∈ opSupp x.2) :
    ∃ y ∈ (circ g).C.prog, z ∈ opSupp y.2 ∧ preTime g z + 1 = mainTime y.1 := by
  obtain ⟨m, hm, -⟩ := exists_min?_eq g hx hz
  obtain ⟨y, hy, hye⟩ := List.mem_filterMap.mp (List.min?_mem hm)
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hye
  obtain ⟨hzy, hye⟩ := hye
  refine ⟨y, hy, hzy, ?_⟩
  rw [preTime, hm, Option.getD_some, ← hye]
  have := one_le_mainTime y.1
  omega

/-- The step before the first location on a qubit is at most `4 k + 1`. -/
theorem preTime_le (z : ι ⊕ Fin k) : preTime g z ≤ 4 * k + 1 := by
  unfold preTime
  cases hm : ((circ g).C.prog.filterMap fun x =>
      if z ∈ opSupp x.2 then some (mainTime x.1) else none).min? with
  | none => simp
  | some m =>
    obtain ⟨y, -, hye⟩ := List.mem_filterMap.mp (List.min?_mem hm)
    split_ifs at hye
    rw [Option.some.injEq] at hye
    rw [Option.getD_some, ← hye]
    have := mainTime_le y.1
    omega

/-- The locations of the consumer are at the step `4 k + 1` or before. -/
theorem wordTime_le (l : (ccirc g).C.L) : wordTime g l ≤ 4 * k + 1 := by
  rcases l with r | p | y
  · exact preTime_le g _
  · exact preTime_le g _
  · exact mainTime_le y

/-- The gates and the final measurements of the consumer are those of the circuit of the
word. -/
theorem exists_mem_circ {y : (TIdx g ⊕ ((ι ⊕ CIdx g) ⊕ (Fin k × Fin 3 ⊕ ι))) × Op (ι ⊕ Fin k)}
    (hy : y ∈ (List.finRange k ×ˢ List.finRange 3).map
        (fun p => (.inr (.inr (.inl p)), (g p.1).ops p.1 p.2)) ++
      (univ : Finset ι).toList.map (fun q => (.inr (.inr (.inr q)), .meas (.inl q)))) :
    ∃ e ∈ (circ g).C.prog, y = (.inr (.inr e.1), e.2) := by
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact ⟨(.inl p, (g p.1).ops p.1 p.2), List.mem_append_left _ (List.mem_map_of_mem hp), rfl⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    exact ⟨(.inr q, .meas (.inl q)), List.mem_append_right _ (List.mem_map_of_mem hq), rfl⟩

/-- The step of a gate or final measurement of the consumer. -/
theorem wordTime_main (y : Fin k × Fin 3 ⊕ ι) :
    wordTime g (.inr (.inr y) : TIdx g ⊕ ((ι ⊕ CIdx g) ⊕ (Fin k × Fin 3 ⊕ ι))) = mainTime y :=
  rfl

/-- The written-out program of the consumer of a word is scheduled. -/
theorem isSched_consProg : (HilbertMB.MemTower.FProg.consProg g).Pairwise fun x y =>
    ¬ Disjoint (opSupp x.2) (opSupp y.2) → wordTime g x.1 < wordTime g y.1 := by
  unfold HilbertMB.MemTower.FProg.consProg
  refine List.pairwise_append.mpr ⟨?_, List.pairwise_append.mpr ⟨?_,
    List.pairwise_append.mpr ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [List.pairwise_map]
    refine (Finset.nodup_toList _).imp fun {r r'} hne hd => absurd ?_ hd
    exact Finset.disjoint_singleton.mpr fun h => hne (tQ_injective g h)
  · rw [List.pairwise_map]
    refine (Finset.nodup_toList _).imp fun {p p'} hne hd => absurd ?_ hd
    exact Finset.disjoint_singleton.mpr fun h => hne (HilbertMB.MemTower.FProg.pQ_injective g h)
  · rw [List.pairwise_map]
    refine (HilbertMB.MemTower.FProg.pairwise_finRange_product k).imp fun {p p'} h _ => ?_
    obtain ⟨i, jj⟩ := p
    obtain ⟨i', jj'⟩ := p'
    have := jj.isLt
    simp only [wordTime_main, mainTime, Sum.elim_inl]
    simp only [Fin.lt_def, Fin.ext_iff] at h
    omega
  · rw [List.pairwise_map]
    refine (Finset.nodup_toList _).imp fun {q q'} hne hd => absurd ?_ hd
    exact Finset.disjoint_singleton.mpr fun h => hne (Sum.inl_injective h)
  · intro x hx y hy _
    obtain ⟨⟨i, jj⟩, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
    have := i.isLt
    have := jj.isLt
    simp only [wordTime_main, mainTime, Sum.elim_inl, Sum.elim_inr]
    omega
  · intro x hx y hy hd
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e, he, rfl⟩ := exists_mem_circ g hy
    obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hd
    rw [Finset.mem_singleton.mp hz1] at hz2
    exact preTime_lt g he hz2
  · intro x hx y hy hd
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
      exact absurd (Finset.disjoint_singleton.mpr (pQ_notMem g p r)) hd
    · obtain ⟨e, he, rfl⟩ := exists_mem_circ g hy
      obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hd
      rw [Finset.mem_singleton.mp hz1] at hz2
      exact preTime_lt g he hz2

/-- **The consumer of a word is scheduled.** -/
theorem isSched_wordTime : IsSched (ccirc g).C.prog (wordTime g) := by
  unfold IsSched
  rw [HilbertMB.MemTower.FProg.prog_ccirc]
  exact isSched_consProg g

/-- **The flags of the consumer of a word depend on the records of the earlier steps only.** -/
theorem flags_wordTime (κ κ' : (ccirc g).C.L → Bool) (s : (ccirc g).C.L)
    (h : ∀ j, wordTime g j < wordTime g s → κ j = κ' j) :
    (ccirc g).had κ s = (ccirc g).had κ' s ∧ (ccirc g).ph κ s = (ccirc g).ph κ' s := by
  rcases s with r | p | ⟨i, jj⟩ | q
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · refine ⟨rfl, ?_⟩
    change (jj == 2 && (g i).ff (κ (.inr (.inr (.inl (i, 1)))))) =
      (jj == 2 && (g i).ff (κ' (.inr (.inr (.inl (i, 1))))))
    rcases eq_or_ne jj 2 with rfl | hj
    · rw [h (.inr (.inr (.inl (i, 1)))) (show 4 * i.val + 1 + 1 < 4 * i.val + 2 + 1 by omega)]
    · rw [beq_false_of_ne hj, Bool.false_and, Bool.false_and]
  · exact ⟨rfl, rfl⟩

/-- **The schedule of the consumer of a word.** -/
noncomputable def wordSched : Sched (ccirc g) where
  t := wordTime g
  sched := isSched_wordTime g
  flags := flags_wordTime g

/-- **The number of locations of the word circuit along its schedule**, waiting steps
included (Definition 10.1): the size of the ideal circuit that Theorem 15.5 simulates. -/
noncomputable def wordT : ℕ := Fintype.card (wfill (ccirc g).C (wordTime g)).L

/-- The word circuit along its schedule has at least the `4 k + 2 m` locations of the word
circuit. -/
theorem le_wordT : 4 * k + 2 * Fintype.card ι ≤ wordT g := by
  rw [← card_ccirc_L g]
  exact Fintype.card_le_of_injective (Sum.inl : (ccirc g).C.L → (wfill (ccirc g).C _).L)
    Sum.inl_injective

/-- The locations of the circuit of a word: the gadgets of the gates and the final
measurements. -/
theorem mem_circ_prog {y : (Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k)} (hy : y ∈ (circ g).C.prog) :
    (∃ i jj, y = (.inl (i, jj), (g i).ops i jj)) ∨ ∃ q, y = (.inr q, .meas (.inl q)) := by
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨⟨i, jj⟩, -, rfl⟩ := List.mem_map.mp hy
    exact Or.inl ⟨i, jj, rfl⟩
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
    exact Or.inr ⟨q, rfl⟩

omit [Fintype ι] in
/-- A location of the gadget of the gate `i'` on the ancilla `i` is one of the gate `i`. -/
theorem eq_of_inr_mem_ops {i i' : Fin k} {jj : Fin 3} (h : Sum.inr i ∈ opSupp ((g i').ops i' jj)) :
    i = i' :=
  HilbertMB.MemTower.FProg.inr_mem_ops ((mem_opSupp_iff_mem_supp _ _).mp h)

/-- **The window of an ancilla in the circuit of a word**: the locations on the ancilla of the
gate `i` are at the steps `4 i + 1`, …, `4 i + 3`. -/
theorem mainTime_window {i : Fin k} {y : (Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k)}
    (hy : y ∈ (circ g).C.prog) (hi : Sum.inr i ∈ opSupp y.2) :
    4 * i.val + 1 ≤ mainTime y.1 ∧ mainTime y.1 ≤ 4 * i.val + 3 := by
  rcases mem_circ_prog g hy with ⟨i', jj, rfl⟩ | ⟨q, rfl⟩
  · obtain rfl := eq_of_inr_mem_ops g hi
    have := jj.isLt
    simp only [mainTime, Sum.elim_inl]
    omega
  · simp [opSupp] at hi

/-- **The preparation or input wait of the ancilla of the gate `i`** is at one of the steps
`4 i`, …, `4 i + 2`. -/
theorem preTime_inr (i : Fin k) :
    4 * i.val ≤ preTime g (.inr i) ∧ preTime g (.inr i) ≤ 4 * i.val + 2 := by
  have hx : ((.inl (i, 1), (g i).ops i 1) : (Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k)) ∈
      (circ g).C.prog :=
    List.mem_append_left _ (List.mem_map.mpr ⟨(i, 1), List.mem_product.mpr
      ⟨List.mem_finRange i, List.mem_finRange 1⟩, rfl⟩)
  have hz : (Sum.inr i : ι ⊕ Fin k) ∈ opSupp ((g i).ops i 1) := by
    cases g i <;> simp [RGate.ops, opSupp]
  obtain ⟨y, hy, hzy, he⟩ := exists_preTime_add_one g hx hz
  have := mainTime_window g hy hzy
  omega

/-- **The window of an ancilla in the consumer of a word**: the locations on the ancilla of the
gate `i` are at the steps `4 i`, …, `4 i + 3`. -/
theorem wordTime_window {i : Fin k} {x : (ccirc g).C.L × Op (ccirc g).C.Q}
    (hx : x ∈ (ccirc g).C.prog) (hi : Sum.inr i ∈ opSupp x.2) :
    4 * i.val ≤ wordTime g x.1 ∧ wordTime g x.1 ≤ 4 * i.val + 3 := by
  rw [HilbertMB.MemTower.FProg.prog_ccirc] at hx
  rcases HilbertMB.MemTower.FProg.mem_consProg hx with ⟨r, rfl⟩ | ⟨p, rfl⟩ | ⟨i', jj, rfl⟩ |
    ⟨q, rfl⟩
  · have e : tQ g r = .inr i := (Finset.mem_singleton.mp hi).symm
    have := preTime_inr g i
    change 4 * i.val ≤ preTime g (tQ g r) ∧ preTime g (tQ g r) ≤ 4 * i.val + 3
    rw [e]
    omega
  · have e : pQ g p = .inr i := (Finset.mem_singleton.mp hi).symm
    have := preTime_inr g i
    change 4 * i.val ≤ preTime g (pQ g p) ∧ preTime g (pQ g p) ≤ 4 * i.val + 3
    rw [e]
    omega
  · obtain rfl := eq_of_inr_mem_ops g hi
    have := jj.isLt
    change 4 * i.val ≤ 4 * i.val + jj.val + 1 ∧ 4 * i.val + jj.val + 1 ≤ 4 * i.val + 3
    omega
  · exact absurd (Finset.mem_singleton.mp hi) Sum.inr_ne_inl

/-- **The size of the word circuit along its schedule**: at most `(4 k + 2) (m + 2) + 4 k + 2 m`
locations; linear in the number of gates for a register of bounded size. -/
theorem wordT_le :
    wordT g ≤ (4 * k + 2) * (Fintype.card ι + 2) + 4 * k + 2 * Fintype.card ι := by
  set S : Finset (ℕ × (ι ⊕ Fin k)) := (range (4 * k + 2) ×ˢ (univ : Finset ι).image Sum.inl) ∪
    (univ : Finset (Fin k)).biUnion fun i => Icc (4 * i.val) (4 * i.val + 3) ×ˢ {Sum.inr i}
  have hS : #S ≤ (4 * k + 2) * Fintype.card ι + 4 * k := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [card_product, card_range]
      exact Nat.mul_le_mul_left _ (card_image_le.trans_eq (card_univ))
    · refine card_biUnion_le.trans (le_of_eq ?_)
      rw [sum_congr rfl fun i _ => show #(Icc (4 * i.val) (4 * i.val + 3) ×ˢ
          {(Sum.inr i : ι ⊕ Fin k)}) = 4 by rw [card_product, Nat.card_Icc, card_singleton]; omega,
        sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hW : Fintype.card (WCell (ccirc g).C.prog (wordTime g)) ≤ #S := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun c => ((c.val.1 : ℕ), c.val.2))
      (fun ⟨⟨j, q⟩, ⟨⟨x, hx, hq, hxj⟩, y, hy, hq', hyj⟩, _⟩ _ => ?_) (fun c _ c' _ h => ?_)
    · dsimp only at hxj hyj hq hq' ⊢
      rcases q with q | i
      · have := wordTime_le g y.1
        exact mem_union_left _ (mem_product.mpr ⟨mem_range.mpr (by omega),
          mem_image_of_mem _ (mem_univ q)⟩)
      · have h1 := wordTime_window g hx hq
        have h2 := wordTime_window g hy hq'
        exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, mem_product.mpr
          ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_singleton_self _⟩⟩)
    · have h1 : (c.val.1 : ℕ) = c'.val.1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Subtype.ext (Prod.ext (Fin.ext h1) h2)
  change Fintype.card ((ccirc g).C.L ⊕ WCell (ccirc g).C.prog (wordTime g)) ≤ _
  rw [Fintype.card_sum, card_ccirc_L]
  nlinarith

/-- The size bound of the level `0` with `r` rounds of distillation, for a word circuit of `V`
locations along its schedule. -/
def lateB (r V : ℕ) : ℕ := 800 * 15 ^ (2 * r) * V

/-- The schedule of the composite of the consumer of a word and its factories of `r` rounds. -/
noncomputable def wsched (r : ℕ) :
    Sched (DistillTower.compW (ccirc g) (cmag g) (Fac.depth r)) :=
  compSched (ccirc g) (cmag g) (Fac.depth r) (wordSched g)

/-- **The size of the level `0` of a word**: at most `800 · 15 ^ (2 r)` locations per location
of the word circuit along its schedule. -/
theorem card_wlev_zero_le (r : ℕ) :
    Fintype.card (jlevelW (compMagic (ccirc g) (cmag g) (Fac.depth r) (wsched g r)) 0).B.L ≤
      lateB r (wordT g) := by
  have h := card_level0_le (ccirc g) (cmag g) (Fac.depth r) (wordSched g)
  have hV : Fintype.card (wfill (ccirc g).C (wordSched g).t).L = wordT g := rfl
  rw [length_eq_card (Fac.depth r).nodup (Fac.depth r).complete, card_Lv_depth, hV] at h
  have hL := card_L_depth r
  have hK : 4 * Fintype.card (TIdx g) ≤ wordT g :=
    le_trans (by have := card_TIdx_le g; omega) (le_wordT g)
  refine h.trans ?_
  unfold lateB
  rw [mul_comm 2 r, pow_mul]
  set a := Fintype.card (Fac.depth r).L
  set u := 15 ^ r
  set V := wordT g
  set K := Fintype.card (TIdx g)
  have hu : 1 ≤ u := Nat.one_le_pow _ _ (by norm_num)
  have h1 : 2 * (a + 1) + 3 ≤ 35 * u ^ 2 := by nlinarith
  have h2 : (a + 2) * (2 * a + u) ≤ 648 * u ^ 2 := by
    have : a + 2 ≤ 18 * u := by omega
    have : 2 * a + u ≤ 36 * u := by omega
    nlinarith
  have h3 : K * ((a + 2) * (2 * a + u)) ≤ 162 * u ^ 2 * V := by
    calc K * ((a + 2) * (2 * a + u)) ≤ K * (648 * u ^ 2) := Nat.mul_le_mul_left _ h2
      _ = 162 * u ^ 2 * (4 * K) := by ring
      _ ≤ 162 * u ^ 2 * V := Nat.mul_le_mul_left _ hK
  have h4 : (2 * (a + 1) + 3) * V ≤ 35 * u ^ 2 * V := Nat.mul_le_mul_right _ h1
  nlinarith

end Word

/-- **The rounds of distillation and the level in closed form, linear size**: for `b ≥ 1` there
is a constant `K` such that every `k ≤ V` and every `δ > 0` have a number `r` of rounds and a
level `n` for which the size bound `(468 · fillJ) ^ n · lateB r V` of the scheduled tower is at
most `K V log (2 + V / δ) ^ 29`, and for which, when `δ ≤ 1`, the error of the distilled states
satisfies `(1 + (1 / 2) ^ (2 ^ r) / 210) ^ k' ≤ 1 + δ / 9` for `k' ≤ k`, and the failure term
`c = N₀ x ^ (2 ^ n)` of the level satisfies `(1 + c) ^ N ≤ 1 + δ / 9`, `c ≤ 1 / (840 b)` and
`c ≤ 1` for every `0 ≤ x ≤ 1 / 2`, `0 ≤ N₀ ≤ lateB r V` and `N ≤ lateB r V`. -/
theorem exists_rounds_level_late {b : ℝ} (hb : 1 ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k V : ℕ), k ≤ V → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
      (((468 * fillJ) ^ n * lateB r V : ℕ) : ℝ) ≤ HilbertMB.MemTower.FProg.polyBound K 29 V δ ∧
      (δ ≤ 1 →
        (∀ k' : ℕ, k' ≤ k → (1 + (1 / 2 : ℝ) ^ 2 ^ r / 210) ^ k' ≤ 1 + δ / 9) ∧
        ∀ (N₀ x : ℝ) (N : ℕ), 0 ≤ x → x ≤ 1 / 2 → 0 ≤ N₀ →
          N₀ ≤ (lateB r V : ℝ) → N ≤ lateB r V →
          (1 + N₀ * x ^ 2 ^ n) ^ N ≤ 1 + δ / 9 ∧ N₀ * x ^ 2 ^ n ≤ 1 / (840 * b) ∧
            N₀ * x ^ 2 ^ n ≤ 1) := by
  obtain ⟨C₁, hC₁, hr⟩ := QCohU.exists_rounds_le (p := 1 / 210) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hn⟩ := exists_level_le hb
  set C₃ : ℝ := 800 * C₁ ^ 2 with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  have hlC : 0 ≤ Real.log (256 + C₃) := Real.log_nonneg (by linarith)
  set c : ℝ := 2 * Real.log (256 + C₃) + 9 with hc
  refine ⟨800 * 2 ^ 29 + C₂ * c ^ 21 * C₃, by positivity, fun k V hkV δ hδ => ?_⟩
  have hV : (0 : ℝ) ≤ V := Nat.cast_nonneg V
  set Y : ℝ := 2 + V / δ with hY
  have hY2 : 2 ≤ Y := le_add_of_nonneg_right (by positivity)
  set y := Real.log Y with hy
  have hl2 := Real.log_two_gt_d9
  have hy2 : Real.log 2 ≤ y := Real.log_le_log two_pos hY2
  have hyh : 1 / 2 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hy8 : 1 ≤ 256 * y ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) hyh 8
    norm_num at this
    linarith
  have hP : ∀ K : ℝ, HilbertMB.MemTower.FProg.polyBound K 29 V δ = K * V * y ^ 29 := fun K => rfl
  have hL : ∀ r n : ℕ, (((468 * fillJ) ^ n * lateB r V : ℕ) : ℝ) =
      ((468 * fillJ : ℕ) : ℝ) ^ n * (lateB r V : ℝ) := by
    intro r n
    push_cast
    rfl
  rcases le_or_gt δ 1 with hδ1 | hδ1
  · obtain ⟨r, hkr, h15⟩ := hr V 0 hδ
    rw [show (105 : ℝ) * (1 / 210) = 1 / 2 by norm_num] at hkr
    rw [Nat.cast_zero, mul_zero, add_zero] at h15
    have hB : (lateB r V : ℝ) ≤ C₃ * y ^ 8 * V := by
      have e : (lateB r V : ℝ) = 800 * ((15 : ℝ) ^ r) ^ 2 * V := by
        unfold lateB
        push_cast
        ring
      have h1 : ((15 : ℝ) ^ r) ^ 2 ≤ (C₁ * y ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) h15 2
      rw [e, hC₃]
      nlinarith
    have hB0 : (0 : ℝ) ≤ lateB r V := Nat.cast_nonneg _
    obtain ⟨n, hn1, hn2⟩ := hn (lateB r V) hδ hδ1
    refine ⟨r, n, ?_, fun _ => ⟨?_, fun N₀ x N hx0 hx hN₀ hN₀B hNB => hn2 N₀ x N hx0 hx hN₀
      (hN₀B.trans ?_) hNB⟩⟩
    · have hZ : 2 + (lateB r V : ℝ) / δ ≤ (256 + C₃) * y ^ 8 * Y := by
        have h1 : (lateB r V : ℝ) / δ ≤ C₃ * y ^ 8 * (V / δ) := by
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right hB hδ.le
        have h2 : C₃ * y ^ 8 * (V / δ) ≤ C₃ * y ^ 8 * Y :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num)) (by positivity)
        nlinarith
      have hZ0 : 0 < 2 + (lateB r V : ℝ) / δ := by positivity
      have hlogZ : Real.log (2 + (lateB r V : ℝ) / δ) ≤ c * y := by
        have hly := Real.log_le_sub_one_of_pos hy0
        calc _ ≤ Real.log ((256 + C₃) * y ^ 8 * Y) := Real.log_le_log hZ0 hZ
          _ = Real.log (256 + C₃) + 8 * Real.log y + y := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity), Real.log_pow]
            push_cast
            ring
          _ ≤ c * y := by nlinarith [mul_le_mul_of_nonneg_left hyh hlC]
      have hlZ0 : 0 ≤ Real.log (2 + (lateB r V : ℝ) / δ) :=
        Real.log_nonneg (le_add_of_le_of_nonneg one_le_two (by positivity))
      have h21 : Real.log (2 + (lateB r V : ℝ) / δ) ^ 21 ≤ (c * y) ^ 21 :=
        pow_le_pow_left₀ hlZ0 hlogZ 21
      rw [hL, hP]
      calc ((468 * fillJ : ℕ) : ℝ) ^ n * (lateB r V : ℝ)
          ≤ C₂ * (c * y) ^ 21 * (C₃ * y ^ 8 * V) :=
            mul_le_mul (hn1.trans (mul_le_mul_of_nonneg_left h21 hC₂)) hB hB0 (by positivity)
        _ = C₂ * c ^ 21 * C₃ * V * y ^ 29 := by ring
        _ ≤ (800 * 2 ^ 29 + C₂ * c ^ 21 * C₃) * V * y ^ 29 := by
          have : 0 ≤ 800 * 2 ^ 29 * V * y ^ 29 := by positivity
          nlinarith
    · intro k' hk'
      set h : ℝ := (1 / 2) ^ 2 ^ r with hh
      have hh0 : 0 ≤ h := by positivity
      have hh1 : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hk'k : (k' : ℝ) ≤ V := by exact_mod_cast hk'.trans hkV
      have hkh : (k' : ℝ) * h ≤ δ / 16 := by
        have h1 : (k' : ℝ) * h ≤ V * h := mul_le_mul_of_nonneg_right hk'k hh0
        nlinarith
      calc (1 + h / 210) ^ k' ≤ 1 + 2 * (k' * (h / 210)) :=
            one_add_pow_le_one_add_two_mul k' (by positivity) (by linarith) (by
              rw [← mul_div_assoc]
              linarith)
        _ ≤ 1 + δ / 9 := by
          rw [← mul_div_assoc]
          linarith
    · rcases Nat.eq_zero_or_pos (lateB r V) with h0 | h0
      · rw [h0, Nat.cast_zero]
        norm_num
      · have : (1 : ℝ) ≤ lateB r V := by exact_mod_cast h0
        nlinarith
  · refine ⟨0, 0, ?_, fun h => absurd h (not_le.mpr hδ1)⟩
    have hy29 : 1 ≤ 2 ^ 29 * y ^ 29 := by
      rw [← mul_pow]
      exact one_le_pow₀ (by linarith)
    rw [hL, hP, pow_zero, one_mul]
    have e : (lateB 0 V : ℝ) = 800 * V := by
      unfold lateB
      push_cast
      ring
    have h1 : 0 ≤ C₂ * c ^ 21 * C₃ * V * y ^ 29 := by positivity
    rw [e]
    calc 800 * (V : ℝ) ≤ 800 * V * (2 ^ 29 * y ^ 29) := le_mul_of_one_le_right (by positivity) hy29
      _ = 800 * 2 ^ 29 * V * y ^ 29 := by ring
      _ ≤ (800 * 2 ^ 29 + C₂ * c ^ 21 * C₃) * V * y ^ 29 := by
        rw [add_mul, add_mul]
        linarith

end LateMagic

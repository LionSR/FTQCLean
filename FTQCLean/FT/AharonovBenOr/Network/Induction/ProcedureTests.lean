/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Threshold

/-!
# Tests of procedures by physical channels

Conditions on the channels of a one-level procedure that imply the conditions on its Kraus
operators.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

section

variable {A B C D E F Q X Y Z : Ports}

/-!
## Exactly which operator directions a physical fault can generate

At a marked vertex every matrix unit is a hidden outcome of a
trace-preserving replacement. A tensor or product of histories can
be realized using one replacement table because the occurrences
are disjoint. Linearity then gives equality, including for circuits
with ancilla creation, discarded outputs and internal measurements.
-/

namespace Net

variable {G : Alphabet Q} {J : Type} {h : J → Bool}

theorem serial_history {u : Net G J A B} {v : Net G J B C}
    (hn : (u.events ++ v.events).Nodup)
    {M : Act Q C B} {N : Act Q B A}
    (hm : M ∈ v.histories h) (hn' : N ∈ u.histories h) :
    M * N ∈ (u.thenDo v).histories h := by
  obtain ⟨e, i, rfl⟩ := hm
  obtain ⟨d, j, rfl⟩ := hn'
  obtain ⟨w, hd, he⟩ := joint_installation h u v hn d e
  refine ⟨w, ?_⟩
  rw [run, hd, he]
  exact ⟨(i, j), rfl⟩

theorem parallel_history {u : Net G J A B} {v : Net G J C D}
    (hn : (u.events ++ v.events).Nodup)
    {M : Act Q B A} {N : Act Q D C}
    (hm : M ∈ u.histories h) (hn' : N ∈ v.histories h) :
    beside M N ∈ (u.both v).histories h := by
  obtain ⟨d, i, rfl⟩ := hm
  obtain ⟨e, j, rfl⟩ := hn'
  obtain ⟨w, hd, he⟩ := joint_installation h u v hn d e
  refine ⟨w, ?_⟩
  rw [run, hd, he]
  exact ⟨(i, j), rfl⟩

theorem path_eq_span_histories (u : Net G J A B) (h : J → Bool) (hd : u.events.Nodup) :
    u.path h = Submodule.span ℂ (u.histories h) := by
  refine le_antisymm ?_ (u.histories_le h)
  induction u with
  | gate j g => exact gate_generated h j g
  | thenDo u v a b =>
    have hs := List.nodup_append.mp hd
    let W := Submodule.span ℂ ((u.thenDo v).histories h)
    rw [path]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    refine Submodule.span_induction₂ (p := fun m n _ _ => m * n ∈ W)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (b hs.2.1 hm) (a hs.1 hn)
    · exact fun _ _ hx hy => Submodule.subset_span (serial_history hd hx hy)
    · simp
    · simp
    · intro x y z _ _ _ hx hy
      rw [Matrix.add_mul]
      exact W.add_mem hx hy
    · intro x y z _ _ _ hy hz
      rw [Matrix.mul_add]
      exact W.add_mem hy hz
    · intro c x y _ _ hx
      rw [Matrix.smul_mul]
      exact W.smul_mem c hx
    · intro c x y _ _ hx
      rw [Matrix.mul_smul]
      exact W.smul_mem c hx
  | both u v a b =>
    have hs := List.nodup_append.mp hd
    let W := Submodule.span ℂ ((u.both v).histories h)
    rw [path]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    refine Submodule.span_induction₂ (p := fun m n _ _ => beside m n ∈ W)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (a hs.1 hm) (b hs.2.1 hn)
    · exact fun _ _ hx hy => Submodule.subset_span (parallel_history hd hx hy)
    · intro x _
      simp [beside]
    · intro x _
      simp [beside]
    · intro x y z _ _ _ hx hy
      rw [beside, Matrix.add_kronecker, Matrix.submatrix_add]
      exact W.add_mem hx hy
    · intro x y z _ _ _ hy hz
      rw [beside, Matrix.kronecker_add, Matrix.submatrix_add]
      exact W.add_mem hy hz
    · intro c x y _ _ hx
      rw [beside, Matrix.smul_kronecker, Matrix.submatrix_smul]
      exact W.smul_mem c hx
    · intro c x y _ _ hx
      rw [beside, Matrix.kronecker_smul, Matrix.submatrix_smul]
      exact W.smul_mem c hx
  | wires u i o a =>
    let W := Submodule.span ℂ ((u.wires i o).histories h)
    rw [path]
    rintro _ ⟨M, hm, rfl⟩
    refine Submodule.span_induction (p := fun m _ => rename o i m ∈ W)
      ?_ ?_ ?_ ?_ (a hd hm)
    · rintro _ ⟨d, j, rfl⟩
      exact Submodule.subset_span ⟨d, j, rfl⟩
    · exact W.zero_mem
    · intro x y _ _ hx hy
      exact W.add_mem hx hy
    · intro c x _ hx
      exact W.smul_mem c hx

end Net

/-!
## Checking one-level procedures using only physical channels

The checks quantify over complete devices on the marked gates.
Linearity extends conclusions about their realized hidden histories
to arbitrary virtual operators created by level reduction.
-/

section

variable {S : Ports} {G : Alphabet Q} {m : ℕ} {c : Coding Q S}

namespace Stage

def passes (u : Stage G m S A B) (h : Fin m → Bool) (W : Space (words S Q) B A) :=
  ∀ d : Hardware G (Fin m), ∀ i, blocks ((u.run h d).op i) ∈ W

theorem passes_iff {u : Stage G m S A B} (hd : u.events.Nodup) (h : Fin m → Bool)
    (W : Space (words S Q) B A) : passes u h W ↔ grouping (u.path h) ≤ W := by
  constructor
  · intro hp
    rw [u.path_eq_span_histories h hd]
    rintro _ ⟨M, hm, rfl⟩
    refine Submodule.span_induction (p := fun m _ => blocks m ∈ W) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨d, i, rfl⟩
      exact hp d i
    · exact W.zero_mem
    · intro a b _ _ ha hb
      exact W.add_mem ha hb
    · intro a b _ hb
      exact W.smul_mem a hb
  exact fun hp d i => hp (blocks_mem (u.run_mem h d i))

def spread (c : Coding Q S) (u : Stage G m S A B)
    (h : Fin m → Bool) (U : Space Q B A) :=
  ∀ d : Hardware G (Fin m), ∀ i,
    blocks ((u.run h d).op i) * bank (fun _ : A => c.encode) ∈ c.cut.sent U

theorem spread_iff {u : Stage G m S A B} (hd : u.events.Nodup) (h : Fin m → Bool)
    (U : Space Q B A) :
    spread c u h U ↔ c.cut.onCode c.encode U (grouping (u.path h)) := by
  constructor
  · intro hp
    rw [u.path_eq_span_histories h hd]
    rintro _ ⟨M, hm, rfl⟩
    let L := bank (fun _ : A => c.encode)
    refine Submodule.span_induction (p := fun m _ => blocks m * L ∈ c.cut.sent U)
      ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨d, i, rfl⟩
      exact hp d i
    · change 0 * L ∈ c.cut.sent U
      simp
    · intro a b _ _ ha hb
      change (blocks a + blocks b) * L ∈ c.cut.sent U
      rw [Matrix.add_mul]
      exact (c.cut.sent U).add_mem ha hb
    · intro a b _ hb
      change (a • blocks b) * L ∈ c.cut.sent U
      rw [Matrix.smul_mul]
      exact (c.cut.sent U).smul_mem a hb
  exact fun hp d i => hp _ (blocks_mem (u.run_mem h d i))

theorem check_one {u : Stage G m S one one} (hd : u.events.Nodup) {h : Fin m → Bool}
    {P : Mat (words S Q) (words S Q) → Prop}
    (hp : ∀ d : Hardware G (Fin m), ∀ i, P (stripOne (blocks ((u.run h d).op i)))) :
    grouping (u.path h) ≤ onBlocks P one :=
  (passes_iff hd h _).mp fun d i =>
    Submodule.subset_span ⟨_, fun _ => hp d i, strip_one _⟩

end Stage

theorem Repair.of_channels {u : Stage G m S one one} (hd : u.events.Nodup)
    (quiet : ∀ d : Hardware G (Fin m), ∀ i,
      Reset c.cut c.encode (stripOne (blocks ((u.run (fun _ => false) d).op i))))
    (noisy : ∀ h : Fin m → Bool, tally h ≤ 1 → ∀ d : Hardware G (Fin m), ∀ i,
      ContainsErrors c.cut (stripOne (blocks ((u.run h d).op i)))) : Repair c u :=
  ⟨Stage.check_one hd quiet, fun h hh => Stage.check_one hd (noisy h hh)⟩

theorem Procedure.of_fresh {u : Stage G m S A B} {U : Space Q B A}
    (hd : u.events.Nodup) (he : IsEmpty A)
    (hp : ∀ h : Fin m → Bool, tally h ≤ 1 → Stage.spread c u h U) :
    Procedure c U u :=
  .fresh u he fun h ht => (Stage.spread_iff hd h _).mp (hp h ht)

theorem Procedure.of_repaired {x y : Stage G m S A A} {u : Stage G m S A B}
    {U : Space Q B A} (hx : Repair c x) (hy : Repair c y)
    (hd : (y.events ++ u.events).Nodup) (hi : Stage.spread c u (fun _ => false) U)
    (hp : ∀ h : Fin m → Bool, tally h ≤ 1 → Stage.spread c (y.thenDo u) h U) :
    Procedure c U (x.thenDo (y.thenDo u)) :=
  .repaired x y u hx hy ((Stage.spread_iff (List.nodup_append.mp hd).2.1 _ _).mp hi)
    fun h ht => (Stage.spread_iff (u := y.thenDo u) hd h _).mp (hp h ht)

end

/-!
## Counting faults in an individual circuit operator

A script has no location names until it is placed. A branch records
one operator per vertex and the number of replacements, counted
before taking any spans. Each installed history induces a branch.
Only a marked vertex admits a free operator, on its own ports.
-/

section

variable {G : Alphabet Q} {J K : Type}

abbrev Script (G : Alphabet Q) (A B : Ports) := Net G Unit A B

def Branch : {A B : Ports} → Script G A B → ℕ → Act Q B A → Prop
  | _, _, .gate _ g, k, M => (k = 0 ∧ ∃ i, M = (G.gate g).op i) ∨ k = 1
  | _, _, .thenDo u v, k, M => ∃ a b L R,
    a + b = k ∧ Branch u a L ∧ Branch v b R ∧ M = R * L
  | _, _, .both u v, k, M => ∃ a b L R,
    a + b = k ∧ Branch u a L ∧ Branch v b R ∧ M = beside L R
  | _, _, .wires u d e, k, M => ∃ N, Branch u k N ∧ M = rename e d N

namespace Net

def forget (u : Net G J A B) : Script G A B := u.index fun _ => ()

def fired (h : J → Bool) (u : Net G J A B) := (u.events.filter h).length

theorem run_branch (h : J → Bool) (d : Hardware G J) (u : Net G J A B) :
    ∀ i, Branch u.forget (u.fired h) ((u.run h d).op i) := by
  induction u with
  | gate j g =>
    rw [run, fired, events, forget, index, List.filter_cons]
    cases h j
    · exact fun i => Or.inl ⟨rfl, i, rfl⟩
    exact fun _ => Or.inr rfl
  | thenDo u v hu hv =>
    rw [fired, events, List.filter_append, List.length_append]
    exact fun i => ⟨_, _, _, _, rfl, hu i.2, hv i.1, rfl⟩
  | both u v hu hv =>
    rw [fired, events, List.filter_append, List.length_append]
    exact fun i => ⟨_, _, _, _, rfl, hu i.1, hv i.2, rfl⟩
  | wires u i o ih => exact fun j => ⟨_, ih j, rfl⟩

theorem fired_false (u : Net G J A B) : u.fired (fun _ => false) = 0 := by
  simp [fired]

theorem fired_le {m : ℕ} (u : Net G (Fin m) A B) (h : Fin m → Bool)
    (hd : u.events.Nodup) : u.fired h ≤ tally h := by
  rw [fired, ← List.toFinset_card_of_nodup (hd.filter h), tally_eq_filter_card]
  refine card_le_card fun i hi => ?_
  exact mem_filter.mpr ⟨mem_univ _, (List.mem_filter.mp (List.mem_toFinset.mp hi)).2⟩

theorem forget_index (f : J → K) (u : Net G J A B) : (u.index f).forget = u.forget := by
  induction u <;> simp_all only [forget, index]

theorem forget_ticks (u : Net G J A B) : u.forget.ticks = u.ticks := ticks_index _ _

theorem forget_space (u : Net G J A B) : u.forget.space = u.space := space_index _ _

theorem forget_timed (u : Net G J A B) : u.forget.Timed ↔ u.Timed := timed_index _ _

end Net

end

/-!
## Fresh occurrence names for physical scripts

Construct a disjoint address type by recursion on the circuit.
An injection into a shared recipe slot set is chosen only once,
after scheduling. All legal faults refer to the compiled net.
-/

section

variable {G : Alphabet Q}

namespace Script

structure Tagged (u : Script G A B) where
  keys : Ports
  net : Net G keys A B
  erases : net.forget = u
  once : net.events.Nodup
  size : Fintype.card keys = u.events.length

theorem twice_once {u : Script G A B} {v : Script G C D} (t : Tagged u) (s : Tagged v) :
    ((t.net.index (Sum.inl (β := s.keys))).events ++
      (s.net.index (Sum.inr (α := t.keys))).events).Nodup := by
  rw [Net.events_index, Net.events_index]
  refine List.nodup_append'.mpr ⟨t.once.map Sum.inl_injective, s.once.map Sum.inr_injective, ?_⟩
  intro i hi hj
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
  obtain ⟨y, _, hy⟩ := List.mem_map.mp hj
  cases hy

theorem twice_size {u : Script G A B} {v : Script G C D} (t : Tagged u) (s : Tagged v) :
    Fintype.card (side t.keys s.keys) = (u.events ++ v.events).length := by
  change Fintype.card (t.keys ⊕ s.keys) = _
  rw [Fintype.card_sum, t.size, s.size, List.length_append]

def tag : {A B : Ports} → (u : Script G A B) → Tagged u
  | _, _, .gate _ g =>
    ⟨one, .gate () g, rfl, List.nodup_singleton _, Fintype.card_unit⟩
  | _, _, .thenDo u v =>
    let t := tag u
    let s := tag v
    ⟨side t.keys s.keys, (t.net.index Sum.inl).thenDo (s.net.index Sum.inr),
      congrArg₂ Net.thenDo ((Net.forget_index _ _).trans t.erases)
        ((Net.forget_index _ _).trans s.erases),
      twice_once t s, twice_size t s⟩
  | _, _, .both u v =>
    let t := tag u
    let s := tag v
    ⟨side t.keys s.keys, (t.net.index Sum.inl).both (s.net.index Sum.inr),
      congrArg₂ Net.both ((Net.forget_index _ _).trans t.erases)
        ((Net.forget_index _ _).trans s.erases),
      twice_once t s, twice_size t s⟩
  | _, _, .wires u d e =>
    let t := tag u
    ⟨t.keys, t.net.wires d e, congrArg (fun w => Net.wires w d e) t.erases,
      t.once, t.size⟩

variable (u : Script G A B) {m : ℕ} (h : u.events.length ≤ m)

def slot : (tag u).keys ↪ Fin m :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [(tag u).size, Fintype.card_fin]
    exact h))

def place := (tag u).net.index (slot u h)

theorem place_once : (place u h).events.Nodup := by
  rw [place, Net.events_index]
  exact (tag u).once.map (slot u h).injective

theorem place_forget : (place u h).forget = u :=
  (Net.forget_index _ _).trans (tag u).erases

theorem place_ticks : (place u h).ticks = u.ticks := by
  rw [← Net.forget_ticks, place_forget]

theorem place_space : (place u h).space = u.space := by
  rw [← Net.forget_space, place_forget]

theorem place_timed : (place u h).Timed ↔ u.Timed := by
  rw [← Net.forget_timed, place_forget]

theorem place_branch (a : Fin m → Bool) (d : Hardware G (Fin m))
    (i : ((place u h).run a d).Index) :
    ∃ k ≤ tally a, Branch u k (((place u h).run a d).op i) := by
  refine ⟨_, (place u h).fired_le a (place_once u h), ?_⟩
  have hv := Net.run_branch a d (place u h) i
  rwa [place_forget] at hv

end Script

end

end

/-!
## Deviation on a specified set of physical outputs

Keep the full input reference. Equality outside the damaged sites
is an equality of partial traces, tested on the matrix units. The
factorization theorem recovers the support of every unobserved
Kraus branch from this single marginal equality.
-/

section

variable {I Y D C : Type} [Fintype I] [DecidableEq I]
    [Fintype D] (e : Y ≃ D × C)

def omitRows (K : KrausFamily I Y) : KrausFamily I C where
  Index := K.Index × D
  op i := (K.op i.1).submatrix (fun x => e.symm (i.2, x)) id

/-- The output marginal with the input reference retained. This is
the corresponding block of the unnormalized Choi matrix. -/
def marginal (K : KrausFamily I Y) (a b : I) (x y : C) : ℂ :=
  ∑ d, K.map (Matrix.single a b 1) (e.symm (d, x)) (e.symm (d, y))

def SameOutside (K J : KrausFamily I Y) : Prop :=
  ∀ a b x y, marginal e K a b x y = marginal e J a b x y

theorem omitRows_entry (K : KrausFamily I Y) (a b : I) (x y : C) :
    (omitRows e K).map (Matrix.single a b 1) x y = marginal e K a b x y := by
  rw [KrausFamily.map_matrixUnit_apply, marginal]
  simp_rw [KrausFamily.map_matrixUnit_apply]
  change (∑ z : K.Index × D, K.op z.1 (e.symm (z.2, x)) a *
    star (K.op z.1 (e.symm (z.2, y)) b)) = _
  rw [Fintype.sum_prod_type, sum_comm]

theorem omitRows_map {K J : KrausFamily I Y} (h : SameOutside e K J) :
    (omitRows e K).map = (omitRows e J).map := by
  apply LinearMap.ext
  intro M
  rw [Matrix.matrix_eq_sum_single M, map_sum, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_sum, map_sum]
  refine sum_congr rfl fun b _ => ?_
  have h₀ : (omitRows e K).map (Matrix.single a b 1) =
      (omitRows e J).map (Matrix.single a b 1) := by
    ext x y
    rw [omitRows_entry, omitRows_entry, h a b x y]
  have hs : Matrix.single a b (M a b) = M a b • Matrix.single a b (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, map_smul, h₀]

variable [DecidableEq D]

/-- The operator obtained by applying the matrix unit |d⟩⟨b| to the
damaged tensor factor, leaving its complement unchanged. -/
def patch (d b : D) (M : Matrix Y I ℂ) : Matrix Y I ℂ :=
  fun x a => if (e x).1 = d then M (e.symm (b, (e x).2)) a else 0

theorem marginal_expansion [Finite C] {K J : KrausFamily I Y}
    (h : SameOutside e K J) (i : K.Index) :
    ∃ L : D → J.Index × D → ℂ, K.op i =
      ∑ d, ∑ j : J.Index × D, L d j • patch e d j.2 (J.op j.1) := by
  obtain ⟨T, ht⟩ := channel_factor (omitRows_map e h)
  refine ⟨fun d j => T (i, d) j, ?_⟩
  ext x a
  rw [Matrix.sum_apply, sum_eq_single (e x).1]
  · have he := congrFun (congrFun (ht (i, (e x).1)) (e x).2) a
    simp only [Matrix.sum_apply, Matrix.smul_apply, patch, ite_true, omitRows,
      Matrix.submatrix_apply, id_eq, Prod.mk.eta, Equiv.symm_apply_apply] at he ⊢
    exact he
  · intro d _ hd
    simp [Matrix.sum_apply, patch, Ne.symm hd]
  · simp

theorem marginal_support [Finite C] {K J : KrausFamily I Y}
    (h : SameOutside e K J) {U : Submodule ℂ (Matrix Y I ℂ)}
    (hu : ∀ d b j, patch e d b (J.op j) ∈ U) (i : K.Index) : K.op i ∈ U := by
  obtain ⟨L, hL⟩ := marginal_expansion e h i
  rw [hL]
  exact U.sum_mem fun _ _ => U.sum_mem fun _ _ => U.smul_mem _ (hu _ _ _)

end

section

variable {A B C D E F Q X Y Z : Ports}

section

variable {S : Ports}

/-!
## From small physical deviations to block-supported operators

The damaged set can vary by output block. The complement keeps
all other physical wires and the entire logical input reference.
A joint error on these sites is expanded into products of local
matrix units only after the partial-trace argument.
-/

section

abbrev BadPart (Q : Ports) (s : Finset S) := (i : s) → Q

abbrev GoodPart (Q : Ports) (s : Finset S) := (i : {j : S // j ∉ s}) → Q

def apart (Q : Ports) (s : Finset S) :
    words S Q ≃ BadPart Q s × GoodPart Q s :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ s) (fun _ => Q)

def apartAll (Q : Ports) (s : B → Finset S) :
    Wire B (words S Q) ≃ (∀ i, BadPart Q (s i)) × (∀ i, GoodPart Q (s i)) where
  toFun x := (fun i => (apart Q (s i) (x i)).1, fun i => (apart Q (s i) (x i)).2)
  invFun x i := (apart Q (s i)).symm (x.1 i, x.2 i)
  left_inv x := by funext i; simp
  right_inv x := by simp

theorem patch_mul {I Y D C Z : Type} [DecidableEq D] [Fintype Z]
    (e : Y ≃ D × C) (d b : D) (M : Matrix Y Z ℂ) (T : Matrix Z I ℂ) :
    patch e d b (M * T) = patch e d b M * T := by
  ext x a
  by_cases h : (e x).1 = d <;> simp [Matrix.mul_apply, patch, h]

theorem patch_bank (s : B → Finset S) (d b : ∀ i, BadPart Q (s i)) (E : Mat (words S Q) Q) :
    patch (apartAll Q s) d b (bank (fun _ : B => E)) =
      bank (fun i => patch (apart Q (s i)) (d i) (b i) E) := by
  ext x a
  simp only [bank, Matrix.piKron_apply, patch, Fintype.prod_ite_zero, ← funext_iff]
  rfl

/-- All matrix units on up to ℓ sites are correctable. -/
def Covers (c : Coding Q S) (ℓ : ℕ) :=
  ∀ s : Finset S, s.card ≤ ℓ → ∀ d b, c.cut.write (patch (apart Q s) d b c.encode)

variable {c : Coding Q S} {ℓ : ℕ}

theorem Covers.all (hc : Covers c ℓ) {s : B → Finset S} (hs : ∀ i, (s i).card ≤ ℓ)
    (d b : ∀ i, BadPart Q (s i)) {U : Space Q B A} {T : Act Q B A} (ht : T ∈ U) :
    patch (apartAll Q s) d b (bank (fun _ : B => c.encode) * T) ∈ c.cut.sent U := by
  rw [patch_mul, patch_bank]
  exact Submodule.subset_span ⟨_, T, fun i => hc _ (hs i) _ _, ht, rfl⟩

/-- A physical channel deviates from the encoded ideal on at most
ℓ sites of each output. Both channels act on the logical input. -/
def Deviated (ℓ : ℕ) (K J : KrausFamily (Wire A Q) (Wire B (words S Q))) : Prop :=
  ∃ s : B → Finset S, (∀ i, (s i).card ≤ ℓ) ∧ SameOutside (apartAll Q s) K J

def idealOutput (c : Coding Q S) (V : Device Q A B) :
    KrausFamily (Wire A Q) (Wire B (words S Q)) :=
  (KrausFamily.single (bank (fun _ : B => c.encode))).comp V

theorem Covers.support (hc : Covers c ℓ) {K : KrausFamily (Wire A Q) (Wire B (words S Q))}
    {V : Device Q A B} (h : Deviated ℓ K (idealOutput c V)) (i : K.Index) :
    K.op i ∈ c.cut.sent (Submodule.span ℂ (Set.range V.op)) := by
  obtain ⟨s, hs, he⟩ := h
  exact marginal_support _ he (fun d b j =>
    hc.all (U := Submodule.span ℂ (Set.range V.op)) hs d b
      (Submodule.subset_span ⟨j.2, rfl⟩)) i

end

/-!
## One-block density tests for correction

Probe an explicit generating set of correctable isometries. The
tests use one common reference for the entire logical letter.
They impose no arbitrary-input requirement on noisy correction.
-/

section

structure Probes (c : Coding Q S) (ℓ : ℕ) where
  tests : Set (Mat (words S Q) Q)
  normalized : ∀ M ∈ tests, Mᴴ * M = 1
  sector : ∀ M, c.cut.write M ↔ M ∈ Submodule.span ℂ tests
  covers : Covers c ℓ

namespace Probes

variable {c : Coding Q S} {ℓ : ℕ} (p : Probes c ℓ)
    {K : KrausFamily (words S Q) (words S Q)}

def Corrects (K : KrausFamily (words S Q) (words S Q)) : Prop :=
  (∃ ρ : Mat Q Q, K.map 1 = c.encode * ρ * c.encodeᴴ) ∧
  ∀ R ∈ p.tests, (K.comp (KrausFamily.single R)).map = (KrausFamily.single c.encode).map

def Confines (K : KrausFamily (words S Q) (words S Q)) : Prop :=
  ∀ R ∈ p.tests, ∃ s : Finset S, s.card ≤ ℓ ∧ SameOutside (apart Q s)
    (K.comp (KrausFamily.single R)) (KrausFamily.single c.encode)

theorem on_sector {T : Mat (words S Q) (words S Q)}
    {U : Submodule ℂ (Mat (words S Q) Q)} (ht : ∀ R ∈ p.tests, T * R ∈ U)
    {R : Mat (words S Q) Q} (h : c.cut.write R) : T * R ∈ U := by
  refine Submodule.span_induction (p := fun (M : Mat (words S Q) Q) _ => T * M ∈ U) ht ?_ ?_ ?_
    ((p.sector R).mp h)
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.mul_add]
    exact U.add_mem hm hn
  · intro a M _ hm
    rw [Matrix.mul_smul]
    exact U.smul_mem a hm

theorem reset (h : p.Corrects K) (i : K.Index) :
    Reset c.cut c.encode (K.op i) := by
  obtain ⟨⟨ρ, hρ⟩, he⟩ := h
  refine ⟨codedRange_of_mixed hρ i, ?_⟩
  intro R hr
  have hw : K.op i * R ∈ Submodule.span ℂ ({c.encode} : Set (Mat (words S Q) Q)) := by
    refine p.on_sector ?_ hr
    intro T ht
    obtain ⟨a, ha⟩ := restores_one (he T ht) i
    exact Submodule.mem_span_singleton.mpr ⟨a, ha.symm⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨a, ha.symm⟩

theorem confined (h : p.Confines K) (i : K.Index) : ContainsErrors c.cut (K.op i) := by
  intro R hr
  refine (p.sector _).mpr (p.on_sector ?_ hr)
  intro T ht
  obtain ⟨s, hs, he⟩ := h T ht
  exact marginal_support _ he (fun d b _ => (p.sector _).mp (p.covers s hs d b)) (i, ())

end Probes

variable {G : Alphabet Q} {m ℓ : ℕ} {c : Coding Q S}

def Stage.singleRun (u : Stage G m S one one) (h : Fin m → Bool)
    (d : Hardware G (Fin m)) : KrausFamily (words S Q) (words S Q) where
  Index := (u.run h d).Index
  op i := stripOne (blocks ((u.run h d).op i))

theorem Stage.singleRun_tp (u : Stage G m S one one) (h : Fin m → Bool)
    (d : Hardware G (Fin m)) : (Stage.singleRun u h d).IsTP :=
  ((u.run_tp h d).reindex (collect one S Q).symm (collect one S Q).symm).reindex
    (oneBasis (words S Q)).symm (oneBasis (words S Q)).symm

theorem Repair.of_marginals {u : Stage G m S one one} (hd : u.events.Nodup)
    (p : Probes c ℓ)
    (hq : ∀ d, p.Corrects (Stage.singleRun u (fun _ => false) d))
    (hn : ∀ h : Fin m → Bool, tally h ≤ 1 → ∀ d, p.Confines (Stage.singleRun u h d)) :
    Repair c u :=
  .of_channels hd (fun d => p.reset (hq d)) (fun h ht d => p.confined (hn h ht d))

end

end

/-!
## One-level computation-code tests on whole channels

A standalone recovery is tested only on its one-block inputs.
A fresh procedure and a rectangle use the exact encoded Choi
input. No internal Kraus label, decoder factor, recursive fault
tree or estimate of success occurs in these tests.
-/

section

variable {G : Alphabet Q} {S : Ports} {m ℓ : ℕ} {c : Coding Q S}

namespace Stage

def grouped (u : Stage G m S A B) (h : Fin m → Bool)
    (d : Hardware G (Fin m)) : Device (words S Q) A B :=
  (u.run h d).reindex (collect A S Q).symm (collect B S Q).symm

theorem grouped_tp (u : Stage G m S A B) (h : Fin m → Bool)
    (d : Hardware G (Fin m)) : (grouped u h d).IsTP :=
  (u.run_tp h d).reindex _ _

def encodedRun (c : Coding Q S) (u : Stage G m S A B) (h : Fin m → Bool)
    (d : Hardware G (Fin m)) : KrausFamily (Wire A Q) (Wire B (words S Q)) :=
  (grouped u h d).comp (KrausFamily.single (bank (fun _ : A => c.encode)))

theorem encodedRun_tp (c : Coding Q S) (u : Stage G m S A B) (h : Fin m → Bool)
    (d : Hardware G (Fin m)) : (encodedRun c u h d).IsTP := by
  refine (grouped_tp u h d).comp ?_
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, bank,
    Matrix.piKron_conjTranspose, Matrix.piKron_mul, c.gram, Matrix.piKron_one]

def Deviates (c : Coding Q S) (ℓ : ℕ) (u : Stage G m S A B) (V : Device Q A B) :=
  ∀ h : Fin m → Bool, tally h ≤ 1 → ∀ d,
    Deviated ℓ (encodedRun c u h d) (idealOutput c V)

def Exact (c : Coding Q S) (u : Stage G m S A B) (V : Device Q A B) :=
  ∀ d, (encodedRun c u (fun _ => false) d).map = (idealOutput c V).map

theorem physical_spread {u : Stage G m S A B} {V : Device Q A B}
    (hc : Covers c ℓ) (hu : Deviates c ℓ u V) (h : Fin m → Bool) (ht : tally h ≤ 1) :
    spread c u h (Submodule.span ℂ (Set.range V.op)) :=
  fun d i => hc.support (hu h ht d) (i, ())

theorem exact_spread {u : Stage G m S A B} {V : Device Q A B}
    (hu : Exact c u V) :
    spread c u (fun _ => false) (Submodule.span ℂ (Set.range V.op)) := by
  intro d i
  refine channel_span (hu d) ?_ (i, ())
  intro j
  exact Submodule.subset_span ⟨fun _ => c.encode, V.op j.2, fun _ => c.writes,
    Submodule.subset_span ⟨j.2, rfl⟩, rfl⟩

end Stage

/-- The arms of a recovery bank can have different physical circuits. -/
inductive PhysicalRepair (p : Probes c ℓ) :
    {A : Ports} → Stage G m S A A → Prop where
  | single (u : Stage G m S one one)
      (quiet : ∀ d, p.Corrects (Stage.singleRun u (fun _ => false) d))
      (noisy : ∀ h : Fin m → Bool, tally h ≤ 1 → ∀ d, p.Confines (Stage.singleRun u h d)) :
      PhysicalRepair p u
  | pair {A B : Ports} {u : Stage G m S A A} {v : Stage G m S B B}
      (hu : PhysicalRepair p u) (hv : PhysicalRepair p v) : PhysicalRepair p (pairStages u v)
  | move {A B : Ports} {u : Stage G m S A A} (e : B ≃ A)
      (hu : PhysicalRepair p u) : PhysicalRepair p (moveStage e u)

theorem PhysicalRepair.repair {p : Probes c ℓ} {u : Stage G m S A A}
    (h : PhysicalRepair p u) (hd : u.events.Nodup) : Repair c u := by
  induction h with
  | single u quiet noisy => exact .of_marginals hd p quiet noisy
  | pair _ _ a b =>
    have hs := List.nodup_append.mp hd
    exact .pair (a hs.1) (b hs.2.1)
  | move e _ a => exact .move e (a hd)

inductive PhysicalProcedure (p : Probes c ℓ) (V : Device Q A B) : Stage G m S A B → Prop where
  | fresh (u : Stage G m S A B) (empty : IsEmpty A)
      (noisy : Stage.Deviates c ℓ u V) : PhysicalProcedure p V u
  | repaired (x y : Stage G m S A A) (u : Stage G m S A B)
      (first : PhysicalRepair p x) (second : PhysicalRepair p y)
      (ideal : Stage.Exact c u V)
      (noisy : Stage.Deviates c ℓ (y.thenDo u) V) :
      PhysicalProcedure p V (x.thenDo (y.thenDo u))

theorem PhysicalProcedure.procedure {p : Probes c ℓ} {V : Device Q A B} {u : Stage G m S A B}
    (h : PhysicalProcedure p V u) (hd : u.events.Nodup) :
    Procedure c (Submodule.span ℂ (Set.range V.op)) u := by
  cases h with
  | fresh u he hu => exact .of_fresh hd he (Stage.physical_spread p.covers hu)
  | repaired x y u hx hy hi hu =>
    have hs := List.nodup_append.mp hd
    have hs' := List.nodup_append.mp hs.2.1
    exact .of_repaired (hx.repair hs.1) (hy.repair hs'.1) hs.2.1
      (Stage.exact_spread hi) (Stage.physical_spread p.covers hu)

end

/-!
## Channel-level translation between a recipe and its interpreter

The proof accepts implementations with different hidden records.
The input and output registers, physical marks, and resulting
completely positive maps are compared on the full matrix algebra.
-/

section

variable {G : Alphabet Q} {S : Ports} {m : ℕ} {h : Fin m → Bool}

theorem reset_mixed {c : Coding Q S} {K : KrausFamily (words S Q) (words S Q)}
    (h : ∀ i, Reset c.cut c.encode (K.op i)) :
    ∃ ρ : Mat Q Q, K.map 1 = c.encode * ρ * c.encodeᴴ := by
  choose L he using fun i => (h i).1
  refine ⟨∑ i, L i * (L i)ᴴ, ?_⟩
  rw [KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_one, he, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem Stage.via_channel {u : Stage G m S A B} (hd : u.events.Nodup)
    {W : Space (words S Q) B A}
    (hx : ∀ d, ∃ K : Device (words S Q) A B,
      (grouped u h d).map = K.map ∧ ∀ i, K.op i ∈ W) :
    grouping (u.path h) ≤ W := by
  apply (passes_iff hd h W).mp
  intro d i
  obtain ⟨K, he, hK⟩ := hx d
  exact channel_span he hK i

theorem Stage.via_single {u : Stage G m S one one} (hd : u.events.Nodup)
    {P : Mat (words S Q) (words S Q) → Prop}
    (hx : ∀ d, ∃ K : KrausFamily (words S Q) (words S Q),
      (singleRun u h d).map = K.map ∧ ∀ i, P (K.op i)) :
    grouping (u.path h) ≤ onBlocks P one := by
  apply (passes_iff hd h _).mp
  intro d i
  obtain ⟨K, he, hK⟩ := hx d
  let F := rebase (oneBasis (words S Q)) (oneBasis (words S Q))
  have hs : ∀ j, K.op j ∈ (onBlocks P one).comap F := by
    intro j
    exact Submodule.subset_span ⟨fun _ => K.op j, fun _ => hK j, (one_bank (K.op j)).symm⟩
  exact channel_span he hs i

theorem Repair.via_single {u : Stage G m S one one} {c : Coding Q S} (hd : u.events.Nodup)
    (quiet : ∀ d, ∃ K : KrausFamily (words S Q) (words S Q),
      (Stage.singleRun u (fun _ => false) d).map = K.map ∧ ∀ i, Reset c.cut c.encode (K.op i))
    (noisy : ∀ h : Fin m → Bool, tally h ≤ 1 →
      ∀ d, ∃ K : KrausFamily (words S Q) (words S Q),
        (Stage.singleRun u h d).map = K.map ∧ ∀ i, ContainsErrors c.cut (K.op i)) :
    Repair c u :=
  ⟨Stage.via_single hd quiet, fun flag hf => Stage.via_single hd (noisy flag hf)⟩

end

/-!
## Why a classical table of basis inputs is insufficient

The sign gate has precisely the same basis density outputs as a
wait. They differ on the off-diagonal block of the physical test,
even before applying any further gates.
-/

namespace PhaseTest

def signGate : Matrix Bool Bool ℂ := Matrix.diagonal fun b => if b then -1 else 1

def keep : Bool ≃ Unit × Bool :=
  ⟨fun x => ((), x), Prod.snd, fun _ => rfl, fun _ => rfl⟩

theorem sign_tp : (KrausFamily.single signGate).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single,
    signGate, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext x y
  cases x <;> cases y <;> simp

theorem basis_equal (x : Bool) :
    (KrausFamily.single signGate).map (Matrix.single x x 1) =
      (KrausFamily.single (1 : Matrix Bool Bool ℂ)).map (Matrix.single x x 1) := by
  rw [KrausFamily.map_single, KrausFamily.map_single, Matrix.conjTranspose_one,
    Matrix.mul_one, Matrix.one_mul, signGate, Matrix.diagonal_conjTranspose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases x <;> cases i <;> cases j <;> simp

theorem reference_detects :
    ¬ SameOutside keep (KrausFamily.single signGate)
        (KrausFamily.single (1 : Matrix Bool Bool ℂ)) := by
  intro h
  have hh := h false true false true
  rw [marginal, marginal, Fintype.sum_unique, Fintype.sum_unique, KrausFamily.map_single,
    KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, signGate,
    Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul] at hh
  norm_num [keep, Matrix.single_apply] at hh

end PhaseTest

end

end

end FTQCLean.AharonovBenOr.LevelReduction

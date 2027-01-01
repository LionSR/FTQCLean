/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.NNCultivation

/-!
# Checks laid out from a template

A *template* (`VerifiedCat.Tmpl`) is a small check drawn on the square grid around the origin: cat
qubits `0, …, N - 1` at the points `tpos k`, the qubit `k > 0` grown by a CNOT gate from
`par k`; the cat qubit `k` is coupled to the data qubit at the point `sl k`, if there is one; and
parities `p < P` between the cat qubits `pa p` and `pb p` with the ancilla at `apos p`. Placed at a
point `c` of a layout of the data qubits (`VerifiedCat.Layout`), the template gives a check
(`VerifiedCat.gCheck`): a cat qubit with a data qubit at its point `c + sl k` is the cat qubit of
that data qubit; the others are bridges, indexed like data qubits whose data qubits are never
touched, as in `FTQCLean/FT/Magic/Cultivation/NNCheck.lean`.

## Main definitions

* `VerifiedCat.Tmpl`, `VerifiedCat.Tmpl.Valid`, `VerifiedCat.Tmpl.Local`.
* `VerifiedCat.Layout`: positions of the data qubits in the plane.
* `VerifiedCat.gCheck`, `VerifiedCat.gAny`: the check of a template at a point.

## Main statements

* `VerifiedCat.gCheck_hasRounds`, `VerifiedCat.gAny_ideal`, `VerifiedCat.gAny_onData`,
  `VerifiedCat.compress_gAny_measured`, `VerifiedCat.gCheck_avoids`: what the round theorems
  need.
* `VerifiedCat.gCheck_adj`: for a local template, every two-qubit gate acts on neighbours.
* `VerifiedCat.gCheck_box`: every qubit the check uses lies in a box around its point.
-/

open Matrix

namespace VerifiedCat

theorem const_of_isTreeFrom {J β : Type*} [DecidableEq J] (x : J → β) (b : β)
    (l : List (J × J)) : ∀ (S : Finset J), IsTreeFrom S l → (∀ pq ∈ l, x pq.1 = x pq.2) →
      (∀ a ∈ S, x a = b) → ∀ a ∈ l.map Prod.snd, x a = b := by
  induction l with
  | nil => exact fun _ _ _ _ a ha => absurd ha List.not_mem_nil
  | cons pq l ih =>
    rintro S ⟨h1, -, h3⟩ hx hS
    have hq : x pq.2 = b := (hx pq List.mem_cons_self).symm.trans (hS _ h1)
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hq
    · exact ih _ h3 (fun pq' h => hx pq' (List.mem_cons_of_mem _ h))
        (fun a' ha' => by
          rcases Finset.mem_insert.1 ha' with rfl | ha'
          · exact hq
          · exact hS a' ha') a ha

instance IsTreeFrom.decidable {J : Type*} [DecidableEq J] :
    ∀ (S : Finset J) (l : List (J × J)), Decidable (IsTreeFrom S l)
  | _, [] => isTrue trivial
  | S, pq :: l =>
    haveI := IsTreeFrom.decidable (insert pq.2 S) l
    inferInstanceAs (Decidable (pq.1 ∈ S ∧ pq.2 ∉ S ∧ IsTreeFrom (insert pq.2 S) l))

theorem isTreeFrom_append_singleton {J : Type*} [DecidableEq J] (x : J × J) :
    ∀ (l : List (J × J)) (S : Finset J), IsTreeFrom S l →
      x.1 ∈ S ∪ (l.map Prod.snd).toFinset → x.2 ∉ S ∪ (l.map Prod.snd).toFinset →
        IsTreeFrom S (l ++ [x])
  | [], S, _, h1, h2 => by
    simp only [List.map_nil, List.toFinset_nil, Finset.union_empty] at h1 h2
    exact ⟨h1, h2, trivial⟩
  | pq :: l, S, ⟨ha, hb, hl⟩, h1, h2 => by
    refine ⟨ha, hb, isTreeFrom_append_singleton x l _ hl ?_ ?_⟩
    · simp only [List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at h1 ⊢
      tauto
    · simp only [List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at h2 ⊢
      tauto

/-- A list of pairs grows along a tree from `r` if each second entry is new and each first entry
is `r` or an earlier second entry. -/
theorem isTreeFrom_of_prev {J : Type*} [DecidableEq J] (r : J) (f : ℕ → J × J) :
    ∀ P : ℕ, (∀ p < P, (f p).2 ≠ r) → (∀ p < P, ∀ p' < p, (f p).2 ≠ (f p').2) →
      (∀ p < P, (f p).1 = r ∨ ∃ p' < p, (f p').2 = (f p).1) →
        IsTreeFrom {r} ((List.range P).map f)
  | 0, _, _, _ => trivial
  | P + 1, h1, h2, h3 => by
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine isTreeFrom_append_singleton _ _ _
      (isTreeFrom_of_prev r f P (fun p hp => h1 p (by omega))
        (fun p hp p' hp' => h2 p (by omega) p' hp') (fun p hp => h3 p (by omega))) ?_ ?_
    · rcases h3 P (by omega) with h | ⟨p', hp', h⟩
      · simp [h]
      · refine Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨f p',
          List.mem_map.2 ⟨p', List.mem_range.2 hp', rfl⟩, h⟩))
    · simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, List.mem_map,
        List.mem_range, not_or, not_exists, not_and]
      refine ⟨h1 P (by omega), fun pq ⟨p', hp', hpq⟩ hq => ?_⟩
      subst hpq
      exact h2 P (by omega) p' hp' hq.symm

/-- A template of a check on the square grid. -/
structure Tmpl where
  /-- The number of cat qubits. -/
  N : ℕ
  /-- The position of the cat qubit `k`. -/
  tpos : ℕ → ℤ × ℤ
  /-- The cat qubit `k > 0` is grown from `par k`. -/
  par : ℕ → ℕ
  /-- The offset of the data qubit coupled to the cat qubit `k`, if any. -/
  sl : ℕ → Option (ℤ × ℤ)
  /-- The number of parities in a round. -/
  P : ℕ
  /-- The first end of the parity `p`. -/
  pa : ℕ → ℕ
  /-- The second end of the parity `p`. -/
  pb : ℕ → ℕ
  /-- The position of the ancilla of the parity `p`. -/
  apos : ℕ → ℤ × ℤ

/-- A template is valid if the cat grows along a tree, the offsets are distinct, and the parities
join all the cat qubits coupled to data along a tree. -/
structure Tmpl.Valid (t : Tmpl) : Prop where
  pos : 0 < t.N
  par_lt : ∀ k < t.N, 0 < k → t.par k < k
  sl_inj : ∀ k < t.N, ∀ k' < t.N, ∀ o, t.sl k = some o → t.sl k' = some o → k = k'
  pa_lt : ∀ p < t.P, t.pa p < t.N
  pb_lt : ∀ p < t.P, t.pb p < t.N
  tree : IsTreeFrom {t.pa 0} ((List.range t.P).map fun p => (t.pa p, t.pb p))
  teeth : ∀ k < t.N, t.sl k ≠ none → k = t.pa 0 ∨ ∃ p < t.P, t.pb p = k

/-- A template is local if every CNOT gate acts on neighbours of the grid. -/
structure Tmpl.Local (t : Tmpl) : Prop where
  grow : ∀ k < t.N, 0 < k → GridAdj (t.tpos (t.par k)) (t.tpos k)
  tooth : ∀ k < t.N, ∀ o, t.sl k = some o → GridAdj (t.tpos k) o
  anc : ∀ p < t.P, GridAdj (t.tpos (t.pa p)) (t.apos p) ∧ GridAdj (t.tpos (t.pb p)) (t.apos p)

/-- Positions of the data qubits in the plane, and the bridges. -/
structure Layout (ι B : Type) where
  /-- The position of the data qubit `q`. -/
  dpos : ι → ℤ × ℤ
  dpos_inj : Function.Injective dpos
  /-- The bridge of the cat qubit `k` of a template. -/
  bj : ℕ → B
  /-- The number of bridges. -/
  NB : ℕ
  bj_inj : Set.InjOn bj (Set.Iio NB)

section Gadget

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]
  (L : Layout ι B) (t : Tmpl) (c : ℤ × ℤ)

/-- The data qubit at a point, if any. -/
noncomputable def Layout.qAt (p : ℤ × ℤ) : Option ι :=
  haveI := Classical.dec (∃ q, L.dpos q = p)
  if h : ∃ q, L.dpos q = p then some h.choose else none

omit [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] in
theorem Layout.qAt_dpos (q : ι) : L.qAt (L.dpos q) = some q := by
  have h : ∃ q', L.dpos q' = L.dpos q := ⟨q, rfl⟩
  simp only [Layout.qAt, h, ↓reduceDIte, Option.some.injEq]
  exact L.dpos_inj h.choose_spec

omit [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] in
theorem Layout.dpos_of_qAt {p : ℤ × ℤ} {q : ι} (h : L.qAt p = some q) : L.dpos q = p := by
  unfold Layout.qAt at h
  split_ifs at h with h'
  obtain rfl := Option.some.inj h
  exact h'.choose_spec

/-- The qubit of the cat qubit `k` of the template at `c`: the data qubit at `c + sl k`, or a
bridge. -/
noncomputable def lab (k : ℕ) : ι ⊕ B :=
  match (t.sl k).bind fun o => L.qAt (c + o) with
  | some q => .inl q
  | none => .inr (L.bj k)

omit [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] in
theorem lab_of_dpos {k : ℕ} {o : ℤ × ℤ} (h : t.sl k = some o) {q : ι} (hq : L.dpos q = c + o) :
    lab L t c k = .inl q := by
  simp only [lab, h, Option.bind_some, ← hq, L.qAt_dpos]

omit [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] in
theorem lab_eq_inl {k : ℕ} {q : ι} (h : lab L t c k = .inl q) :
    ∃ o, t.sl k = some o ∧ L.dpos q = c + o := by
  unfold lab at h
  split at h
  · rename_i q' hq'
    obtain rfl := Sum.inl.inj h
    obtain ⟨o, ho, hq⟩ := Option.bind_eq_some_iff.1 hq'
    exact ⟨o, ho, L.dpos_of_qAt hq⟩
  · exact absurd h Sum.inr_ne_inl

omit [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] in
theorem lab_eq_inr {k : ℕ} {b : B} (h : lab L t c k = .inr b) : b = L.bj k := by
  unfold lab at h
  split at h
  · exact absurd h Sum.inl_ne_inr
  · exact (Sum.inr.inj h).symm


omit [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] in
theorem lab_injOn (ht : t.Valid) (htN : t.N ≤ L.NB) : Set.InjOn (lab L t c) (Set.Iio t.N) := by
  intro k hk k' hk' h
  rw [Set.mem_Iio] at hk hk'
  rcases hl : lab L t c k with q | b
  · obtain ⟨o, ho, hq⟩ := lab_eq_inl L t c hl
    obtain ⟨o', ho', hq'⟩ := lab_eq_inl L t c (h ▸ hl)
    exact ht.sl_inj k hk k' hk' o ho (by rw [ho', add_left_cancel (hq'.symm.trans hq)])
  · have h1 := lab_eq_inr L t c hl
    have h2 := lab_eq_inr L t c (h ▸ hl)
    exact L.bj_inj (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) (h1.symm.trans h2)

/-- The gates that grow the cat. -/
noncomputable def gGrow : List ((ι ⊕ B) × (ι ⊕ B)) :=
  (List.range' 1 (t.N - 1)).map fun k => (lab L t c (t.par k), lab L t c k)

omit [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] in
theorem gCat_eq (ht : t.Valid) : lab L t c 0 :: (gGrow L t c).map Prod.snd =
    (List.range' 0 t.N).map (lab L t c) := by
  obtain ⟨m, hm⟩ : ∃ m, t.N = m + 1 := ⟨t.N - 1, by have := ht.pos; omega⟩
  rw [gGrow, List.map_map, hm, List.range'_succ, Nat.add_sub_cancel]
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] in
theorem gCat_nodup (ht : t.Valid) (htN : t.N ≤ L.NB) :
    (lab L t c 0 :: (gGrow L t c).map Prod.snd).Nodup := by
  rw [gCat_eq L t c ht]
  refine List.Nodup.map_on (fun a ha b hb h => lab_injOn L t c ht htN ?_ ?_ h) List.nodup_range'
  · simp only [List.mem_range'_1] at ha; exact Set.mem_Iio.2 (by omega)
  · simp only [List.mem_range'_1] at hb; exact Set.mem_Iio.2 (by omega)

omit [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] in
theorem mem_gCat (ht : t.Valid) {k : ℕ} (hk : k < t.N) :
    lab L t c k ∈ lab L t c 0 :: (gGrow L t c).map Prod.snd := by
  rw [gCat_eq L t c ht, List.mem_map]
  exact ⟨k, List.mem_range'_1.2 ⟨Nat.zero_le _, by omega⟩, rfl⟩

/-- The data qubits of `T`. -/
def gSupp (T : Finset ι) : Finset (ι ⊕ B) := T.map Function.Embedding.inl

omit [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] in
theorem mem_gSupp {T : Finset ι} {v : ι ⊕ B} : v ∈ gSupp T ↔ ∃ q ∈ T, v = .inl q := by
  simp [gSupp, eq_comm]

/-- The data qubits of `T` are at the offsets of the template. -/
def Fits (T : Finset ι) : Prop := ∀ q ∈ T, ∃ k < t.N, t.sl k = some (L.dpos q - c)

omit [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] in
theorem Fits.exists {T : Finset ι} (hT : Fits L t c T) {q : ι} (hq : q ∈ T) :
    ∃ k < t.N, lab L t c k = .inl q ∧ t.sl k = some (L.dpos q - c) := by
  obtain ⟨k, hk, hs⟩ := hT q hq
  exact ⟨k, hk, lab_of_dpos L t c hs (by abel), hs⟩

omit [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] in
theorem gSupp_mem (ht : t.Valid) {T : Finset ι} (hT : Fits L t c T) :
    ∀ v ∈ gSupp (B := B) T, v ∈ lab L t c 0 :: (gGrow L t c).map Prod.snd := by
  intro v hv
  obtain ⟨q, hq, rfl⟩ := mem_gSupp.1 hv
  obtain ⟨k, hk, hl, -⟩ := Fits.exists L t c hT hq
  rw [← hl]
  exact mem_gCat L t c ht hk


/-- The ends of the parity `e.2`, in each round. -/
noncomputable def gEnds {R : ℕ} (e : Fin R × Fin t.P) : (ι ⊕ B) × (ι ⊕ B) :=
  (lab L t c (t.pa e.2), lab L t c (t.pb e.2))


/-- **The check of the template `t` at the point `c`**, coupled to the data qubits `T`, with
`R` rounds of the parities of the template. -/
noncomputable def gCheck (ht : t.Valid) (htN : t.N ≤ L.NB) (U : ι → Matrix F2 F2 ℂ)
    (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset ι) (hT : Fits L t c T) (R : ℕ) :
    Check (ι ⊕ B) (Fin R × Fin t.P) :=
  Check.tree (Sum.elim U fun _ => 1) (by rintro (q | b) <;> simp [hU]) (gEnds L t c) 0
    (lab L t c 0) (gGrow L t c) (gCat_nodup L t c ht htN) (gSupp T) (gSupp_mem L t c ht hT)
    (gridRounds R t.P).flatten (nodup_gridRounds_flatten _ _) mem_gridRounds_flatten

/-- The check as a check with its type of parities. -/
noncomputable def gAny (ht : t.Valid) (htN : t.N ≤ L.NB) (U : ι → Matrix F2 F2 ℂ)
    (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset ι) (hT : Fits L t c T) (R : ℕ) :
    AnyCheck (ι ⊕ B) :=
  @AnyCheck.mk _ _ (Fin R × Fin t.P) inferInstance inferInstance
    (gCheck L t c ht htN U hU T hT R)

variable (ht : t.Valid) (htN : t.N ≤ L.NB) (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1)
  (T : Finset ι) (hT : Fits L t c T) (R : ℕ)

omit [Fintype ι] [Fintype B] in
theorem gCheck_circuit : (gCheck L t c ht htN U hU T hT R).circuit =
    (Loc.root (lab L t c 0) :: (gGrow L t c).map fun pq => Loc.grow pq.1 pq.2) ++
      ((gridRounds R t.P).flatten.flatMap verifyLocs ++
        ((lab L t c 0 :: (gGrow L t c).map Prod.snd).filter (· ∈ gSupp T)).flatMap coupleLocs) ++
      (lab L t c 0 :: (gGrow L t c).map Prod.snd).map Loc.read := rfl

omit [Fintype ι] [Fintype B] in
/-- The check has `R` rounds of parities. -/
theorem gCheck_hasRounds :
    ∃ cpl, (gCheck L t c ht htN U hU T hT R).HasRounds (gridRounds R t.P) cpl := by
  refine ⟨((lab L t c 0 :: (gGrow L t c).map Prod.snd).filter (· ∈ gSupp T)).flatMap coupleLocs,
    ⟨?_, nodup_gridRounds_flatten _ _, ?_, ?_, ?_⟩⟩
  · change (gridRounds R t.P).flatten.flatMap verifyLocs ++ _ = _
    rw [flatMap_flatten]
    rfl
  · intro ℓ hℓ
    obtain ⟨q, -, hq⟩ := List.mem_flatMap.1 hℓ
    simp only [coupleLocs, List.mem_cons, List.not_mem_nil, or_false] at hq
    exact ⟨q, hq⟩
  · intro ℓ hℓ p
    change ℓ ∈ Loc.root _ :: List.map _ _ at hℓ
    rcases List.mem_cons.1 hℓ with rfl | hℓ
    · simp [Check.support]
    · obtain ⟨pq, _, rfl⟩ := List.mem_map.1 hℓ
      simp [Check.support]
  · intro r hr x hx
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hr
    have hpar : ∀ pq ∈ (List.range t.P).map (fun p => (t.pa p, t.pb p)),
        (x ∘ lab L t c) pq.1 = (x ∘ lab L t c) pq.2 := by
      intro pq hpq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hpq
      exact hx (r, ⟨p, List.mem_range.1 hp⟩) (List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩)
    have key := const_of_isTreeFrom (x ∘ lab L t c) (x (lab L t c (t.pa 0))) _ _ ht.tree hpar
      (fun a ha => by rw [Finset.mem_singleton.1 ha]; rfl)
    refine ⟨x (lab L t c (t.pa 0)), fun v hv => ?_⟩
    obtain ⟨q, hq, rfl⟩ := mem_gSupp.1 hv
    obtain ⟨k, hk, hl, hs⟩ := Fits.exists L t c hT hq
    rw [← hl]
    rcases ht.teeth k hk (by rw [hs]; exact Option.some_ne_none _) with rfl | ⟨p, hp, rfl⟩
    · rfl
    · exact key _ (List.mem_map.2 ⟨(t.pa p, t.pb p), List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩,
        rfl⟩)

omit [Fintype ι] [Fintype B] in
theorem gAny_hasRoundsAtLeast {d : ℕ} (hR : d ≤ R) :
    (gAny L t c ht htN U hU T hT R).HasRoundsAtLeast d := by
  obtain ⟨cpl, hc⟩ := gCheck_hasRounds L t c ht htN U hU T hT R
  exact ⟨gridRounds R t.P, cpl, hc, hR.trans (length_gridRounds R t.P).ge⟩

/-- **Without faults the check measures `M`.** -/
theorem gAny_ideal : (gAny L t c ht htN U hU T hT R).Ideal := by
  intro K v m hK
  have hK' : K = (gCheck L t c ht htN U hU T hT R).ideal
      (gCheck L t c ht htN U hU T hT R).circuit := hK.eq_ideal
  have htree : IsTreeFrom {lab L t c 0} (gGrow L t c) := by
    have h := isTreeFrom_of_par (lab L t c) (fun k => if k < t.N then t.par k else 0)
      (fun k hk => by split_ifs with h; exacts [ht.par_lt k h hk, hk]) (t.N - 1) 1 one_pos
      (by
        refine (lab_injOn L t c ht htN).mono fun k hk => ?_
        rw [Set.mem_Iio] at hk ⊢
        have := ht.pos
        omega)
    have h1 : (Finset.range 1).image (lab L t c) = {lab L t c 0} := by simp
    rw [h1] at h
    convert h using 1
    refine List.map_congr_left fun k hk => ?_
    rw [List.mem_range'_1] at hk
    simp only [show k < t.N by omega, ↓reduceIte]
  have hends : ∀ e : Fin R × Fin t.P,
      (gEnds L t c e).1 ∈ lab L t c 0 :: (gGrow L t c).map Prod.snd ∧
        (gEnds L t c e).2 ∈ lab L t c 0 :: (gGrow L t c).map Prod.snd :=
    fun e => ⟨mem_gCat L t c ht (ht.pa_lt _ e.2.isLt), mem_gCat L t c ht (ht.pb_lt _ e.2.isLt)⟩
  obtain ⟨a, -, h⟩ := Check.tree_ideal (Sum.elim U fun _ => 1)
    (by rintro (q | b) <;> simp [hU]) (gEnds L t c) 0 (lab L t c 0) (gGrow L t c)
    (gCat_nodup L t c ht htN) (gSupp T) (gSupp_mem L t c ht hT) (gridRounds R t.P).flatten
    (nodup_gridRounds_flatten _ _) mem_gridRounds_flatten hends htree
  have hs : (∏ q ∈ (lab L t c 0 :: (gGrow L t c).map Prod.snd).toFinset,
      if (0 : ι ⊕ B → F2) q = 0 then (1 : ℂ) else -1) = 1 :=
    Finset.prod_eq_one fun _ _ => by simp
  have h1 := h v m
  rw [hs, one_smul] at h1
  rw [hK']
  exact ⟨_, h1⟩

omit [Fintype ι] [Fintype B] in
theorem gCheck_factor_inl :
    (fun q => (gCheck L t c ht htN U hU T hT R).factor (Sum.inl q)) =
      fun q => if q ∈ T then U q * xpow 1 * (U q)ᴴ else 1 := by
  funext q
  have : (Sum.inl q : ι ⊕ B) ∈ (gCheck L t c ht htN U hU T hT R).supp ↔ q ∈ T := by
    change _ ∈ gSupp T ↔ _
    rw [mem_gSupp]
    simp
  simp only [Check.factor, this]
  rfl

omit [Fintype ι] [Fintype B] in
theorem gCheck_factor_inr (b : B) : (gCheck L t c ht htN U hU T hT R).factor (Sum.inr b) = 1 := by
  have : (Sum.inr b : ι ⊕ B) ∉ (gCheck L t c ht htN U hU T hT R).supp := fun h => by
    obtain ⟨q, -, hq⟩ := mem_gSupp.1 h
    exact Sum.inr_ne_inl hq
  simp only [Check.factor, this, ↓reduceIte]

/-- What the check measures, on the data qubits. -/
theorem compress_gAny_measured :
    compress (κ := B) (gAny L t c ht htN U hU T hT R).check.measured =
      piKron (fun q => if q ∈ T then U q * xpow 1 * (U q)ᴴ else 1) := by
  change compress (Check.measured (gCheck L t c ht htN U hU T hT R)) = _
  rw [Check.measured, compress_piKron _ (gCheck_factor_inr L t c ht htN U hU T hT R),
    gCheck_factor_inl]

theorem gAny_onData : (gAny L t c ht htN U hU T hT R).OnData := by
  intro v
  rw [compress_gAny_measured]
  change Check.measured (gCheck L t c ht htN U hU T hT R) *ᵥ _ = _
  rw [Check.measured, piKron_mulVec_ext _ (gCheck_factor_inr L t c ht htN U hU T hT R),
    gCheck_factor_inl]

omit [Fintype ι] [Fintype B] in
/-- No location of the check touches the data qubit of a bridge. -/
theorem gCheck_avoids : ∀ ℓ ∈ (gCheck L t c ht htN U hU T hT R).circuit, ∀ b,
    data (Sum.inr b) ∉ (gCheck L t c ht htN U hU T hT R).support ℓ := by
  intro ℓ hℓ b hb
  rw [gCheck_circuit] at hℓ
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap] at hℓ
  rcases hℓ with ((rfl | ⟨pq, -, rfl⟩) | (⟨p, -, hp⟩ | ⟨q, hq, hql⟩)) | ⟨q, -, rfl⟩
  · simp [Check.support] at hb
  · simp [Check.support] at hb
  · simp only [verifyLocs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [Check.support] at hb
  · obtain ⟨q', -, rfl⟩ := mem_gSupp.1 (of_decide_eq_true (List.mem_filter.1 hq).2)
    simp only [coupleLocs, List.mem_cons, List.not_mem_nil, or_false] at hql
    rcases hql with rfl | rfl | rfl <;> simp [Check.support] at hb
  · simp [Check.support] at hb

end Gadget

/-! ### Positions -/

theorem gridAdj_add (c a b : ℤ × ℤ) : GridAdj (c + a) (c + b) ↔ GridAdj a b := by
  simp only [GridAdj, Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub]

/-- A point at most `ρ` from the origin in each coordinate. -/
def InBox (ρ : ℤ) (p : ℤ × ℤ) : Prop := |p.1| ≤ ρ ∧ |p.2| ≤ ρ

/-- Every qubit of the template lies at most `ρ` from its centre in each coordinate. -/
structure Tmpl.Box (t : Tmpl) (ρ : ℤ) : Prop where
  cat : ∀ k < t.N, InBox ρ (t.tpos k)
  data : ∀ k < t.N, ∀ o, t.sl k = some o → InBox ρ o
  anc : ∀ p < t.P, InBox ρ (t.apos p)

section Positions

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]
  (L : Layout ι B) (t : Tmpl) (c : ℤ × ℤ)

/-- The cat qubit of the template that a qubit stands for. -/
noncomputable def nodeOf (v : ι ⊕ B) : ℕ :=
  if h : ∃ k, k < t.N ∧ lab L t c k = v then Nat.find h else 0

omit [Fintype ι] [Fintype B] in
theorem nodeOf_lab {t : Tmpl} (ht : t.Valid) (htN : t.N ≤ L.NB) {k : ℕ} (hk : k < t.N) :
    nodeOf L t c (lab L t c k) = k := by
  have h : ∃ k', k' < t.N ∧ lab L t c k' = lab L t c k := ⟨k, hk, rfl⟩
  simp only [nodeOf, h, ↓reduceDIte]
  exact lab_injOn L t c ht htN (Nat.find_spec h).1 hk (Nat.find_spec h).2

/-- **The positions of the qubits of the check of the template `t` at `c`.** The data qubits at
their positions in the layout, the cat qubits and the ancillas at `c` plus their positions in the
template. The ancilla of a parity has the same position in every round. -/
noncomputable def gPos (R : ℕ) : Site (ι ⊕ B) (Fin R × Fin t.P) → ℤ × ℤ
  | .inl (.inl q) => L.dpos q
  | .inl (.inr _) => c
  | .inr (.inl v) => c + t.tpos (nodeOf L t c v)
  | .inr (.inr e) => c + t.apos e.2

variable {t} (ht : t.Valid) (htN : t.N ≤ L.NB) (U : ι → Matrix F2 F2 ℂ)
  (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset ι) (hT : Fits L t c T) (R : ℕ)

omit [Fintype ι] [Fintype B] in
/-- The check uses the cat qubits of the template, the ancillas and the data qubits of `T`. -/
theorem gCheck_support_mem : ∀ ℓ ∈ (gCheck L t c ht htN U hU T hT R).circuit,
    ∀ a ∈ (gCheck L t c ht htN U hU T hT R).support ℓ,
      (∃ k < t.N, a = cat (lab L t c k)) ∨ (∃ e, a = anc e) ∨ ∃ q ∈ T, a = data (.inl q) := by
  have hcat : ∀ v ∈ lab L t c 0 :: (gGrow L t c).map Prod.snd, ∃ k < t.N, v = lab L t c k := by
    intro v hv
    rw [gCat_eq L t c ht, List.mem_map] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    exact ⟨k, by rw [List.mem_range'_1] at hk; omega, rfl⟩
  intro ℓ hℓ a ha
  rw [gCheck_circuit] at hℓ
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap] at hℓ
  rcases hℓ with ((rfl | ⟨pq, hpq, rfl⟩) | (⟨p, -, hp⟩ | ⟨q, hq, hql⟩)) | ⟨q, hq, rfl⟩
  · simp only [Check.support, Finset.mem_singleton] at ha
    exact Or.inl ⟨0, ht.pos, ha⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hpq
    rw [List.mem_range'_1] at hk
    simp only [Check.support, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Or.inl ⟨t.par k, (ht.par_lt k (by omega) (by omega)).trans (by omega), rfl⟩
    · exact Or.inl ⟨k, by omega, rfl⟩
  · simp only [verifyLocs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp only [Check.support, Finset.mem_insert, Finset.mem_singleton] at ha
    · exact Or.inr (Or.inl ⟨p, ha⟩)
    · rcases ha with rfl | rfl
      · exact Or.inl ⟨t.pa p.2, ht.pa_lt _ p.2.isLt, rfl⟩
      · exact Or.inr (Or.inl ⟨p, rfl⟩)
    · rcases ha with rfl | rfl
      · exact Or.inl ⟨t.pb p.2, ht.pb_lt _ p.2.isLt, rfl⟩
      · exact Or.inr (Or.inl ⟨p, rfl⟩)
    · exact Or.inr (Or.inl ⟨p, ha⟩)
  · obtain ⟨q', hq', rfl⟩ := mem_gSupp.1 (of_decide_eq_true (List.mem_filter.1 hq).2)
    obtain ⟨k, hk, -⟩ := hcat _ (List.mem_filter.1 hq).1
    obtain ⟨k', hk', hl, -⟩ := Fits.exists L t c hT hq'
    simp only [coupleLocs, List.mem_cons, List.not_mem_nil, or_false] at hql
    rcases hql with rfl | rfl | rfl <;>
      simp only [Check.support, Finset.mem_insert, Finset.mem_singleton] at ha
    · exact Or.inr (Or.inr ⟨q', hq', ha⟩)
    · rcases ha with rfl | rfl
      · exact Or.inl ⟨k', hk', by rw [hl]⟩
      · exact Or.inr (Or.inr ⟨q', hq', rfl⟩)
    · exact Or.inr (Or.inr ⟨q', hq', ha⟩)
  · simp only [Check.support, Finset.mem_singleton] at ha
    obtain ⟨k, hk, rfl⟩ := hcat q (by
      rcases hq with rfl | ⟨pq, hpq, rfl⟩
      exacts [List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_map_of_mem hpq)])
    exact Or.inl ⟨k, hk, ha⟩

omit [Fintype ι] [Fintype B] in
/-- **The check is local**: every qubit it uses lies at most `ρ` from `c` in each coordinate, if
the template does. -/
theorem gCheck_box {ρ : ℤ} (hbox : t.Box ρ) : ∀ ℓ ∈ (gCheck L t c ht htN U hU T hT R).circuit,
    ∀ a ∈ (gCheck L t c ht htN U hU T hT R).support ℓ, InBox ρ (gPos L t c R a - c) := by
  intro ℓ hℓ a ha
  rcases gCheck_support_mem L c ht htN U hU T hT R ℓ hℓ a ha with ⟨k, hk, rfl⟩ | ⟨e, rfl⟩ |
    ⟨q, hq, rfl⟩
  · simp only [gPos, nodeOf_lab L c ht htN hk, add_sub_cancel_left]
    exact hbox.cat k hk
  · simp only [gPos, add_sub_cancel_left]
    exact hbox.anc _ e.2.isLt
  · obtain ⟨k, hk, hs⟩ := hT q hq
    exact hbox.data k hk _ hs

omit [Fintype ι] [Fintype B] in
/-- **Every two-qubit gate of the check of a local template acts on neighbours of the grid.** -/
theorem gCheck_adj (hloc : t.Local) : ∀ ℓ ∈ (gCheck L t c ht htN U hU T hT R).circuit,
    ∀ a ∈ (gCheck L t c ht htN U hU T hT R).support ℓ,
      ∀ b ∈ (gCheck L t c ht htN U hU T hT R).support ℓ, a ≠ b →
        GridAdj (gPos L t c R a) (gPos L t c R b) := by
  have two : ∀ (x y : Site (ι ⊕ B) (Fin R × Fin t.P)), GridAdj (gPos L t c R x) (gPos L t c R y) →
      ∀ a ∈ ({x, y} : Finset _), ∀ b ∈ ({x, y} : Finset _), a ≠ b →
        GridAdj (gPos L t c R a) (gPos L t c R b) := by
    intro x y h a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact h
    · exact gridAdj_symm h
    · exact absurd rfl hab
  have one : ∀ (x : Site (ι ⊕ B) (Fin R × Fin t.P)), ∀ a ∈ ({x} : Finset _),
      ∀ b ∈ ({x} : Finset _), a ≠ b → GridAdj (gPos L t c R a) (gPos L t c R b) := by
    intro x a ha b hb hab
    rw [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  intro ℓ hℓ
  rw [gCheck_circuit] at hℓ
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap] at hℓ
  rcases hℓ with ((rfl | ⟨pq, hpq, rfl⟩) | (⟨p, -, hp⟩ | ⟨q, hq, hql⟩)) | ⟨q, -, rfl⟩
  · exact one _
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hpq
    rw [List.mem_range'_1] at hk
    have hpk := ht.par_lt k (by omega) (by omega)
    refine two _ _ ?_
    simp only [gPos, nodeOf_lab L c ht htN (show t.par k < t.N by omega),
      nodeOf_lab L c ht htN (show k < t.N by omega), gridAdj_add]
    exact hloc.grow k (by omega) (by omega)
  · simp only [verifyLocs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact one _
    · refine two _ _ ?_
      simp only [Check.endpt, gCheck, Check.tree, Check.std, gEnds, Bool.false_eq_true,
        ↓reduceIte, gPos, nodeOf_lab L c ht htN (ht.pa_lt _ p.2.isLt), gridAdj_add]
      exact (hloc.anc _ p.2.isLt).1
    · refine two _ _ ?_
      simp only [Check.endpt, gCheck, Check.tree, Check.std, gEnds, ↓reduceIte, gPos,
        nodeOf_lab L c ht htN (ht.pb_lt _ p.2.isLt), gridAdj_add]
      exact (hloc.anc _ p.2.isLt).2
    · exact one _
  · obtain ⟨q', hq', rfl⟩ := mem_gSupp.1 (of_decide_eq_true (List.mem_filter.1 hq).2)
    obtain ⟨k, hk, hl, hs⟩ := Fits.exists L t c hT hq'
    simp only [coupleLocs, List.mem_cons, List.not_mem_nil, or_false] at hql
    rcases hql with rfl | rfl | rfl
    · exact one _
    · refine two _ _ ?_
      have h1 : gPos L t c R (cat (.inl q')) = c + t.tpos k := by
        simp only [gPos, ← hl, nodeOf_lab L c ht htN hk]
      have h2 : gPos L t c R (data (.inl q')) = c + (L.dpos q' - c) := by
        simp only [gPos, add_sub_cancel]
      rw [h1, h2, gridAdj_add]
      exact hloc.tooth k hk _ hs
    · exact one _
  · exact one _

omit [Fintype ι] [Fintype B] in
include ht htN hT in
/-- The coupling gates act on neighbours if every cat qubit of the template coupled to data is a
neighbour of its offset. -/
theorem gCheck_couple_adj (htooth : ∀ k < t.N, ∀ o, t.sl k = some o → GridAdj (t.tpos k) o) :
    ∀ q ∈ T, GridAdj (gPos L t c R (cat (.inl q))) (gPos L t c R (data (.inl q))) := by
  intro q hq
  obtain ⟨k, hk, hl, hs⟩ := Fits.exists L t c hT hq
  have h1 : gPos L t c R (cat (.inl q)) = c + t.tpos k := by
    simp only [gPos, ← hl, nodeOf_lab L c ht htN hk]
  have h2 : gPos L t c R (data (.inl q)) = c + (L.dpos q - c) := by
    simp only [gPos, add_sub_cancel]
  rw [h1, h2, gridAdj_add]
  exact htooth k hk _ hs

omit [Fintype ι] [Fintype B] in
/-- **The qubits of the check are at distinct points**, except that the ancilla of a parity is
reused in every round, if the template has distinct points and the data qubits are away from its
cat qubits and ancillas. -/
theorem gCheck_pos_inj
    (hcat : ∀ j < t.N, ∀ j' < t.N, t.tpos j = t.tpos j' → j = j')
    (hanc : ∀ p < t.P, ∀ p' < t.P, t.apos p = t.apos p' → p = p')
    (hca : ∀ j < t.N, ∀ p < t.P, t.tpos j ≠ t.apos p)
    (hfar : ∀ q, ∀ j < t.N, L.dpos q ≠ c + t.tpos j)
    (hfar' : ∀ q, ∀ p < t.P, L.dpos q ≠ c + t.apos p) :
    ∀ ℓ ∈ (gCheck L t c ht htN U hU T hT R).circuit,
    ∀ ℓ' ∈ (gCheck L t c ht htN U hU T hT R).circuit,
      ∀ a ∈ (gCheck L t c ht htN U hU T hT R).support ℓ,
        ∀ b ∈ (gCheck L t c ht htN U hU T hT R).support ℓ', gPos L t c R a = gPos L t c R b →
          a = b ∨ ∃ e e', a = anc e ∧ b = anc e' ∧ e.2 = e'.2 := by
  intro ℓ hℓ ℓ' hℓ' a ha b hb h
  have hc : ∀ j < t.N, gPos L t c R (cat (lab L t c j)) = c + t.tpos j := fun j hj => by
    simp only [gPos, nodeOf_lab L c ht htN hj]
  have he : ∀ e : Fin R × Fin t.P, gPos L t c R (anc e) = c + t.apos e.2 := fun e => rfl
  have hd : ∀ q, gPos L t c R (data (.inl q)) = L.dpos q := fun q => rfl
  rcases gCheck_support_mem L c ht htN U hU T hT R ℓ hℓ a ha with ⟨j, hj, rfl⟩ | ⟨e, rfl⟩ |
      ⟨q, -, rfl⟩ <;>
    rcases gCheck_support_mem L c ht htN U hU T hT R ℓ' hℓ' b hb with ⟨j', hj', rfl⟩ | ⟨e', rfl⟩ |
      ⟨q', -, rfl⟩
  · rw [hc j hj, hc j' hj', add_right_inj] at h
    exact Or.inl (by rw [hcat j hj j' hj' h])
  · rw [hc j hj, he, add_right_inj] at h
    exact absurd h (hca j hj _ e'.2.isLt)
  · rw [hc j hj, hd] at h
    exact absurd h.symm (hfar q' j hj)
  · rw [he, hc j' hj', add_right_inj] at h
    exact absurd h.symm (hca j' hj' _ e.2.isLt)
  · rw [he, he, add_right_inj] at h
    exact Or.inr ⟨e, e', rfl, rfl, Fin.ext (hanc _ e.2.isLt _ e'.2.isLt h)⟩
  · rw [he, hd] at h
    exact absurd h.symm (hfar' q' _ e.2.isLt)
  · rw [hd, hc j' hj'] at h
    exact absurd h (hfar q j' hj')
  · rw [hd, he] at h
    exact absurd h (hfar' q _ e'.2.isLt)
  · rw [hd, hd] at h
    exact Or.inl (by rw [L.dpos_inj h])

end Positions

/-! ### Checks with few rounds -/

section Few

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A run of locations that touch only data qubits off `C` keeps the data an operator on `Cᶜ`
applied to `ψ`, whatever the faults. -/
theorem Check.Run.slice_mem_reach_data {E : Type} [Fintype E] [DecidableEq E] {c : Check ι E}
    {C : Finset ι} {ψ : (ι → F2) → ℂ} {l : List (Loc ι E)} {s : ℕ}
    {K : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} (hK : c.Run l s K)
    (hl : ∀ ℓ ∈ l, ∀ q, data q ∈ c.support ℓ → q ∉ C) :
    ∀ {Φ : (Site ι E → F2) → ℂ}, (∀ m, slice Φ m ∈ reach Cᶜ ψ) →
      ∀ m, slice (K *ᵥ Φ) m ∈ reach Cᶜ ψ := by
  induction hK with
  | nil => intro Φ hΦ; simpa using hΦ
  | ok ℓ _ ih =>
    intro Φ hΦ
    rw [← Matrix.mulVec_mulVec]
    exact ih (fun ℓ' h' => hl ℓ' (List.mem_cons_of_mem _ h'))
      (slice_mem_reach_of_mulVec (c.isSupportedOn_op ℓ)
        (fun q hq => Finset.mem_compl.2 (hl ℓ List.mem_cons_self q hq)) hΦ)
  | fault ℓ A hA _ ih =>
    intro Φ hΦ
    rw [← Matrix.mulVec_mulVec]
    exact ih (fun ℓ' h' => hl ℓ' (List.mem_cons_of_mem _ h'))
      (slice_mem_reach_of_mulVec hA
        (fun q hq => Finset.mem_compl.2 (hl ℓ List.mem_cons_self q hq)) hΦ)

/-- A check has few rounds for the distance `d`: it has `R` rounds of parities, and either
`R ≥ d`, or it touches at most `R` data qubits. -/
def AnyCheck.FewRounds (c : AnyCheck ι) (d : ℕ) : Prop :=
  ∃ R, c.HasRoundsAtLeast R ∧ (d ≤ R ∨ ∃ S : Finset ι, S.card ≤ R ∧
    ∀ ℓ ∈ c.check.circuit, ∀ q, data q ∈ c.check.support ℓ → q ∈ S)

omit [Fintype ι] in
theorem AnyCheck.HasRoundsAtLeast.fewRounds {c : AnyCheck ι} {d : ℕ}
    (h : c.HasRoundsAtLeast d) : c.FewRounds d := ⟨d, h, Or.inl le_rfl⟩

/-- **The charged qubits of a sequence of checks with few rounds.** A check with fewer faults than
rounds has a fault-free round and is charged as in `VerifiedCat.rounds_reach`; a check with at least
as many faults as rounds is charged with the at most `R` data qubits it touches. -/
theorem rounds_reach_few {ψ : (ι → F2) → ℂ} {d : ℕ} :
    ∀ {cs : List (AnyCheck ι)} {s : ℕ} {v w : (ι → F2) → ℂ}, Rounds cs s v w → s < d →
      (∀ c ∈ cs, c.FewRounds d) → (∀ c ∈ cs, ∃ z : ℂ, c.check.measured *ᵥ ψ = z • ψ) →
      ∃ W : Finset ι, W.card ≤ s ∧ ∀ W', W ⊆ W' → ∀ C : Finset ι, Disjoint C W' →
        v ∈ reach Cᶜ ψ → w ∈ reach Cᶜ ψ := by
  intro cs s v w hrun
  induction hrun with
  | nil v => exact fun _ _ _ => ⟨∅, le_rfl, fun _ _ _ _ h => h⟩
  | @cons c cs s s' K v w m hK _ ih =>
    intro hs hrd heig
    obtain ⟨W₂, hW₂, h₂⟩ := ih (by omega) (fun c' h => hrd c' (List.mem_cons_of_mem _ h))
      fun c' h => heig c' (List.mem_cons_of_mem _ h)
    obtain ⟨z, hz⟩ := heig c List.mem_cons_self
    obtain ⟨R, ⟨rs, cpl, hc, hR⟩, hcase⟩ := hrd c List.mem_cons_self
    by_cases hsR : s < R
    · obtain ⟨W₁, hW₁, hK₁⟩ := hK.exists_runW
      refine ⟨W₁ ∪ W₂, (Finset.card_union_le _ _).trans (by omega), fun W' hW' C hCW hv => ?_⟩
      refine h₂ W' (Finset.union_subset_right hW') C hCW ?_
      exact c.check.slice_mem_reach_rounds hc hCW (hK₁.mono (Finset.union_subset_left hW'))
        (by omega) hz hv m
    · rcases hcase with hdR | ⟨S, hS, hSc⟩
      · omega
      · refine ⟨S ∪ W₂, (Finset.card_union_le _ _).trans (by omega), fun W' hW' C hCW hv => ?_⟩
        refine h₂ W' (Finset.union_subset_right hW') C hCW ?_
        classical
        refine hK.slice_mem_reach_data (fun ℓ hℓ q hq hqC => ?_) (fun m' => ?_) m
        · exact Finset.disjoint_left.1 hCW hqC
            (Finset.union_subset_left hW' (hSc ℓ hℓ q hq))
        · rw [slice_input]
          split_ifs
          · exact hv
          · exact Submodule.zero_mem _

end Few

variable {κ' : Type} [Fintype κ'] [DecidableEq κ']

/-- `VerifiedCat.ext_rounds_distance` for checks with few rounds. -/
theorem ext_rounds_distance_few {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {d : ℕ}
    (hd : S.DistGE d) {cs : List (AnyCheck (ι ⊕ κ'))} (hcs : ∀ c ∈ cs, c.FewRounds d)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace)
    (heig : ∀ c ∈ cs, ∃ z : ℂ, c.check.measured *ᵥ ext (κ := κ') ψ = z • ext ψ) {s : ℕ}
    (hs : s < d) {w : (ι ⊕ κ' → F2) → ℂ} (hrun : Rounds cs s (ext ψ) w) :
    ∃ y : ℂ, ∀ φ ∈ S.codeSpace, star (ext (κ := κ') φ) ⬝ᵥ w = y * (star φ ⬝ᵥ ψ) := by
  obtain ⟨W, hWs, hW⟩ := rounds_reach_few hrun hs hcs heig
  have hw := hW W subset_rfl Wᶜ disjoint_compl_left (by
    rw [compl_compl]; exact self_mem_reach _ _)
  rw [compl_compl] at hw
  obtain ⟨O, hO, rfl⟩ := hw
  have hCe := StabCode.correctsErasure_of_card_lt hd
    ((card_preimage_inl W).trans_lt (hWs.trans_lt hs))
  have hdet : QCode.Detects S.codeSpace (supportedOperators (fun _ : ι => F2)
      (W.preimage Sum.inl Sum.inl_injective.injOn)) :=
    StabCode.detects_supportedOperators_codeSpace fun v hv hvD =>
      StabCode.correctsErasure_iff_symp.1 hCe
        ⟨hvD, Symp.mem_supported_iff.2 (Finset.coe_subset.2 hv)⟩
  obtain ⟨y, hy⟩ := hdet (isSupportedOn_compress hO)
  exact ⟨y, fun φ hφ => by rw [dotProduct_ext]; exact hy φ hφ ψ hψ⟩

/-! ### A round of cultivation from checks with the needed properties -/

section Round

open Cultivation

variable {κ B : Type} [Fintype κ] [DecidableEq κ] [Fintype B] [DecidableEq B] {Φ : Type}
  [Fintype Φ] (H : Matrix Φ κ F2)

/-- One round: the `X` checks `cX f` and the `Z` checks `cZ f` of the faces, then the check `cM`
of `M`. -/
noncomputable def checkRound (cX cZ : Φ → AnyCheck (κ ⊕ B)) (cM : AnyCheck (κ ⊕ B)) :
    List (AnyCheck (κ ⊕ B)) :=
  Finset.univ.toList.map cX ++ Finset.univ.toList.map cZ ++ [cM]

/-- What a check of the round needs: no fault means a measurement, it acts on the data only,
it has `d` rounds of parities, and it does not touch the data qubits of the bridges. -/
def AnyCheck.Good (c : AnyCheck (κ ⊕ B)) (d : ℕ) : Prop :=
  c.Ideal ∧ c.OnData ∧ c.FewRounds d ∧
    ∀ ℓ ∈ c.check.circuit, ∀ b, data (Sum.inr b) ∉ c.check.support ℓ

/-- **A round of cultivation, from any checks that measure the right operators.** Let `D` be a
pattern of `T` and `T†` on a self-dual CSS code with one logical qubit, an odd number of qubits and
distance at least `d`, and `ψ ≠ 0` its magic state. Let the checks of `checkRound` be `Good` and
measure the `X` and `Z` generators and `M`. Then at least `d` rounds, on any state of the data
with the bridges in `|0⟩` and with fewer than `d` faulty locations in all, leave for every outcome
a state whose projection onto the code, with the bridges in `|0⟩`, is a multiple of `ψ`. -/
theorem round_cultivation (h : H * Hᵀ = 0) {D : Finset κ} (hD : IsPattern H D)
    (hodd : Odd (Fintype.card κ)) (hk : (CSSCode.ofCheck H H h).toStabCode.numLogical = 1)
    {d : ℕ} (hd : (CSSCode.ofCheck H H h).toStabCode.DistGE d)
    {ψ : (κ → F2) → ℂ} (hψ : ψ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace) (hψ0 : ψ ≠ 0)
    (hψM : patM D *ᵥ ψ = ψ) (cX cZ : Φ → AnyCheck (κ ⊕ B)) (cM : AnyCheck (κ ⊕ B))
    (hgood : ∀ c ∈ checkRound cX cZ cM, c.Good d)
    (hX : ∀ f, compress (cX f).check.measured =
      Pauli.toMatrix (CSSCode.checkGenerators H H (.inl f)))
    (hZ : ∀ f, compress (cZ f).check.measured =
      Pauli.toMatrix (CSSCode.checkGenerators H H (.inr f)))
    (hM : compress cM.check.measured = patM D) {r s : ℕ} (hr : d ≤ r) (hs : s < d)
    {v : (κ → F2) → ℂ} {w : (κ ⊕ B → F2) → ℂ}
    (hrun : Rounds (List.replicate r (checkRound cX cZ cM)).flatten s (ext v) w) :
    ∃ y : ℂ, ∀ φ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace,
      star (ext (κ := B) φ) ⬝ᵥ w = y * (star φ ⬝ᵥ ψ) := by
  set S := (CSSCode.ofCheck H H h).toStabCode with hS
  have hgenby := CSSCode.ofCheck_isGeneratedBy H H h
  have hline : ∀ v ∈ S.codeSpace, patM D *ᵥ v = v → ∃ z : ℂ, v = z • ψ := by
    obtain ⟨χ, -, -, -, hall⟩ := exists_magic h hD hodd hk
    obtain ⟨y, hy⟩ := hall ψ hψ hψM
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hψ0 (by rw [hy, zero_smul])
    intro v hv hMv
    obtain ⟨z, hz⟩ := hall v hv hMv
    exact ⟨z * y⁻¹, by rw [hz, hy, smul_smul, inv_mul_cancel_right₀ hy0]⟩
  let st : List (AnyCheck (κ ⊕ B)) := Finset.univ.toList.map cX ++ Finset.univ.toList.map cZ
  have hst' : ∀ c ∈ st, c ∈ checkRound cX cZ cM := fun c hc => List.mem_append_left _ hc
  have hst : ∀ c ∈ st, ∃ i, compress (κ := B) c.check.measured =
      Pauli.toMatrix (CSSCode.checkGenerators H H i) := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
    exacts [⟨_, hX f⟩, ⟨_, hZ f⟩]
  -- every check fixes the encoded states that are `+1` eigenstates of what it measures
  have heig : ∀ c ∈ checkRound cX cZ cM, ∀ u ∈ S.codeSpace, patM D *ᵥ u = u →
      ∃ z : ℂ, c.check.measured *ᵥ ext (κ := B) u = z • ext u := by
    intro c hc u hu hMu
    refine ⟨1, ?_⟩
    rw [(hgood c hc).2.1, one_smul]
    congr 1
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨i, hi⟩ := hst c hc
      rw [hi]
      exact hgenby.mem_codeSpace_iff.1 hu i
    · obtain rfl := List.mem_singleton.1 hc
      rw [hM, hMu]
  have hproj : ∀ v w, IsExt v → Rounds (checkRound cX cZ cM) 0 v w →
      ∃ z : ℂ, w = z • ext (κ := B) ψ := by
    intro v w hv hr
    obtain ⟨s₁, s₂, u, h0, h1, h2⟩ := Rounds.exists_append (cs := st) hr
    obtain ⟨rfl, rfl⟩ : s₁ = 0 ∧ s₂ = 0 := by omega
    obtain ⟨u', rfl, hfix⟩ := Rounds.ext_fixed h1 rfl (fun c hc => (hgood c (hst' c hc)).1)
      (fun c hc => (hgood c (hst' c hc)).2.1)
      (fun c hc c' hc' => by
        obtain ⟨i, hi⟩ := hst c hc
        obtain ⟨j, hj⟩ := hst c' hc'
        rw [hi, hj]
        exact (hgenby.commute i j).map Pauli.toMatrix) _ hv.eq_ext
    have hu : u' ∈ S.codeSpace := by
      refine hgenby.mem_codeSpace_iff.2 ?_
      rintro (f | f)
      · have := hfix _ (List.mem_append_left _ (List.mem_map_of_mem
          (Finset.mem_toList.2 (Finset.mem_univ f))))
        rwa [hX] at this
      · have := hfix _ (List.mem_append_right _ (List.mem_map_of_mem
          (Finset.mem_toList.2 (Finset.mem_univ f))))
        rwa [hZ] at this
    have hgM := hgood cM (List.mem_append_right _ List.mem_cons_self)
    generalize hs2 : 0 = s₂ at h2
    cases h2 with
    | @cons _ _ s s' K' _ _ m hK h3 =>
      obtain ⟨rfl, rfl⟩ : s = 0 ∧ s' = 0 := by omega
      cases h3
      obtain ⟨a, ha⟩ := hgM.1 K' (ext u') m hK
      rw [hgM.2.1, hM] at ha
      have hMM : patM D *ᵥ (patM D *ᵥ u') = u' := by
        rw [Matrix.mulVec_mulVec, patM_mul_self, Matrix.one_mulVec]
      obtain ⟨z, hz⟩ := hline (u' + patM D *ᵥ u')
        (Submodule.add_mem _ hu (patM_mem h hD hu)) (by rw [Matrix.mulVec_add, hMM, add_comm])
      exact ⟨a * z, by rw [ha, ← ext_add, hz, ext_smul, smul_smul]⟩
  have hP : ∀ s v w, Rounds (checkRound cX cZ cM) s v w → IsExt v → IsExt w :=
    fun s v w hr hv => Rounds.isExt (fun c hc => (hgood c hc).2.2.2) hr hv
  obtain ⟨r', s', z, hs', h'⟩ :=
    exists_clean_round_of IsExt hP hproj (hs.trans_le hr) (isExt_ext v) hrun
  rw [← ext_smul] at h'
  have hmem : ∀ c ∈ (List.replicate r' (checkRound cX cZ cM)).flatten,
      c ∈ checkRound cX cZ cM := by
    intro c hc
    obtain ⟨l, hl, hcl⟩ := List.mem_flatten.1 hc
    rwa [List.eq_of_mem_replicate hl] at hcl
  obtain ⟨y, hy⟩ := ext_rounds_distance_few hd (fun c hc => (hgood c (hmem c hc)).2.2.1)
    (S.codeSpace.smul_mem z hψ) (fun c hc => heig c (hmem c hc) _ (S.codeSpace.smul_mem z hψ)
      (by rw [Matrix.mulVec_smul, hψM])) (hs'.trans_lt hs) h'
  exact ⟨y * z, fun φ hφ => by rw [hy φ hφ, dotProduct_smul, smul_eq_mul, mul_assoc]⟩

omit [Fintype Φ] in
theorem gAny_good {L : Layout κ B} {t : Tmpl}
    {c : ℤ × ℤ} (ht : t.Valid) (htN : t.N ≤ L.NB) (U : κ → Matrix F2 F2 ℂ)
    (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset κ) (hT : Fits L t c T) {R d : ℕ} (hR : d ≤ R) :
    (gAny L t c ht htN U hU T hT R).Good d :=
  ⟨gAny_ideal L t c ht htN U hU T hT R, gAny_onData L t c ht htN U hU T hT R,
    (gAny_hasRoundsAtLeast L t c ht htN U hU T hT R hR).fewRounds,
    gCheck_avoids L t c ht htN U hU T hT R⟩

end Round

end VerifiedCat

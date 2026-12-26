/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.VerifiedCat.TreeCheck
import FTQCLean.FT.VerifiedCat.PathRounds

/-!
# A check with nearest-neighbour gates on the square grid

The check of `∏_q U_q X_q U_q†` on `n` data qubits, laid out on the square grid so that every
two-qubit gate acts on neighbours:

* the data qubit of column `i` sits at `(2 i, 2)` and its cat qubit at `(2 i, 1)`;
* the ancilla of the parity of the cat qubits `i` and `i + 1` sits at `(2 i + 1, 1)`, between them;
* the cat grows from the cat qubit of column `0` through `2 n - 1` bridge qubits at `(j, 0)`, which
  belong to the cat but are not coupled to data. Their data qubits, at `(j, -1)`, are not used.

All cat qubits coupled to data have the same colour, so the parities of single ancillas join them
(`VerifiedCat.sameColor_of_commonNeighbour` says that no other choice works). The parities are
measured in `R` rounds, so with `R ≥ d` the check keeps the distance `d` of the code
(`VerifiedCat.Check.slice_mem_reach_rounds`).

The data qubits sit in a row next to the cat, as in the checks of arXiv:2611.24852, Fig. 8, which
also start from an encoded state without stabilizer measurements around them. The measurements of
the stabilizers, which need a two-dimensional layout of the data, are not laid out here.

## Main definitions

* `VerifiedCat.nnCheck`: the check.
* `VerifiedCat.nnPos`: the positions of its qubits.

## Main statements

* `VerifiedCat.isTreeFrom_of_par`: growth along a parent function.
* `VerifiedCat.nnCheck_adj`: every two-qubit gate acts on neighbours of the grid.
-/

open Matrix

namespace VerifiedCat

/-! ### Growth along a parent function -/

section Tree

variable {J : Type*} [DecidableEq J]

/-- Growth along a parent function: the site `k` is grown from the site `par k < k`. -/
theorem isTreeFrom_of_par (s : ℕ → J) (par : ℕ → ℕ) (hpar : ∀ k, 0 < k → par k < k) :
    ∀ (L m : ℕ), 0 < m → Set.InjOn s (Set.Iio (m + L)) →
      IsTreeFrom ((Finset.range m).image s) ((List.range' m L).map fun k => (s (par k), s k))
  | 0, _, _, _ => trivial
  | L + 1, m, hm, hinj => by
    rw [List.range'_succ, List.map_cons]
    refine ⟨Finset.mem_image.2 ⟨par m, Finset.mem_range.2 (hpar m hm), rfl⟩, fun h => ?_, ?_⟩
    · obtain ⟨k, hk, hks⟩ := Finset.mem_image.1 h
      have := hinj (Set.mem_Iio.2 (by rw [Finset.mem_range] at hk; omega))
        (Set.mem_Iio.2 (by omega)) hks
      rw [Finset.mem_range] at hk
      omega
    · have : insert (s m) ((Finset.range m).image s) = (Finset.range (m + 1)).image s := by
        rw [Finset.range_add_one, Finset.image_insert]
      rw [this]
      exact isTreeFrom_of_par s par hpar L (m + 1) (by omega) (by
        rw [show m + 1 + L = m + (L + 1) by omega]; exact hinj)

end Tree

/-! ### The sites of the cat -/

section Layout

variable {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (hn : 0 < n)

/-- The data qubits, and the bridge qubits of the cat. -/
abbrev NNQ (ι : Type) (n : ℕ) := ι ⊕ Fin (2 * n - 1)

/-- The data qubit of column `i`. -/
def col (i : ℕ) (hi : i < n) : ι := e.symm ⟨i, hi⟩

/-- The sites of the cat in the order of growth: the cat qubit of column `0`, the bridges `0, …,
2 n - 2`, and the cat qubits of the columns `1, …, n - 1`. -/
def site (k : ℕ) : NNQ ι n :=
  if k = 0 then .inl (col e 0 hn)
  else if h : k ≤ 2 * n - 1 then .inr ⟨k - 1, by omega⟩
  else if h' : k - 2 * n + 1 < n then .inl (col e (k - 2 * n + 1) h') else .inl (col e 0 hn)

/-- The parent of a site: the previous bridge, or the bridge below a cat qubit. -/
def par (n k : ℕ) : ℕ :=
  if k ≤ 2 * n - 1 then k - 1 else if k ≤ 3 * n - 2 then 2 * (k - 2 * n + 1) + 1 else 0

theorem par_lt (k : ℕ) (hk : 0 < k) (hk' : k ≤ 3 * n - 2) : par n k < k := by
  unfold par
  split_ifs <;> omega

theorem col_injective {i j : ℕ} {hi : i < n} {hj : j < n} (h : col e i hi = col e j hj) :
    i = j := by
  have := congrArg Fin.val (e.symm.injective h)
  simpa using this

theorem site_injOn : Set.InjOn (site e hn) (Set.Iio (3 * n - 1)) := by
  intro a ha b hb h
  simp only [Set.mem_Iio] at ha hb
  unfold site at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 <;>
    first
    | omega
    | (simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at h
       first | omega | (have := col_injective e h; omega))

/-- The CNOT gates of the growth. -/
def growth : List (NNQ ι n × NNQ ι n) :=
  (List.range' 1 (3 * n - 2)).map fun k => (site e hn (par n k), site e hn k)

theorem isTreeFrom_growth [DecidableEq ι] : IsTreeFrom {site e hn 0} (growth e hn) := by
  have h := isTreeFrom_of_par (site e hn) (par n) (fun k hk => ?_) (3 * n - 2) 1 one_pos
    (by rw [show 1 + (3 * n - 2) = 3 * n - 1 by omega]; exact site_injOn e hn)
  · simpa [growth] using h
  · by_cases hk' : k ≤ 3 * n - 2
    · exact par_lt k hk hk'
    · unfold par
      split_ifs <;> omega

theorem cat_list_eq : site e hn 0 :: (growth e hn).map Prod.snd =
    (List.range' 0 (3 * n - 1)).map (site e hn) := by
  rw [growth, List.map_map]
  rw [show 3 * n - 1 = 3 * n - 2 + 1 by omega, List.range'_succ]
  rfl

theorem nodup_cat : (site e hn 0 :: (growth e hn).map Prod.snd).Nodup := by
  rw [cat_list_eq]
  refine List.Nodup.map_on (fun a ha b hb h => site_injOn e hn ?_ ?_ h) List.nodup_range'
  · simp only [List.mem_range'_1] at ha; exact Set.mem_Iio.2 (by omega)
  · simp only [List.mem_range'_1] at hb; exact Set.mem_Iio.2 (by omega)

theorem mem_cat (q : ι) : (.inl q : NNQ ι n) ∈ site e hn 0 :: (growth e hn).map Prod.snd := by
  rw [cat_list_eq, List.mem_map]
  by_cases h0 : (e q).val = 0
  · refine ⟨0, List.mem_range'_1.2 ⟨le_rfl, by omega⟩, ?_⟩
    simp only [site, ↓reduceIte, col]
    congr
    rw [Equiv.symm_apply_eq]
    exact Fin.ext h0.symm
  · refine ⟨2 * n - 1 + (e q).val, List.mem_range'_1.2 ⟨by omega, by have := (e q).isLt; omega⟩,
      ?_⟩
    have h1 : 2 * n - 1 + (e q).val ≠ 0 := by omega
    have h2 : ¬ 2 * n - 1 + (e q).val ≤ 2 * n - 1 := by omega
    have h3 : 2 * n - 1 + (e q).val - 2 * n + 1 < n := by have := (e q).isLt; omega
    simp only [site, h1, h2, h3, ↓reduceIte, ↓reduceDIte, col]
    congr
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp; omega)

/-! ### The check -/

/-- The rounds of parities: round `r` measures the parity of the columns `i` and `i + 1` for each
`i < m`. -/
def gridRounds (R m : ℕ) : List (List (Fin R × Fin m)) :=
  (List.finRange R).map fun r => (List.finRange m).map fun i => (r, i)

theorem mem_gridRounds_flatten {R m : ℕ} (p : Fin R × Fin m) : p ∈ (gridRounds R m).flatten :=
  List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨p.1, List.mem_finRange _, rfl⟩,
    List.mem_map.2 ⟨p.2, List.mem_finRange _, rfl⟩⟩

theorem nodup_gridRounds_flatten (R m : ℕ) : (gridRounds R m).flatten.Nodup := by
  rw [List.nodup_flatten]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hl
    exact (List.nodup_finRange _).map fun i j h => by simpa using h
  · rw [gridRounds, List.pairwise_map]
    refine (List.nodup_finRange R).pairwise_of_forall_ne fun r _ r' _ hrr' => ?_
    rw [List.disjoint_left]
    intro p hp hp'
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨i', -, h⟩ := List.mem_map.1 hp'
    exact hrr' (congrArg Prod.fst h).symm

theorem length_gridRounds (R m : ℕ) : (gridRounds R m).length = R := by simp [gridRounds]

/-- The ends of a parity: the cat qubits of the columns `i` and `i + 1`. -/
def nnEnds {R : ℕ} (p : Fin R × Fin (n - 1)) : NNQ ι n × NNQ ι n :=
  (.inl (col e p.2 (Nat.lt_of_lt_of_le p.2.isLt (Nat.sub_le n 1))),
    .inl (col e (p.2 + 1) (Nat.add_lt_of_lt_sub p.2.isLt)))

/-- The gates: `U_q` on the data qubits, the identity on the unused data qubits of the bridges. -/
def nnU (U : ι → Matrix F2 F2 ℂ) : NNQ ι n → Matrix F2 F2 ℂ := Sum.elim U fun _ => 1

theorem nnU_unitary {U : ι → Matrix F2 F2 ℂ} (hU : ∀ q, U q * (U q)ᴴ = 1) (q : NNQ ι n) :
    nnU U q * (nnU U q)ᴴ = 1 := by
  rcases q with q | j
  · exact hU q
  · simp [nnU]

variable [DecidableEq ι]

/-- The data qubits of `T`. -/
def nnSupp (T : Finset ι) : Finset (NNQ ι n) := T.map Function.Embedding.inl

omit [DecidableEq ι] in
theorem mem_nnSupp {T : Finset ι} {q : NNQ ι n} : q ∈ nnSupp T ↔ ∃ q' ∈ T, q = .inl q' := by
  simp [nnSupp, eq_comm]

/-- **The check with nearest-neighbour gates**, with `R` rounds of parities. -/
def nnCheck (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset ι) (R : ℕ) :
    Check (NNQ ι n) (Fin R × Fin (n - 1)) :=
  Check.tree (nnU U) (nnU_unitary hU) (nnEnds e) 0 (site e hn 0) (growth e hn) (nodup_cat e hn)
    (nnSupp T) (fun q hq => by obtain ⟨q', -, rfl⟩ := mem_nnSupp.1 hq; exact mem_cat e hn q')
    (gridRounds R (n - 1)).flatten (nodup_gridRounds_flatten _ _) mem_gridRounds_flatten

/-! ### The positions -/

/-- The positions of the qubits on the grid. -/
def nnPos {R : ℕ} : Site (NNQ ι n) (Fin R × Fin (n - 1)) → ℤ × ℤ
  | .inl (.inl q) => (2 * ((e q : ℕ) : ℤ), 2)
  | .inl (.inr j) => (((j : ℕ) : ℤ), -1)
  | .inr (.inl (.inl q)) => (2 * ((e q : ℕ) : ℤ), 1)
  | .inr (.inl (.inr j)) => (((j : ℕ) : ℤ), 0)
  | .inr (.inr p) => (2 * ((p.2 : ℕ) : ℤ) + 1, 1)

theorem gridAdj_symm {p q : ℤ × ℤ} (h : GridAdj p q) : GridAdj q p := by
  rw [GridAdj] at *
  rw [abs_sub_comm, abs_sub_comm q.2]
  exact h

theorem gridAdj_of_eq {a b c d : ℤ} (h : (a = c ∧ (b = d + 1 ∨ d = b + 1)) ∨
    (b = d ∧ (a = c + 1 ∨ c = a + 1))) : GridAdj (a, b) (c, d) := by
  rw [GridAdj]
  rcases h with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;> subst h <;> simp

omit [DecidableEq ι] in
theorem e_col (i : ℕ) (hi : i < n) : ((e (col e i hi) : ℕ) : ℤ) = i := by simp [col]

omit [DecidableEq ι] in
/-- The position of the cat qubit of a site of the growth. -/
theorem nnPos_site {R : ℕ} (k : ℕ) (hk : k < 3 * n - 1) :
    nnPos e (R := R) (cat (site e hn k)) = if k = 0 then (0, 1) else if k ≤ 2 * n - 1 then
      ((k : ℤ) - 1, 0) else (2 * ((k : ℤ) - 2 * n + 1), 1) := by
  unfold site
  by_cases h0 : k = 0
  · simp [h0, nnPos, col]
  · by_cases h1 : k ≤ 2 * n - 1
    · simp only [h0, h1, ↓reduceIte, ↓reduceDIte, nnPos]
      congr 1
      push_cast [show 1 ≤ k by omega]
      ring
    · have h2 : k - 2 * n + 1 < n := by omega
      simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte, nnPos, e_col]
      congr 1
      push_cast [show 2 * n ≤ k by omega]
      ring

/-- **Every two-qubit gate of the check acts on neighbours of the grid.** -/
theorem nnCheck_adj (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset ι)
    (R : ℕ) :
    ∀ ℓ ∈ (nnCheck e hn U hU T R).circuit, ∀ a ∈ (nnCheck e hn U hU T R).support ℓ,
      ∀ b ∈ (nnCheck e hn U hU T R).support ℓ, a ≠ b → GridAdj (nnPos e a) (nnPos e b) := by
  set c := nnCheck e hn U hU T R
  -- two-site locations: it suffices to check one order
  have two : ∀ (x y : Site (NNQ ι n) (Fin R × Fin (n - 1))), GridAdj (nnPos e x) (nnPos e y) →
      ∀ a ∈ ({x, y} : Finset _), ∀ b ∈ ({x, y} : Finset _), a ≠ b →
        GridAdj (nnPos e a) (nnPos e b) := by
    intro x y h a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact h
    · exact gridAdj_symm h
    · exact absurd rfl hab
  have one : ∀ (x : Site (NNQ ι n) (Fin R × Fin (n - 1))), ∀ a ∈ ({x} : Finset _),
      ∀ b ∈ ({x} : Finset _), a ≠ b → GridAdj (nnPos e a) (nnPos e b) := by
    intro x a ha b hb hab
    rw [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  intro ℓ hℓ
  change ℓ ∈ (Loc.root (site e hn 0) :: (growth e hn).map fun pq => Loc.grow pq.1 pq.2) ++
    ((gridRounds R (n - 1)).flatten.flatMap verifyLocs ++
      ((site e hn 0 :: (growth e hn).map Prod.snd).filter (· ∈ nnSupp T)).flatMap coupleLocs) ++
    (site e hn 0 :: (growth e hn).map Prod.snd).map Loc.read at hℓ
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap] at hℓ
  rcases hℓ with ((rfl | ⟨pq, hpq, rfl⟩) | (⟨p, -, hp⟩ | ⟨q, hq, hql⟩)) | ⟨q, -, rfl⟩
  · exact one _
  · -- a gate of the growth
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hpq
    rw [List.mem_range'_1] at hk
    refine two _ _ ?_
    have hpk := par_lt (n := n) k (by omega) (by omega)
    have hd : (k ≤ 2 * n - 1 → par n k = k - 1) ∧
        (¬ k ≤ 2 * n - 1 → par n k = 2 * (k - 2 * n + 1) + 1) := by
      unfold par
      constructor <;> intro h <;> split_ifs <;> omega
    rw [nnPos_site e hn k (by omega), nnPos_site e hn (par n k) (by omega)]
    generalize par n k = d at hd hpk
    split_ifs <;> apply gridAdj_of_eq <;> omega
  · -- a parity
    simp only [verifyLocs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact one _
    · refine two _ _ ?_
      simp only [Check.endpt, nnPos, c, nnCheck, Check.tree, Check.std, nnEnds, col]
      apply gridAdj_of_eq
      simp
    · refine two _ _ ?_
      simp only [Check.endpt, nnPos, c, nnCheck, Check.tree, Check.std, nnEnds, col, ↓reduceIte]
      apply gridAdj_of_eq
      simp only [Equiv.apply_symm_apply]
      refine Or.inr ⟨trivial, Or.inl ?_⟩
      rw [Nat.cast_add, Nat.cast_one]
      ring
    · exact one _
  · -- the coupling
    obtain ⟨q', -, rfl⟩ := mem_nnSupp.1 (of_decide_eq_true (List.mem_filter.1 hq).2)
    simp only [coupleLocs, List.mem_cons, List.not_mem_nil, or_false] at hql
    rcases hql with rfl | rfl | rfl
    · exact one _
    · refine two _ _ ?_
      exact gridAdj_of_eq (Or.inl ⟨rfl, Or.inr (by norm_num)⟩)
    · exact one _
  · exact one _

omit [DecidableEq ι] in
/-- **The positions are those of distinct qubits.** Data and cat qubits have distinct positions,
different from those of the ancillas, and the ancillas of one round have distinct positions. The
ancilla of the parity `i` has the same position in every round: it is reused, after its
measurement, in the next round. -/
theorem nnPos_injective {R : ℕ} (a b : Site (NNQ ι n) (Fin R × Fin (n - 1)))
    (h : nnPos e a = nnPos e b) :
    a = b ∨ (∃ p p' : Fin R × Fin (n - 1), a = anc p ∧ b = anc p' ∧ p.2 = p'.2) := by
  have he : ∀ q q' : ι, ((e q : ℕ) : ℤ) = ((e q' : ℕ) : ℤ) → q = q' := fun q q' h =>
    e.injective (Fin.ext (by exact_mod_cast h))
  rcases a with (q | j) | (q | j) | p <;> rcases b with (q' | j') | (q' | j') | p' <;>
    simp only [nnPos, Prod.mk.injEq] at h <;>
    first
    | omega
    | (left; congr; exact he _ _ (by omega))
    | (left; congr; exact Fin.ext (by omega))
    | (right; exact ⟨p, p', rfl, rfl, Fin.ext (by omega)⟩)

omit [DecidableEq ι] in
include hn in
/-- Values equal on the parities of neighbouring columns are constant on the data qubits. -/
theorem const_of_cols (x : NNQ ι n → F2) (hx : ∀ i : Fin (n - 1),
    x (.inl (col e i (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)))) =
      x (.inl (col e (i + 1) (Nat.add_lt_of_lt_sub i.isLt)))) :
    ∃ β, ∀ q : ι, x (.inl q) = β := by
  classical
  have key : ∀ j (hj : j < n), x (.inl (col e j hj)) = x (.inl (col e 0 hn)) := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      rw [← ih (by omega)]
      exact (hx ⟨j, by omega⟩).symm
  refine ⟨x (.inl (col e 0 hn)), fun q' => ?_⟩
  have : q' = col e (e q') (e q').isLt := by simp [col]
  rw [this]
  exact key _ _

/-- The check has `R` rounds of parities, each the path of neighbouring columns. -/
theorem nnCheck_hasRounds (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset ι)
    (R : ℕ) : ∃ cpl, (nnCheck e hn U hU T R).HasRounds (gridRounds R (n - 1)) cpl := by
  refine ⟨((site e hn 0 :: (growth e hn).map Prod.snd).filter (· ∈ nnSupp T)).flatMap
    coupleLocs,
    ⟨?_, nodup_gridRounds_flatten _ _, ?_, ?_, ?_⟩⟩
  · change (gridRounds R (n - 1)).flatten.flatMap verifyLocs ++ _ = _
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
    obtain ⟨β, hβ⟩ := const_of_cols e hn x fun i =>
      hx (r, i) (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩)
    refine ⟨β, fun q hq => ?_⟩
    obtain ⟨q', -, rfl⟩ := mem_nnSupp.1 hq
    exact hβ q'

/-- **Without faults the check measures `M`**: for the outcomes `m` that are accepted, the data in
the state `v` are left in a nonzero multiple of `v ± M v`. -/
theorem nnCheck_ideal [Fintype ι] (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1)
    (T : Finset ι) (R : ℕ) :
    ∃ a : (NNQ ι n ⊕ (Fin R × Fin (n - 1)) → F2) → ℂ,
      (∀ m, (∀ j, (∀ q ∈ site e hn 0 :: (growth e hn).map Prod.snd, j ≠ Sum.inl q) → m j = 0) →
        a m ≠ 0) ∧
      ∀ v m, slice ((nnCheck e hn U hU T R).ideal (nnCheck e hn U hU T R).circuit *ᵥ
        input v) m =
        (if ∀ j, (∀ q ∈ site e hn 0 :: (growth e hn).map Prod.snd, j ≠ Sum.inl q) → m j = 0
          then a m else 0) • (v + (nnCheck e hn U hU T R).measured *ᵥ v) := by
  have hsupp : ∀ q ∈ (nnSupp T : Finset (NNQ ι n)),
      q ∈ site e hn 0 :: (growth e hn).map Prod.snd :=
    fun q hq => by obtain ⟨q', -, rfl⟩ := mem_nnSupp.1 hq; exact mem_cat e hn q'
  have hends : ∀ p : Fin R × Fin (n - 1), (nnEnds e p).1 ∈ site e hn 0 :: (growth e hn).map
      Prod.snd ∧ (nnEnds e p).2 ∈ site e hn 0 :: (growth e hn).map Prod.snd :=
    fun p => ⟨mem_cat e hn _, mem_cat e hn _⟩
  have := Check.tree_ideal (nnU U) (nnU_unitary hU) (nnEnds e) 0 (site e hn 0)
    (growth e hn) (nodup_cat e hn) (nnSupp T) hsupp
    (gridRounds R (n - 1)).flatten (nodup_gridRounds_flatten _ _) mem_gridRounds_flatten
    hends (isTreeFrom_growth e hn)
  obtain ⟨a, ha, h⟩ := this
  have hs : (∏ q ∈ (site e hn 0 :: (growth e hn).map Prod.snd).toFinset,
      if (0 : NNQ ι n → F2) q = 0 then (1 : ℂ) else -1) = 1 :=
    Finset.prod_eq_one fun _ _ => by simp
  have hc : nnCheck e hn U hU T R = Check.tree (nnU U) (nnU_unitary hU) (nnEnds e) 0
      (site e hn 0) (growth e hn) (nodup_cat e hn) (nnSupp T) hsupp (gridRounds R (n - 1)).flatten
      (nodup_gridRounds_flatten _ _) mem_gridRounds_flatten := rfl
  refine ⟨a, ha, fun v m => ?_⟩
  have h1 := h v m
  rw [hs, one_smul] at h1
  rw [hc]
  convert h1 using 3

/-- The check as a check with its type of parities. -/
noncomputable def nnAny (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset ι)
    (R : ℕ) : AnyCheck (NNQ ι n) :=
  @AnyCheck.mk _ _ (Fin R × Fin (n - 1)) inferInstance inferInstance (nnCheck e hn U hU T R)

end Layout

/-! ### The unused data qubits of the bridges -/

section Extend

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A state of the data next to the bridges in `|0⟩`. -/
def ext (v : (ι → F2) → ℂ) : (ι ⊕ κ → F2) → ℂ := fun σ =>
  if (fun b => σ (Sum.inr b)) = 0 then v fun q => σ (Sum.inl q) else 0

/-- An operator restricted to the bridges in `|0⟩`. -/
def compress (O : Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun x y => O (Sum.elim x 0) (Sum.elim y 0)

theorem sum_split (f : (ι ⊕ κ → F2) → ℂ) :
    ∑ σ, f σ = ∑ x : ι → F2, ∑ y : κ → F2, f (Sum.elim x y) := by
  rw [← (Equiv.sumArrowEquivProdArrow ι κ F2).symm.sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_ext (f : (ι ⊕ κ → F2) → ℂ) (v : (ι → F2) → ℂ) :
    ∑ σ, f σ * ext (κ := κ) v σ = ∑ x : ι → F2, f (Sum.elim x 0) * v x := by
  rw [sum_split]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single 0]
  · have h0 : (fun b => (Sum.elim x 0 : ι ⊕ κ → F2) (Sum.inr b)) = 0 := rfl
    simp only [ext, h0, ↓reduceIte]
    rfl
  · intro y _ hy
    have : (fun b => (Sum.elim x y : ι ⊕ κ → F2) (Sum.inr b)) ≠ 0 := by simpa using hy
    simp only [ext, this, ↓reduceIte, mul_zero]
  · simp

theorem dotProduct_ext (φ ψ : (ι → F2) → ℂ) (O : Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ) :
    star (ext (κ := κ) φ) ⬝ᵥ (O *ᵥ ext ψ) = star φ ⬝ᵥ (compress O *ᵥ ψ) := by
  have h1 : star (ext (κ := κ) φ) = ext (star φ) := by
    funext σ
    simp only [ext, Pi.star_apply]
    split_ifs <;> simp
  rw [h1, dotProduct_comm, dotProduct, sum_ext, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm]
  congr 1
  simp only [Matrix.mulVec, dotProduct, sum_ext]
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem isSupportedOn_compress {O : Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ} {W : Finset (ι ⊕ κ)}
    (hO : O.IsSupportedOn (X := fun _ : ι ⊕ κ => F2) W) :
    (compress O).IsSupportedOn (X := fun _ : ι => F2)
      (W.preimage Sum.inl Sum.inl_injective.injOn) := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · refine hO.1 _ _ ⟨Sum.inl v, fun h => hv (by simpa using h), by simpa using hne⟩
  · refine hO.2 _ _ _ _ (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
    all_goals rcases j with q | b
    all_goals first
      | rfl
      | simp only [Sum.elim_inl]
    · exact h1 q (by simpa using hj)
    · exact h2 q (by simpa using hj)
    · exact h3 q (fun h => hj (by simpa using h))
    · exact h4 q (fun h => hj (by simpa using h))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem card_preimage_inl (W : Finset (ι ⊕ κ)) :
    (W.preimage Sum.inl Sum.inl_injective.injOn).card ≤ W.card := by
  rw [← Finset.card_map ⟨Sum.inl, Sum.inl_injective⟩]
  refine Finset.card_le_card fun j hj => ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hj
  simpa using hq

/-- A product operator that is the identity on the bridges acts on the data only. -/
theorem piKron_mulVec_ext (f : ι ⊕ κ → Matrix F2 F2 ℂ) (hf : ∀ b, f (Sum.inr b) = 1)
    (v : (ι → F2) → ℂ) :
    piKron f *ᵥ ext (κ := κ) v = ext (piKron (fun q => f (Sum.inl q)) *ᵥ v) := by
  funext σ
  simp only [Matrix.mulVec, dotProduct, sum_ext, piKron_apply, Fintype.prod_sum_type, hf]
  by_cases hσ : (fun b => σ (Sum.inr b)) = 0
  · simp only [ext, hσ, ↓reduceIte]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ∀ b, (1 : Matrix F2 F2 ℂ) (σ (Sum.inr b)) ((Sum.elim x 0 : ι ⊕ κ → F2) (Sum.inr b)) =
        1 := fun b => by
      have := congrFun hσ b
      simp only [Pi.zero_apply] at this
      rw [this]
      rfl
    simp only [this, Finset.prod_const_one, mul_one]
    rfl
  · simp only [ext, hσ, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hσ
    rw [Finset.prod_eq_zero (Finset.mem_univ b)]
    · simp
    · have hb' : σ (Sum.inr b) ≠ 0 := hb
      simp [Matrix.one_apply, hb']

end Extend

/-! ### Fault tolerance -/

section Distance

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n) (hn : 0 < n)

theorem nnCheck_measured_ext (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1)
    (T : Finset ι) (R : ℕ) (v : (ι → F2) → ℂ) :
    (nnCheck e hn U hU T R).measured *ᵥ ext (κ := Fin (2 * n - 1)) v =
      ext (piKron (fun q => if q ∈ T then U q * xpow 1 * (U q)ᴴ else 1) *ᵥ v) := by
  have hf : (fun q => (nnCheck e hn U hU T R).factor (Sum.inl q)) =
      fun q => if q ∈ T then U q * xpow 1 * (U q)ᴴ else 1 := by
    funext q
    have : (Sum.inl q : NNQ ι n) ∈ (nnCheck e hn U hU T R).supp ↔ q ∈ T := by
      change _ ∈ nnSupp T ↔ _
      rw [mem_nnSupp]
      simp
    simp only [Check.factor, this]
    rfl
  rw [Check.measured, piKron_mulVec_ext, hf]
  intro b
  have : (Sum.inr b : NNQ ι n) ∉ (nnCheck e hn U hU T R).supp := fun h => by
    obtain ⟨q, -, hq⟩ := mem_nnSupp.1 h
    exact Sum.inr_ne_inl hq
  simp only [Check.factor, this, ↓reduceIte]

/-- **The check with nearest-neighbour gates keeps the full distance.** Let `S` be a stabilizer
code of distance at least `d` on `n ≥ 1` qubits and `ψ` a code state that is an eigenvector of
`M = ∏_q U_q X_q U_q†`. Run the check `nnCheck` with `R ≥ d` rounds of parities on `ψ`, with the
bridges in `|0⟩`, and let fewer than `d` of its locations be faulty, each with an arbitrary
operator on its qubits. Then for every outcome the data state, with the bridges in `|0⟩`, has a
projection onto the code that is a multiple of `ψ`. -/
theorem nnCheck_distance (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset ι)
    {R : ℕ}
    {S : StabCode ι} {d : ℕ} (hd : S.DistGE d) (hR : d ≤ R) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ S.codeSpace) {z : ℂ}
    (hM : piKron (fun q => if q ∈ T then U q * xpow 1 * (U q)ᴴ else 1) *ᵥ ψ = z • ψ) {s : ℕ}
    (hs : s < d)
    {K : Matrix (Site (NNQ ι n) (Fin R × Fin (n - 1)) → F2)
      (Site (NNQ ι n) (Fin R × Fin (n - 1)) → F2) ℂ}
    (hK : (nnCheck e hn U hU T R).Run (nnCheck e hn U hU T R).circuit s K)
    (m : NNQ ι n ⊕ (Fin R × Fin (n - 1)) → F2) :
    ∃ y : ℂ, ∀ φ ∈ S.codeSpace, star (ext (κ := Fin (2 * n - 1)) φ) ⬝ᵥ
      slice (K *ᵥ input (ext ψ)) m = y * (star φ ⬝ᵥ ψ) := by
  obtain ⟨W, hW, hKW⟩ := hK.exists_runW
  obtain ⟨cpl, hc⟩ := nnCheck_hasRounds e hn U hU T R
  have hmeas : (nnCheck e hn U hU T R).measured *ᵥ ext (κ := Fin (2 * n - 1)) ψ = z • ext ψ := by
    rw [nnCheck_measured_ext, hM]
    funext σ
    simp only [ext, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have h1 := (nnCheck e hn U hU T R).slice_mem_reach_rounds hc (C := Wᶜ) disjoint_compl_left hKW
    (by rw [length_gridRounds]; omega) hmeas (v := ext ψ)
    (by rw [compl_compl]; exact self_mem_reach _ _) m
  rw [compl_compl] at h1
  obtain ⟨O, hO, hOeq⟩ := h1
  rw [hOeq]
  have hO' := isSupportedOn_compress hO
  have hCe := StabCode.correctsErasure_of_card_lt hd
    ((card_preimage_inl W).trans_lt (hW.trans_lt hs))
  have hdet : QCode.Detects S.codeSpace (supportedOperators (fun _ : ι => F2)
      (W.preimage Sum.inl Sum.inl_injective.injOn)) :=
    StabCode.detects_supportedOperators_codeSpace fun v hv hvD =>
      StabCode.correctsErasure_iff_symp.1 hCe
        ⟨hvD, Symp.mem_supported_iff.2 (Finset.coe_subset.2 hv)⟩
  obtain ⟨y, hy⟩ := hdet hO'
  exact ⟨y, fun φ hφ => by rw [dotProduct_ext]; exact hy φ hφ ψ hψ⟩

end Distance

/-! ### The octagon codes -/

section Octagon

open OctagonCode

/-- A shortcut for the equality of qubits, which keeps the search for instances short. -/
local instance instDecEqQubitNNCheck (k : ℕ) : DecidableEq (Qubit k) := instDecidableEqSum

theorem card_qubit_pos (k : ℕ) : 0 < Fintype.card (Qubit k) :=
  Fintype.card_pos_iff.2 ⟨.inl 0⟩

/-- **A check with nearest-neighbour gates on the octagon codes, at every distance.** For every `k`
there are a pattern `D` of `T` and `T†` and a magic state `ψ` of the octagon code of distance
`2 k + 1` such that, for every number `R ≥ 2 k + 1` of rounds, the check `nnCheck` of
`M = ∏_q U_q X_q U_q†` with `U_q = T` or `T†`

* has every two-qubit gate between neighbours of the square grid, at the positions `nnPos`;
* without faults measures `M`, of which `ψ` is the unique eigenvector with eigenvalue `+1` in the
  code (`VerifiedCat.nnCheck_ideal`);
* with fewer than `2 k + 1` faulty locations, each an arbitrary operator on its qubits, leaves for
  every outcome a data state whose projection onto the code is a multiple of `ψ`, the bridges being
  in `|0⟩`.

The data qubits are numbered by `Fintype.equivFin` and sit in a row; the stabilizers are not
measured. -/
theorem octagon_nnCheck (k : ℕ) :
    ∃ (D : Finset (Qubit k)) (ψ : (Qubit k → F2) → ℂ), ψ ∈ (code k).toStabCode.codeSpace ∧
      ψ ≠ 0 ∧ patM D *ᵥ ψ = ψ ∧
      (∀ v ∈ (code k).toStabCode.codeSpace, patM D *ᵥ v = v → ∃ z : ℂ, v = z • ψ) ∧
      ∀ R : ℕ, 2 * k + 1 ≤ R →
        (∀ ℓ ∈ (nnCheck (Fintype.equivFin (Qubit k)) (card_qubit_pos k) (patGate D)
            (patGate_unitary D) Finset.univ R).circuit,
          ∀ a ∈ (nnCheck (Fintype.equivFin (Qubit k)) (card_qubit_pos k) (patGate D)
            (patGate_unitary D) Finset.univ R).support ℓ,
          ∀ b ∈ (nnCheck (Fintype.equivFin (Qubit k)) (card_qubit_pos k) (patGate D)
            (patGate_unitary D) Finset.univ R).support ℓ,
          a ≠ b → GridAdj (nnPos (Fintype.equivFin (Qubit k)) a)
            (nnPos (Fintype.equivFin (Qubit k)) b)) ∧
        ∀ (s : ℕ) (K : Matrix _ _ ℂ), s < 2 * k + 1 →
          (nnCheck (Fintype.equivFin (Qubit k)) (card_qubit_pos k) (patGate D)
            (patGate_unitary D) Finset.univ R).Run (nnCheck (Fintype.equivFin (Qubit k))
              (card_qubit_pos k) (patGate D) (patGate_unitary D) Finset.univ R).circuit s K →
          ∀ m, ∃ y : ℂ, ∀ φ ∈ (code k).toStabCode.codeSpace,
            star (ext (κ := Fin (2 * Fintype.card (Qubit k) - 1)) φ) ⬝ᵥ
              slice (K *ᵥ input (ext ψ)) m = y * (star φ ⬝ᵥ ψ) := by
  obtain ⟨D, hD⟩ := exists_pattern (check k) check_mul_transpose linearIndependent_check
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_magic check_mul_transpose hD odd_card numLogical_code
  refine ⟨D, ψ, h1, h2, h3, h4, fun R hR => ⟨nnCheck_adj _ _ _ _ _ R, fun s K hs hK m => ?_⟩⟩
  refine nnCheck_distance _ _ (patGate D) (patGate_unitary D) Finset.univ distGE_code hR h1
    (z := 1) ?_ hs hK m
  rw [one_smul]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact h3

end Octagon

end VerifiedCat

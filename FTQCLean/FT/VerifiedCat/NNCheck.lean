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

variable [Fintype ι] [DecidableEq ι]

/-- The data qubits. -/
def nnSupp : Finset (NNQ ι n) := Finset.univ.map Function.Embedding.inl

omit [DecidableEq ι] in
theorem mem_nnSupp {q : NNQ ι n} : q ∈ nnSupp ↔ ∃ q', q = .inl q' := by
  simp [nnSupp, eq_comm]

/-- **The check with nearest-neighbour gates**, with `R` rounds of parities. -/
def nnCheck (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (R : ℕ) :
    Check (NNQ ι n) (Fin R × Fin (n - 1)) :=
  Check.tree (nnU U) (nnU_unitary hU) (nnEnds e) 0 (site e hn 0) (growth e hn) (nodup_cat e hn)
    nnSupp (fun q hq => by obtain ⟨q', rfl⟩ := mem_nnSupp.1 hq; exact mem_cat e hn q')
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

omit [Fintype ι] [DecidableEq ι] in
theorem e_col (i : ℕ) (hi : i < n) : ((e (col e i hi) : ℕ) : ℤ) = i := by simp [col]

omit [Fintype ι] [DecidableEq ι] in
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
theorem nnCheck_adj (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (R : ℕ) :
    ∀ ℓ ∈ (nnCheck e hn U hU R).circuit, ∀ a ∈ (nnCheck e hn U hU R).support ℓ,
      ∀ b ∈ (nnCheck e hn U hU R).support ℓ, a ≠ b → GridAdj (nnPos e a) (nnPos e b) := by
  set c := nnCheck e hn U hU R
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
      ((site e hn 0 :: (growth e hn).map Prod.snd).filter (· ∈ nnSupp)).flatMap coupleLocs) ++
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
    obtain ⟨q', rfl⟩ := mem_nnSupp.1 (of_decide_eq_true (List.mem_filter.1 hq).2)
    simp only [coupleLocs, List.mem_cons, List.not_mem_nil, or_false] at hql
    rcases hql with rfl | rfl | rfl
    · exact one _
    · refine two _ _ ?_
      exact gridAdj_of_eq (Or.inl ⟨rfl, Or.inr (by norm_num)⟩)
    · exact one _
  · exact one _

end Layout

end VerifiedCat

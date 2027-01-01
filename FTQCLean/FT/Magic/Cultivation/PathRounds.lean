/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.Rounds
import FTQCLean.FT.Magic.Cultivation.Pattern

/-!
# Cats verified along a path, in rounds

A check whose cat is verified in `R` rounds, each the `|T| - 1` parities of consecutive qubits of
the support `T` in a fixed order (`VerifiedCat.pathCheck`). With `d` rounds in every check, such
checks keep the full distance of any stabilizer code (`VerifiedCat.rounds_distance`), and a
cultivation round made of them on the octagon codes tolerates `2 k` faults at every distance
`2 k + 1`, from any input (`VerifiedCat.octagon_cultivation_path`).

The parities of a round form a path, so each cat qubit takes part in at most two parities per round.
This is the structure that a layout with nearest-neighbour gates needs; the layout itself is not
given here (see `VerifiedCat.sameColor_of_commonNeighbour` for what it cannot be).

## Main definitions

* `VerifiedCat.pathCheck`: the check.
* `VerifiedCat.pathRound`: a round of cultivation with these checks.

## Main statements

* `VerifiedCat.pathCheck_hasRounds`, `VerifiedCat.pathCheck_ideal`.
* `VerifiedCat.octagon_cultivation_path`.
* `VerifiedCat.sameColor_of_commonNeighbour`: on the square grid, two qubits with a common
  neighbour have the same colour, so the parities of single ancillas never join the two colour
  classes.
-/

open Matrix Cultivation

namespace VerifiedCat

variable {κ : Type}

/-- The edges of the path through `T` in increasing order. -/
noncomputable def pathEnds [LinearOrder κ] (T : Finset κ) {R : ℕ} (e : Fin R × Fin (T.card - 1)) :
    κ × κ :=
  (T.orderEmbOfFin rfl ⟨e.2, by omega⟩, T.orderEmbOfFin rfl ⟨e.2 + 1, by omega⟩)

/-- The rounds: round `r` is the list of the edges of the path. -/
def pathRounds (T : Finset κ) (R : ℕ) : List (List (Fin R × Fin (T.card - 1))) :=
  (List.finRange R).map fun r => (List.finRange (T.card - 1)).map fun i => (r, i)

theorem mem_pathRounds_flatten (T : Finset κ) {R : ℕ} (e : Fin R × Fin (T.card - 1)) :
    e ∈ (pathRounds T R).flatten := by
  exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨e.1, List.mem_finRange _, rfl⟩,
    List.mem_map.2 ⟨e.2, List.mem_finRange _, rfl⟩⟩

theorem nodup_pathRounds_flatten (T : Finset κ) (R : ℕ) : (pathRounds T R).flatten.Nodup := by
  rw [List.nodup_flatten]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hl
    exact (List.nodup_finRange _).map fun i j h => by simpa using h
  · rw [pathRounds, List.pairwise_map]
    refine (List.nodup_finRange R).pairwise_of_forall_ne fun r _ r' _ hrr' => ?_
    rw [List.disjoint_left]
    intro e he he'
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    obtain ⟨i', -, h⟩ := List.mem_map.1 he'
    exact hrr' (congrArg Prod.fst h).symm

theorem length_pathRounds (T : Finset κ) (R : ℕ) : (pathRounds T R).length = R := by
  simp [pathRounds]

theorem flatMap_flatten {α β : Type*} (f : α → List β) :
    ∀ rs : List (List α), rs.flatten.flatMap f = (rs.map (·.flatMap f)).flatten
  | [] => rfl
  | r :: rs => by rw [List.flatten_cons, List.flatMap_append, flatMap_flatten f rs]; rfl

/-- Values equal on the edges of the path are constant on `T`. -/
theorem const_of_path [LinearOrder κ] {T : Finset κ} (x : κ → F2) (hx : ∀ i : Fin (T.card - 1),
    x (T.orderEmbOfFin rfl ⟨i, by omega⟩) = x (T.orderEmbOfFin rfl ⟨i + 1, by omega⟩)) :
    ∃ β, ∀ q ∈ T, x q = β := by
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · exact ⟨0, fun q hq => absurd (Finset.card_pos.2 ⟨q, hq⟩) (by omega)⟩
  have key : ∀ j (hj : j < T.card), x (T.orderEmbOfFin rfl ⟨j, hj⟩) =
      x (T.orderEmbOfFin rfl ⟨0, hpos⟩) := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      rw [← ih (by omega)]
      exact (hx ⟨j, by omega⟩).symm
  refine ⟨x (T.orderEmbOfFin rfl ⟨0, hpos⟩), fun q hq => ?_⟩
  have : q ∈ Set.range (T.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hq
  obtain ⟨j, rfl⟩ := this
  exact key j.val j.isLt

variable [LinearOrder κ]

/-- **The check of `∏_{q ∈ T} U_q X_q U_q†` with a cat verified along a path in `R` rounds.** -/
noncomputable def pathCheck (T : Finset κ) (hT : T.Nonempty) (R : ℕ) (U : κ → Matrix F2 F2 ℂ)
    (hU : ∀ q, U q * (U q)ᴴ = 1) : AnyCheck κ where
  E := Fin R × Fin (T.card - 1)
  check := Check.std U hU (pathEnds T) 0 (T.min' hT) (T.erase (T.min' hT)).toList
    (List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩) T
    (fun q hq => by by_cases h : q = T.min' hT <;> simp [h, hq])
    (pathRounds T R).flatten (nodup_pathRounds_flatten T R) (mem_pathRounds_flatten T)

variable {T : Finset κ} {hT : T.Nonempty} {R : ℕ} {U : κ → Matrix F2 F2 ℂ}
  {hU : ∀ q, U q * (U q)ᴴ = 1}

theorem pathCheck_measured [Fintype κ] : (pathCheck T hT R U hU).check.measured =
    piKron fun q => if q ∈ T then U q * xpow 1 * (U q)ᴴ else 1 := rfl

theorem pathCheck_supp : (pathCheck T hT R U hU).check.supp = T := rfl

/-- The check has `R` rounds of parities, each a path through `T`. -/
theorem pathCheck_hasRounds : ∃ cpl, (pathCheck T hT R U hU).check.HasRounds
    (pathRounds T R) cpl := by
  refine ⟨((T.min' hT :: (T.erase (T.min' hT)).toList).filter (· ∈ T)).flatMap coupleLocs,
    ⟨?_, nodup_pathRounds_flatten T R, ?_, ?_, ?_⟩⟩
  · change (pathRounds T R).flatten.flatMap verifyLocs ++ _ = _
    rw [flatMap_flatten]
    rfl
  · intro ℓ hℓ
    obtain ⟨q, -, hq⟩ := List.mem_flatMap.1 hℓ
    simp only [coupleLocs, List.mem_cons, List.not_mem_nil, or_false] at hq
    exact ⟨q, hq⟩
  · intro ℓ hℓ e
    change ℓ ∈ Loc.root _ :: List.map (Loc.grow _) _ at hℓ
    rcases List.mem_cons.1 hℓ with rfl | hℓ
    · simp [Check.support]
    · obtain ⟨q, _, rfl⟩ := List.mem_map.1 hℓ
      simp [Check.support]
  · intro r hr x hx
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hr
    exact const_of_path x fun i => hx (r, i) (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩)

theorem pathCheck_hasRoundsAtLeast : (pathCheck T hT R U hU).HasRoundsAtLeast R := by
  obtain ⟨cpl, hc⟩ := pathCheck_hasRounds (T := T) (hT := hT) (R := R) (U := U) (hU := hU)
  exact ⟨_, cpl, hc, (length_pathRounds T R).ge⟩

/-- Without faults the check leaves a multiple of `v + M v`. -/
theorem pathCheck_ideal [Fintype κ] : (pathCheck T hT R U hU).Ideal := by
  intro K v m hK
  rw [hK.eq_ideal]
  have hmem : ∀ q ∈ T, q ∈ T.min' hT :: (T.erase (T.min' hT)).toList := fun q hq => by
    by_cases h : q = T.min' hT <;> simp [h, hq]
  obtain ⟨a, -, ha⟩ := Check.std_ideal U hU (pathEnds T) 0 (T.min' hT)
    (T.erase (T.min' hT)).toList (List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩) T hmem
    (pathRounds T R).flatten (nodup_pathRounds_flatten T R) (mem_pathRounds_flatten T)
    fun e => ⟨hmem _ (Finset.orderEmbOfFin_mem _ _ _), hmem _ (Finset.orderEmbOfFin_mem _ _ _)⟩
  have h1 := ha v m
  simp only [Pi.zero_apply, ↓reduceIte, Finset.prod_const_one, one_smul] at h1
  exact ⟨_, h1⟩

/-! ### Cultivation -/

/-- **`d` rounds make up for an arbitrary input**, with checks that have `d` rounds of parities
each: the analogue of `VerifiedCat.noisy_full_distance` for any stabilizer code. -/
theorem noisy_rounds_distance {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {d : ℕ}
    (hd : S.DistGE d) {round : List (AnyCheck ι)} (hcs : ∀ c ∈ round, c.HasRoundsAtLeast d)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace)
    (heig : ∀ c ∈ round, ∃ z : ℂ, c.check.measured *ᵥ ψ = z • ψ)
    (hproj : ∀ v w, Rounds round 0 v w → ∃ z : ℂ, w = z • ψ) {r s : ℕ} (hr : d ≤ r) (hs : s < d)
    {v w : (ι → F2) → ℂ} (hrun : Rounds (List.replicate r round).flatten s v w) :
    ∃ z : ℂ, ∀ φ ∈ S.codeSpace, star φ ⬝ᵥ w = z * (star φ ⬝ᵥ ψ) := by
  obtain ⟨r', s', z, hs', h⟩ := exists_clean_round hproj (hs.trans_le hr) hrun
  have hmem : ∀ c ∈ (List.replicate r' round).flatten, c ∈ round := by
    intro c hc
    obtain ⟨l, hl, hcl⟩ := List.mem_flatten.1 hc
    rwa [List.eq_of_mem_replicate hl] at hcl
  obtain ⟨z', hz'⟩ := rounds_distance hd (fun c hc => hcs c (hmem c hc))
    (S.codeSpace.smul_mem z hψ) (fun c hc => by
      obtain ⟨y, hy⟩ := heig c (hmem c hc)
      exact ⟨y, by rw [Matrix.mulVec_smul, hy, smul_comm]⟩) (hs'.trans_lt hs) h
  exact ⟨z' * z, fun φ hφ => by rw [hz' φ hφ, dotProduct_smul, smul_eq_mul, mul_assoc]⟩

section Cultivation

variable [Fintype κ] {Φ : Type} [Fintype Φ] (H : Matrix Φ κ F2) (h : H * Hᵀ = 0)

/-- One round: the `X` and the `Z` check of every face, and then the check `M` with `T` or `T†` on
each qubit, every cat verified along a path in `R` rounds. -/
noncomputable def pathRound (D : Finset κ) (hne : ∀ f, (faceSupp H f).Nonempty)
    (hn : (Finset.univ : Finset κ).Nonempty) (R : ℕ) : List (AnyCheck κ) :=
  (Finset.univ.toList.map fun f =>
      pathCheck (faceSupp H f) (hne f) R (fun _ => 1) (fun _ => by simp)) ++
    (Finset.univ.toList.map fun f =>
      pathCheck (faceSupp H f) (hne f) R (fun _ => hadamard) (fun _ => hadamard_unitary)) ++
      [pathCheck Finset.univ hn R (patGate D) (patGate_unitary D)]

/-- **Cultivation with cats verified along paths, from an arbitrary input.** As
`VerifiedCat.pattern_cultivation`, with every cat verified in `d` rounds, each the parities of
consecutive qubits of a path through its support. -/
theorem pattern_cultivation_path {D : Finset κ} (hD : IsPattern H D)
    (hodd : Odd (Fintype.card κ)) (hk : (CSSCode.ofCheck H H h).toStabCode.numLogical = 1) {d : ℕ}
    (hd : (CSSCode.ofCheck H H h).toStabCode.DistGE d) (hne : ∀ f, (faceSupp H f).Nonempty)
    (hn : (Finset.univ : Finset κ).Nonempty) {ψ : (κ → F2) → ℂ}
    (hψ : ψ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace) (hψ0 : ψ ≠ 0)
    (hψM : patM D *ᵥ ψ = ψ) {r s : ℕ} (hr : d ≤ r) (hs : s < d) {v w : (κ → F2) → ℂ}
    (hrun : Rounds (List.replicate r (pathRound H D hne hn d)).flatten s v w) :
    ∃ z : ℂ, ∀ φ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace,
      star φ ⬝ᵥ w = z * (star φ ⬝ᵥ ψ) := by
  set S := (CSSCode.ofCheck H H h).toStabCode with hS
  have hline : ∀ v ∈ S.codeSpace, patM D *ᵥ v = v → ∃ z : ℂ, v = z • ψ := by
    obtain ⟨χ, -, -, -, hall⟩ := exists_magic h hD hodd hk
    obtain ⟨y, hy⟩ := hall ψ hψ hψM
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hψ0 (by rw [hy, zero_smul])
    intro v hv hMv
    obtain ⟨z, hz⟩ := hall v hv hMv
    exact ⟨z * y⁻¹, by rw [hz, hy, smul_smul, inv_mul_cancel_right₀ hy0]⟩
  have hgenby := CSSCode.ofCheck_isGeneratedBy H H h
  let st : List (AnyCheck κ) :=
    (Finset.univ.toList.map fun f =>
      pathCheck (faceSupp H f) (hne f) d (fun _ => 1) (fun _ => by simp)) ++
    (Finset.univ.toList.map fun f =>
      pathCheck (faceSupp H f) (hne f) d (fun _ => hadamard) (fun _ => hadamard_unitary))
  have hXm : ∀ f, (pathCheck (faceSupp H f) (hne f) d (fun _ => 1)
      (fun _ => by simp)).check.measured = Pauli.toMatrix (CSSCode.checkGenerators H H (.inl f)) :=
    fun f => by
      rw [pathCheck_measured, piKron_X, colorIndicator_faceSupp]
      rfl
  have hZm : ∀ f, (pathCheck (faceSupp H f) (hne f) d (fun _ => hadamard)
      (fun _ => hadamard_unitary)).check.measured =
        Pauli.toMatrix (CSSCode.checkGenerators H H (.inr f)) := fun f => by
      rw [pathCheck_measured, piKron_Z, colorIndicator_faceSupp]
      rfl
  have hTm : (pathCheck Finset.univ hn d (patGate D) (patGate_unitary D)).check.measured =
      patM D := by
    rw [pathCheck_measured, patM]
    congr 1
    funext q
    rw [ite_eq_left (Finset.mem_univ q)]
    rfl
  have hst : ∀ c ∈ st, c.Ideal ∧
      ∃ i, c.check.measured = Pauli.toMatrix (CSSCode.checkGenerators H H i) := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
    · exact ⟨pathCheck_ideal, .inl f, hXm f⟩
    · exact ⟨pathCheck_ideal, .inr f, hZm f⟩
  have hproj : ∀ v w, Rounds (pathRound H D hne hn d) 0 v w → ∃ z : ℂ, w = z • ψ := by
    intro v w hr
    obtain ⟨s₁, s₂, u, h0, h1, h2⟩ := Rounds.exists_append (cs := st) hr
    obtain ⟨rfl, rfl⟩ : s₁ = 0 ∧ s₂ = 0 := by omega
    have hfix := h1.fixed (fun c hc => (hst c hc).1) fun c hc c' hc' => by
      obtain ⟨-, i, hi⟩ := hst c hc
      obtain ⟨-, j, hj⟩ := hst c' hc'
      rw [hi, hj]
      exact (hgenby.commute i j).map Pauli.toMatrix
    have hu : u ∈ S.codeSpace := by
      refine hgenby.mem_codeSpace_iff.2 ?_
      rintro (f | f)
      · rw [← hXm f]
        exact hfix _ (List.mem_append_left _ (List.mem_map_of_mem
          (Finset.mem_toList.2 (Finset.mem_univ f))))
      · rw [← hZm f]
        exact hfix _ (List.mem_append_right _ (List.mem_map_of_mem
          (Finset.mem_toList.2 (Finset.mem_univ f))))
    generalize hs2 : 0 = s₂ at h2
    cases h2 with
    | @cons _ _ s s' K' _ _ m hK h3 =>
      obtain ⟨rfl, rfl⟩ : s = 0 ∧ s' = 0 := by omega
      cases h3
      obtain ⟨a, ha⟩ := (pathCheck_ideal (T := Finset.univ) (hT := hn) (R := d)
        (U := patGate D) (hU := patGate_unitary D)) K' u m hK
      rw [hTm] at ha
      have hMM : patM D *ᵥ (patM D *ᵥ u) = u := by
        rw [Matrix.mulVec_mulVec, patM_mul_self, Matrix.one_mulVec]
      obtain ⟨z, hz⟩ := hline (u + patM D *ᵥ u)
        (Submodule.add_mem _ hu (patM_mem h hD hu)) (by rw [Matrix.mulVec_add, hMM, add_comm])
      exact ⟨a * z, by rw [ha, hz, smul_smul]⟩
  have hall : ∀ c ∈ pathRound H D hne hn d, c.HasRoundsAtLeast d ∧
      ∃ z : ℂ, c.check.measured *ᵥ ψ = z • ψ := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨-, i, hi⟩ := hst c hc
      refine ⟨?_, 1, by rw [hi, one_smul]; exact hgenby.mem_codeSpace_iff.1 hψ i⟩
      rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc <;>
        exact pathCheck_hasRoundsAtLeast
    · obtain rfl := List.mem_singleton.1 hc
      exact ⟨pathCheck_hasRoundsAtLeast, 1, by rw [hTm, one_smul, hψM]⟩
  exact noisy_rounds_distance hd (fun c hc => (hall c hc).1) hψ (fun c hc => (hall c hc).2) hproj
    hr hs hrun

end Cultivation

section Octagon

open OctagonCode

/-- **Cultivation at every odd distance with cats verified along paths.** For every `k` there are a
pattern of `T` and `T†` and a magic state of the octagon code of distance `2 k + 1`, such that at
least `2 k + 1` rounds of `pathRound`, each cat verified in `2 k + 1` rounds of `|T| - 1` parities,
on data in any state and with fewer than `2 k + 1` faulty locations in all, leave for every
outcome a data state whose projection onto the code is a multiple of the magic state. -/
theorem octagon_cultivation_path (k : ℕ) :
    ∃ (D : Finset (Qubit k)) (ψ : (Qubit k → F2) → ℂ), ψ ∈ (code k).toStabCode.codeSpace ∧
      ψ ≠ 0 ∧ patM D *ᵥ ψ = ψ ∧
      ∀ (r s : ℕ) (v w : (Qubit k → F2) → ℂ), 2 * k + 1 ≤ r → s < 2 * k + 1 →
        Rounds (List.replicate r (pathRound (check k) D faceSupp_nonempty
          ⟨.inl 0, Finset.mem_univ _⟩ (2 * k + 1))).flatten s v w →
        ∃ z : ℂ, ∀ φ ∈ (code k).toStabCode.codeSpace, star φ ⬝ᵥ w = z * (star φ ⬝ᵥ ψ) := by
  obtain ⟨D, hD⟩ := exists_pattern (check k) check_mul_transpose linearIndependent_check
  obtain ⟨ψ, h1, h2, h3, -⟩ := exists_magic check_mul_transpose hD odd_card numLogical_code
  exact ⟨D, ψ, h1, h2, h3, fun r s v w hr hs hrun =>
    pattern_cultivation_path (check k) check_mul_transpose hD odd_card numLogical_code
      distGE_code faceSupp_nonempty _ h1 h2 h3 hr hs hrun⟩

end Octagon

/-! ### Single ancillas on the square grid -/

/-- The colour of a point of the square grid. -/
def gridColor (p : ℤ × ℤ) : ZMod 2 := ((p.1 + p.2 : ℤ) : ZMod 2)

/-- Neighbours on the square grid. -/
def GridAdj (p q : ℤ × ℤ) : Prop := |p.1 - q.1| + |p.2 - q.2| = 1

theorem gridColor_of_adj {p q : ℤ × ℤ} (h : GridAdj p q) : gridColor p = gridColor q + 1 := by
  have key : p.1 + p.2 = q.1 + q.2 + 1 ∨ p.1 + p.2 = q.1 + q.2 - 1 := by
    rw [GridAdj] at h
    rcases abs_cases (p.1 - q.1) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rcases abs_cases (p.2 - q.2) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> omega
  rw [gridColor, gridColor]
  rcases key with h1 | h1 <;> rw [h1] <;> push_cast
  · rfl
  · rw [sub_eq_add_neg, show (-1 : ZMod 2) = 1 from rfl]

/-- **Two qubits with a common neighbour have the same colour.** A parity measured by one ancilla
with a CNOT from each of two cat qubits joins two qubits of the same colour, while the growth of a
cat by CNOT gates between neighbours alternates the colours. So on the square grid the parities of
single ancillas split the cat into its two colour classes, and a round of them is never connected
on a cat that contains a CNOT between two of its qubits. -/
theorem sameColor_of_commonNeighbour {p q a : ℤ × ℤ} (hp : GridAdj p a) (hq : GridAdj q a) :
    gridColor p = gridColor q := by
  rw [gridColor_of_adj hp, gridColor_of_adj hq]

end VerifiedCat

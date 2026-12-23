/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.FaultSpan
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.BrokenInput

/-!
# Few faults are sparse at every root

An operator of a compiled network with fewer than `(k + 1) ^ r` faults
is a path operator whose fault labels are sparse in every block of
level `r` (Aharonov and Ben-Or, Definitions 17 and 18). Hence it acts
on code blocks as an operator of the ideal network, with arbitrary
operators on the input blocks that were already wrong.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G H : Alphabet Q} {J : Type} {m k q ρ n : ℕ}

theorem Net.path_mono (u : Net G J A B) {g h : J → Bool} (hg : ∀ j, g j = true → h j = true) :
    u.path g ≤ u.path h := by
  induction u with
  | gate j e =>
    rw [path, path]
    by_cases hj : g j = true
    · rw [ite_eq_left hj, ite_eq_left (hg j hj)]
    rw [ite_eq_right hj]
    by_cases hj' : h j = true
    · rw [ite_eq_left hj']
      exact le_top
    rw [ite_eq_right hj']
  | thenDo u v hu hv =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact serial_mem (hv hx) (hu hy)
  | both u v hu hv =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact parallel_mem (hu hx) (hv hy)
  | wires u i o hu =>
    rintro _ ⟨x, hx, rfl⟩
    exact route_mem _ _ (hu hx)

/-- A branch with `n` faults is a path operator with at most `n` marked names. -/
theorem Net.branch_marks (u : Net G J A B) {M : Act Q B A} (hm : Branch u.forget n M) :
    ∃ E : Finset J, E.card ≤ n ∧ M ∈ u.path fun j => open _root_.Classical in decide (j ∈ E) := by
  classical
  induction u generalizing n with
  | gate j e =>
    rcases hm with ⟨rfl, i, rfl⟩ | rfl
    · exact ⟨∅, le_rfl, Submodule.subset_span ⟨i, rfl⟩⟩
    refine ⟨{j}, le_rfl, ?_⟩
    rw [path, ite_eq_left (by simp)]
    exact Submodule.mem_top
  | thenDo u v hu hv =>
    obtain ⟨a, b, L, T, rfl, hl, ht, rfl⟩ := hm
    obtain ⟨E, he, hE⟩ := hu hl
    obtain ⟨F, hf, hF⟩ := hv ht
    refine ⟨E ∪ F, (card_union_le _ _).trans (add_le_add he hf), serial_mem ?_ ?_⟩
    · exact v.path_mono (fun j hj => by simp_all) hF
    exact u.path_mono (fun j hj => by simp_all) hE
  | both u v hu hv =>
    obtain ⟨a, b, L, T, rfl, hl, ht, rfl⟩ := hm
    obtain ⟨E, he, hE⟩ := hu hl
    obtain ⟨F, hf, hF⟩ := hv ht
    refine ⟨E ∪ F, (card_union_le _ _).trans (add_le_add he hf), parallel_mem ?_ ?_⟩
    · exact u.path_mono (fun j hj => by simp_all) hE
    exact v.path_mono (fun j hj => by simp_all) hF
  | wires u i o hu =>
    obtain ⟨N, hn, rfl⟩ := hm
    obtain ⟨E, he, hE⟩ := hu hn
    exact ⟨E, he, route_mem _ _ hE⟩

/-- A set of names of level `r` makes few roots bad: each bad root uses up
`(k + 1) ^ r` names. -/
theorem sparse_roots (k : ℕ) (r : ℕ) (E : Finset (sites m r J)) :
    ∃ (a : J → Labels m r) (D : Finset J), D.card * (k + 1) ^ r ≤ E.card ∧
      (∀ j, j ∉ D → Labels.Sparse k (a j)) ∧
      flatten m r a = fun x => open _root_.Classical in decide (x ∈ E) := by
  classical
  induction r generalizing J with
  | zero =>
    exact ⟨fun j => decide ((show J from j) ∈ (show Finset J from E)), E,
      (Nat.mul_one _).le, fun j hj => decide_eq_false hj, rfl⟩
  | succ r ih =>
    obtain ⟨a, D, hd, ha, he⟩ := ih (J := J × Fin m) E
    let bad (j : J) : Finset (Fin m) := univ.filter fun i => Labels.bad k (a (j, i)) = true
    have hb (j : J) {i : Fin m} (hi : i ∈ bad j) : (j, i) ∈ D := by
      by_contra hn
      have h₀ : Labels.bad k (a (j, i)) = false := ha _ hn
      rw [(mem_filter.mp hi).2] at h₀
      exact Bool.noConfusion h₀
    let F : Finset J := (D.image Prod.fst).filter fun j => k < (bad j).card
    refine ⟨fun j i => a (j, i), F, ?_, fun j hj => ?_, he⟩
    · have hf : F.card * (k + 1) ≤ D.card := by
        calc
          _ = ∑ _j ∈ F, (k + 1) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ j ∈ F, ((bad j).map ⟨Prod.mk j, Prod.mk_right_injective j⟩).card :=
            sum_le_sum fun j hj => by
              rw [card_map]
              exact (mem_filter.mp hj).2
          _ = (F.biUnion fun j => (bad j).map ⟨Prod.mk j, Prod.mk_right_injective j⟩).card := by
            refine (card_biUnion fun i _ j _ hij => ?_).symm
            refine disjoint_left.mpr fun x hx hy => hij ?_
            obtain ⟨_, _, rfl⟩ := mem_map.mp hx
            obtain ⟨_, _, h⟩ := mem_map.mp hy
            exact (congrArg Prod.fst h).symm
          _ ≤ D.card := by
            refine card_le_card fun x hx => ?_
            obtain ⟨j, _, hx⟩ := mem_biUnion.mp hx
            obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
            exact hb j hi
      calc
        _ = F.card * (k + 1) * (k + 1) ^ r := by rw [pow_succ', mul_assoc]
        _ ≤ D.card * (k + 1) ^ r := Nat.mul_le_mul_right _ hf
        _ ≤ E.card := hd
    refine (Labels.sparse_succ (m := m) (r := r) (k := k) fun i => a (j, i)).mpr ?_
    rw [tally_eq_filter_card]
    by_contra hn
    have hc : k < (bad j).card := not_le.mp hn
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hc)
    exact hj (mem_filter.mpr ⟨mem_image.mpr ⟨_, hb j hi, rfl⟩, hc⟩)

namespace ComputationCode

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}

/-- With fewer than `(k + 1) ^ r` faults, `r` levels simulate the ideal network,
whatever the state of the marked input blocks. -/
theorem Corrects.compiled_branch (hc : Corrects c q v) (hk : ρ ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (x : Q) (r : ℕ) (u : Net G J A B) (δ : A → Bool)
    {M : Act Q (region S r B) (region S r A)} (hm : Branch (P.compile r u).forget n M)
    (hn : n < (k + 1) ^ r) (i : (repeatedRead c v r B).Index)
    {T : Act Q (region S r A) A} (ht : T ∈ blockInput c ρ r A δ) :
    (repeatedRead c v r B).op i * M * T ∈ damaged (u.path fun _ => false) δ := by
  obtain ⟨E, he, hM⟩ := (P.compile r u).branch_marks hm
  obtain ⟨a, D, hd, ha, hf⟩ := sparse_roots (m := m) k r E
  have h₀ : D = ∅ := by
    rw [← card_eq_zero]
    by_contra hz
    have := Nat.mul_le_mul_right ((k + 1) ^ r) (Nat.one_le_iff_ne_zero.mpr hz)
    omega
  subst h₀
  rw [← hf] at hM
  have h := hc.recursive_broken hk hp x r u a δ M hM i T ht
  rwa [show (fun y => Labels.bad k (a y)) = fun _ => false from
    funext fun j => ha j (notMem_empty j)] at h

/-- The operators of a noisy run are spanned by the branches with its number of faults. -/
theorem operate_histories (u : Script G A B) (ht : u.Timed)
    (a : Fin u.events.length → Bool) (d : (schedule u ht).Noise a)
    (i : ((schedule u ht).operate a d).Index) :
    ((schedule u ht).operate a d).op i ∈ histories u ((schedule u ht).net.fired a) := by
  let z := schedule u ht
  let v := Script.place u le_rfl
  have e : Reorders v z.net := Net.timeline_spec _ _
  have hk := operated_path z a d i
  rw [Net.path_eq_span_histories _ _ (schedule_once u ht)] at hk
  refine Submodule.span_le.mpr ?_ hk
  rintro _ ⟨N, j, rfl⟩
  have he := e.run (switch a N)
  rw [switch_run, switch_run] at he
  refine channel_span he (fun l => Submodule.subset_span ?_) j
  have hb := v.run_branch a N l
  rwa [show v.fired a = z.net.fired a from (e.events.filter a).length_eq,
    show v.forget = u from Script.place_forget _ _] at hb

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction

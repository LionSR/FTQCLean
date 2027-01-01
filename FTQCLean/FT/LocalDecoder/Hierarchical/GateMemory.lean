/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Hierarchical.GateDecoder
import FTQCLean.FT.LocalDecoder.Hierarchical.SiteMemory

/-!
# Quantum memories corrected by small sites with few gates

The machines of `SiteMemory.lean` with an explicit update rule and a bound for its cost. The state
of a site is given by `β` bits. In every round the new bits and the corrections at the site are
computed by a Boolean circuit of fan-in two (`Cost`) from the measured outcome, the bits of the site
and the bits of the adjacent sites.

* `SiteRule`: a machine with nearest-neighbour signals, `β` bits and at most `g` gates for every
  site and round.
* `gate_memory`: for a number `m` of levels and `R ≥ K`, `β ≤ C (m+1) 3^(D m) R^(D+1) + 1` bits and
  at most `C' R^c` gates; the exponent `c` depends on `D` only, `C'` on `D` and `m`.
* `gate_memory_root`: for every `a ≥ 1` the failure probability `2 (T+1) L^D exp(-c A L)` is reached
  with `O(L^(1/a))` bits and `O(L^(1/a))` gates for every site and round.

The circuits may depend on the site and on the round: the sites know their positions and have a
common clock, and no uniformity of the circuits is claimed. Gates are assumed to be free of errors.
The exponent `c` is large, as no effort was made to find small circuits.
-/

open Finset Peeling UnionFind Pipeline

namespace LocalDecoder.Memory

open Torus

variable {D L T : ℕ}

/-- What a site can use in a round: the outcome, and the bits of the site and its neighbours. -/
def ruleInputs {B κ : Type} (bits : κ → B → F2) (x : Site D L) :
    Set (BitFn (F2 × (Site D L → B))) :=
  {fun a => a.1} ∪ {f | ∃ x' j, (x' = x ∨ SiteAdj x x') ∧ f = fun a => bits j (a.2 x')}

/-- **A machine with `β` bits and `g` gates per site and round**: the states are determined by `β`
bits, and there is a circuit with at most `g` gates for the new bits of a site and the corrections
on its edges. -/
structure SiteRule {B : Type} (M : StreamMachine (Site D L) F2 B SiteAdj)
    (read : ℕ → Site D L → B → Fin D → F2) (β g : ℕ) where
  /-- the index set of the bits -/
  κ : Type
  fin : Fintype κ
  card_κ : @Fintype.card κ fin = β
  /-- the bits of a state -/
  bits : κ → B → F2
  bits_inj : ∀ s s', (∀ j, bits j s = bits j s') → s = s'
  cost : ∀ t x, Cost (ruleInputs bits x)
    (Set.range (fun j a => bits j (M.next t x a.1 a.2)) ∪
      Set.range fun i a => read t x (M.next t x a.1 a.2) i) g

/-! ### The machine -/

section Machine

variable {M : SiteDecoder D L T} {β g go : ℕ}

/-- **The machine with the explicit rule.** -/
def GateDecoder.machine (G : GateDecoder M β g go) :
    StreamMachine (Site D L) F2 (M.W × F2) SiteAdj where
  init x := (M.state 0 0 x, 0)
  next t x a s := (G.step t x (if t ≤ T then a + (s x).2 else 0) (s x).1
    fun d => (s (nbSite x d)).1, a)
  next_congr t x a s s' h0 h := by
    rw [h0]
    congr 2
    funext d
    rw [h _ (siteAdj_nbSite x d)]

theorem GateDecoder.machine_run (G : GateDecoder M β g go) (m : ℕ → Site D L → F2) (t : ℕ)
    (x : Site D L) : G.machine.run m t x =
      (M.state (stSyn T (change m)) t x, if t = 0 then 0 else m (t - 1) x) := by
  induction t generalizing x with
  | zero => exact Prod.ext (M.state_zero _ _ x) rfl
  | succ t ih =>
    refine Prod.ext ?_ rfl
    rw [G.state_step]
    change G.step t x _ _ _ = _
    simp only [ih]
    rfl

/-- The bits and gates of the machine. -/
def GateDecoder.rule (G : GateDecoder M β g go) :
    SiteRule G.machine M.read (β + 1) (1 + (g + D * go)) where
  κ := G.κ ⊕ Unit
  fin := @instFintypeSum _ _ G.fin _
  card_κ := by
    let := G.fin
    rw [Fintype.card_sum, G.card_κ, Fintype.card_unit]
  bits := Sum.elim (fun j s => G.bits j s.1) fun _ s => s.2
  bits_inj s s' h := Prod.ext (G.bits_inj _ _ fun j => h (.inl j)) (h (.inr ()))
  cost t x := by
    classical
    let Arg := F2 × (Site D L → M.W × F2)
    let bits : G.κ ⊕ Unit → M.W × F2 → F2 := Sum.elim (fun j s => G.bits j s.1) fun _ s => s.2
    set I : Set (BitFn Arg) := ruleInputs bits x with hI
    let inp : BitFn Arg := fun a => if t ≤ T then a.1 + (a.2 x).2 else 0
    let φ : Arg → F2 × M.W × (Fin D × Bool → M.W) := fun a =>
      (inp a, (a.2 x).1, fun d => (a.2 (nbSite x d)).1)
    let new : Arg → M.W := fun a => G.step t x (φ a).1 (φ a).2.1 (φ a).2.2
    -- the change of the outcome
    have h1 : Cost I {inp} 1 := by
      by_cases ht : t ≤ T
      · have h2 : inp = fun a => a.1 + (a.2 x).2 := funext fun a => ite_eq_left ht
        rw [h2]
        exact (Cost.of_mem (n := 0) (Or.inl rfl)).op₂ (· + ·) (Cost.of_mem (n := 0)
          (f := fun a : Arg => (a.2 x).2) (Or.inr ⟨x, .inr (), Or.inl rfl, rfl⟩))
      · have h2 : inp = fun _ => 0 := funext fun a => ite_eq_right ht
        rw [h2]
        exact Cost.zero
    -- the new state
    have h2 : Cost (I ∪ {inp}) (Set.range fun j a => G.bits j (new a)) g := by
      refine (((G.step_cost t x).pull φ).mono_left ?_).mono le_rfl ?_
      · rintro _ ⟨f, hf | ⟨j, rfl⟩ | ⟨⟨d, j⟩, rfl⟩, rfl⟩
        · rw [Set.mem_singleton_iff.1 hf]; exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨x, .inl j, Or.inl rfl, rfl⟩)
        · exact Or.inl (Or.inr ⟨nbSite x d, .inl j, Or.inr (siteAdj_nbSite x d), rfl⟩)
      · rintro _ ⟨j, rfl⟩
        exact ⟨_, ⟨j, rfl⟩, rfl⟩
    -- the corrections
    have h3 : Cost (I ∪ {inp} ∪ Set.range fun j a => G.bits j (new a))
        ((fun (i : Fin D) (a : Arg) => ∑ r : Fin (T + 1), M.out t x (new a) (.inl ((x, i), r))) ''
          ((univ : Finset (Fin D)) : Set (Fin D))) (#(univ : Finset (Fin D)) * go) := by
      refine Cost.family univ fun i _ => ?_
      refine (((G.out_cost t x i).pull new).mono_left ?_).mono le_rfl ?_
      · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        exact Or.inr ⟨j, rfl⟩
      · rintro _ rfl
        exact ⟨_, rfl, rfl⟩
    refine (h1.comp ((h2.trans h3).trans (Cost.of_subset (n := 0)
      (F := {fun a : Arg => a.1}) ?_))).mono (by simp) ?_
    · rintro _ rfl
      exact Or.inl (Or.inl (Or.inl rfl))
    · rintro _ (⟨j | j, rfl⟩ | ⟨i, rfl⟩)
      · exact Or.inl (Or.inl ⟨j, rfl⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨i, mem_coe.2 (mem_univ i), rfl⟩)

end Machine

/-! ### All levels -/

/-- The gates for the new bits. -/
def stepGates (D : ℕ) : List ℕ → ℕ
  | [] => 0
  | R :: Rs => stepCost D R (14 * R + 3) (stepGates D Rs)

/-- The gates for the corrections on an edge. -/
def outGates (D L₀ : ℕ) : List ℕ → ℕ
  | [] => locCost D L₀
  | R :: Rs => outCost D R (14 * R + 3) (outGates D L₀ Rs)

/-- **The hierarchical decoder with an explicit rule.** -/
theorem exists_gate_hier {D : ℕ} (hD : 0 < D) {L₀ : ℕ} (T₀ : ℕ) [NeZero L₀] (hL₀ : 3 ≤ L₀)
    (Rs : List ℕ) : ∃ M : SiteDecoder D (side L₀ Rs) (rounds T₀ Rs),
      M.Computes (siteLat D L₀ Rs) (hier D L₀ T₀ Rs) ∧
        Nonempty (GateDecoder M (siteBits D L₀ Rs) (stepGates D Rs) (outGates D L₀ Rs)) := by
  induction Rs with
  | nil => exact ⟨floodLocal D L₀ T₀ L₀, floodLocal_computes L₀, ⟨gateLocal hD L₀ T₀ L₀⟩⟩
  | cons R Rs ih =>
    obtain ⟨M, hM, ⟨G⟩⟩ := ih
    have h3 : 3 ≤ side L₀ Rs := by
      have : ∀ Rs : List ℕ, L₀ ≤ side L₀ Rs := fun Rs => by
        induction Rs with
        | nil => exact le_rfl
        | cons R Rs ih => exact ih.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      exact hL₀.trans (this Rs)
    exact ⟨composeSite (rounds_cons T₀ R Rs) (Nat.succ_pos _) rfl R (by omega) (by omega) M
      (siteLat D L₀ Rs), composeSite_computes h3 hM,
        ⟨gateCompose hD (rounds_cons T₀ R Rs) (Nat.succ_pos _) rfl R (by omega) (by omega) G
          (siteLat D L₀ Rs)⟩⟩

/-! ### Polynomial bounds -/

/-- Bounded by a polynomial. -/
def IsPoly (f : ℕ → ℕ) : Prop := ∃ C c, ∀ R, 1 ≤ R → f R ≤ C * R ^ c

namespace IsPoly

variable {f g : ℕ → ℕ}

theorem const (k : ℕ) : IsPoly fun _ => k := ⟨k, 0, fun R _ => by simp⟩

theorem id : IsPoly fun R => R := ⟨1, 1, fun R _ => by simp⟩

theorem add (hf : IsPoly f) (hg : IsPoly g) : IsPoly fun R => f R + g R := by
  obtain ⟨C, c, h⟩ := hf
  obtain ⟨C', c', h'⟩ := hg
  refine ⟨C + C', c + c', fun R hR => ?_⟩
  have h1 : R ^ c ≤ R ^ (c + c') := Nat.pow_le_pow_right hR (Nat.le_add_right _ _)
  have h2 : R ^ c' ≤ R ^ (c + c') := Nat.pow_le_pow_right hR (Nat.le_add_left _ _)
  calc f R + g R ≤ C * R ^ (c + c') + C' * R ^ (c + c') :=
        Nat.add_le_add ((h R hR).trans (Nat.mul_le_mul_left _ h1))
          ((h' R hR).trans (Nat.mul_le_mul_left _ h2))
    _ = _ := by ring

theorem mul (hf : IsPoly f) (hg : IsPoly g) : IsPoly fun R => f R * g R := by
  obtain ⟨C, c, h⟩ := hf
  obtain ⟨C', c', h'⟩ := hg
  exact ⟨C * C', c + c', fun R hR => (Nat.mul_le_mul (h R hR) (h' R hR)).trans
    (le_of_eq (by ring))⟩

theorem pow (hf : IsPoly f) (k : ℕ) : IsPoly fun R => f R ^ k := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

end IsPoly

theorem isPoly_ballCard (D : ℕ) : IsPoly (ballCard D) :=
  ((((IsPoly.const 2).mul (((IsPoly.const 9).mul .id).add (.const 1))).add (.const 1)).pow (D + 1))

theorem isPoly_growCost {f g : ℕ → ℕ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly fun R => growCost (f R) (g R) :=
  hg.add ((hf.mul ((hf.mul hf).mul (((IsPoly.const 2).mul hg).add (.const 1)))).add
    ((hf.mul (hf.mul (.const 2))).add (hg.mul (.const 3))))

theorem isPoly_readCost {f g : ℕ → ℕ} (δ : ℕ) (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly fun R => readCost (f R) (g R) δ :=
  (hf.mul ((hf.mul hf).mul (((IsPoly.const 2).mul hg).add (.const 1)))).add
    ((hf.mul (hf.add (.const 1))).add ((((hf.add (.const 1)).mul hf).mul (hf.mul (.const 2))).add
      ((hg.mul ((hf.mul (.const 6)).add (.const 1))).add
        ((hg.mul ((IsPoly.const _).add (.const 1))).add
          (((hf.add (.const 1)).mul (hf.mul ((hg.mul (.const 2)).add (.const 1)))).add
            (.const 4))))))

theorem isPoly_locCost (D : ℕ) : IsPoly (locCost D) := by
  have h1 := isPoly_ballCard D
  have h2 : IsPoly fun R => ballCard D R * (2 * D + 2) := h1.mul (.const _)
  exact (((IsPoly.const 3).mul .id).mul (isPoly_growCost h1 h2)).add
    (h2.add (isPoly_readCost _ h1 h2))

theorem isPoly_blockCard (D : ℕ) : IsPoly fun R => blockCard D (14 * R + 3) :=
  (((IsPoly.const 2).mul (((IsPoly.const 14).mul .id).add (.const 3))).add (.const 1)).pow (D + 1)

theorem isPoly_remCost (D : ℕ) : IsPoly (remCost D) :=
  ((IsPoly.const _).mul ((isPoly_locCost D).add (.const 1))).add (.const 1)

/-- **The number of gates is a polynomial in `R`, with an exponent that does not depend on the
number of levels.** -/
theorem gates_replicate_le (D : ℕ) : ∃ c, ∀ m, ∃ C, ∀ R, 1 ≤ R →
    1 + (stepGates D (List.replicate m R) + D * outGates D R (List.replicate m R)) ≤ C * R ^ c := by
  have hpar : IsPoly fun R => parCost D R (14 * R + 3) :=
    (isPoly_blockCard D).mul ((isPoly_remCost D).add (.const 1))
  have hlay : IsPoly fun R => layCost D R (14 * R + 3) :=
    (((isPoly_blockCard D).mul ((isPoly_locCost D).add (.const 1))).add
      ((isPoly_blockCard D).mul ((isPoly_remCost D).add (.const 2)))).add (.const 1)
  obtain ⟨C₀, c, h⟩ := (hpar.add hlay).add (isPoly_locCost D)
  refine ⟨c, fun m => ?_⟩
  have key : ∃ C, ∀ R, 1 ≤ R → stepGates D (List.replicate m R) ≤ C * R ^ c ∧
      outGates D R (List.replicate m R) ≤ C * R ^ c := by
    induction m with
    | zero =>
      refine ⟨C₀, fun R hR => ⟨Nat.zero_le _, ?_⟩⟩
      have h1 := h R hR
      simp only [List.replicate_zero, outGates]
      simp only at h1
      omega
    | succ m ih =>
      obtain ⟨C, ih⟩ := ih
      refine ⟨C₀ + 3 ^ D * (C₀ + C) + 3 ^ D * (D * (C + 2) + 1) + 1, fun R hR => ?_⟩
      obtain ⟨h1, h2⟩ := ih R hR
      have h3 := h R hR
      simp only at h3
      have hP : 1 ≤ R ^ c := Nat.one_le_pow _ _ hR
      set P := R ^ c
      simp only [List.replicate_succ, stepGates, outGates]
      unfold stepCost outCost
      have h4 : 3 ^ D * (parCost D R (14 * R + 3) + stepGates D (List.replicate m R)) ≤
          3 ^ D * (C₀ + C) * P := by
        rw [mul_assoc]
        refine Nat.mul_le_mul_left _ ?_
        rw [add_mul]
        omega
      have h5 : 3 ^ D * (D * (outGates D R (List.replicate m R) + 2) + 1) ≤
          3 ^ D * (D * (C + 2) + 1) * P := by
        rw [mul_assoc]
        refine Nat.mul_le_mul_left _ ?_
        have h6 : D * (outGates D R (List.replicate m R) + 2) ≤ D * ((C + 2) * P) := by
          refine Nat.mul_le_mul_left _ ?_
          rw [add_mul]
          omega
        calc _ ≤ D * ((C + 2) * P) + P := Nat.add_le_add h6 hP
          _ = _ := by ring
      have h7 : (C₀ + 3 ^ D * (C₀ + C) + 3 ^ D * (D * (C + 2) + 1) + 1) * P =
          C₀ * P + 3 ^ D * (C₀ + C) * P + 3 ^ D * (D * (C + 2) + 1) * P + P := by ring
      rw [h7]
      constructor <;> omega
  obtain ⟨C, hC⟩ := key
  refine ⟨1 + (C + D * C), fun R hR => ?_⟩
  obtain ⟨h1, h2⟩ := hC R hR
  have hP : 1 ≤ R ^ c := Nat.one_le_pow _ _ hR
  calc _ ≤ R ^ c + (C * R ^ c + D * (C * R ^ c)) :=
        Nat.add_le_add hP (Nat.add_le_add h1 (Nat.mul_le_mul_left _ h2))
    _ = _ := by ring

/-! ### The theorems -/

open Classical in
/-- **A memory with small sites and few gates.** Let `K = 40 (D+1) 3^(D+1)`. There is an exponent
`c` such that for every number `m` of levels there is `C` with the following property. For every
`R ≥ K` and `T₀` there are `T ≥ T₀` and, for `L = (14R+3)^m R`, a machine with nearest-neighbour
signals, at most `C_D (m+1) 3^(D m) R^(D+1) + 1` bits on every site, at most `C R^c` gates for
every site and round, and latency less than `(14D+11) L`. For all local stochastic noise of rate
`exp(-A)`, `A ≥ 2040 (D+1)`, on data and measurements, the memory fails within the `T + 1` rounds
with probability at most `2 (T+1) L^D exp(-A L / (20 (17K)^m))`. -/
theorem gate_memory {D : ℕ} (hD : 0 < D) : ∃ c, ∀ m, ∃ C, ∀ R, lossK D ≤ R → ∀ T₀,
    ∃ (L T : ℕ) (_ : NeZero L), L = (14 * R + 3) ^ m * R ∧ T₀ ≤ T ∧
      ∃ (B : Type) (M : StreamMachine (Site D L) F2 B SiteAdj)
        (read : ℕ → Site D L → B → Fin D → F2) (β g ℓ : ℕ), Nonempty (SiteRule M read β g) ∧
        β ≤ bitConst D * (m + 1) * 3 ^ (D * m) * R ^ (D + 1) + 1 ∧ g ≤ C * R ^ c ∧
        ℓ < (14 * D + 11) * L ∧
        ∀ A : ℝ, 2040 * ((D : ℝ) + 1) ≤ A → ∀ w : Finset (Fault D L T) → ℝ,
          IsLocalStochastic w (fun _ => Real.exp (-A)) →
            ∑ Φ with MachineFails M read T ℓ (F2.indicator Φ), w Φ ≤ 2 * (T + 1) * (L : ℝ) ^ D *
              Real.exp (-(A * L / (20 * (17 * lossK D) ^ m))) := by
  obtain ⟨c, hc⟩ := gates_replicate_le D
  refine ⟨c, fun m => ?_⟩
  obtain ⟨C, hC⟩ := hc m
  refine ⟨C, fun R hR T₀ => ?_⟩
  have hK : 40 ≤ lossK D := by
    have : 1 ≤ (D + 1) * 3 ^ (D + 1) := Nat.mul_pos (Nat.succ_pos _) (by positivity)
    unfold lossK; omega
  have : NeZero R := ⟨by omega⟩
  set Rs := List.replicate m R with hRs
  obtain ⟨M, hM, ⟨G⟩⟩ := exists_gate_hier hD T₀ (by omega : 3 ≤ R) Rs
  have hT : ∀ Rs : List ℕ, T₀ + 1 ≤ rounds T₀ Rs + 1 := fun Rs => by
    induction Rs with
    | nil => exact le_rfl
    | cons R Rs ih =>
      rw [rounds_cons]
      exact ih.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hS : R ≤ side R Rs := by
    rw [hRs, side_replicate]; exact Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨side R Rs, rounds T₀ Rs, inferInstance, side_replicate R m,
    Nat.le_of_succ_le_succ (hT Rs), M.W × F2, G.machine, M.read, _, _, siteLat D R Rs, ⟨G.rule⟩,
    Nat.succ_le_succ (siteBits_replicate_le (by omega) m), hC R (by omega), ?_,
    fun A hA w hw => ?_⟩
  · have := siteLat_le (D := D) (by omega : 1 ≤ R) Rs
    omega
  · have h1 := suppresses_hier (T₀ := T₀) hD (by omega : 2 ≤ R) Rs
      (fun R' h => (List.eq_of_mem_replicate h).symm ▸ hR) hA w hw
    have hlen : Rs.length = m := List.length_replicate
    rw [hlen] at h1
    have h2 : ((T₀ : ℝ) + 1) ≤ rounds T₀ Rs + 1 := by exact_mod_cast hT Rs
    have h3 : (R : ℝ) ≤ side R Rs := by exact_mod_cast hS
    refine (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw.nonneg Φ).trans
      (h1.trans (by gcongr))
    simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
    refine ⟨F2.indicator Φ, fun e he => ?_, fun hc => not_machineFails hM hc ?_⟩
    · by_contra h
      exact he (by simp only [F2.indicator, ite_eq_right h])
    · unfold MachineFails at hΦ ⊢
      simp only [G.machine_run] at hΦ
      simp only [SiteDecoder.machine_run]
      exact hΦ

open Classical in
/-- **Failure probability `exp(-Ω(L))` with `O(L^(1/a))` bits and gates.** For every `D` and `a ≥ 1`
there are `c > 0` and `C` such that for arbitrarily large `L` and `T` there is a machine with
nearest-neighbour signals, `β` bits and at most `g` gates for every site and round, `β^a ≤ C L` and
`g^a ≤ C L`, and latency less than `(14D+11) L`, such that the memory fails with probability at most
`2 (T+1) L^D exp(-c A L)` for all local stochastic noise of rate `exp(-A)`, `A ≥ 2040 (D+1)`. -/
theorem gate_memory_root {D : ℕ} (hD : 0 < D) {a : ℕ} (ha : 1 ≤ a) :
    ∃ (c : ℝ) (C : ℕ), 0 < c ∧ ∀ X : ℕ, ∃ (L T : ℕ) (_ : NeZero L), X ≤ L ∧ X ≤ T ∧
      ∃ (B : Type) (M : StreamMachine (Site D L) F2 B SiteAdj)
        (read : ℕ → Site D L → B → Fin D → F2) (β g ℓ : ℕ), Nonempty (SiteRule M read β g) ∧
        β ^ a ≤ C * L ∧ g ^ a ≤ C * L ∧ ℓ < (14 * D + 11) * L ∧
        ∀ A : ℝ, 2040 * ((D : ℝ) + 1) ≤ A → ∀ w : Finset (Fault D L T) → ℝ,
          IsLocalStochastic w (fun _ => Real.exp (-A)) →
            ∑ Φ with MachineFails M read T ℓ (F2.indicator Φ), w Φ ≤
              2 * (T + 1) * (L : ℝ) ^ D * Real.exp (-(c * A * L)) := by
  have hK : 1 ≤ lossK D := Nat.one_le_iff_ne_zero.2 (by unfold lossK; positivity)
  have hK' : (0 : ℝ) < lossK D := by exact_mod_cast hK
  obtain ⟨e, he⟩ := gate_memory hD
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = (D + 1 + e) * a :=
    ⟨(D + 1 + e) * a - 1, Nat.sub_add_cancel (Nat.mul_pos (by omega) ha)⟩
  obtain ⟨C₁, hC₁⟩ := he m
  set C₀ := bitConst D * (m + 1) * 3 ^ (D * m) with hC₀
  refine ⟨1 / (20 * (17 * lossK D) ^ m), (C₀ + 1 + C₁) ^ a, by positivity, fun X => ?_⟩
  obtain ⟨L, T, hL, h1, h2, B, M, read, β, g, ℓ, h3, h4, h4', h5, h6⟩ :=
    hC₁ (lossK D + X) (Nat.le_add_right _ _) X
  set R := lossK D + X
  have h7 := pow_le_of_eq h1
  have hR : 1 ≤ R := by omega
  have hroot : ∀ n, n ≤ (C₀ + 1 + C₁) * R ^ (D + 1 + e) → n ^ a ≤ (C₀ + 1 + C₁) ^ a * L := by
    intro n hn
    calc n ^ a ≤ ((C₀ + 1 + C₁) * R ^ (D + 1 + e)) ^ a := Nat.pow_le_pow_left hn a
      _ = (C₀ + 1 + C₁) ^ a * R ^ (m + 1) := by rw [mul_pow, ← pow_mul, hm]
      _ ≤ _ := Nat.mul_le_mul_left _ h7
  refine ⟨L, T, hL, ?_, h2, B, M, read, β, g, ℓ, h3, hroot _ (h4.trans ?_),
    hroot _ (h4'.trans ?_), h5, fun A hA w hw => ?_⟩
  · calc X ≤ R := by omega
      _ ≤ R ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) R
      _ ≤ L := h7
  · calc C₀ * R ^ (D + 1) + 1 ≤ C₀ * R ^ (D + 1) + R ^ (D + 1) :=
          Nat.add_le_add_left (Nat.one_le_pow _ _ hR) _
      _ = (C₀ + 1) * R ^ (D + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hR (by omega))
  · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hR (by omega))
  · refine (h6 A hA w hw).trans (le_of_eq ?_)
    congr 2
    ring

end LocalDecoder.Memory

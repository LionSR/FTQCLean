/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.Base
import FTQCLean.FT.Generic.Scheduling.Wait
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Ket

/-!
# Gadgets with every `CNOT` routed along a path of ancillas (Section 15.2.2)

A gadget of a fault-tolerant protocol is a list of locations on the qubits of its blocks. To run it
with gates between neighbours only, every `CNOT` between two distant qubits is replaced by `CNOT`s
between consecutive qubits of a path of ancillas from the target to the control. Let the path from
`y₀` be `y₀, y₁, …, yₘ` and let `a` be the control, a neighbour of `yₘ`. The list
`fan a [y₀, …, yₘ]` applies the `CNOT`s `y₁ → y₀, …, yₘ → yₘ₋₁`, then `a → yₘ`, then the others in
the reverse order; it adds the bit of `a` to all of `y₀, …, yₘ`. The same list without `y₀` then
restores the ancillas. The data qubits stay at their places and the ancillas may be in any state.

A run of the routed list with `s` faults, seen from any basis state of the ancillas, is a
combination of runs of the given list with at most `s` faults. So the routed gadget has the
properties of the gadget.

## Main definitions

* `KitRoute.fan`, `KitRoute.fanMap`: the `CNOT`s along a path and their map of basis states.
* `KitRoute.routeLoc`, `KitRoute.route`: a location and a list with routed `CNOT`s; every location
  takes the same number `D` of locations.

## Main statements

* `KitRoute.route_run_ideal`: a routed list without faults is the list, placed on the data qubits.
* `KitRoute.route_run`: a run of the routed list with `s` faults, on a basis state of the ancillas,
  is a combination of runs of the list with at most `s` faults.
* `KitRoute.mem_route`: the `CNOT`s of a routed list act on consecutive qubits of the paths.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.2.2; Definitions 10.10, 10.11.
-/

open Finset Matrix

namespace HilbertMB

namespace KitRoute

open Wire Kit StabKit DepthOne SteaneCh

/-! ### The `CNOT`s along a path -/

section Fan

variable {W Bc : Type}

/-- **The `CNOT`s along a path**: they add the bit of `a` to every qubit of the path `l`, whose last
qubit is next to `a`. -/
def fan (a : W) : List W → List (MLoc W Bc)
  | [] => []
  | [x] => [.cnot a x]
  | y :: x :: l => .cnot x y :: (fan a (x :: l) ++ [.cnot x y])

/-- The bit of `a` is added to every qubit of `l`. -/
def fanMap [DecidableEq W] (a : W) (l : List W) (σ : W → F2) : W → F2 :=
  fun w => if w ∈ l then σ w + σ a else σ w

/-- The number of `CNOT`s along a path. -/
theorem length_fan_le (a : W) : ∀ l : List W, (fan (Bc := Bc) a l).length ≤ 2 * l.length
  | [] => Nat.zero_le _
  | [x] => by simp [fan]
  | y :: x :: l => by
    have := length_fan_le a (x :: l)
    simp only [fan, List.length_cons, List.length_append, List.length_nil] at this ⊢
    omega

/-- **The `CNOT`s act on consecutive qubits of the path**, the control nearer to `a`. -/
theorem infix_of_mem_fan {a : W} : ∀ {l : List W} {k : MLoc W Bc}, k ∈ fan a l →
    ∃ x y, k = .cnot x y ∧ [y, x] <:+: l ++ [a]
  | [], _, h => absurd h List.not_mem_nil
  | [x], k, h => ⟨a, x, List.mem_singleton.1 h, List.infix_rfl⟩
  | y :: x :: l, k, h => by
    have key : k = .cnot x y → ∃ x' y', k = .cnot x' y' ∧ [y', x'] <:+: y :: x :: l ++ [a] :=
      fun h => ⟨x, y, h, (List.prefix_append [y, x] (l ++ [a])).isInfix⟩
    rw [fan, List.mem_cons, List.mem_append, List.mem_singleton] at h
    rcases h with h | h | h
    · exact key h
    · obtain ⟨x', y', hk, h'⟩ := infix_of_mem_fan h
      exact ⟨x', y', hk, h'.trans (List.suffix_cons y _).isInfix⟩
    · exact key h

variable [Fintype W] [DecidableEq W] {C : Type} [DecidableEq C] {p : W → C} {θ : Bc → F2}

/-- **The `CNOT`s along a path without faults** add the bit of `a` to every qubit of the path. -/
theorem fan_run_ideal {a : W} : ∀ {l : List W} {i : ℕ} {r r' : ℕ → F2}
    {M : Matrix (W → F2) (W → F2) ℂ}, (a :: l).Nodup → MRun p θ i (fan a l) 0 r r' M →
      r' = r ∧ M = permM (fanMap a l)
  | [], i, r, r', M, _, h => by
    cases h
    refine ⟨rfl, (permM_id.symm.trans (congrArg permM ?_))⟩
    funext σ w
    simp [fanMap]
  | [x], i, r, r', M, hl, h => by
    obtain ⟨r₁, M₁, M₂, h1, h2, rfl⟩ := MRun.cons_ideal h
    cases h2
    obtain ⟨rfl, rfl⟩ := h1
    refine ⟨rfl, ?_⟩
    rw [Matrix.one_mul]
    refine congrArg permM ?_
    funext σ w
    by_cases hw : w = x
    · subst hw
      simp [F2.cnotMap, fanMap]
    · simp [F2.cnotMap, fanMap, hw]
  | y :: x :: l, i, r, r', M, hl, h => by
    obtain ⟨r₁, M₁, M₂, h1, h2, rfl⟩ := MRun.cons_ideal h
    obtain ⟨r₂, M₃, M₄, h3, h4, rfl⟩ := MRun.append_ideal h2
    obtain ⟨r₃, M₅, M₆, h5, h6, rfl⟩ := MRun.cons_ideal h4
    cases h6
    obtain ⟨hay, hl'⟩ := List.nodup_cons.1 hl
    obtain ⟨hy, hl''⟩ := List.nodup_cons.1 hl'
    obtain ⟨rfl, rfl⟩ := fan_run_ideal (List.nodup_cons.2
      ⟨fun h => hay (List.mem_cons_of_mem _ h), hl''⟩) h3
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h5
    refine ⟨rfl, ?_⟩
    rw [Matrix.one_mul, permM_mul, permM_mul]
    refine congrArg permM ?_
    funext σ w
    have hxy : x ≠ y := fun h => hy (h ▸ List.mem_cons_self)
    have hya : a ≠ y := fun h => hay (h ▸ List.mem_cons_self)
    by_cases hw : w = y
    · subst hw
      simp only [Function.comp_apply, F2.cnotMap, fanMap, Function.update_self, hy, ↓reduceIte,
        List.mem_cons_self, Function.update_of_ne hxy, Function.update_of_ne hya]
      rw [add_assoc, ← add_assoc (σ x), CharTwo.add_self_eq_zero, zero_add]
    · simp only [Function.comp_apply, F2.cnotMap, fanMap, Function.update_of_ne hw,
        Function.update_of_ne hya, List.mem_cons (a := w) (b := y), hw, false_or]

end Fan

/-! ### Operators and basis states of the ancillas -/

section Lift

variable {V W J : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (ι : V ↪ W)

/-- **An operator on the data qubits** acts on their state and not on the ancillas. -/
theorem lift_mul_ket (N : Matrix (V → F2) (V → F2) ℂ) (z : W → F2) (T : Matrix (V → F2) J ℂ) :
    lift ι N * ket ι z T = ket ι z (N * T) := by
  classical
  ext σ j
  have hoff : ∀ (t : V → F2) (w : W), w ∉ Set.range ι → Function.extend ι t σ w = σ w :=
    fun t w hw => Function.extend_apply' _ _ _ hw
  have hon : ∀ t : V → F2, (fun v => Function.extend ι t σ (ι v)) = t := fun t =>
    funext fun v => ι.injective.extend_apply t σ v
  rw [Matrix.mul_apply, ket_apply]
  have h1 : ∀ t : V → F2, ket ι z T (Function.extend ι t σ) j =
      if ∀ w, w ∉ Set.range ι → σ w = z w then T t j else 0 := fun t => by
    rw [ket_apply, hon]
    refine if_congr (forall₂_congr fun w hw => ?_) rfl rfl
    rw [hoff t w hw]
  have h2 : ∑ t, N (σ ∘ ι) t * (if ∀ w, w ∉ Set.range ι → σ w = z w then T t j else 0) =
      ∑ τ, lift ι N σ τ * ket ι z T τ j := by
    refine sum_of_injOn (fun t => Function.extend ι t σ) (fun t _ t' _ h => ?_) (fun _ _ =>
      mem_coe.2 (mem_univ _)) (fun τ _ hτ => ?_) fun t _ => ?_
    · rw [← hon t, ← hon t']
      exact funext fun v => congrFun h (ι v)
    · rw [lift_apply, ite_eq_right, zero_mul]
      intro h
      refine hτ ⟨τ ∘ ι, mem_coe.2 (mem_univ _), funext fun w => ?_⟩
      by_cases hw : w ∈ Set.range ι
      · obtain ⟨v, rfl⟩ := hw
        exact ι.injective.extend_apply _ _ v
      · exact (hoff _ w hw).trans (h w fun v hv => hw ⟨v, hv⟩)
    · rw [h1, lift_apply, ite_eq_left fun w hw => (hoff t w fun ⟨v, hv⟩ => hw v hv).symm]
      exact congrArg (N (σ ∘ ι) · * _) (hon t).symm
  rw [← h2, Matrix.mul_apply]
  split_ifs
  · rfl
  · simp

/-- **A `CNOT` on data qubits.** -/
theorem permM_cnotMap_eq_lift (a b : V) :
    permM (F2.cnotMap (ι a) (ι b)) = lift ι (permM (F2.cnotMap a b)) := by
  ext σ τ
  rw [permM_apply, lift_apply, permM_apply]
  by_cases h : ∀ w, (∀ v, ι v ≠ w) → σ w = τ w
  · rw [ite_eq_left h]
    refine if_congr ⟨fun h' => ?_, fun h' => ?_⟩ rfl rfl
    · funext v
      rw [Function.comp_apply, h']
      by_cases hv : v = b
      · subst hv
        simp [F2.cnotMap]
      · rw [F2.cnotMap, F2.cnotMap, Function.update_of_ne hv, Function.update_of_ne
          fun h => hv (ι.injective h)]
        rfl
    · funext w
      by_cases hw : ∃ v, ι v = w
      · obtain ⟨v, rfl⟩ := hw
        refine (congrFun h' v).trans ?_
        by_cases hv : v = b
        · subst hv
          simp [F2.cnotMap]
        · rw [F2.cnotMap, F2.cnotMap, Function.update_of_ne hv, Function.update_of_ne
            fun h => hv (ι.injective h)]
          rfl
      · push Not at hw
        rw [F2.cnotMap, Function.update_of_ne (hw b).symm]
        exact h w hw
  · rw [ite_eq_right h, ite_eq_right]
    rintro rfl
    refine h fun w hw => ?_
    rw [F2.cnotMap, Function.update_of_ne (hw b).symm]

/-- **An operator on one data qubit.** -/
theorem on1_eq_lift (a : V) (e : Matrix F2 F2 ℂ) :
    on1 (ι a) e = lift ι (on1 a e) := by
  ext σ τ
  rw [lift_apply, on1, on1, of_apply, of_apply]
  by_cases h : ∀ w, (∀ v, ι v ≠ w) → σ w = τ w
  · rw [ite_eq_left h]
    refine if_congr ⟨fun h' v hv => h' (ι v) fun e => hv (ι.injective e), fun h' w hw => ?_⟩ rfl rfl
    by_cases hr : ∃ v, ι v = w
    · obtain ⟨v, rfl⟩ := hr
      exact h' v fun e => hw (congrArg ι e)
    · exact h w (not_exists.1 hr)
  · rw [ite_eq_right h, ite_eq_right fun h' => h fun w hw => h' w (hw a).symm]

/-- **A fault** on the qubits `S` acts on the data qubits in `S` and changes the basis states of the
ancillas. -/
theorem mul_ket_mem_span_supported {B : Matrix (W → F2) (W → F2) ℂ} {S : Finset W}
    (hB : Matrix.IsSupportedOn (X := fun _ : W => F2) B S) (z : W → F2)
    (T : Matrix (V → F2) J ℂ) :
    B * ket ι z T ∈ Submodule.span ℂ {T' | ∃ (N : Matrix (V → F2) (V → F2) ℂ) (z' : W → F2),
      Matrix.IsSupportedOn (X := fun _ : V => F2) N (univ.filter fun v => ι v ∈ S) ∧
        T' = ket ι z' (N * T)} := by
  refine Submodule.span_mono ?_ (mul_ket_mem_span hB z T)
  rintro _ ⟨z', E, -, hE, rfl⟩
  refine ⟨_, z', ?_, rfl⟩
  have h1 : E.support ⊆ univ.filter fun v => ι v ∈ S := fun v hv => by
    refine mem_filter.2 ⟨mem_univ v, ?_⟩
    by_contra h
    obtain ⟨h2, h3⟩ := hE v h
    exact (GenPauli.mem_support.1 hv).elim (fun h => h h2) fun h => h h3
  exact (Pauli.isSupportedOn_toMatrix E).mono h1

end Lift

/-! ### Lists of locations with routed `CNOT`s -/

section Route

variable {V W Bc : Type}

/-- **A location on other wires**, which reads the outcome `i` at the number `ν i`. -/
def place (ι : V → W) (ν : ℕ → ℕ) : MLoc V Bc → MLoc W Bc
  | .idle a => .idle (ι a)
  | .cnot a b => .cnot (ι a) (ι b)
  | .had a => .had (ι a)
  | .prep0 a => .prep0 (ι a)
  | .prepT a => .prepT (ι a)
  | .phase a j => .phase (ι a) j
  | .cphase c a j => .cphase c (ι a) j
  | .meas a => .meas (ι a)
  | .pauli a f g => .pauli (ι a) (fun r θ => f (fun i => r (ν i)) θ) fun r θ =>
      g (fun i => r (ν i)) θ

/-- The first wire of a location. -/
def anchor : MLoc V Bc → V
  | .idle a | .cnot a _ | .had a | .prep0 a | .prepT a | .phase a _ | .cphase _ a _ | .meas a
  | .pauli a _ _ => a

variable (ι : V ↪ W) (path : V → V → List W) (D : ℕ)

/-- **A location with its `CNOT` routed**: the `CNOT` from `a` to `b` runs along the path of
ancillas `path a b`, from `b` to `a`, in both directions. -/
def core : MLoc V Bc → List (MLoc W Bc)
  | .cnot a b => fan (ι a) (ι b :: path a b) ++ fan (ι a) (path a b)
  | k => [place ι (D * ·) k]

/-- **A location with its `CNOT` routed, followed by wait locations**, `D` locations in all. -/
def routeLoc (k : MLoc V Bc) : List (MLoc W Bc) :=
  core ι path D k ++ List.replicate (D - (core ι path D k).length) (.idle (ι (anchor k)))

/-- **A list of locations with every `CNOT` routed**: the location `j` of the list becomes the
locations `D j, …, D j + D - 1`. -/
def route (P : List (MLoc V Bc)) : List (MLoc W Bc) := P.flatMap (routeLoc ι path D)

variable {ι path D}

/-- The paths leave room for the locations. -/
theorem length_core_le (hD : ∀ a b, 4 * (path a b).length + 2 ≤ D) (k : MLoc V Bc) :
    1 ≤ D → (core ι path D k).length ≤ D := fun h1 => by
  cases k with
  | cnot a b =>
    have h2 := length_fan_le (Bc := Bc) (ι a) (ι b :: path a b)
    have h3 := length_fan_le (Bc := Bc) (ι a) (path a b)
    have h4 := hD a b
    rw [List.length_cons] at h2
    rw [core, List.length_append]
    omega
  | _ => exact h1

/-- A location takes `D` locations. -/
theorem length_routeLoc (hD : ∀ a b, 4 * (path a b).length + 2 ≤ D) (h1 : 1 ≤ D)
    (k : MLoc V Bc) : (routeLoc ι path D k).length = D := by
  rw [routeLoc, List.length_append, List.length_replicate]
  have := length_core_le (ι := ι) hD k h1
  omega

/-- The number of locations of a routed list. -/
theorem length_route (hD : ∀ a b, 4 * (path a b).length + 2 ≤ D) (h1 : 1 ≤ D)
    (P : List (MLoc V Bc)) : (route ι path D P).length = D * P.length := by
  induction P with
  | nil => rfl
  | cons k P ih =>
    rw [route, List.flatMap_cons, List.length_append, length_routeLoc hD h1, ← route, ih,
      List.length_cons]
    ring

/-- The locations of a routed `CNOT` are on consecutive qubits of the path from its target to its
control. -/
theorem mem_core_cnot {a b : V} {k : MLoc W Bc} (h : k ∈ core ι path D (.cnot a b)) :
    ∃ x y, k = .cnot x y ∧ [y, x] <:+: ι b :: path a b ++ [ι a] := by
  rcases List.mem_append.1 h with h | h
  · exact infix_of_mem_fan h
  · obtain ⟨x, y, hk, h'⟩ := infix_of_mem_fan h
    exact ⟨x, y, hk, h'.trans (List.suffix_cons _ _).isInfix⟩

/-- **The locations of a routed list**: wait locations, locations of the list on one data qubit, and
`CNOT`s on consecutive qubits of the path of a `CNOT` of the list. -/
theorem mem_route {P : List (MLoc V Bc)} {k : MLoc W Bc} (h : k ∈ route ι path D P) :
    (∃ x, k = .idle x) ∨ (∃ k₀ ∈ P, (∀ a b, k₀ ≠ .cnot a b) ∧ k = place ι (D * ·) k₀) ∨
      ∃ a b x y, .cnot a b ∈ P ∧ k = .cnot x y ∧ [y, x] <:+: ι b :: path a b ++ [ι a] := by
  obtain ⟨k₀, h₀, h⟩ := List.mem_flatMap.1 h
  rcases List.mem_append.1 h with h | h
  · cases k₀ with
    | cnot a b =>
      obtain ⟨x, y, hk, h'⟩ := mem_core_cnot h
      exact .inr (.inr ⟨a, b, x, y, h₀, hk, h'⟩)
    | _ => exact .inr (.inl ⟨_, h₀, fun _ _ => nofun, List.mem_singleton.1 h⟩)
  · exact .inl ⟨_, List.eq_of_mem_replicate h⟩

/-- The preparations of magic states of a routed list. -/
theorem place_eq_prepT {ν : ℕ → ℕ} {k : MLoc V Bc} {x : W} (h : place ι ν k = .prepT x) :
    ∃ a, k = .prepT a := by
  cases k with
  | prepT a => exact ⟨a, rfl⟩
  | _ => cases h

section Run

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {θ : Bc → F2}

/-- A run without measurement keeps the outcomes. -/
theorem run_outcome {P : List (MLoc W Bc)} {l s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (W → F2) (W → F2) ℂ} (h : MRun id θ l P s r r' M)
    (hP : ∀ k ∈ P, k.isMeas = false) : r' = r := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [ih fun k hk => hP k (List.mem_cons_of_mem _ hk)]
    exact (KitWait.step_outcome h).resolve_right fun h' =>
      absurd h'.1 (by rw [hP _ List.mem_cons_self]; decide)

/-- Wait locations without faults. -/
theorem idle_run_ideal {x : W} : ∀ {n l : ℕ} {r r' : ℕ → F2} {M : Matrix (W → F2) (W → F2) ℂ},
    MRun id θ l (List.replicate n (.idle x : MLoc W Bc)) 0 r r' M → r' = r ∧ M = 1
  | 0, l, r, r', M, h => by
    cases h
    exact ⟨rfl, rfl⟩
  | n + 1, l, r, r', M, h => by
    rw [List.replicate_succ] at h
    obtain ⟨r₁, M₁, M₂, h1, h2, rfl⟩ := MRun.cons_ideal h
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := idle_run_ideal h2
    exact ⟨rfl, Matrix.one_mul _⟩

/-- A location on other wires without fault. -/
theorem place_ideal (hD : 1 ≤ D) {j : ℕ} {k : MLoc V Bc} (hk : ∀ a b, k ≠ .cnot a b)
    {r r' : ℕ → F2} {M : Matrix (W → F2) (W → F2) ℂ}
    (h : (place ι (D * ·) k).Ideal θ (D * j) r r' M) :
    ∃ N, k.Ideal θ j (fun i => r (D * i)) (fun i => r' (D * i)) N ∧ M = lift ι N := by
  cases k with
  | cnot a b => exact absurd rfl (hk a b)
  | idle a =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨1, ⟨rfl, rfl⟩, (lift_one ι).symm⟩
  | meas a =>
    obtain ⟨b, rfl, rfl⟩ := h
    exact ⟨_, ⟨b, Function.update_comp_eq_of_injective r
      (mul_right_injective₀ (Nat.one_le_iff_ne_zero.1 hD)) j b, rfl⟩, on1_eq_lift ι a _⟩
  | prep0 a =>
    obtain ⟨rfl, x, rfl⟩ := h
    exact ⟨_, ⟨rfl, x, rfl⟩, on1_eq_lift ι a _⟩
  | prepT a =>
    obtain ⟨rfl, x, rfl⟩ := h
    exact ⟨_, ⟨rfl, x, rfl⟩, on1_eq_lift ι a _⟩
  | cphase c a j =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, ⟨rfl, rfl⟩, on1_eq_lift ι a _⟩
  | _ a =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, ⟨rfl, rfl⟩, on1_eq_lift ι a _⟩

variable (hpath : ∀ a b, (path a b).Nodup ∧ ∀ x ∈ path a b, x ∉ Set.range ι)

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
include hpath in
/-- The qubits of the path of a `CNOT` are distinct. -/
theorem nodup_path {a b : V} (hab : a ≠ b) : (ι a :: ι b :: path a b).Nodup := by
  obtain ⟨h1, h2⟩ := hpath a b
  refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2 ⟨fun h => h2 _ h ⟨b, rfl⟩, h1⟩⟩
  rcases List.mem_cons.1 h with h | h
  · exact hab (ι.injective h)
  · exact h2 _ h ⟨a, rfl⟩

include hpath in
/-- **A routed location without faults** is the location on the data qubits. -/
theorem routeLoc_run_ideal (hD : 1 ≤ D) {j : ℕ} {k : MLoc V Bc} (hk : k.Ok) {r r' : ℕ → F2}
    {M : Matrix (W → F2) (W → F2) ℂ} (h : MRun id θ (D * j) (routeLoc ι path D k) 0 r r' M) :
    ∃ N, k.Ideal θ j (fun i => r (D * i)) (fun i => r' (D * i)) N ∧ M = lift ι N := by
  obtain ⟨r₁, M₁, M₂, h1, h2, rfl⟩ := MRun.append_ideal h
  obtain ⟨rfl, rfl⟩ := idle_run_ideal h2
  rw [Matrix.one_mul]
  by_cases hc : ∀ a b, k ≠ .cnot a b
  · have e : core ι path D k = [place ι (D * ·) k] := by
      cases k with
      | cnot a b => exact absurd rfl (hc a b)
      | _ => rfl
    rw [e] at h1
    obtain ⟨r₂, N₁, N₂, h3, h4, rfl⟩ := MRun.cons_ideal h1
    cases h4
    rw [Matrix.one_mul]
    exact place_ideal hD hc h3
  · push Not at hc
    obtain ⟨a, b, rfl⟩ := hc
    obtain ⟨r₂, N₁, N₂, h3, h4, rfl⟩ := MRun.append_ideal h1
    have hn := nodup_path hpath hk
    obtain ⟨h5, h6⟩ := List.nodup_cons.1 hn
    obtain ⟨rfl, rfl⟩ := fan_run_ideal hn h3
    obtain ⟨rfl, rfl⟩ := fan_run_ideal (List.nodup_cons.2
      ⟨fun h => h5 (List.mem_cons_of_mem _ h), (List.nodup_cons.1 h6).2⟩) h4
    refine ⟨_, ⟨rfl, rfl⟩, ?_⟩
    rw [← permM_cnotMap_eq_lift, permM_mul]
    refine congrArg permM ?_
    funext σ w
    have ha : ι a ∉ path a b := fun h => h5 (List.mem_cons_of_mem _ h)
    have hb : ι b ∉ path a b := (List.nodup_cons.1 h6).1
    simp only [Function.comp_apply, fanMap, h5, ↓reduceIte]
    by_cases hw : w ∈ path a b
    · have hwb : w ≠ ι b := fun h => hb (h ▸ hw)
      simp only [hw, List.mem_cons_of_mem _ hw, ↓reduceIte, F2.cnotMap, Function.update_of_ne hwb]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · by_cases hwb : w = ι b
      · subst hwb
        simp [F2.cnotMap, hw]
      · simp [F2.cnotMap, hw, hwb]

include hpath in
/-- **A routed location with faults**, on a basis state of the ancillas, is a combination of the
location with at most one fault on the data qubits. -/
theorem routeLoc_run (hD : 1 ≤ D) {J : Type} {j s : ℕ} {k : MLoc V Bc} (hk : k.Ok) {r r' : ℕ → F2}
    {M : Matrix (W → F2) (W → F2) ℂ} (h : MRun id θ (D * j) (routeLoc ι path D k) s r r' M)
    (z : W → F2) (T : Matrix (V → F2) J ℂ) :
    M * ket ι z T ∈ Submodule.span ℂ {T' | ∃ s' ≤ s, ∃ (N : Matrix (V → F2) (V → F2) ℂ)
      (z' : W → F2), MStep id θ j k s' (fun i => r (D * i)) (fun i => r' (D * i)) N ∧
        T' = ket ι z' (N * T)} := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · obtain ⟨N, h1, rfl⟩ := routeLoc_run_ideal hpath hD hk h
    rw [lift_mul_ket]
    exact Submodule.subset_span ⟨0, le_rfl, N, z, .ok h1, rfl⟩
  -- the outcomes
  have hr : (fun i => r' (D * i)) = (fun i => r (D * i)) ∨ k.isMeas = true ∧
      ∃ b, (fun i => r' (D * i)) = Function.update (fun i => r (D * i)) j b := by
    by_cases hm : ∃ a, k = .meas a
    · obtain ⟨a, rfl⟩ := hm
      obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, -, -⟩ := MRun.cons_inv h
      have h3 := run_outcome h2 fun k hk => by rw [List.eq_of_mem_replicate hk]; rfl
      rcases KitWait.step_outcome h1 with h4 | ⟨-, b, h4⟩
      · exact .inl (by rw [h3, h4])
      · refine .inr ⟨rfl, b, ?_⟩
        rw [h3, h4]
        exact Function.update_comp_eq_of_injective r
          (mul_right_injective₀ (Nat.one_le_iff_ne_zero.1 hD)) j b
    · refine .inl ?_
      rw [run_outcome h fun k' hk' => ?_]
      rcases List.mem_append.1 hk' with h' | h'
      · cases k with
        | meas a => exact absurd ⟨a, rfl⟩ hm
        | cnot a b =>
          obtain ⟨x, y, rfl, -⟩ := mem_core_cnot h'
          rfl
        | _ =>
          rw [List.mem_singleton.1 h']
          rfl
      · rw [List.eq_of_mem_replicate h']
        rfl
  -- the wires
  have hS : ∀ k' ∈ routeLoc ι path D k, spread id k'.wires ⊆
      univ.filter fun w => ∀ v, ι v = w → v ∈ k.wires := by
    intro k' hk' w hw
    rw [spread_id] at hw
    refine mem_filter.2 ⟨mem_univ w, ?_⟩
    rcases List.mem_append.1 hk' with h' | h'
    · cases k with
      | cnot a b =>
        obtain ⟨x, y, rfl, h''⟩ := mem_core_cnot h'
        rintro v rfl
        have h1 : ι v ∈ [y, x] := by
          rcases mem_insert.1 hw with h | h
          · rw [h]
            exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [mem_singleton.1 h]
            exact List.mem_cons_self
        have h2 := h''.subset h1
        rw [List.mem_append, List.mem_cons, List.mem_singleton] at h2
        rcases h2 with (h2 | h2) | h2
        · rw [ι.injective h2]
          exact mem_insert_of_mem (mem_singleton_self _)
        · exact absurd ⟨v, rfl⟩ ((hpath a b).2 _ h2)
        · rw [ι.injective h2]
          exact mem_insert_self _ _
      | _ =>
        rw [List.mem_singleton.1 h'] at hw
        rintro v rfl
        rw [ι.injective (mem_singleton.1 hw)]
        exact mem_singleton_self _
    · rw [List.eq_of_mem_replicate h'] at hw
      rintro v rfl
      rw [ι.injective (mem_singleton.1 hw)]
      cases k with
      | cnot a b => exact mem_insert_self _ _
      | _ => exact mem_singleton_self _
  refine Submodule.span_mono ?_ (mul_ket_mem_span_supported ι (run_supported h hS) z T)
  rintro _ ⟨N, z', hN, rfl⟩
  refine ⟨1, hs, N, z', .fault (hN.mono fun v hv => ?_) hr, rfl⟩
  rw [spread_id]
  exact (mem_filter.1 (mem_filter.1 hv).2).2 v rfl

/-- An operator maps the combinations of some vectors to combinations of their images. -/
theorem mul_mem_of_mem_span {X Y J : Type} [Fintype X] {S : Set (Matrix X J ℂ)}
    {U : Submodule ℂ (Matrix Y J ℂ)} {M : Matrix Y X ℂ} (h : ∀ T ∈ S, M * T ∈ U)
    {T : Matrix X J ℂ} (hT : T ∈ Submodule.span ℂ S) : M * T ∈ U := by
  induction hT using Submodule.span_induction with
  | mem T hT => exact h T hT
  | zero =>
    rw [Matrix.mul_zero]
    exact zero_mem _
  | add T T' _ _ h h' =>
    rw [Matrix.mul_add]
    exact add_mem h h'
  | smul c T _ h =>
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ _ h

variable (hD : ∀ a b, 4 * (path a b).length + 2 ≤ D) (hD1 : 1 ≤ D)

include hpath hD hD1 in
/-- **A routed list without faults** is the list on the data qubits. -/
theorem route_run_ideal {P : List (MLoc V Bc)} (hP : ∀ k ∈ P, k.Ok) {j : ℕ} {r r' : ℕ → F2}
    {M : Matrix (W → F2) (W → F2) ℂ} (h : MRun id θ (D * j) (route ι path D P) 0 r r' M) :
    ∃ N, MRun id θ j P 0 (fun i => r (D * i)) (fun i => r' (D * i)) N ∧ M = lift ι N := by
  induction P generalizing j r M with
  | nil =>
    cases h
    exact ⟨1, .nil _ _, (lift_one ι).symm⟩
  | cons k P ih =>
    rw [route, List.flatMap_cons] at h
    obtain ⟨r₁, M₁, M₂, h1, h2, rfl⟩ := MRun.append_ideal h
    rw [length_routeLoc hD hD1, ← Nat.mul_succ] at h2
    obtain ⟨N₁, h3, rfl⟩ := routeLoc_run_ideal hpath hD1 (hP k List.mem_cons_self) h1
    obtain ⟨N₂, h4, rfl⟩ := ih (fun k hk => hP k (List.mem_cons_of_mem _ hk)) h2
    exact ⟨N₂ * N₁, .cons (.ok h3) h4, (lift_mul ι N₂ N₁).symm⟩

include hpath hD hD1 in
/-- **A run of a routed list with `s` faults**, on any basis state of the ancillas, is a combination
of runs of the list with at most `s` faults (Gottesman, Section 15.2.2). -/
theorem route_run {J : Type} {P : List (MLoc V Bc)} (hP : ∀ k ∈ P, k.Ok) {j s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (W → F2) (W → F2) ℂ} (h : MRun id θ (D * j) (route ι path D P) s r r' M)
    (z : W → F2) (T : Matrix (V → F2) J ℂ) :
    M * ket ι z T ∈ Submodule.span ℂ {T' | ∃ s' ≤ s, ∃ (N : Matrix (V → F2) (V → F2) ℂ)
      (z' : W → F2), MRun id θ j P s' (fun i => r (D * i)) (fun i => r' (D * i)) N ∧
        T' = ket ι z' (N * T)} := by
  induction P generalizing j s r M z T with
  | nil =>
    cases h
    exact Submodule.subset_span ⟨0, le_rfl, 1, z, .nil _ _, by rw [Matrix.one_mul, Matrix.one_mul]⟩
  | cons k P ih =>
    rw [route, List.flatMap_cons] at h
    obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, rfl, rfl⟩ := MRun.append_inv h
    rw [length_routeLoc hD hD1, ← Nat.mul_succ] at h2
    rw [Matrix.mul_assoc]
    refine mul_mem_of_mem_span ?_ (routeLoc_run hpath hD1 (hP k List.mem_cons_self) h1 z T)
    rintro _ ⟨s₁', hs₁, N₁, z₁, h3, rfl⟩
    refine Submodule.span_mono ?_
      (ih (fun k hk => hP k (List.mem_cons_of_mem _ hk)) h2 z₁ (N₁ * T))
    rintro _ ⟨s₂', hs₂, N₂, z₂, h4, rfl⟩
    exact ⟨s₁' + s₂', Nat.add_le_add hs₁ hs₂, N₂ * N₁, z₂, .cons h3 h4, by
      rw [Matrix.mul_assoc]⟩

end Run

end Route

end KitRoute

end HilbertMB

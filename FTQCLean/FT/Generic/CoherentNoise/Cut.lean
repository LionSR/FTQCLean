/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.OneLevel

/-!
# Fault runs with an operator inserted between two locations

Gottesman, Section 15.8.3. In the proof of Theorem 15.5 for a simulation that starts in the state
`|0…0⟩` of the physical systems, a unitary operator `U` is inserted between two consecutive
locations of a circuit. The fault runs of the circuit with `U` are the products `N₂ U X N₁`: `N₁` a
fault run of the locations before the cut, `N₂` one of the locations after the cut, and `X` a
product of operators on the systems whose first location after the cut is faulty.

A product operator on systems whose next location is faulty is a part of that location
(`Kit.LocData.mul_piKron_mem_ops`).

## Main definitions

* `Kit.LocData.nxt`: the first location of a list that acts on a system.
* `Kit.LocData.Hits`: this location exists and is faulty.
* `Kit.LocData.jn`: the products of operators on the systems whose next location is faulty.
* `Kit.LocData.cutOps`: **the fault runs through two lists with an operator between them.**
* `Kit.ACircuit.cutSpan`: the amplitude vectors of the fault runs of a circuit with an operator
  between two locations, from an arbitrary initial state.

## Main statements

* `Kit.LocData.mul_piKron_mem_ops`: the faulty location absorbs the operators before it.
* `Kit.LocData.cutOps_comap`: the runs do not depend on the names of the locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Theorem 15.5, Lemma 15.7, eqs. (15.55)-(15.60).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

namespace LocData

variable {A : Alphabet Lb} {V Mm I : Type} [DecidableEq V] (D : LocData A V Mm I)

/-- **The first location of a list that acts on the system `b`.** -/
def nxt (l : List I) (b : V) : Option I :=
  l.find? fun i => decide (b ∈ univ.map (D.pos i))

/-- **The first location of a list that acts on `b` is faulty.** -/
def Hits (F : I → Prop) (l : List I) (b : V) : Prop :=
  ∃ i, D.nxt l b = some i ∧ F i

theorem nxt_cons_of_mem {i : I} {b : V} (h : b ∈ univ.map (D.pos i)) (l : List I) :
    D.nxt (i :: l) b = some i :=
  List.find?_cons_of_pos (decide_eq_true h)

theorem nxt_cons_of_notMem {i : I} {b : V} (h : b ∉ univ.map (D.pos i)) (l : List I) :
    D.nxt (i :: l) b = D.nxt l b :=
  List.find?_cons_of_neg (by simpa using h)

theorem Hits.mono {D : LocData A V Mm I} {F G : I → Prop} (h : ∀ i, F i → G i) {l : List I}
    {b : V} : D.Hits F l b → D.Hits G l b :=
  fun ⟨i, h1, h2⟩ => ⟨i, h1, h i h2⟩

theorem nxt_comap {I' : Type} (e : I' → I) (l : List I') (b : V) :
    D.nxt (l.map e) b = ((D.comap e).nxt l b).map e :=
  List.find?_map

theorem hits_comap {I' : Type} (e : I' → I) {F : I → Prop} {F' : I' → Prop}
    (hF : ∀ i, F' i ↔ F (e i)) (l : List I') (b : V) :
    (D.comap e).Hits F' l b ↔ D.Hits F (l.map e) b := by
  unfold Hits
  rw [nxt_comap]
  constructor
  · rintro ⟨i, h1, h2⟩
    exact ⟨e i, by rw [h1]; rfl, (hF i).1 h2⟩
  · rintro ⟨i, h1, h2⟩
    obtain ⟨i', h3, rfl⟩ := Option.map_eq_some_iff.1 h1
    exact ⟨i', h3, (hF i').2 h2⟩

variable [Fintype V]

/-- **The products of operators on the systems whose next location is faulty.** -/
def jn (F : I → Prop) (l : List I) : Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ) :=
  Submodule.span ℂ {N | ∃ f : V → Matrix Lb Lb ℂ, (∀ b, f b ≠ 1 → D.Hits F l b) ∧ N = piKron f}

theorem jn_mono {F G : I → Prop} (h : ∀ i, F i → G i) (l : List I) : D.jn F l ≤ D.jn G l :=
  Submodule.span_mono fun _ ⟨f, hf, hN⟩ => ⟨f, fun b hb => (hf b hb).mono h, hN⟩

theorem one_mem_jn (F : I → Prop) (l : List I) : (1 : Matrix (V → Lb) (V → Lb) ℂ) ∈ D.jn F l :=
  Submodule.subset_span ⟨fun _ => 1, fun _ h => absurd rfl h, piKron_one.symm⟩

/-- **A faulty location absorbs the operators before it**: a fault run through a list, after a
product of operators on the systems whose first location in the list is faulty, is a fault run
through the list. -/
theorem mul_piKron_mem_ops (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) (l : List I) (m : Mm)
    {N : Matrix (V → Lb) (V → Lb) ℂ} (hN : N ∈ D.ops F v l m) {f : V → Matrix Lb Lb ℂ}
    (hf : ∀ b, f b ≠ 1 → D.Hits F l b) : N * piKron f ∈ D.ops F v l m := by
  induction l generalizing m N f with
  | nil =>
    have h : f = fun _ => 1 := funext fun b => by
      by_contra hb
      obtain ⟨i, hi, -⟩ := hf b hb
      exact absurd hi (by simp [nxt])
    rw [h, piKron_one, Matrix.mul_one]
    exact hN
  | cons i l ih =>
    rw [ops_cons] at hN ⊢
    induction hN using Submodule.mul_induction_on' with
    | add N _ N' _ h h' =>
      rw [Matrix.add_mul]
      exact Submodule.add_mem _ h h'
    | mem_mul_mem N₂ hN₂ N₁ hN₁ =>
      obtain ⟨N₀, hN₀, rfl⟩ := hN₁
      change N₂ * lift (D.pos i) N₀ * piKron f ∈ _
      rw [Matrix.mul_assoc, lift_mul_piKron, ← Matrix.mul_assoc]
      refine Submodule.mul_mem_mul (ih _ hN₂ fun b hb => ?_) ⟨_, ?_, rfl⟩
      · have hbi : b ∉ univ.map (D.pos i) := fun h => hb (ite_eq_left h)
        rw [ite_eq_right hbi] at hb
        obtain ⟨i', h1, h2⟩ := hf b hb
        exact ⟨i', (D.nxt_cons_of_notMem hbi l).symm.trans h1, h2⟩
      · by_cases hi : F i
        · rw [locSp_of_fault hi]
          trivial
        · have h : (fun a => f (D.pos i a)) = fun _ => 1 := funext fun a => by
            by_contra hb
            obtain ⟨i', h1, h2⟩ := hf _ hb
            rw [D.nxt_cons_of_mem (mem_map_of_mem _ (mem_univ a))] at h1
            exact hi (Option.some_injective _ h1 ▸ h2)
          rw [h, piKron_one, Matrix.mul_one]
          exact hN₀

theorem ops_mul_jn_le (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) (l : List I) (m : Mm) :
    D.ops F v l m * D.jn F l ≤ D.ops F v l m := by
  refine Submodule.mul_le.2 fun N hN X hX => ?_
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨f, hf, rfl⟩ := hX
    exact D.mul_piKron_mem_ops F v l m hN hf
  | zero =>
    rw [Matrix.mul_zero]
    exact Submodule.zero_mem _
  | add X Y _ _ hX hY =>
    rw [Matrix.mul_add]
    exact Submodule.add_mem _ hX hY
  | smul a X _ hX =>
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ a hX

/-- **The fault runs through the lists `l₁` and `l₂` with the operator `U` between them**, and
before `U` a product of operators on the systems whose first location in `l₂` is faulty. -/
noncomputable def cutOps (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) (U : Matrix (V → Lb) (V → Lb) ℂ)
    (l₁ l₂ : List I) (m : Mm) : Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ) :=
  D.ops F v l₂ (D.memL v l₁ m) * (Submodule.span ℂ {U} * D.jn F l₂) * D.ops F v l₁ m

theorem cutOps_mono {F G : I → Prop} (h : ∀ i, F i → G i) (v : ∀ i, A.Ov (D.sh i))
    (U : Matrix (V → Lb) (V → Lb) ℂ) (l₁ l₂ : List I) (m : Mm) :
    D.cutOps F v U l₁ l₂ m ≤ D.cutOps G v U l₁ l₂ m :=
  mul_le_mul' (mul_le_mul' (D.ops_mono h _ _ _)
    (mul_le_mul' le_rfl (D.jn_mono h _))) (D.ops_mono h _ _ _)

theorem jn_comap {I' : Type} (e : I' → I) {F : I → Prop} {F' : I' → Prop}
    (hF : ∀ i, F' i ↔ F (e i)) (l : List I') :
    ((D.comap e).jn F' l : Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ)) = D.jn F (l.map e) := by
  unfold jn
  simp only [D.hits_comap e hF]

/-- **The runs do not depend on the names of the locations.** -/
theorem cutOps_comap {I' : Type} (e : I' → I) {F : I → Prop} {F' : I' → Prop}
    (hF : ∀ i, F' i ↔ F (e i)) (v : ∀ i, A.Ov (D.sh i)) (U : Matrix (V → Lb) (V → Lb) ℂ)
    (l₁ l₂ : List I') (m : Mm) :
    (D.comap e).cutOps F' (fun i => v (e i)) U l₁ l₂ m =
      D.cutOps F v U (l₁.map e) (l₂.map e) m := by
  unfold cutOps
  rw [D.ops_comap e hF, D.ops_comap e hF, D.memL_comap, D.jn_comap e hF]

end LocData

/-! ### The fault runs of a circuit with an operator between two locations -/

/-- The first `k` locations. -/
theorem mem_take_finRange {n k : ℕ} {i : Fin n} : i ∈ (List.finRange n).take k ↔ i.val < k := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [List.getElem_finRange, Fin.val_cast]
    omega
  · exact fun h => ⟨i, by simp; omega, by simp⟩

/-- The locations from the position `k` on. -/
theorem mem_drop_finRange {n k : ℕ} {i : Fin n} : i ∈ (List.finRange n).drop k ↔ k ≤ i.val := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp
  · exact fun h => ⟨i.val - k, by simp; omega, by simp [Nat.add_sub_cancel' h]⟩

/-- The locations from the position `N` on before the position `k`. -/
theorem mem_drop_take_finRange {n k N : ℕ} {i : Fin n} :
    i ∈ ((List.finRange n).take k).drop N ↔ N ≤ i.val ∧ i.val < k := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.length_take] at hj
    simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨i.val - N, ?_, Fin.ext ?_⟩
    · rw [List.length_take, List.length_finRange]
      omega
    · simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
      omega

namespace ACircuit

variable {A : Alphabet Lb} {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
  (C : ACircuit A n B M Out)

/-- The first location from the time `k` on that acts on the system `b`. -/
def nxt (k : ℕ) (b : B) : Option (Fin (n + 2)) :=
  C.prog.data.nxt ((List.finRange (n + 2)).drop k) b

/-- **The locations that are the first ones on a system.** -/
def startSet : Finset (Fin (n + 2)) := univ.filter fun j => ∃ b, C.nxt 0 b = some j

/-- **The vectors reached by the fault runs on `Φ` with the visible outcomes `v` and the operator
`U` before the location `k`**, from an arbitrary initial state; the first locations on the systems
are faulty. -/
noncomputable def cutV (U : Matrix (B → Lb) (B → Lb) ℂ) (k : ℕ) (Φ : Finset (Fin (n + 2)))
    (v : ∀ j, A.Ov (C.prog.sh j)) : Submodule ℂ ((B → Lb) → ℂ) :=
  act (C.prog.data.cutOps (· ∈ Φ ∪ C.startSet) v U ((List.finRange (n + 2)).take k)
    ((List.finRange (n + 2)).drop k) C.m0) ⊤

/-- **The amplitude vectors of the fault runs on `Φ` with the operator `U` before the location
`k`**, from an arbitrary initial state. -/
noncomputable def cutSpan (U : Matrix (B → Lb) (B → Lb) ℂ) (k : ℕ) (Φ : Finset (Fin (n + 2))) :
    Submodule ℂ (C.Rec × (B → Lb) → ℂ) where
  carrier := {ξ | ∀ o, (fun q => ξ (o, q)) ∈ C.cutV U k Φ (C.visR o)}
  add_mem' h h' o := Submodule.add_mem _ (h o) (h' o)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ h o := Submodule.smul_mem _ c (h o)

theorem mem_cutSpan {U : Matrix (B → Lb) (B → Lb) ℂ} {k : ℕ} {Φ : Finset (Fin (n + 2))}
    {ξ : C.Rec × (B → Lb) → ℂ} :
    ξ ∈ C.cutSpan U k Φ ↔ ∀ o, (fun q => ξ (o, q)) ∈ C.cutV U k Φ (C.visR o) := Iff.rfl

end ACircuit

end Kit

end HilbertMB

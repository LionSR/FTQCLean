/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Architecture
import FTQCLean.FT.Generic.Locality.PlanePath
import FTQCLean.FT.Generic.Locality.Route
import FTQCLean.FT.Generic.Stabilizer.Waits
import FTQCLean.FT.Generic.Locality.Strip

/-!
# The locations of an arrangement on two lines

Gottesman, Section 15.2.2, Figure 15.3. Two parallel lines of systems with `N` positions form a
ladder, and the first line holds the systems of a circuit. A location on one system is performed
where the system is. A `CNOT` between two systems of the first line is performed by `CNOT`s between
neighbours of the ladder along the second line. They return the systems of the second line to their
state, whatever it is, so that these systems need no preparation.

If a circuit acts on registers of qubits, the lines hold registers, and a `CNOT` between qubits of
two registers is performed by `CNOT`s between qubits of neighbouring registers.

## Main definitions

* `KitRoute.fanPairs`: the pairs of qubits of the `CNOT`s along a path.
* `Kit.ladder`: the sites of the two lines on the square grid.
* `Kit.Alphabet.Routable`: every location on more than one system is a `CNOT`.

## Main statements

* `Kit.exists_isCore_cnot`: **the locations that perform a `CNOT` along a path.**
* `Kit.exists_strip`: **the arrangement of a circuit on two lines.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.2.2, Figure 15.3.
-/

open Finset Matrix

namespace HilbertMB

namespace KitRoute

open Wire MemEC

/-! ### The `CNOT`s along a path as pairs of qubits -/

section Pairs

variable {W : Type}

/-- **The `CNOT`s along a path**, each one given by its control and its target. -/
def fanPairs (a : W) : List W → List (W × W)
  | [] => []
  | [x] => [(a, x)]
  | y :: x :: l => (x, y) :: (fanPairs a (x :: l) ++ [(x, y)])

theorem map_fanPairs (a : W) : ∀ l : List W,
    (fanPairs a l).map (fun p => (.cnot p.1 p.2 : MLoc W Empty)) = fan a l
  | [] => rfl
  | [_] => rfl
  | y :: x :: l => by
    rw [fanPairs, fan, List.map_cons, List.map_append, map_fanPairs a (x :: l)]
    rfl

/-- **The `CNOT`s of a routed `CNOT`** from `a` to `b` along the path `l` from `b` to `a`. -/
def routePairs (a b : W) (l : List W) : List (W × W) := fanPairs a (b :: l) ++ fanPairs a l

theorem length_routePairs_le (a b : W) (l : List W) :
    (routePairs a b l).length ≤ 4 * l.length + 2 := by
  have h : ∀ l' : List W, (fanPairs a l').length = (fan (Bc := Empty) a l').length := fun l' => by
    rw [← map_fanPairs, List.length_map]
  have h1 := length_fan_le (Bc := Empty) a (b :: l)
  have h2 := length_fan_le (Bc := Empty) a l
  rw [List.length_cons] at h1
  rw [routePairs, List.length_append, h, h]
  omega

theorem routePairs_ne_nil (a b : W) (l : List W) : routePairs a b l ≠ [] := by
  cases l <;> simp [routePairs, fanPairs]

/-- **The `CNOT`s act on consecutive qubits of the path.** -/
theorem infix_of_mem_routePairs {a b : W} {l : List W} {p : W × W} (h : p ∈ routePairs a b l) :
    [p.2, p.1] <:+: b :: l ++ [a] := by
  have key : ∀ l' : List W, p ∈ fanPairs a l' → [p.2, p.1] <:+: l' ++ [a] := fun l' h' => by
    have h1 : (.cnot p.1 p.2 : MLoc W Empty) ∈ fan a l' :=
      map_fanPairs a l' ▸ List.mem_map.2 ⟨p, h', rfl⟩
    obtain ⟨x, y, hk, h2⟩ := infix_of_mem_fan h1
    injection hk with h3 h4
    rwa [h3, h4]
  rcases List.mem_append.1 h with h | h
  · exact key _ h
  · exact (key _ h).trans (List.suffix_cons _ _).isInfix

variable [Fintype W] [DecidableEq W]

/-- The product of the `CNOT`s of a list, the first one on the right. -/
noncomputable def cxProd : List (W × W) → Matrix (W → F2) (W → F2) ℂ
  | [] => 1
  | p :: l => cxProd l * cxQ p.1 p.2

theorem mRun_cxProd (r : ℕ → F2) : ∀ (l : List (W × W)) (i : ℕ), MRun id (nofun : Empty → F2) i
    (l.map fun p => (.cnot p.1 p.2 : MLoc W Empty)) 0 r r (cxProd l)
  | [], i => MRun.nil i r
  | _ :: l, i => MRun.cons (s₁ := 0) (s₂ := 0) (MStep.ok ⟨rfl, rfl⟩) (mRun_cxProd r l (i + 1))

/-- **The routed `CNOT` is the `CNOT`.** -/
theorem cxProd_routePairs {a b : W} {l : List W} (h : (a :: b :: l).Nodup) :
    cxProd (routePairs a b l) = cxQ a b := by
  have h1 := mRun_cxProd 0 (routePairs a b l) 0
  rw [routePairs, List.map_append, map_fanPairs, map_fanPairs] at h1
  obtain ⟨r₁, M₁, M₂, h3, h4, h2⟩ := MRun.append_ideal h1
  obtain ⟨h5, h6⟩ := List.nodup_cons.1 h
  obtain ⟨rfl, rfl⟩ := fan_run_ideal h h3
  obtain ⟨-, rfl⟩ := fan_run_ideal (List.nodup_cons.2
    ⟨fun h => h5 (List.mem_cons_of_mem _ h), (List.nodup_cons.1 h6).2⟩) h4
  rw [← routePairs] at h2
  rw [h2, SteaneCh.permM_mul]
  refine congrArg DepthOne.permM ?_
  funext σ w
  have ha : a ∉ l := fun h => h5 (List.mem_cons_of_mem _ h)
  have hb : b ∉ l := (List.nodup_cons.1 h6).1
  simp only [Function.comp_apply, fanMap, h5, ↓reduceIte]
  by_cases hw : w ∈ l
  · have hwb : w ≠ b := fun h => hb (h ▸ hw)
    simp only [hw, List.mem_cons_of_mem _ hw, ↓reduceIte, F2.cnotMap, Function.update_of_ne hwb]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · by_cases hwb : w = b
    · subst hwb
      simp [F2.cnotMap, hw]
    · simp [F2.cnotMap, hw, hwb]

end Pairs

end KitRoute

namespace Kit

open HilbertStrip Compile MemEC KitRoute Geometry

/-! ### The runs of a list of unitary locations -/

section Core

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {V V' Mm I : Type}
  [Fintype V'] [DecidableEq V']

/-- **A location on one system is performed by itself.** -/
theorem exists_isCore_self (D : LocData A V Mm I) (i : I) (ι : V ↪ V') :
    ∃ (C : LocData A V' Mm (Fin 1)) (out : (∀ r, A.Ov (C.sh r)) → A.Ov (D.sh i)),
      D.IsCore i ι C out ∧ (∀ r, C.sh r = D.sh i) ∧
        ∀ r, univ.map (C.pos r) = univ.map ((D.pos i).trans ι) := by
  refine ⟨⟨fun _ => D.sh i, fun _ => (D.pos i).trans ι, fun _ => D.sel i, fun _ => D.upd i⟩,
    fun v => v 0, ⟨fun _ _ => rfl, fun v m => ?_, fun _ _ _ h => h, fun _ =>
      .inr ⟨id, fun _ _ => rfl⟩⟩, fun _ => rfl, fun _ => rfl⟩
  change LocData.ops _ _ v [0] m ≤ _
  rw [LocData.ops_cons, LocData.ops_nil, one_mul]

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (E : (V' → Lb) ≃ (V' × Λ → F2))
  (cx : ∀ p : (V' × Λ) × (V' × Λ), p.1.1 ≠ p.2.1 → Σ σ : A.Sh, (Fin (A.ar σ) ↪ V') × A.P σ)

/-- **The locations that perform a `CNOT` along a path** (Gottesman, Section 15.2.2): the registers
`V'` consist of the qubits `Λ`, the location `i` is the `CNOT` from the qubit `a` to the qubit `b`,
in different registers, and `path` leads from the register of `b` to that of `a`. -/
theorem exists_isCore_cnot {D : LocData A V Mm I} {i : I} {ι : V ↪ V'} {a b : V' × Λ}
    {path : List V'} (hp : (a.1 :: b.1 :: path).Nodup)
    (hcx : ∀ p h w, (locSp (cx p h).1 False (cx p h).2.2 w).map (liftA (cx p h).2.1).toLinearMap ≤
      Submodule.span ℂ {(cxQ p.1 p.2).submatrix E E})
    (hi : ∀ m w, (cxQ a b).submatrix E E ∈ (locSp (D.sh i) False (D.sel i m) w).map
      (liftA ((D.pos i).trans ι)).toLinearMap) (w₀ : A.Ov (D.sh i)) :
    ∃ (L : ℕ) (C : LocData A V' Mm (Fin L)) (out : (∀ r, A.Ov (C.sh r)) → A.Ov (D.sh i)),
      L ≤ 4 * path.length + 2 ∧ D.IsCore i ι C out ∧ ∀ r, ∃ p h, C.sh r = (cx p h).1 ∧
        univ.map (C.pos r) = univ.map (cx p h).2.1 ∧ [p.2.1, p.1.1] <:+: b.1 :: path ++ [a.1] := by
  let l := routePairs a b (path.map fun v => (v, a.2))
  have hl : ∀ r : Fin l.length, [(l.get r).2.1, (l.get r).1.1] <:+: b.1 :: path ++ [a.1] :=
    fun r => by
      have h1 := (infix_of_mem_routePairs (List.get_mem l r)).map Prod.fst
      have h2 : (b :: path.map (fun v => (v, a.2)) ++ [a]).map Prod.fst = b.1 :: path ++ [a.1] := by
        simp [Function.comp_def]
      rwa [h2] at h1
  have hnd : (b.1 :: path ++ [a.1]).Nodup := (List.nodup_middle (l₂ := [])).2 (by simpa using hp)
  have hne : ∀ r : Fin l.length, (l.get r).1.1 ≠ (l.get r).2.1 := fun r h => by
    have h1 := (hl r).sublist.nodup hnd
    rw [h] at h1
    simp at h1
  have hq : (a :: b :: path.map fun v => (v, a.2)).Nodup := by
    refine List.Nodup.of_map Prod.fst ?_
    simpa [Function.comp_def] using hp
  have h0 : 0 < l.length := List.length_pos_iff.2 (routePairs_ne_nil _ _ _)
  let C : LocData A V' Mm (Fin l.length) :=
    ⟨fun r => (cx (l.get r) (hne r)).1, fun r => (cx (l.get r) (hne r)).2.1,
      fun r _ => (cx (l.get r) (hne r)).2.2, fun r m _ => if r.val = 0 then D.upd i m w₀ else m⟩
  refine ⟨l.length, C, fun _ => w₀, (length_routePairs_le _ _ _).trans_eq (by
    rw [List.length_map]), ⟨fun v m => ?_, fun v m => ?_, fun _ _ _ _ => rfl, fun r => ?_⟩,
    fun r => ⟨l.get r, hne r, rfl, rfl, hl r⟩⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero h0.ne'
    have h1 : ∀ (l' : List (Fin l.length)) (m : Mm), (∀ r ∈ l', r.val ≠ 0) →
        C.memL v l' m = m := fun l' m h => C.memL_eq_self v l' m fun r hr _ _ =>
      ite_eq_right (h r hr)
    have h2 : List.finRange l.length = ⟨0, h0⟩ :: (List.finRange l.length).tail := by
      generalize l.length = k at h0 hn
      subst hn
      rw [List.finRange_succ]
      rfl
    rw [h2]
    change C.memL v _ (if (0 : ℕ) = 0 then D.upd i m w₀ else m) = _
    rw [ite_eq_left rfl, h1]
    intro r hr h3
    have h4 := List.nodup_finRange l.length
    rw [h2] at h4
    exact (List.nodup_cons.1 h4).1 ((Fin.ext h3 : r = ⟨0, h0⟩) ▸ hr)
  · have key : ∀ (l' : List (Fin l.length)) (m : Mm), C.ops (fun _ => False) v l' m ≤
        Submodule.span ℂ {(cxProd (l'.map l.get)).submatrix E E} := by
      intro l'
      induction l' with
      | nil =>
        intro m
        refine Submodule.one_le.2 ?_
        rw [List.map_nil, cxProd, submatrix_one_equiv]
        exact Submodule.mem_span_singleton_self _
      | cons r l' ih =>
        intro m
        rw [LocData.ops_cons, List.map_cons, cxProd, ← submatrix_mul_equiv _ _ E E E]
        refine (mul_le_mul' (ih _) (hcx _ (hne r) _)).trans_eq ?_
        rw [Submodule.span_mul_span, Set.singleton_mul_singleton]
    refine (key _ m).trans ?_
    rw [List.map_get_finRange, cxProd_routePairs hq]
    exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (hi m w₀))
  · by_cases hr : r.val = 0
    · exact .inr ⟨fun _ => w₀, fun _ _ => ite_eq_left hr⟩
    · exact .inl fun _ _ => ite_eq_right hr

end Core

/-! ### The ladder -/

section Ladder

variable {N : ℕ}

/-- **The sites of two parallel lines** (Gottesman, Section 15.2.2, Figure 15.3). -/
def ladder (z : Fin N × Bool) : ℕ × ℕ := (z.1, z.2.toNat)

theorem ladder_injective : Function.Injective (ladder (N := N)) := by
  rintro ⟨p, a⟩ ⟨q, b⟩ h
  have h1 : p = q := Fin.ext (congrArg Prod.fst h)
  have h2 : a.toNat = b.toNat := congrArg Prod.snd h
  have h3 : a = b := by
    revert h2
    cases a <;> cases b <;> decide
  rw [h1, h3]

theorem ladder_snd_lt (z : Fin N × Bool) : (ladder z).2 < 2 := Bool.toNat_lt z.2

/-- **The path along the second line** between two positions of the first one. -/
theorem exists_lanePath (p q : Fin N) {lo R : ℕ} (hp : lo ≤ p ∧ p ≤ lo + R)
    (hq : lo ≤ q ∧ q ≤ lo + R) : ∃ path : List (Fin N × Bool), path.Nodup ∧
      path.length ≤ R + 1 ∧ (∀ z ∈ path, z.2 = true ∧ lo ≤ z.1 ∧ z.1 ≤ lo + R) ∧
        ((p, false) :: path ++ [(q, false)]).IsChain fun z z' =>
          GridAdj (ladder z) (ladder z') := by
  -- it is enough to find the path to the right
  have key : ∀ p q : Fin N, p ≤ q → ∃ path : List (Fin N × Bool), path.Nodup ∧
      path.length = q - p + 1 ∧ (∀ z ∈ path, z.2 = true ∧ p ≤ z.1 ∧ z.1 ≤ q) ∧
        ((p, false) :: path ++ [(q, false)]).IsChain fun z z' =>
          GridAdj (ladder z) (ladder z') := by
    intro p q hpq
    have hN : 0 < N := p.pos
    let f : ℕ → Fin N × Bool := fun n => (⟨n % N, Nat.mod_lt n hN⟩, true)
    have hf : ∀ n ≤ q.val, (f n).1.val = n := fun n hn => Nat.mod_eq_of_lt (hn.trans_lt q.isLt)
    have hq : ∀ n ∈ List.range' p (q - p + 1), p.val ≤ n ∧ n ≤ q.val := fun n hn => by
      have h1 := List.mem_range'_1.1 hn
      have h2 : p.val ≤ q.val := hpq
      omega
    refine ⟨(List.range' p (q - p + 1)).map f, ?_, by simp, fun z hz => ?_, ?_⟩
    · refine List.Nodup.map_on (fun x hx y hy h => ?_) List.nodup_range'
      rw [← hf x (hq x hx).2, ← hf y (hq y hy).2, h]
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hz
      have h1 := hq n hn
      have h2 := hf n h1.2
      exact ⟨rfl, Fin.le_def.2 (h2.symm ▸ h1.1), Fin.le_def.2 (h2.symm ▸ h1.2)⟩
    · have h1 : ((List.range' p (q - p + 1)).map f).IsChain fun z z' =>
          GridAdj (ladder z) (ladder z') := by
        rw [List.isChain_map]
        refine (List.isChain_range' p (q - p + 1) 1).imp_of_mem_imp fun a b ha hb h => ?_
        have h2 := hf a (hq a ha).2
        have h3 := hf b (hq b hb).2
        refine .inr ⟨rfl, .inl ?_⟩
        change (f a).1.val + 1 = (f b).1.val
        omega
      have h2 : p.val ≤ q.val := hpq
      rw [List.cons_append, List.isChain_cons]
      refine ⟨fun z hz => ?_, List.isChain_append.2 ⟨h1, List.isChain_singleton _,
        fun z hz z' hz' => ?_⟩⟩
      · rw [List.head?_append, List.head?_map, List.range'_succ] at hz
        obtain rfl : f p = z := by simpa using hz
        exact .inl ⟨(hf p h2).symm, .inl rfl⟩
      · rw [List.getLast?_map, List.getLast?_range'] at hz
        obtain rfl : f q = z := by
          have h3 : p.val + (q.val - p.val) = q.val := by omega
          simpa [h3] using hz
        obtain rfl : (q, false) = z' := by simpa using hz'
        exact .inl ⟨hf q le_rfl, .inr rfl⟩
  rcases le_total p q with h | h
  · obtain ⟨path, h1, h2, h3, h4⟩ := key p q h
    refine ⟨path, h1, by omega, fun z hz => ?_, h4⟩
    obtain ⟨h5, h6, h7⟩ := h3 z hz
    have h6 := Fin.le_def.1 h6
    have h7 := Fin.le_def.1 h7
    exact ⟨h5, by omega, by omega⟩
  · obtain ⟨path, h1, h2, h3, h4⟩ := key q p h
    refine ⟨path.reverse, List.nodup_reverse.2 h1, by rw [List.length_reverse]; omega,
      fun z hz => ?_, ?_⟩
    · obtain ⟨h5, h6, h7⟩ := h3 z (List.mem_reverse.1 hz)
      have h6 := Fin.le_def.1 h6
      have h7 := Fin.le_def.1 h7
      exact ⟨h5, by omega, by omega⟩
    · have h5 : (p, false) :: path.reverse ++ [(q, false)] =
          ((q, false) :: path ++ [(p, false)]).reverse := by simp
      rw [h5, List.isChain_reverse]
      exact h4.imp fun _ _ h => Geometry.GridAdj.symm h

end Ladder

/-! ### Alphabets whose locations on several systems are `CNOT`s -/

section Routable

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

/-- **Every location on more than one system is a `CNOT`** between qubits of two systems, each of
which consists of the qubits `Λ`, and every such `CNOT` is a location. It is not fragile. -/
def Alphabet.Routable (A : Alphabet Lb) (fr : A.Sh → Bool) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ)
    (E : (V → Lb) ≃ (V × Λ → F2)) (cx : ∀ p : (V × Λ) × (V × Λ), p.1.1 ≠ p.2.1 →
      Σ σ : A.Sh, (Fin (A.ar σ) ↪ V) × A.P σ),
    (∀ p h, fr (cx p h).1 = false ∧ univ.map (cx p h).2.1 = {p.1.1, p.2.1} ∧
      ∀ w, (locSp (cx p h).1 False (cx p h).2.2 w).map (liftA (cx p h).2.1).toLinearMap ≤
        Submodule.span ℂ {(cxQ p.1 p.2).submatrix E E}) ∧
    ∀ σ, A.ar σ = 1 ∨ fr σ = false ∧ Nonempty (A.Ov σ) ∧
      ∀ κ : Fin (A.ar σ) ↪ V, ∃ a b : V × Λ, a.1 ≠ b.1 ∧ univ.map κ = {a.1, b.1} ∧
        ∀ p w, (cxQ a b).submatrix E E ∈ (locSp σ False p w).map (liftA κ).toLinearMap

/-- **Every system has a wait location** of a shape in `Q`: some location on this system is a
multiple of the identity when it has no fault. -/
def Alphabet.Waits (A : Alphabet Lb) (Q : A.Sh → Prop) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (z : V), ∃ q : Σ σ : A.Sh, (Fin (A.ar σ) ↪ V) × A.P σ,
    Q q.1 ∧ univ.map q.2.1 = {z} ∧ ∀ w, (locSp q.1 False q.2.2 w).map (liftA q.2.1).toLinearMap ≤
      (1 : Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ))

variable {A : Alphabet Lb} {Out : Type}

/-- **The arrangement of a circuit on two lines** (Gottesman, Section 15.2.2, Figure 15.3): a
circuit in time steps, with systems on a line and locations on systems at a distance at most `R`, is
performed on two parallel lines by locations on one system or on two neighbours. -/
theorem exists_strip {fr : A.Sh → Bool} (hA : A.Routable fr) (har : ∀ σ, 0 < A.ar σ)
    {Q : A.Sh → Prop} (hQ : A.Waits Q) (s : KSpec A Out) {N R : ℕ} (x : s.B ↪ Fin N)
    (hR : ∀ i, ∀ b ∈ s.circ.prog.blk i, ∀ b' ∈ s.circ.prog.blk i, (x b).val ≤ x b' + R)
    {τ : Fin (s.n + 2) → ℕ} (h1 : s.circ.prog.IsSched id τ) (h2 : s.circ.prog.IsFull τ) :
    ∃ S : Strip s N R (4 * (R + 1) + 2), S.x = x ∧ S.τ = τ ∧ (∀ z, Q (S.wait z).1) ∧
      (∀ i r, fr ((S.core i).sh r) = true → fr (s.circ.prog.sh i) = true ∧ S.L i ≤ 1) ∧
        ∀ i r c c', c ≠ c' →
          GridAdj (ladder ((S.core i).pos r c)) (ladder ((S.core i).pos r c')) := by
  classical
  obtain ⟨Λ, _, _, E, cx, hcx, hσ⟩ := hA (Fin N × Bool)
  let ι : s.B ↪ Fin N × Bool := x.trans ⟨fun p => (p, false), fun _ _ h => congrArg Prod.fst h⟩
  -- the first position of a location
  have hlo : ∀ i, ∃ b ∈ s.circ.prog.blk i, ∀ b' ∈ s.circ.prog.blk i, x b ≤ x b' := fun i =>
    exists_min_image _ _ ⟨_, mem_map_of_mem _ (mem_univ ⟨0, har _⟩)⟩
  choose b₀ hb₀ hmin using hlo
  have hlo' : ∀ i, ∀ b ∈ s.circ.prog.blk i, (x (b₀ i)).val ≤ x b ∧ (x b).val ≤ x (b₀ i) + R :=
    fun i b hb => ⟨hmin i b hb, hR i b hb _ (hb₀ i)⟩
  have hadj1 : ∀ {σ : A.Sh} (pos : Fin (A.ar σ) ↪ Fin N × Bool) {c c' : Fin (A.ar σ)}
      {z z' : Fin N × Bool}, univ.map pos = {z, z'} → GridAdj (ladder z) (ladder z') → c ≠ c' →
        GridAdj (ladder (pos c)) (ladder (pos c')) := by
    intro σ pos c c' z z' hpos hz hc
    have h3 : pos c ∈ univ.map pos := mem_map_of_mem _ (mem_univ c)
    have h4 : pos c' ∈ univ.map pos := mem_map_of_mem _ (mem_univ c')
    rw [hpos, mem_insert, mem_singleton] at h3 h4
    have h5 : pos c ≠ pos c' := fun h => hc (pos.injective h)
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> rw [h3, h4] at h5 ⊢
    · exact absurd rfl h5
    · exact hz
    · exact Geometry.GridAdj.symm hz
    · exact absurd rfl h5
  have key : ∀ i, ∃ (L : ℕ) (C : LocData A (Fin N × Bool) s.M (Fin L))
      (out : (∀ r, A.Ov (C.sh r)) → A.Ov (s.circ.prog.sh i)), L ≤ 4 * (R + 1) + 2 ∧
        s.circ.prog.data.IsCore i ι C out ∧
        (∀ r, ∀ z ∈ univ.map (C.pos r), if z.2 then (x (b₀ i)).val ≤ z.1 ∧
          z.1 ≤ (x (b₀ i)).val + R else ∃ b ∈ s.circ.prog.blk i, x b = z.1) ∧
        (∀ r, fr (C.sh r) = true → fr (s.circ.prog.sh i) = true ∧ L ≤ 1) ∧
        ∀ r c c', c ≠ c' → GridAdj (ladder (C.pos r c)) (ladder (C.pos r c')) := by
    intro i
    have hbase : ∀ z ∈ univ.map ((s.circ.prog.pos i).trans ι), z.2 = false ∧
        ∃ b ∈ s.circ.prog.blk i, x b = z.1 := fun z hz => by
      obtain ⟨c, -, rfl⟩ := mem_map.1 hz
      exact ⟨rfl, _, mem_map_of_mem _ (mem_univ c), rfl⟩
    rcases hσ (s.circ.prog.sh i) with h3 | ⟨h3, ⟨w₀⟩, h4⟩
    · obtain ⟨C, out, hC, h5, h6⟩ := exists_isCore_self s.circ.prog.data i ι
      refine ⟨1, C, out, by omega, hC, fun r z hz => ?_,
        fun r h => ⟨(congrArg fr (h5 r)).symm.trans h, le_rfl⟩,
        fun r c c' hc => absurd (Fin.ext ?_) hc⟩
      · rw [h6] at hz
        obtain ⟨h7, h8⟩ := hbase z hz
        simpa [h7] using h8
      · have h7 : A.ar (C.sh r) = 1 := (congrArg A.ar (h5 r)).trans h3
        have := c.isLt
        have := c'.isLt
        omega
    · obtain ⟨a, b, hab, hmap, hi⟩ := h4 ((s.circ.prog.pos i).trans ι)
      obtain ⟨ha₀, a', ha', hax⟩ := hbase a.1 (hmap ▸ mem_insert_self _ _)
      obtain ⟨hb₀', b', hb', hbx⟩ := hbase b.1 (hmap ▸ mem_insert_of_mem (mem_singleton_self _))
      have ha1 : a.1 = (x a', false) := Prod.ext hax.symm ha₀
      have hb1 : b.1 = (x b', false) := Prod.ext hbx.symm hb₀'
      obtain ⟨path, hn, hlen, hmem, hch⟩ := exists_lanePath (x b') (x a') (hlo' i b' hb')
        (hlo' i a' ha')
      have hnot : ∀ y, (x y, false) ∉ path := fun y hy =>
        Bool.false_ne_true (hmem _ hy).1
      have hp : (a.1 :: b.1 :: path).Nodup := by
        rw [List.nodup_cons, List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨hab, ha1 ▸ hnot a'⟩, hb1 ▸ hnot b', hn⟩
      obtain ⟨L, C, out, hL, hC, hr⟩ := exists_isCore_cnot (D := s.circ.prog.data) (i := i)
        (ι := ι) E cx hp (fun p h => (hcx p h).2.2) (fun m w => hi _ w) w₀
      rw [ha1, hb1] at hr
      refine ⟨L, C, out, hL.trans (by omega), hC, fun r z hz => ?_, fun r h => ?_,
        fun r c c' hc => ?_⟩
      · obtain ⟨p, h, h5, h6, h7⟩ := hr r
        rw [h6, (hcx p h).2.1, mem_insert, mem_singleton] at hz
        have h8 : z ∈ (x b', false) :: path ++ [(x a', false)] := by
          rcases hz with rfl | rfl
          · exact h7.subset (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact h7.subset List.mem_cons_self
        rw [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton] at h8
        rcases h8 with rfl | h8 | rfl
        · exact ⟨b', hb', rfl⟩
        · obtain ⟨h9, h10⟩ := hmem z h8
          simpa [h9] using h10
        · exact ⟨a', ha', rfl⟩
      · obtain ⟨p, h', h5, -, -⟩ := hr r
        rw [h5, (hcx p h').1] at h
        cases h
      · obtain ⟨p, h, h5, h6, h7⟩ := hr r
        have h8 := (hch.infix h7)
        rw [List.isChain_pair] at h8
        exact hadj1 _ (h6.trans (hcx p h).2.1) (Geometry.GridAdj.symm h8) hc
  choose L C out hL hC hmem hfr hadj using key
  choose w hwQ hwb hw1 using hQ (Fin N × Bool)
  exact ⟨⟨x, τ, h1, h2, fun i => x (b₀ i), fun i => ⟨b₀ i, hb₀ i, rfl⟩, hlo', L, hL, C, out, hC,
    hmem, w, hwb, hw1, by omega⟩, rfl, rfl, hwQ, hfr, hadj⟩

end Routable

end Kit

end HilbertMB

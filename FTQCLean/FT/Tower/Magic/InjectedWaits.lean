/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.InjectedNoise

/-!
# Simulations of circuits with an input, and waits added to them

One level of the Steane tower over a circuit with an input, outputs and feed-forward
(`STower.InjCircuit`) turns faults into faults of the circuit. Waits that are added to a circuit do
the same: a fault on an added wait is a fault of the location before it. This file defines what both
have in common, so that the levels and the waits can be used in any order.

## Main statements

* `STower.InjCircuit.pad`: a circuit with plain waits added after its locations.
* `STower.InjCircuit.Sim`: a fault-tolerant simulation of a circuit by another one, for the output
  states and for the sets of faults.
* `STower.InjCircuit.Sim.next`: one level of the Steane tower is a simulation.
* `STower.InjCircuit.Sim.pad`: a circuit with waits added simulates the circuit.
* `STower.InjCircuit.Sim.trans`: simulations can be composed.
* `STower.InjCircuit.Sim.phys_out`: the output of a simulation, with the controller that decodes the
  logical record.

## Restrictions

Pauli faults, which in `Sim.phys_out` are fixed before the circuit runs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Chapters 10 and 13 and Theorem 14.6; *Fault-Tolerant Quantum Computation with
Constant Overhead*, `arXiv:1310.2984v3`, Section 5. The sources do not write out these statements.
-/

open Finset Matrix

open scoped ComplexOrder

namespace STower

open CSSTower HTower ATower MTower MInj OutCircuit OutCircuit.Flags DecodingNoise

/-- **The waits change only the noise, on an input** (as `STower.Circuit.sum_outVal_pad`). -/
theorem Circuit.sum_outValI_pad {Out : Type} (C : Circuit Out) (n : C.L → C.Q → ℕ)
    (hn : ∀ l q, q ∉ (C.opAt l).supp → n l q = 0) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (F : PadLab n → Fault) (w : PV C.Q) (r : C.L → Bool) :
    ∑ r' : PadLab n → Bool, (if r' ∘ Sum.inl = r then (C.pad n hn).outValI ρ F w r' else 0) =
      C.outValI ρ (C.fold F) w r := by
  refine congrFun (eq_of_sum_chiR_eq (μ := fun r => ∑ r' : PadLab n → Bool,
    (if r' ∘ Sum.inl = r then (C.pad n hn).outValI ρ F w r' else 0)) fun a => ?_) r
  have h1 := (C.pad n hn).fourier_outValI ρ F w (Sum.elim a fun _ => false)
  have h2 := sback_padP C.basis C.had C.ph C.dg a F (C.fold F) C.prog
    (fun x hx => by rw [fold, C.opAt_eq hx]) (some w)
  rw [C.fourier_outValI, ← h2]
  refine Eq.trans ?_ h1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r' _ => ?_
  have h3 : chiR (Sum.elim a fun _ => false) r' = chiR a (r' ∘ Sum.inl) := by
    refine (Fintype.prod_sum_type _).trans ((congrArg (_ * ·) (prod_eq_one fun x _ => ?_)).trans
      (mul_one _))
    simp
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  exact congrArg (fun x : ℝ => (x : ℂ) * _) h3.symm

/-- The sets of one location: `l`, or a wait after it. -/
noncomputable def padMal {Q L : Type} [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L]
    (n : L → Q → ℕ) (l : L) : Finset (Finset (PadLab n)) :=
  (univ.filter fun s : PadLab n => padBase s = l).image fun s => {s}

theorem mem_padMal {Q L : Type} [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L]
    {n : L → Q → ℕ} {l : L} {M : Finset (PadLab n)} :
    M ∈ padMal n l ↔ ∃ s, padBase s = l ∧ {s} = M := by
  simp [padMal]

/-- The folded fault of `l` depends only on the faults of `l` and of the waits after it. -/
theorem Circuit.fold_congr {Out : Type} (C : Circuit Out) {n : C.L → C.Q → ℕ}
    {F F' : PadLab n → Fault} {l : C.L} (h : ∀ s, padBase s = l → F s = F' s) :
    C.fold F l = C.fold F' l := by
  have h2 : foldX F l = foldX F' l := funext fun q => by
    simp only [foldX, h (Sum.inr ⟨(l, q), _⟩) rfl]
  have h3 : foldZ F l = foldZ F' l := funext fun q => by
    simp only [foldZ, h (Sum.inr ⟨(l, q), _⟩) rfl]
  unfold Circuit.fold foldF
  rw [h2, h3, h _ rfl]

namespace InjCircuit

variable {R I J : Type} {rJ : J → ℕ}

/-- **The circuit with waits added**: `n l q` plain waits on `q` after the location `l`, and none
after the last location of an output. -/
def pad (X : InjCircuit R I rJ) (n : X.C.L → X.C.Q → ℕ)
    (hn : ∀ l q, q ∉ (X.C.opAt l).supp → n l q = 0) (hl : ∀ i, n (X.regs.last i) (X.o i) = 0) :
    InjCircuit R I rJ where
  C := X.C.pad n hn
  o := X.o
  oinj := X.oinj
  regs := X.regs.pad n hn hl
  ι := X.ι
  inj := X.inj
  sep := X.sep
  wl r := Sum.inl (X.wl r)
  first r := by
    obtain ⟨A, B, h1, h2⟩ := X.first r
    refine ⟨padP n A, waitsAt n (X.wl r, Op.wait (X.ι r)) ++ padP n B, ?_, fun y hy h => ?_⟩
    · change padP n X.C.prog = _
      rw [h1, padP, List.flatMap_append, List.flatMap_cons]
      rfl
    · obtain ⟨x, hx, -, -, h4⟩ := exists_of_mem_padP hy
      exact h2 x hx (h4 h)
  had κ := Sum.elim (X.had κ) fun _ => false
  ph κ := Sum.elim (X.ph κ) fun _ => false
  ro κ r := X.ro κ (r ∘ Sum.inl)
  cor κ r := X.cor κ (r ∘ Sum.inl)
  rk := X.rk ∘ padBase
  top := X.top
  le_top l := X.le_top _
  pf κ := by
    have h := prepFirstH_padP (n := n) _ (X.pf κ)
    have e : (fun l : PadLab n => (Sum.elim (X.had κ) fun _ => false : PadLab n → Bool) l ||
        (Sum.elim (X.ph κ) fun _ => false : PadLab n → Bool) l) =
          Sum.elim (fun l => X.had κ l || X.ph κ l) fun _ => false :=
      funext fun s => by cases s <;> rfl
    exact e ▸ h
  wlf κ r := X.wlf κ r
  minr r l := X.minr r _
  plain κ i := X.plain κ i
  sorted := by
    have hb : ∀ x, ∀ y ∈ (Sum.inl x.1, x.2) :: waitsAt n x, padBase y.1 = x.1 := fun x y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · rfl
      · obtain ⟨q, -, i, rfl⟩ := mem_waitsAt.1 hy
        rfl
    refine List.pairwise_flatMap.2 ⟨fun x _ => ?_, X.sorted.imp fun {x x'} h y hy y' hy' => ?_⟩
    · refine List.pairwise_of_forall_mem_list fun y hy y' hy' => ?_
      exact (congrArg X.rk ((hb x y hy).trans (hb x y' hy').symm)).le
    · change X.rk (padBase y.1) ≤ X.rk (padBase y'.1)
      rw [hb x y hy, hb x' y' hy']
      exact h
  flags κ κ' s h := by
    rcases s with s | s
    · exact X.flags κ κ' s h
    · exact ⟨rfl, rfl⟩
  causal κ κ' r r' j hκ hr := X.causal κ κ' _ _ j hκ fun t ht => hr (Sum.inl t) ht

variable [Fintype R]

/-- **A fault-tolerant simulation of `X` by `Y`**: what the reduction of the faults of `Y` to faults
of `X` gives, for the output states and for the noise. One level of the Steane tower is such a
simulation (`Sim.next`), and so are waits that are added to a circuit (`Sim.pad`). Simulations can
be composed (`Sim.trans`). -/
structure Sim [Fintype J] [DecidableEq R] [Fintype I] [DecidableEq I]
    (X Y : InjCircuit R I rJ) where
  /-- The locations of `X` that fail for a set of faults of `Y`. -/
  fail : Finset Y.C.L → Finset X.C.L
  /-- There is a fault next to an output. -/
  hit : I → Finset Y.C.L → Prop
  /-- The sets of faults of `Y` that can make a location of `X` fail. -/
  mal : X.C.L → Finset (Finset Y.C.L)
  /-- The sets of faults of `Y` that can make an error on an output. -/
  wit : I → Finset (Finset Y.C.L)
  /-- The output of `Y` on a logical record is that of `X` with a Pauli error. -/
  out : ∀ {σ : Matrix (R → F2) (R → F2) ℂ}, IsDensity σ → ∀ {Φ : Finset Y.C.L}
    {F : (J → Bool) → Y.C.L → Fault}, (∀ κ s, s ∉ Φ → F κ s = 0) → Y.CausalF F →
    ∃ (G : (J → Bool) → X.C.L → Fault) (e : (J → Bool) → (I → Bool) × (I → Bool)),
      (∀ κ l, l ∉ fail Φ → G κ l = 0) ∧ X.CausalF G ∧
      (∀ κ i, ¬ hit i Φ → (e κ).1 i = false ∧ (e κ).2 i = false) ∧
      ∀ (κ : J → Bool) (a a' : I → Bool),
        ∑ r, (if Y.ro κ r = κ then F2.sign ℂ (F2.ofBool (sgnI (Y.cor κ r) a a')) else 0) *
          (Y.slice κ).outValI (embed Y.ι σ) (F κ) (opI Y.o a a') r =
        F2.sign ℂ (F2.ofBool (sgnI (e κ) a a')) *
          ∑ s, (if X.ro κ s = κ then F2.sign ℂ (F2.ofBool (sgnI (X.cor κ s) a a')) else 0) *
            (X.slice κ).outValI (embed X.ι σ) (G κ) (opI X.o a a') s
  exists_mal : ∀ Φ, ∃ g : X.C.L → Finset Y.C.L, (∀ l ∈ fail Φ, g l ∈ mal l ∧ g l ⊆ Φ) ∧
    ∀ l ∈ fail Φ, ∀ l' ∈ fail Φ, l ≠ l' → Disjoint (g l) (g l')
  exists_wit : ∀ i Φ, hit i Φ → ∃ M ∈ wit i, M ⊆ Φ
  /-- The input is not in the region of an output. -/
  inp : ∀ i r, Y.wl r ∉ Y.regs.reg i
  mal_reg : ∀ i, ∀ l ∈ X.regs.reg i, ∀ M ∈ mal l, ∀ s ∈ M, s ∈ Y.regs.reg i
  wit_reg : ∀ i, ∀ M ∈ wit i, ∀ s ∈ M, s ∈ Y.regs.reg i

namespace Sim

variable [Fintype J] [DecidableEq R] [Fintype I] [DecidableEq I] {X Y Z : InjCircuit R I rJ}

/-- If all locations of `M` fail, the faults contain a set that is grafted on `M`. -/
theorem exists_graft (S : Sim X Y) {Φ : Finset Y.C.L} {M : Finset X.C.L} (hM : M ⊆ S.fail Φ) :
    ∃ N ∈ graft S.mal M, N ⊆ Φ := by
  obtain ⟨g, h1, h2⟩ := S.exists_mal Φ
  exact ⟨M.biUnion g, mem_graft (fun l hl => (h1 l (hM hl)).1) fun l hl l' hl' =>
    h2 l (hM hl) l' (hM hl'), biUnion_subset.2 fun l hl => (h1 l (hM hl)).2⟩

/-- **A circuit simulates itself.** -/
def refl (X : InjCircuit R I rJ) (hX : ∀ i r, X.wl r ∉ X.regs.reg i) : Sim X X where
  fail := id
  hit _ _ := False
  mal l := {{l}}
  wit _ := ∅
  out {_} _ {_ F} hF hc := ⟨F, 0, hF, hc, fun _ _ _ => ⟨rfl, rfl⟩, fun κ a a' => by
    rw [Pi.zero_apply, sgnI_zero_left]
    exact (one_mul _).symm⟩
  exists_mal Φ := ⟨fun l => {l}, fun l hl => ⟨mem_singleton_self _, singleton_subset_iff.2 hl⟩,
    fun _ _ _ _ h => disjoint_singleton.2 h⟩
  exists_wit _ _ h := h.elim
  inp := hX
  mal_reg i l hl M hM s hs := by
    rw [mem_singleton.1 hM] at hs
    exact mem_singleton.1 hs ▸ hl
  wit_reg _ _ h := absurd h (notMem_empty _)

/-- **Simulations can be composed.** -/
def trans (S : Sim X Y) (T : Sim Y Z) : Sim X Z where
  fail Φ := S.fail (T.fail Φ)
  hit i Φ := T.hit i Φ ∨ S.hit i (T.fail Φ)
  mal l := (S.mal l).biUnion (graft T.mal)
  wit i := T.wit i ∪ (S.wit i).biUnion (graft T.mal)
  out {σ} hσ {Φ F} hF hc := by
    obtain ⟨G, e, h1, h2, h3, h4⟩ := T.out hσ hF hc
    obtain ⟨G', e', h1', h2', h3', h4'⟩ := S.out hσ h1 h2
    refine ⟨G', e + e', h1', h2', fun κ i hi => ?_, fun κ a a' => ?_⟩
    · obtain ⟨x1, x2⟩ := h3 κ i fun h => hi (Or.inl h)
      obtain ⟨y1, y2⟩ := h3' κ i fun h => hi (Or.inr h)
      exact ⟨(congrArg₂ (· + ·) x1 y1).trans rfl, (congrArg₂ (· + ·) x2 y2).trans rfl⟩
    · rw [h4 κ a a', h4' κ a a', Pi.add_apply, sgnI_add, bf_add, F2.sign_add, mul_assoc]
  exists_mal Φ := by
    obtain ⟨g, h1, h2⟩ := S.exists_mal (T.fail Φ)
    obtain ⟨f, h3, h4⟩ := T.exists_mal Φ
    refine ⟨fun l => (g l).biUnion f, fun l hl => ⟨mem_biUnion.2 ⟨g l, (h1 l hl).1,
      mem_graft (fun s hs => (h3 s ((h1 l hl).2 hs)).1) fun s hs s' hs' =>
        h4 s ((h1 l hl).2 hs) s' ((h1 l hl).2 hs')⟩,
      biUnion_subset.2 fun s hs => (h3 s ((h1 l hl).2 hs)).2⟩, fun l hl l' hl' hne => ?_⟩
    refine (disjoint_biUnion_left _ _ _).2 fun s hs => (disjoint_biUnion_right _ _ _).2
      fun s' hs' => ?_
    refine h4 s ((h1 l hl).2 hs) s' ((h1 l' hl').2 hs') fun he => ?_
    exact disjoint_left.1 (h2 l hl l' hl' hne) hs (he ▸ hs')
  exists_wit i Φ h := by
    rcases h with h | h
    · obtain ⟨M, hM, h1⟩ := T.exists_wit i Φ h
      exact ⟨M, mem_union_left _ hM, h1⟩
    · obtain ⟨M, hM, h1⟩ := S.exists_wit i _ h
      obtain ⟨N, hN, h2⟩ := T.exists_graft h1
      exact ⟨N, mem_union_right _ (mem_biUnion.2 ⟨M, hM, hN⟩), h2⟩
  inp := T.inp
  mal_reg i l hl M hM s hs := by
    obtain ⟨N, hN, hM⟩ := mem_biUnion.1 hM
    obtain ⟨t, ht, N', hN', hs⟩ := exists_of_mem_graft hM hs
    exact T.mal_reg i t (S.mal_reg i l hl N hN t ht) N' hN' s hs
  wit_reg i M hM s hs := by
    rcases mem_union.1 hM with hM | hM
    · exact T.wit_reg i M hM s hs
    · obtain ⟨N, hN, hM⟩ := mem_biUnion.1 hM
      obtain ⟨t, ht, N', hN', hs⟩ := exists_of_mem_graft hM hs
      exact T.mal_reg i t (S.wit_reg i N hN t ht) N' hN' s hs

/-- **One level of the Steane tower is a simulation.** -/
noncomputable def next (X : InjCircuit R I rJ) (hX : ∀ i r, X.wl r ∉ X.regs.reg i) :
    Sim X X.next where
  fail := X.bad
  hit i Φ := ¬ Disjoint (X.near i) Φ
  mal := X.mal
  wit i := (X.near i).image fun l => {l}
  out {_} hσ {_ _} hF hc := by
    obtain ⟨G, e, h1, h2, h3, h4⟩ := X.slice_out hσ 1 hF hc
    exact ⟨G, e, h1, h2, fun κ i hi => h3 κ i fun h => h.elim hi id, h4⟩
  exists_mal := X.exists_wit
  exists_wit i Φ h := by
    obtain ⟨l, h1, h2⟩ := not_disjoint_iff.1 h
    exact ⟨{l}, mem_image_of_mem _ h1, singleton_subset_iff.2 h2⟩
  inp i r h := by
    obtain ⟨x, -, h⟩ := h
    exact Sum.inr_ne_inl h
  mal_reg i l hl M hM s hs := by
    rw [X.mal_eq_malP fun r h => hX i r (h ▸ hl)] at hM
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hM
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
    exact X.rect_subset hl t ((mem_powersetCard.1 hT).1 ht)
  wit_reg i M hM s hs := X.wit_subset i 1 M (mem_union_left _ hM) s hs

/-- **Waits that are added to a circuit give a simulation.** A location fails if it or a wait after
it is faulty. -/
noncomputable def pad (X : InjCircuit R I rJ) (hX : ∀ i r, X.wl r ∉ X.regs.reg i)
    (n : X.C.L → X.C.Q → ℕ) (hn : ∀ l q, q ∉ (X.C.opAt l).supp → n l q = 0)
    (hl : ∀ i, n (X.regs.last i) (X.o i) = 0) : Sim X (X.pad n hn hl) where
  fail Φ := Φ.image (padBase (n := n))
  hit _ _ := False
  mal := padMal n
  wit _ := ∅
  out {σ} hσ {Φ F} hF hc := by
    refine ⟨fun κ => X.C.fold (F κ), 0, fun κ l hl => X.C.fold_eq_zero fun s hs => hF κ s fun h =>
      hl (mem_image.2 ⟨s, h, hs⟩), fun κ κ' l h => ?_, fun _ _ _ => ⟨rfl, rfl⟩, fun κ a a' => ?_⟩
    · exact X.C.fold_congr fun s hs => hc κ κ' s fun j hj => h j (hs ▸ hj)
    · rw [Pi.zero_apply, sgnI_zero_left]
      refine Eq.trans ?_ (one_mul _).symm
      have h1 := fun r => (X.slice κ).sum_outValI_pad n hn (embed X.ι σ) (F κ) (opI X.o a a') r
      refine Eq.trans ?_ (sum_congr rfl fun r _ => congrArg (_ * ·) (h1 r))
      simp only [mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun r' _ => ?_
      rw [sum_ite_eq, ite_eq_left (mem_univ _)]
      rfl
  exists_mal Φ := by
    have h : ∀ l, ∃ N : Finset (PadLab n), l ∈ Φ.image (padBase (n := n)) →
        ∃ s ∈ Φ, padBase (n := n) s = l ∧ N = {s} := fun l => by
      by_cases hl : l ∈ Φ.image (padBase (n := n))
      · obtain ⟨s, hs, h⟩ := mem_image.1 hl
        exact ⟨{s}, fun _ => ⟨s, hs, h, rfl⟩⟩
      · exact ⟨∅, fun h => absurd h hl⟩
    choose g hg using h
    refine ⟨g, fun l hl => ?_, fun l hl l' hl' hne => ?_⟩
    · obtain ⟨s, hs, h1, h2⟩ := hg l hl
      rw [h2]
      exact ⟨mem_padMal.2 ⟨s, h1, rfl⟩, singleton_subset_iff.2 hs⟩
    · obtain ⟨s, -, h1, h2⟩ := hg l hl
      obtain ⟨s', -, h1', h2'⟩ := hg l' hl'
      rw [h2, h2']
      exact disjoint_singleton.2 fun he => hne (h1.symm.trans ((congrArg _ he).trans h1'))
  exists_wit _ _ h := h.elim
  inp i r := hX i r
  mal_reg i l hl M hM s hs := by
    obtain ⟨t, h, rfl⟩ := mem_padMal.1 hM
    obtain rfl := mem_singleton.1 hs
    exact (h.symm ▸ hl : padBase (n := n) s ∈ X.regs.reg i)
  wit_reg _ _ h := absurd h (notMem_empty _)

/-- **The output state of a simulation, with the controller** (as `InjCircuit.tower_out`). -/
theorem phys_out [DecidableEq J] {σ : Matrix (R → F2) (R → F2) ℂ} (S : Sim X Y)
    (hσ : IsDensity σ) {Φ : Finset Y.C.L} {F : Y.C.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ (G : (J → Bool) → X.C.L → Fault) (e : (J → Bool) → (I → Bool) × (I → Bool)),
      (∀ κ l, l ∉ S.fail Φ → G κ l = 0) ∧ X.CausalF G ∧
      (∀ κ i, ¬ S.hit i Φ → (e κ).1 i = false ∧ (e κ).2 i = false) ∧
      ∀ a a' : I → Bool, ∑ r, Y.physVal σ F a a' r =
        ∑ κ, F2.sign ℂ (F2.ofBool (sgnI (e κ) a a')) *
          ∑ s, (if X.ro κ s = κ then F2.sign ℂ (F2.ofBool (sgnI (X.cor κ s) a a')) else 0) *
            (X.slice κ).outValI (embed X.ι σ) (G κ) (opI X.o a a') s := by
  obtain ⟨G, e, h1, h2, h3, h4⟩ := S.out hσ (Φ := Φ) (F := fun _ => F) (fun _ => hF)
    fun _ _ _ _ => rfl
  exact ⟨G, e, h1, h2, h3, fun a a' => (Y.sum_physVal_eq F a a').trans
    (sum_congr rfl fun κ _ => h4 κ a a')⟩

end Sim

end InjCircuit

end STower

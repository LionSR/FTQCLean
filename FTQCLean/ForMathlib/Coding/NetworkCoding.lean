/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib

/-!
# Linear network coding achieves the multicast capacity

An acyclic network is a finite set of edges `E` with tail and head nodes `tl e < hd e` (nodes
are natural numbers in topological order).  The source `s` holds `h` symbols `x : Fin h → F`.
In a *linear network code* every edge carries a linear combination of the symbols on the edges
entering its tail, plus (for edges leaving the source) of the source symbols; the coefficients
form `k : Var E h → F`.  The symbol on edge `e` is then `∑_j gv k e j * x j`, where
`gv k e` is the *global encoding vector* of `e` (`NetworkCoding.gv`, `NetworkCoding.sym_eq`).

A sink `t` with `h` edge-disjoint paths from the source is described by a `PathSystem`: each
edge carries at most one path label, every labelled edge other than the first edge of its path
has a predecessor with the same label entering its tail, and the path labelled `i` ends with an
edge `lst i` entering `t`.  By Menger's theorem this is exactly the condition that every cut
between `s` and `t` has at least `h` edges.

**Theorem** (`NetworkCoding.exists_code`; Ahlswede–Cai–Li–Yeung 2000, Li–Yeung–Cai 2003,
Koetter–Médard 2003).  Let finitely many sinks each have `h` edge-disjoint paths from the
source.  If `S ⊆ F` has more than `#sinks · h · (D + 1)` elements, where `D` bounds the node
labels, then there are coefficients in `S` with which **every** sink can decode all `h` source
symbols simultaneously (`NetworkCoding.decode`).  Routing alone cannot do this in general
(the butterfly network).

*Proof.*  With indeterminate coefficients the transfer matrix `M_t` of sink `t` (rows: the
global encoding vectors of the last edges of its paths) has polynomial entries of degree
`≤ D + 1` (`totalDegree_gv_le`).  Routing each source symbol along its path makes `M_t` the
identity (`gv_route`), so `det M_t` is a nonzero polynomial.  The product over the sinks is a
nonzero polynomial of degree `≤ #sinks · h · (D + 1)`, so by the combinatorial
Nullstellensatz it does not vanish at some point of `S^Var`.

## References

* R. Ahlswede, N. Cai, S.-Y. R. Li and R. W. Yeung, *Network information flow*,
  IEEE Trans. Inform. Theory 46 (2000).
* R. Koetter and M. Médard, *An algebraic approach to network coding*, IEEE/ACM Trans.
  Networking 11 (2003).
-/

open Finset MvPolynomial

namespace NetworkCoding

/-- Coding coefficients: `Sum.inl (e', e)` is the coefficient of the symbol on `e'` in the
symbol on `e`; `Sum.inr (i, e)` is the coefficient of source symbol `i` on `e`. -/
abbrev Var (E : Type*) (h : ℕ) := (E × E) ⊕ (Fin h × E)

variable {E : Type*} [Fintype E] (tl hd : E → ℕ) (s h : ℕ)

/-- The global encoding vector of edge `e` under the coefficients `k`. -/
def gv (hlt : ∀ e, tl e < hd e) {R : Type*} [CommSemiring R] (k : Var E h → R) (e : E)
    (i : Fin h) : R :=
  (if tl e = s then k (Sum.inr (i, e)) else 0) +
    ∑ e' : {e' : E // hd e' = tl e}, k (Sum.inl (e'.val, e)) * gv hlt k e'.val i
termination_by tl e
decreasing_by
  have := hlt e'.val
  rw [e'.property] at this
  exact this

variable (hlt : ∀ e, tl e < hd e)

theorem gv_eq {R : Type*} [CommSemiring R] (k : Var E h → R) (e : E) (i : Fin h) :
    gv tl hd s h hlt k e i = (if tl e = s then k (Sum.inr (i, e)) else 0) +
      ∑ e' : {e' : E // hd e' = tl e}, k (Sum.inl (e'.val, e)) * gv tl hd s h hlt k e'.val i := by
  rw [gv]

/-- The symbol carried by edge `e` when the source sends `x`. -/
def sym {R : Type*} [CommSemiring R] (k : Var E h → R) (x : Fin h → R) (e : E) : R :=
  ∑ j, gv tl hd s h hlt k e j * x j

/-- **The network operates linearly**: the symbol on `e` is the prescribed linear combination of
the source symbols (if `e` leaves the source) and of the symbols entering the tail of `e`. -/
theorem sym_eq {R : Type*} [CommSemiring R] (k : Var E h → R) (x : Fin h → R) (e : E) :
    sym tl hd s h hlt k x e = (if tl e = s then ∑ j, k (Sum.inr (j, e)) * x j else 0) +
      ∑ e' : {e' : E // hd e' = tl e}, k (Sum.inl (e'.val, e)) * sym tl hd s h hlt k x e'.val := by
  simp only [sym]
  simp_rw [gv_eq tl hd s h hlt k e, add_mul, sum_add_distrib, sum_mul, mul_sum]
  congr 1
  · split_ifs <;> simp
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem map_gv {R R' : Type*} [CommSemiring R] [CommSemiring R'] (φ : R →+* R')
    (k : Var E h → R) (e : E) (i : Fin h) :
    φ (gv tl hd s h hlt k e i) = gv tl hd s h hlt (φ ∘ k) e i := by
  induction hn : tl e using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    rw [gv_eq, gv_eq, map_add, map_sum, apply_ite φ, map_zero]
    congr 1
    refine sum_congr rfl fun e' _ => ?_
    rw [map_mul, ih (tl e'.val) ((lt_of_lt_of_eq (hlt e'.val) e'.property).trans_eq hn) e'.val rfl]
    rfl

theorem totalDegree_gv_le {F : Type*} [Field F] (e : E) (i : Fin h) :
    (gv tl hd s h hlt (X : Var E h → MvPolynomial (Var E h) F) e i).totalDegree ≤ tl e + 1 := by
  induction hn : tl e using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    rw [gv_eq]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · split_ifs
      · rw [totalDegree_X]; omega
      · rw [totalDegree_zero]; omega
    · refine totalDegree_finsetSum_le fun e' _ => (totalDegree_mul _ _).trans ?_
      have hlt' : tl e'.val < n := (lt_of_lt_of_eq (hlt e'.val) e'.property).trans_eq hn
      have := ih (tl e'.val) hlt' e'.val rfl
      rw [totalDegree_X]
      omega

/-- `h` edge-disjoint paths from the source `s` to the sink `t`, encoded by path labels and
predecessors. -/
structure PathSystem (t : ℕ) where
  /-- The label of the path through an edge, if any. -/
  lab : E → Option (Fin h)
  /-- The previous edge on the path through an edge. -/
  pred : E → Option E
  /-- The first edge of path `i`. -/
  fst : Fin h → E
  /-- The last edge of path `i`. -/
  lst : Fin h → E
  lab_fst : ∀ i, lab (fst i) = some i
  tl_fst : ∀ i, tl (fst i) = s
  pred_fst : ∀ i, pred (fst i) = none
  eq_fst : ∀ e i, lab e = some i → pred e = none → e = fst i
  pred_some : ∀ e e', pred e = some e' → hd e' = tl e ∧ lab e' = lab e
  lab_lst : ∀ i, lab (lst i) = some i
  hd_lst : ∀ i, hd (lst i) = t

variable {tl hd s h}

/-- Routing: forward along the paths. -/
def route [DecidableEq E] {F : Type*} [Field F] {t : ℕ} (P : PathSystem tl hd s h t) : Var E h → F
  | Sum.inl (e', e) => if P.pred e = some e' then 1 else 0
  | Sum.inr (j, e) => if e = P.fst j then 1 else 0

/-- Under routing, every edge of path `i` carries source symbol `i` and every other edge
carries nothing. -/
theorem gv_route [DecidableEq E] {F : Type*} [Field F] {t : ℕ} (P : PathSystem tl hd s h t) (e : E)
    (j : Fin h) : gv tl hd s h hlt (route (F := F) P) e j = if P.lab e = some j then 1 else 0 := by
  induction hn : tl e using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    rw [gv_eq]
    have hsum : ∑ e' : {e' : E // hd e' = tl e}, route (F := F) P (Sum.inl (e'.val, e)) *
        gv tl hd s h hlt (route P) e'.val j =
        match P.pred e with
        | none => 0
        | some e₀ => if P.lab e₀ = some j then 1 else 0 := by
      rcases hp : P.pred e with _ | e₀
      · refine sum_eq_zero fun e' _ => ?_
        simp [route, hp]
      · obtain ⟨hhd, -⟩ := P.pred_some e e₀ hp
        rw [Fintype.sum_eq_single ⟨e₀, hhd⟩]
        · simp only [route, hp, ↓reduceIte, one_mul]
          exact ih (tl e₀) (((hlt e₀).trans_eq hhd).trans_eq hn) e₀ rfl
        · intro e' he'
          have : P.pred e ≠ some e'.val := by
            rw [hp]; intro h'; exact he' (Subtype.ext (Option.some_injective _ h').symm)
          simp [route, this]
    rw [hsum]
    rcases hp : P.pred e with _ | e₀
    · rcases hl : P.lab e with _ | i
      · have hne : ∀ j', e ≠ P.fst j' := fun j' h' => by
          rw [h', P.lab_fst] at hl; exact Option.some_ne_none _ hl
        simp [route, hne]
      · have he := P.eq_fst e i hl hp
        subst he
        have hinj : ∀ j', P.fst i = P.fst j' ↔ i = j' := fun j' =>
          ⟨fun h' => Option.some_injective _ (by rw [← P.lab_fst, h', P.lab_fst]),
            fun h' => h' ▸ rfl⟩
        simp [route, hinj, P.tl_fst]
    · have hne : ∀ j', e ≠ P.fst j' := fun j' h' => by
        rw [h', P.pred_fst] at hp; exact Option.some_ne_none _ hp.symm
      obtain ⟨-, hlab⟩ := P.pred_some e e₀ hp
      simp [route, hne, hlab]

/-- The transfer matrix of a sink: the global encoding vectors of the last edges of its
paths. -/
def transfer {R : Type*} [CommSemiring R] (k : Var E h → R) {t : ℕ}
    (P : PathSystem tl hd s h t) : Matrix (Fin h) (Fin h) R :=
  Matrix.of fun i j => gv tl hd s h hlt k (P.lst i) j

theorem transfer_route [DecidableEq E] {F : Type*} [Field F] {t : ℕ} (P : PathSystem tl hd s h t) :
    transfer hlt (route (F := F) P) P = 1 := by
  ext i j
  simp only [transfer, Matrix.of_apply, gv_route, P.lab_lst, Option.some.injEq,
    Matrix.one_apply]

theorem totalDegree_det_le {F : Type*} [Field F] {σ : Type*} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ F)) {d : ℕ}
    (hM : ∀ i j, (M i j).totalDegree ≤ d) : M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun σ' _ => ?_
  have hp : (∏ i, M (σ' i) i).totalDegree ≤ n * d := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ' i) i).totalDegree ≤ ∑ _i : Fin n, d := sum_le_sum fun i _ => hM _ _
      _ = n * d := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ') with h1 | h1 <;>
    simp only [h1, one_smul, Units.neg_smul, totalDegree_neg] <;> exact hp

/-- Decoding: a sink whose transfer matrix is invertible recovers the source message from the
symbols on the last edges of its paths. -/
theorem decode {F : Type*} [Field F] (k : Var E h → F) {t : ℕ} (P : PathSystem tl hd s h t)
    (hdet : (transfer hlt k P).det ≠ 0) (x x' : Fin h → F)
    (hxx : ∀ i, sym tl hd s h hlt k x (P.lst i) = sym tl hd s h hlt k x' (P.lst i)) :
    x = x' := by
  refine Matrix.mulVec_injective_of_det_ne_zero hdet ?_
  funext i
  simpa [Matrix.mulVec, dotProduct, transfer, sym] using hxx i

/-- **The multicast theorem for linear network coding.** -/
theorem exists_code {F : Type*} [Field F] {ι : Type*} [Fintype ι] (sink : ι → ℕ)
    (P : (τ : ι) → PathSystem tl hd s h (sink τ)) (S : Finset F)
    (hS : Fintype.card ι * (h * (univ.sup tl + 1)) < #S) :
    ∃ k : Var E h → F, (∀ v, k v ∈ S) ∧ ∀ τ, (transfer hlt k (P τ)).det ≠ 0 := by
  classical
  set Q : MvPolynomial (Var E h) F := ∏ τ, (transfer hlt X (P τ)).det with hQ
  have heval : ∀ (k : Var E h → F) (τ : ι),
      eval k (transfer hlt X (P τ)).det = (transfer hlt k (P τ)).det := by
    intro k τ
    rw [RingHom.map_det]
    congr 1
    ext i j
    have hk : (⇑(eval k) ∘ X : Var E h → F) = k := by funext v; simp
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, transfer, Matrix.of_apply]
    rw [map_gv tl hd s h hlt (eval k), hk]
  have hQ0 : Q ≠ 0 := by
    refine prod_ne_zero_iff.2 fun τ _ h0 => ?_
    have := heval (route (P τ)) τ
    rw [h0, map_zero, transfer_route] at this
    exact zero_ne_one (this.trans Matrix.det_one)
  have hdeg : Q.totalDegree < #S := by
    refine lt_of_le_of_lt ((totalDegree_finsetProd _ _).trans ?_) hS
    calc ∑ τ, (transfer hlt X (P τ)).det.totalDegree ≤ ∑ _τ : ι, h * (univ.sup tl + 1) :=
          sum_le_sum fun τ _ => totalDegree_det_le _ fun i j =>
            (totalDegree_gv_le tl hd s h hlt _ _).trans
              (Nat.add_le_add_right (le_sup (mem_univ _)) 1)
      _ = Fintype.card ι * (h * (univ.sup tl + 1)) := by simp
  by_contra hall
  push Not at hall
  refine hQ0 (eq_zero_of_eval_zero_at_prod_finset Q (fun _ => S)
    (fun v => (degreeOf_le_totalDegree Q v).trans_lt hdeg) fun k hk => ?_)
  obtain ⟨τ, hτ⟩ := hall k hk
  rw [hQ, map_prod]
  exact prod_eq_zero (mem_univ τ) ((heval k τ).trans hτ)

end NetworkCoding

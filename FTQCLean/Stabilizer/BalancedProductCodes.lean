/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LiftedExpander
import FTQCLean.Stabilizer.BalancedLifted

/-!
# Breuckmann–Eberhardt balanced product codes of Cayley-graph Tanner codes

Breuckmann and Eberhardt (arXiv:2103.06309v2, §4.4, L584–585; App. A.6, L1085; primary source
arXiv:2012.09271, §§IV–VI) take the Tanner code of a Cayley graph of a finite group `G` with a
local code, let a cyclic subgroup `H = ⟨s⟩` act on it by right translation, and form the balanced
product over `H` with the cyclic repetition code of length `|H|`. They also note (§4.5, L605–607)
that the balanced product of two Cayley-graph Tanner codes over the whole (non-abelian) group has
linear rate.

The Cayley graph has vertices `G` and edges `G × J`, the edge `(x, j)` joining `x` and `t j * x`
for generators `t : J → G`; the half-edges at `x` are indexed by `J ⊕ J` (`cayleyEdge`). Right
translation by `G` commutes with it. Its quotient by a subgroup `H` acting by right translation is
a voltage graph over `H` (Gross–Tucker): vertices the left cosets `G ⧸ H`, edges `(G ⧸ H) × J`,
voltages from the chosen coset representatives (`quotEdge`, `quotVoltage`). Expanded by the
regular representation of `H`, its Tanner matrix over `𝔽₂[H]` is the Tanner matrix of the
Cayley graph, read in the coordinates `x = rep(xH) · h` (`liftA_tannerLift_quot`, with
`cosetCoord` a bijection intertwining right translation, `cosetCoord_mul`). Hence the balanced
product over `H` with the cyclic repetition code is the Panteleev–Kalachev form
`LP(T, 1 + s)` of `Stabilizer/LiftedExpander.lean`, and its parameters follow:

* `card_qubits_beCode`: `n = (|J| + r)|G|`;
* `card_le_numLogical_beCode`, `numLogical_beCode_le`: `|G ⧸ H| (|J| − r) ≤ k ≤ |G ⧸ H| (|J| + r)`,
  so `k = Θ(n / |H|)` when `|J| > r`; with `|H| = Θ(n^{1/5})` this is the review's
  `k ∈ Θ(n^{4/5})`;
* `rowWeightLe_beCode_X`, `rowWeightLe_beCode_Z`: check weights at most `2|J| + 2` and `2r + 2`.

For two Cayley-graph Tanner codes over the whole group `G` (`bouquetLift`, the Cayley graph as
the derived graph of a bouquet of `|J|` loops, `liftA_bouquetLift`), the balanced product over `G`
encodes `k ≥ (|J| − r)(|J'| − r')|G|` qubits on `n = (|J||J'| + r r')|G|`
(`card_mul_le_numLogical_cayleyBalanced`): linear rate when both local codes have rate above one
half (L605–607). The generic count is `CSSCode.card_le_numLogical_groupLiftedProduct`.

**Scope restriction (BE-16, distance):** the distance bound `d ∈ Ω(n^{3/5})` of
arXiv:2012.09271 rests on the spectral expansion of the Lubotzky–Phillips–Sarnak Cayley graphs
(the Ramanujan property, quoted) and is not formalized, nor is the choice of the family of
groups. Formalized are the construction, its identification with the balanced product, the
number of qubits, the check weights and the exact range of `k`. Recorded in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`.

**Local fix (E12):** the review says `PGL(2, q)` in App. A.6 and `PSL(2, q)` in §4.4; the
construction needs only a finite group with generators and a subgroup acting freely by right
translation, which is how it is stated here.
-/

open Finset Matrix Module LiftedExpander BalancedLifted

namespace BalancedProductCodes

variable {G : Type} [Group G]

/-! ### Cayley graphs and their quotients -/

section Cayley

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The half-edges of the Cayley graph at the vertex `x`: `inl j` lies on the edge `(x, j)` from
`x` to `t j * x`, and `inr j` on the edge `(t j⁻¹ * x, j)` from `t j⁻¹ * x` to `x`. -/
def cayleyEdge (t : J → G) (x : G) : J ⊕ J → G × J
  | .inl j => (x, j)
  | .inr j => ((t j)⁻¹ * x, j)

variable (H : Subgroup G)

/-- Coordinates `(xH, h) ↦ rep(xH) · h` on `G`, through the chosen coset representatives. -/
noncomputable def cosetCoord : (G ⧸ H) × H ≃ G where
  toFun p := p.1.out * p.2
  invFun x := (QuotientGroup.mk x,
    ⟨(QuotientGroup.mk x : G ⧸ H).out⁻¹ * x, QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩)
  left_inv := by
    rintro ⟨v, g⟩
    have hv : (QuotientGroup.mk (v.out * g) : G ⧸ H) = v := by
      rw [QuotientGroup.mk_mul_of_mem _ g.property, QuotientGroup.out_eq']
    ext
    · exact hv
    · simp only
      rw [hv, inv_mul_cancel_left]
  right_inv x := by simp

@[simp] theorem cosetCoord_apply (p : (G ⧸ H) × H) : cosetCoord H p = p.1.out * p.2 :=
  rfl

/-- The coordinates intertwine right translation by `H`. -/
theorem cosetCoord_mul (v : G ⧸ H) (g h : H) :
    cosetCoord H (v, g * h) = cosetCoord H (v, g) * h := by
  simp [mul_assoc]

/-- `u g = rep(w) η` iff `u` lies in the coset `w` and `rep(uH)⁻¹ u = η g⁻¹`. -/
theorem mul_eq_out_mul_iff (u : G) (g η : H) (w : G ⧸ H) :
    u * g = w.out * η ↔
      (QuotientGroup.mk u : G ⧸ H) = w ∧ w.out⁻¹ * u = (η : G) * (g : G)⁻¹ := by
  constructor
  · intro h
    have hw : (QuotientGroup.mk u : G ⧸ H) = w := by
      rw [← QuotientGroup.mk_mul_of_mem u g.property, h, QuotientGroup.mk_mul_of_mem _ η.property,
        QuotientGroup.out_eq']
    refine ⟨hw, ?_⟩
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
  · rintro ⟨-, h⟩
    rw [inv_mul_eq_iff_eq_mul] at h
    rw [h, mul_assoc, inv_mul_cancel_right]

/-- The voltage condition of a half-edge in coset coordinates. -/
theorem voltage_iff (u : G) (g η : H) (w : G ⧸ H) (x : H)
    (hx : (x : G) = ((QuotientGroup.mk u : G ⧸ H).out⁻¹ * u)⁻¹) :
    ((QuotientGroup.mk u : G ⧸ H) = w ∧ x = g * η⁻¹) ↔ u * g = w.out * η := by
  rw [mul_eq_out_mul_iff, Subtype.ext_iff, hx, Subgroup.coe_mul, InvMemClass.coe_inv]
  constructor
  · rintro ⟨rfl, h1⟩
    refine ⟨rfl, ?_⟩
    rw [← _root_.inv_inj, h1]
    group
  · rintro ⟨rfl, h1⟩
    refine ⟨rfl, ?_⟩
    rw [h1]
    group

/-- The edge of the quotient voltage graph at the half-edge `k` of the coset `v`. -/
noncomputable def quotEdge (t : J → G) (v : G ⧸ H) : J ⊕ J → (G ⧸ H) × J
  | .inl j => (v, j)
  | .inr j => (QuotientGroup.mk ((t j)⁻¹ * v.out), j)

/-- The voltage of the half-edge `k` of the coset `v`: trivial on `inl j`, and on `inr j` the
inverse of `rep(w)⁻¹ t_j⁻¹ rep(v)`, `w` the coset of `t_j⁻¹ rep(v)`. -/
noncomputable def quotVoltage (t : J → G) (v : G ⧸ H) : J ⊕ J → H
  | .inl _ => 1
  | .inr j => ⟨((QuotientGroup.mk ((t j)⁻¹ * v.out) : G ⧸ H).out⁻¹ * ((t j)⁻¹ * v.out))⁻¹,
      H.inv_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))⟩

variable [Fintype G] [DecidableEq G] [DecidablePred (· ∈ H)]

omit [Fintype G] in
/-- **The Cayley graph is the derived graph of its quotient voltage graph** (Gross–Tucker;
Breuckmann–Eberhardt, App. A.6, L1076–1085): the expansion over `H` of the Tanner matrix of the
quotient voltage graph is the Tanner matrix of the Cayley graph, in the coordinates
`cosetCoord`. -/
theorem liftA_tannerLift_quot {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) :
    liftA (tannerLift (quotEdge H t) (quotVoltage H t) h) =
      (tannerMatrix (cayleyEdge t) h).submatrix
        (fun p : ((G ⧸ H) × Fin r) × H => (cosetCoord H (p.1.1, p.2), p.1.2))
        (fun q : ((G ⧸ H) × J) × H => (cosetCoord H (q.1.1, q.2), q.1.2)) := by
  ext ⟨⟨v, i⟩, g⟩ ⟨⟨w, j⟩, η⟩
  simp only [liftA, Matrix.of_apply, leftRegMatrix_apply, tannerLift, tannerMatrix,
    Matrix.submatrix_apply, cosetCoord_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have key : (quotEdge H t v k = (w, j) ∧ quotVoltage H t v k = g * η⁻¹) ↔
      cayleyEdge t (v.out * g) k = (w.out * η, j) := by
    rcases k with j' | j'
    · simp only [quotEdge, quotVoltage, cayleyEdge, Prod.mk.injEq]
      rw [mul_eq_out_mul_iff, QuotientGroup.out_eq']
      constructor
      · rintro ⟨⟨rfl, rfl⟩, h1⟩
        refine ⟨⟨rfl, ?_⟩, rfl⟩
        rw [inv_mul_cancel, eq_comm, mul_inv_eq_one, eq_comm]
        rw [eq_comm, mul_inv_eq_one] at h1
        exact congrArg Subtype.val h1
      · rintro ⟨⟨rfl, h1⟩, rfl⟩
        refine ⟨⟨rfl, rfl⟩, ?_⟩
        rw [inv_mul_cancel, eq_comm, mul_inv_eq_one, eq_comm] at h1
        rw [eq_comm, mul_inv_eq_one]
        exact Subtype.ext h1
    · have e := voltage_iff H ((t j')⁻¹ * v.out) g η w (quotVoltage H t v (.inr j')) rfl
      simp only [quotEdge, cayleyEdge, Prod.mk.injEq]
      rw [← mul_assoc, ← e]
      tauto
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (key.1 h1) h2
  · exact absurd (key.2 h2) h1
  · rfl

omit [DecidableEq G] in
/-- The quotient of the Cayley graph carries two half-edges on every edge. -/
theorem card_quotEdge_le_two (t : J → G) (e : (G ⧸ H) × J) :
    (Finset.univ.filter fun q : (G ⧸ H) × (J ⊕ J) => quotEdge H t q.1 q.2 = e).card ≤ 2 := by
  obtain ⟨w, j⟩ := e
  calc (Finset.univ.filter fun q : (G ⧸ H) × (J ⊕ J) => quotEdge H t q.1 q.2 = (w, j)).card
      ≤ ({(w, .inl j), (QuotientGroup.mk (t j * w.out), .inr j)} :
          Finset ((G ⧸ H) × (J ⊕ J))).card := by
        refine Finset.card_le_card fun q hq => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton]
        obtain ⟨v, k | k⟩ := q
        · simp only [quotEdge, Prod.mk.injEq] at hq
          obtain ⟨rfl, rfl⟩ := hq
          exact Or.inl rfl
        · simp only [quotEdge, Prod.mk.injEq] at hq
          obtain ⟨hv, rfl⟩ := hq
          refine Or.inr (Prod.ext ?_ rfl)
          simp only
          rw [← QuotientGroup.out_eq' v, QuotientGroup.eq]
          rw [← QuotientGroup.out_eq' w, QuotientGroup.eq] at hv
          simpa [mul_assoc] using hv
    _ ≤ 2 := Finset.card_le_two

end Cayley

/-! ### The balanced product with the cyclic repetition code -/

section BECode

variable {J : Type} [Fintype J] [DecidableEq J] (H : Subgroup G)
variable [Fintype G] [DecidableEq G] [DecidablePred (· ∈ H)]

/-- The **Breuckmann–Eberhardt code** (arXiv:2012.09271, §IV; review §4.4, L584–585): the lifted
product, over the subgroup `H`, of the Tanner matrix of the quotient of the Cayley graph by `H`
with `1 + s`. By `beCode_eq_balancedProduct` it is the balanced product over `H` of the Tanner
code of the Cayley graph and the cyclic repetition code. -/
noncomputable def beCode {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) (s : H) :=
  pkCode (quotEdge H t) (quotVoltage H t) h s

/-- **The Breuckmann–Eberhardt code is a balanced product** (review §4.4, L575–585; App. A.6,
L1076–1085): it is, up to relabelling the qubits, the balanced product over `H` of the complex
of `liftA T` (the Tanner code of the Cayley graph, `liftA_tannerLift_quot`, with `H` acting by
right translation) and the complex of the cyclic repetition code `1 + s`. -/
theorem beCode_eq_balancedProduct {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) (s : H) :
    (actA (tannerLift (quotEdge H t) (quotVoltage H t) h)).balancedProductCSS
        (actB (fun (_ : Unit) (_ : Unit) => onePlus s)) 0 =
      (beCode H t h s).reindex (E₁ _ _).symm :=
  balancedProductCSS_eq_groupLiftedProduct _ _

omit [DecidableEq J] [DecidableEq G] in
/-- The Breuckmann–Eberhardt code has `n = (|J| + r)|G|` qubits. -/
theorem card_qubits_beCode {r : ℕ} :
    Fintype.card ((((G ⧸ H) × J) × Unit × H) ⊕ (((G ⧸ H) × Fin r) × Unit × H)) =
      (Fintype.card J + r) * Fintype.card G := by
  rw [card_qubits_pkCode, ← Fintype.card_congr (cosetCoord H)]
  simp only [Fintype.card_prod]
  ring

/-- **Rate of the Breuckmann–Eberhardt code, lower bound**: `|G ⧸ H| |J| ≤ k + |G ⧸ H| r`,
i.e. `k ≥ |G ⧸ H| (|J| − r)`. -/
theorem card_le_numLogical_beCode {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) {s : H}
    (hs : ∀ g, g ∈ Subgroup.zpowers s) :
    Fintype.card (G ⧸ H) * Fintype.card J ≤
      (beCode H t h s).toStabCode.numLogical + Fintype.card (G ⧸ H) * r := by
  have := card_sub_le_numLogical_pkCode (quotEdge H t) (quotVoltage H t) h hs
  rwa [Fintype.card_prod] at this

/-- **Rate of the Breuckmann–Eberhardt code, upper bound**: `k ≤ |G ⧸ H| (|J| + r)`, so
`k |H| ≤ n`. -/
theorem numLogical_beCode_le {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) {s : H}
    (hs : ∀ g, g ∈ Subgroup.zpowers s) :
    (beCode H t h s).toStabCode.numLogical ≤ Fintype.card (G ⧸ H) * (Fintype.card J + r) := by
  have := numLogical_pkCode (quotEdge H t) (quotVoltage H t) h hs
  rw [Fintype.card_prod] at this
  change (beCode H t h s).toStabCode.numLogical + _ = _ at this
  nlinarith

/-- `k |H| ≤ n` for the Breuckmann–Eberhardt code. -/
theorem numLogical_beCode_mul_card_le {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s) :
    (beCode H t h s).toStabCode.numLogical * Fintype.card H ≤
      (Fintype.card J + r) * Fintype.card G := by
  have h1 := numLogical_beCode_le H t h hs
  have h2 : Fintype.card (G ⧸ H) * Fintype.card H = Fintype.card G := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr (cosetCoord H)
  calc (beCode H t h s).toStabCode.numLogical * Fintype.card H
      ≤ Fintype.card (G ⧸ H) * (Fintype.card J + r) * Fintype.card H :=
        Nat.mul_le_mul_right _ h1
    _ = (Fintype.card J + r) * Fintype.card G := by rw [← h2]; ring

/-- `(|J| − r) |G| ≤ k |H|` for the Breuckmann–Eberhardt code. -/
theorem card_sub_mul_card_le_numLogical_beCode {r : ℕ} (t : J → G)
    (h : Matrix (Fin r) (J ⊕ J) F2) {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s) :
    (Fintype.card J - r) * Fintype.card G ≤
      (beCode H t h s).toStabCode.numLogical * Fintype.card H := by
  have h1 := card_le_numLogical_beCode H t h hs
  have h2 : Fintype.card (G ⧸ H) * Fintype.card H = Fintype.card G := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr (cosetCoord H)
  rw [← h2]
  have h3 : Fintype.card (G ⧸ H) * (Fintype.card J - r) ≤
      (beCode H t h s).toStabCode.numLogical := by
    rw [Nat.mul_sub]; omega
  calc (Fintype.card J - r) * (Fintype.card (G ⧸ H) * Fintype.card H)
      = Fintype.card (G ⧸ H) * (Fintype.card J - r) * Fintype.card H := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h3

/-- `X`-checks of the Breuckmann–Eberhardt code have weight at most `2|J| + 2`. -/
theorem rowWeightLe_beCode_X {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) (s : H) :
    (hX (tannerLift (quotEdge H t) (quotVoltage H t) h) s).RowWeightLe
      (2 * Fintype.card J + 2) := by
  have := rowWeightLe_pkCode_X (quotEdge H t) (quotVoltage H t) h s
  rwa [Fintype.card_sum, ← two_mul] at this

/-- `Z`-checks of the Breuckmann–Eberhardt code have weight at most `2 + 2r`. -/
theorem rowWeightLe_beCode_Z {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) (s : H) :
    (hZ (tannerLift (quotEdge H t) (quotVoltage H t) h) s).RowWeightLe (2 + 2 * r) :=
  rowWeightLe_pkCode_Z (quotEdge H t) (quotVoltage H t) h s (card_quotEdge_le_two H t)

end BECode

/-! ### Two Cayley-graph Tanner codes over the whole group -/

section TwoCayley

variable [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- **Counting bound for lifted products**: `n − (#X-checks) − (#Z-checks) ≤ k`, i.e.
`(|nA||mB| + |mA||nB|)|G| ≤ k + (|mA||mB| + |nA||nB|)|G|`, over any finite group. -/
theorem _root_.CSSCode.card_le_numLogical_groupLiftedProduct {mA nA mB nB : Type*}
    [Fintype mA] [Fintype nA] [Fintype mB] [Fintype nB]
    [DecidableEq mA] [DecidableEq nA] [DecidableEq mB] [DecidableEq nB]
    (A : mA → nA → (G → F2)) (B : mB → nB → (G → F2)) :
    (Fintype.card nA * Fintype.card mB + Fintype.card mA * Fintype.card nB) * Fintype.card G ≤
      (CSSCode.groupLiftedProduct A B).toStabCode.numLogical +
        (Fintype.card mA * Fintype.card mB + Fintype.card nA * Fintype.card nB) *
          Fintype.card G := by
  have hk := CSSCode.numLogical_ofCheck_add
    (lpHX (fun i j => leftRegMatrix (A i j)) (fun i j => rightRegMatrix (B i j)))
    (lpHZ (fun i j => leftRegMatrix (A i j)) (fun i j => rightRegMatrix (B i j)))
    (lpHX_mul_lpHZ_transpose _ _ fun i₁ j₁ i₂ j₂ =>
      leftRegMatrix_mul_rightRegMatrix (A i₁ j₁) (B i₂ j₂))
  have h1 := Matrix.rank_le_card_height
    (lpHX (fun i j => leftRegMatrix (A i j)) (fun i j => rightRegMatrix (B i j)))
  have h2 := Matrix.rank_le_card_height
    (lpHZ (fun i j => leftRegMatrix (A i j)) (fun i j => rightRegMatrix (B i j)))
  simp only [Fintype.card_sum, Fintype.card_prod] at hk h1 h2
  change (CSSCode.groupLiftedProduct A B).toStabCode.numLogical + _ + _ = _ at hk
  nlinarith

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The Tanner matrix over `𝔽₂[G]` of the Cayley graph as the derived graph of a bouquet of `|J|`
loops: one vertex, edges `J`, the loop `j` with voltages `1` and `t j` at its two ends. -/
def bouquetLift {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) :
    Unit × Fin r → J → (G → F2) :=
  tannerLift (fun (_ : Unit) k => Sum.elim id id k) (fun _ k => Sum.elim (fun _ => 1) t k) h

omit [Fintype G] in
/-- The expansion of `bouquetLift t h` is the Tanner matrix of the Cayley graph. -/
theorem liftA_bouquetLift {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) :
    liftA (bouquetLift t h) =
      (tannerMatrix (cayleyEdge t) h).submatrix
        (fun p : (Unit × Fin r) × G => (p.2, p.1.2)) (fun q : J × G => (q.2, q.1)) := by
  ext ⟨⟨⟨⟩, i⟩, x⟩ ⟨j, y⟩
  simp only [liftA, bouquetLift, Matrix.of_apply, leftRegMatrix_apply, tannerLift, tannerMatrix,
    Matrix.submatrix_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have key : (Sum.elim id id k = j ∧ Sum.elim (fun _ => (1 : G)) t k = x * y⁻¹) ↔
      cayleyEdge t x k = (y, j) := by
    rcases k with j' | j'
    · simp only [Sum.elim_inl, id, cayleyEdge, Prod.mk.injEq]
      rw [eq_comm (a := (1 : G)), mul_inv_eq_one]
      tauto
    · simp only [Sum.elim_inr, id, cayleyEdge, Prod.mk.injEq]
      rw [inv_mul_eq_iff_eq_mul, eq_comm (a := t j'), mul_inv_eq_iff_eq_mul]
      tauto
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (key.1 h1) h2
  · exact absurd (key.2 h2) h1
  · rfl

variable {J' : Type} [Fintype J'] [DecidableEq J']

omit [Group G] [Fintype G] [DecidableEq G] in
theorem sub_mul_sub_mul_le {a b r r' g k : ℕ}
    (h : (a * b + r * r') * g ≤ k + (r * b + a * r') * g) :
    (a - r) * (b - r') * g ≤ k := by
  rcases le_total r a with hra | hra
  · rcases le_total r' b with hrb | hrb
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le hra
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hrb
      simp only [Nat.add_sub_cancel_left]
      nlinarith
    · simp [Nat.sub_eq_zero_of_le hrb]
  · simp [Nat.sub_eq_zero_of_le hra]

/-- **Balanced products of two Cayley-graph Tanner codes have linear rate**
(Breuckmann–Eberhardt, review §4.5, L605–607; arXiv:2012.09271, §VI): over the whole finite group
`G`, abelian or not, the balanced product of the Tanner codes of two Cayley graphs (generators
`t : J → G`, `t' : J' → G`; local codes with `r`, `r'` checks) encodes
`k ≥ (|J| − r)(|J'| − r')|G|` logical qubits on `(|J||J'| + r r')|G|` qubits. -/
theorem card_mul_le_numLogical_cayleyBalanced {r r' : ℕ} (t : J → G) (t' : J' → G)
    (h : Matrix (Fin r) (J ⊕ J) F2) (h' : Matrix (Fin r') (J' ⊕ J') F2) :
    (Fintype.card J - r) * (Fintype.card J' - r') * Fintype.card G ≤
      ((actA (bouquetLift t h)).balancedProductCSS
        (actB (fun j p => bouquetLift t' h' p j)) 0).toStabCode.numLogical := by
  rw [numLogical_balancedProductCSS]
  have := CSSCode.card_le_numLogical_groupLiftedProduct (bouquetLift t h)
    (fun j p => bouquetLift t' h' p j)
  simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul] at this
  exact sub_mul_sub_mul_le this

end TwoCayley

end BalancedProductCodes

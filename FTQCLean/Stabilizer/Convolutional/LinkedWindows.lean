/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.TensorCodes.ProductCodes
import FTQCLean.ForMathlib.LinearAlgebra.FinrankMap
import FTQCLean.Stabilizer.CSSLogical
import FTQCLean.Stabilizer.CSSLogicalBasis
import FTQCLean.Stabilizer.Convolutional.WindowCode

/-!
# Connecting sliding windows along the checks of an outer CSS code

Replace each site by a strip with `n` layers and `b^M` states per layer.
At a designated layer for each outer bit check, enforce it separately
at every state. A phase pattern has a well-defined parity along each
strip when its inner syndrome is zero. Read these parities to test for
an outer stabilizer. The dimension is unchanged and both distances
multiply exactly. No independence or separation of the checks is needed
for these statements.
-/

open Matrix Finset Module

namespace WindowCode.Linked

abbrev Wire (V : Type*) (b M n : ℕ) := V × Site b M n

variable {V X : Type*} {b M n : ℕ}

/-- One copy of a local matrix on each wire. -/
def copies {I J : Type*} (V : Type*) [DecidableEq V] (H : Matrix I J F2) :
    Matrix (V × I) (V × J) F2 :=
  Matrix.of fun a u => if a.1 = u.1 then H a.2 u.2 else 0

/-- Enforce an outer check separately at each state of its designated layer. -/
def link (b M : ℕ) [NeZero b] (A : Matrix X V F2) (t : X → Fin n) :
    Matrix (X × State b M) (Wire V b M n) F2 :=
  Matrix.of fun a u => if u.2 = (t a.1, a.2) then A a.1 u.1 else 0

def wire (e : Wire V b M n → F2) (v : V) (q : Site b M n) := e (v, q)

variable [NeZero b] [NeZero M] [Fintype V] [DecidableEq V]

def checks (b M : ℕ) [NeZero b] [NeZero M] (A : Matrix X V F2) (t : X → Fin n) :=
  Matrix.fromRows (copies V (bit b M n)) (link b M A t)

omit [NeZero b] [NeZero M] in
theorem copies_eval {I J : Type*} [Fintype J] (H : Matrix I J F2) (a : V × I)
    (e : V × J → F2) : (copies V H *ᵥ e) a = (H *ᵥ fun j => e (a.1, j)) a.2 := by
  simp [mulVec, dotProduct, copies, Fintype.sum_prod_type, ite_mul]

omit [NeZero M] [DecidableEq V] in
theorem link_eval (A : Matrix X V F2) (t : X → Fin n) (x : X) (s : State b M)
    (e : Wire V b M n → F2) :
    (link b M A t *ᵥ e) (x, s) = ∑ v, A x v * e (v, t x, s) := by
  simp [mulVec, dotProduct, link, Fintype.sum_prod_type, ite_mul]

variable {A : Matrix X V F2} {t : X → Fin n} {e : Wire V b M n → F2}

theorem kernel :
    checks b M A t *ᵥ e = 0 ↔
      (∀ v, bit b M n *ᵥ wire e v = 0) ∧ ∀ x s, ∑ v, A x v * e (v, t x, s) = 0 := by
  rw [checks, fromRows_mulVec]
  constructor
  · intro h
    refine ⟨fun v => funext fun i => ?_, fun x s => ?_⟩
    · have hi : (copies V (bit b M n) *ᵥ e) (v, i) = 0 := congrFun h (.inl (v, i))
      rwa [copies_eval] at hi
    · exact (link_eval A t x s e).symm.trans (congrFun h (.inr (x, s)))
  · rintro ⟨hi, hx⟩
    funext q
    rcases q with ⟨v, i⟩ | ⟨x, s⟩
    · exact (copies_eval _ (v, i) e).trans (congrFun (hi v) i)
    · exact (link_eval A t x s e).trans (hx x s)

variable [NeZero n]

/-- Read the parity on layer zero in every wire. -/
def read (V : Type*) (b M n : ℕ) [NeZero b] [NeZero n] :
    (Wire V b M n → F2) →ₗ[F2] (V → F2) where
  toFun e v := ∑ s, e (v, 0, s)
  map_add' := by intros; funext v; simp [sum_add_distrib]
  map_smul' := by intros; funext v; simp [Finset.mul_sum]

omit [NeZero n] [NeZero M] [Fintype V] [DecidableEq V] in
theorem section_eval (u : Site b M n → F2) (i : Fin n) :
    sectionX b M i ⬝ᵥ u = ∑ s, u (i, s) := by
  simp [sectionX, dotProduct, Fintype.sum_prod_type_right, ite_mul]

omit [Fintype V] [DecidableEq V] in
theorem constant (u : Site b M n → F2) (hu : bit b M n *ᵥ u = 0) (i : Fin n) :
    ∑ s, u (0, s) = ∑ s, u (i, s) := by
  have hz : u ∈ (code b M n).C_X.dual := by
    rwa [code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  have he := LinearCode.mem_dual.mp hz _
    (section_reduce (section_dual 0) (section_nontrivial 0) i)
  rwa [add_dotProduct, section_eval, section_eval, add_eq_zero_iff_eq_neg, F2.neg_eq] at he

theorem read_at (h : checks b M A t *ᵥ e = 0) (v : V) (i : Fin n) :
    read V b M n e v = ∑ s, e (v, i, s) := constant (wire e v) ((kernel.mp h).1 v) i

theorem read_kernel (h : checks b M A t *ᵥ e = 0) : A *ᵥ read V b M n e = 0 := by
  funext x
  change (∑ v, A x v * read V b M n e v) = 0
  simp_rw [fun v => read_at h v (t x), mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun s _ => (kernel.mp h).2 x s

omit [NeZero b] [NeZero M] [NeZero n] [Fintype V] [DecidableEq V] in
/-- On every incident wire the selected state must agree at the check. -/
def Synced (A : Matrix X V F2) (t : X → Fin n) (u : V → Fin n → State b M) : Prop :=
  ∀ x v w, A x v ≠ 0 → A x w ≠ 0 → u v (t x) = u w (t x)

/-- A phase operator follows the chosen path in each active wire. -/
def path (u : V → Fin n → State b M) (z : V → F2) (a : Wire V b M n) :=
  z a.1 * line (u a.1) a.2

omit [NeZero M] [Fintype V] [DecidableEq V] in
@[simp] theorem read_path (u : V → Fin n → State b M) (z : V → F2) :
    read V b M n (path u z) = z := by
  funext v
  simp [read, path, line, mul_ite]

omit [NeZero n] in
theorem path_kernel {u : V → Fin n → State b M} (hu : ∀ v, Route (u v))
    (hs : Synced A t u) {z : V → F2} (hz : A *ᵥ z = 0) :
    checks b M A t *ᵥ path u z = 0 := by
  refine kernel.mpr ⟨fun v => ?_, fun x s => ?_⟩
  · have he : wire (path u z) v = z v • line (u v) := rfl
    rw [he, mulVec_smul, (hu v).kernel, smul_zero]
  by_cases ha : ∃ w, A x w ≠ 0
  · obtain ⟨w, hw⟩ := ha
    have he : ∑ v, A x v * path u z (v, t x, s) =
        (A *ᵥ z) x * line (u w) (t x, s) := by
      rw [mulVec, dotProduct, sum_mul]
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : A x v = 0
      · simp [hv]
      · simp only [path, line, hs x v w hv hw, mul_assoc]
    rw [he, hz, Pi.zero_apply, zero_mul]
  · push Not at ha
    simp [ha]

variable {C : CSSCode V}

/-- The phase stabilizers are the zero-syndrome words whose wire
parities give outer phase stabilizers. -/
def linked (b M : ℕ) [NeZero b] [NeZero M] (C : CSSCode V) (A : Matrix X V F2) (t : X → Fin n) :
    CSSCode (Wire V b M n) where
  C_X := LinearCode.ofGenerator (checks b M A t)
  C_Z := (LinearCode.ofGenerator (checks b M A t)).dual ⊓ C.C_Z.comap (read V b M n)
  orth := fun _ hx => LinearCode.mem_dual.mpr fun _ hz => by
    rw [dotProduct_comm]
    exact LinearCode.mem_dual.mp hz.1 _ hx

theorem dual : e ∈ (linked b M C A t).C_X.dual ↔ checks b M A t *ᵥ e = 0 := by
  rw [linked, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]

theorem phase_mem :
    e ∈ (linked b M C A t).C_Z ↔ checks b M A t *ᵥ e = 0 ∧ read V b M n e ∈ C.C_Z :=
  and_congr_left' (dual (C := C))

omit [DecidableEq V] in
theorem outer_dual (hA : LinearCode.ofGenerator A = C.C_X) {z : V → F2} :
    z ∈ C.C_X.dual ↔ A *ᵥ z = 0 := by
  rw [← hA, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]

/-- A lift at the same state in every layer of an active wire. -/
def straight (n : ℕ) (s : State b M) (z : V → F2) :=
  path (n := n) (fun _ => fun _ => s) z

omit [Fintype V] [DecidableEq V] [NeZero M] in
@[simp] theorem read_straight (s : State b M) (z : V → F2) :
    read V b M n (straight n s z) = z := read_path _ _

theorem straight_dual (hA : LinearCode.ofGenerator A = C.C_X)
    {z : V → F2} (hz : z ∈ C.C_X.dual) (s : State b M) :
    straight n s z ∈ (linked b M C A t).C_X.dual :=
  dual.mpr (path_kernel (fun _ => fixed _) (fun _ _ _ _ _ => rfl) ((outer_dual hA).mp hz))

theorem straight_mem (hA : LinearCode.ofGenerator A = C.C_X)
    {z : V → F2} (hz : z ∈ C.C_Z) (s : State b M) :
    straight n s z ∈ (linked b M C A t).C_Z :=
  ⟨straight_dual hA (C.C_Z_le_C_X_dual hz) s, show read V b M n (straight n s z) ∈ C.C_Z
    from by rwa [read_straight]⟩

theorem read_dual (hA : LinearCode.ofGenerator A = C.C_X)
    (he : e ∈ (linked b M C A t).C_X.dual) : read V b M n e ∈ C.C_X.dual :=
  (outer_dual hA).mpr (read_kernel (dual.mp he))

/-- The lift of the readout represents the same phase class. -/
theorem reduce (hA : LinearCode.ofGenerator A = C.C_X)
    (he : e ∈ (linked b M C A t).C_X.dual) (s : State b M) :
    e + straight n s (read V b M n e) ∈ (linked b M C A t).C_Z := by
  refine ⟨Submodule.add_mem _ he (straight_dual hA (read_dual hA he) s), ?_⟩
  change read V b M n (e + straight n s _) ∈ C.C_Z
  rw [map_add, read_straight, F2.vec_add_self]
  exact C.C_Z.zero_mem

/-- Every linked code has exactly the number of logical qubits of
the outer code. -/
theorem numLogical (hA : LinearCode.ofGenerator A = C.C_X) :
    (linked b M C A t).toStabCode.numLogical = C.toStabCode.numLogical := by
  let G := linked b M C A t
  let f := read V b M n
  have h1 : G.C_X.dual.map f = C.C_X.dual := by
    refine le_antisymm ?_ fun z hz => ⟨straight n 0 z, straight_dual hA hz _, read_straight _ _⟩
    rintro _ ⟨u, hu, rfl⟩
    exact read_dual hA hu
  have h2 : G.C_Z.map f = C.C_Z := by
    refine le_antisymm ?_ fun z hz => ⟨straight n 0 z, straight_mem hA hz _, read_straight _ _⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hu.2
  have h3 : G.C_X.dual ⊓ LinearMap.ker f = G.C_Z ⊓ LinearMap.ker f := by
    refine le_antisymm (fun u hu => ⟨⟨hu.1, ?_⟩, hu.2⟩) (inf_le_inf G.C_Z_le_C_X_dual le_rfl)
    change f u ∈ C.C_Z
    rw [LinearMap.mem_ker.mp hu.2]
    exact C.C_Z.zero_mem
  have h4 := G.C_X.dual.finrank_map_add_finrank_inf_ker f
  have h5 := G.C_Z.finrank_map_add_finrank_inf_ker f
  rw [h1, h3] at h4
  rw [h2] at h5
  have := LinearCode.finrank_dual_add_finrank G.C_X
  have := LinearCode.finrank_dual_add_finrank C.C_X
  have := C.numLogical_toStabCode_add
  have := G.numLogical_toStabCode_add
  change G.toStabCode.numLogical = _
  omega

/-- A transverse bit operator. -/
def cross (b M n : ℕ) [NeZero n] (x : V → F2) :=
  LinearCode.tensor x (sectionX b M (0 : Fin n))

omit [NeZero M] [DecidableEq V] in
theorem cross_dot (x : V → F2) (z : Wire V b M n → F2) :
    cross b M n x ⬝ᵥ z = x ⬝ᵥ read V b M n z := by
  simp only [cross, dotProduct, Fintype.sum_prod_type, LinearCode.tensor, read,
    LinearMap.coe_mk, AddHom.coe_mk, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  simp [sectionX, mul_ite, ite_mul]

theorem cross_dual {x : V → F2} (hx : x ∈ C.C_Z.dual) :
    cross b M n x ∈ (linked b M C A t).C_Z.dual := by
  refine LinearCode.mem_dual.mpr fun z hz => ?_
  rw [dotProduct_comm, cross_dot, dotProduct_comm]
  exact LinearCode.mem_dual.mp hx _ ((phase_mem.mp hz).2)

theorem basis (hA : LinearCode.ofGenerator A = C.C_X) {K : Type*} [Fintype K]
    {lx lz : K → V → F2} (h : C.IsLogicalBasis lx lz) (s : State b M) :
    (linked b M C A t).IsLogicalBasis (fun i => cross b M n (lx i))
      (fun i => straight n s (lz i)) := by
  refine ⟨fun i => cross_dual (h.lx_mem i), fun i => straight_dual hA (h.lz_mem i) _,
    fun i => ?_, fun i j hij => ?_, h.card_eq.trans (numLogical hA).symm⟩
  · rw [cross_dot, read_straight, h.dotProduct_self]
  · rw [cross_dot, read_straight, h.dotProduct_of_ne i j hij]

/-! ## Exact distances -/

theorem weight_read (he : checks b M A t *ᵥ e = 0) :
    hammingNorm (read V b M n e) * n ≤ hammingNorm e := by
  have heq : hammingNorm e = ∑ v, hammingNorm (wire e v) := by
    rw [hammingNorm, card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => (card_filter _ _).symm
  rw [heq, hammingNorm, card_filter, sum_mul]
  refine sum_le_sum fun v _ => ?_
  by_cases hv : read V b M n e v = 0
  · simp [hv]
  rw [ite_eq_left hv, one_mul]
  by_contra! h
  have hw : wire e v ∈ (code b M n).C_X.dual := by
    rw [code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    exact (kernel.mp he).1 v
  have hz := LinearCode.mem_dual.mp (section_dual (0 : Fin n)) _ (zDist _ hw h)
  rw [dotProduct_comm, section_eval] at hz
  exact hv hz

omit [NeZero M] [DecidableEq V] [NeZero n] in
theorem weight_straight (n : ℕ) (s : State b M) (z : V → F2) :
    hammingNorm (straight n s z) = hammingNorm z * n := by
  change hammingNorm (LinearCode.tensor z (line (fun _ : Fin n => s))) = _
  rw [LinearCode.hammingNorm_tensor, weight_line]

theorem zDistance (hA : LinearCode.ofGenerator A = C.C_X) :
    (linked b M C A t).zDistance = C.zDistance * n := by
  apply le_antisymm
  · unfold CSSCode.zDistance
    rw [ENat.iInf_mul_of_ne (by exact_mod_cast NeZero.ne n : (n : ℕ∞) ≠ 0)]
    refine le_iInf fun ⟨z, hz, hn⟩ => ?_
    have hw : straight n (0 : State b M) z ∉ (linked b M C A t).C_Z := fun h => hn
      (by simpa only [read_straight] using (phase_mem.mp h).2)
    have hu := CSSCode.zDistance_le (straight_dual hA hz _) hw
    rwa [weight_straight, Nat.cast_mul] at hu
  · refine le_iInf fun ⟨e, he, hn⟩ => ?_
    have hz := CSSCode.zDistance_le (read_dual hA he)
      (fun h => hn ((phase_mem.mpr ⟨dual.mp he, h⟩)))
    exact (mul_le_mul_left hz _).trans (by
      rw [← Nat.cast_mul]
      exact_mod_cast weight_read (dual.mp he))

/-- Read the conjugate operator along a constant path on every wire. -/
def along (e : Wire V b M n → F2) (s : State b M) (v : V) := ∑ i, e (v, i, s)

omit [NeZero n] [NeZero M] [DecidableEq V] in
theorem straight_dot (s : State b M) (z : V → F2) (x : Wire V b M n → F2) :
    straight n s z ⬝ᵥ x = z ⬝ᵥ along x s := by
  simp [dotProduct, straight, path, line, along, Fintype.sum_prod_type, mul_ite, ite_mul, mul_sum]

theorem along_dual (hA : LinearCode.ofGenerator A = C.C_X)
    (hx : e ∈ (linked b M C A t).C_Z.dual) (s : State b M) : along e s ∈ C.C_Z.dual := by
  refine LinearCode.mem_dual.mpr fun z hz => ?_
  rw [← straight_dot]
  exact LinearCode.mem_dual.mp hx _ (straight_mem hA hz s)

theorem along_trivial (hA : LinearCode.ofGenerator A = C.C_X)
    (hx : e ∈ (linked b M C A t).C_Z.dual) {s : State b M}
    (hs : along e s ∈ C.C_X) : e ∈ (linked b M C A t).C_X := by
  rw [← LinearCode.dual_dual (linked b M C A t).C_X, LinearCode.mem_dual]
  intro z hz
  have hh := LinearCode.mem_dual.mp hx _ (reduce hA hz s)
  rw [add_dotProduct, straight_dot, dotProduct_comm (read V b M n z),
    LinearCode.mem_dual.mp (read_dual hA hz) _ hs, add_zero] at hh
  exact hh

omit [NeZero n] [NeZero M] [DecidableEq V] in
theorem weight_along (x : Wire V b M n → F2) :
    ∑ s, hammingNorm (along x s) ≤ hammingNorm x := by
  simp only [hammingNorm, card_filter]
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_le_sum fun v _ => ?_
  rw [Fintype.sum_prod_type_right]
  refine sum_le_sum fun s _ => ?_
  split
  · rename_i h
    rw [← card_filter]
    refine card_pos.mpr ?_
    by_contra he
    exact h (sum_eq_zero fun i _ => by
      by_contra hi
      exact he ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
  · exact Nat.zero_le _

theorem cross_trivial (hA : LinearCode.ofGenerator A = C.C_X)
    {x : V → F2} (hx : cross b M n x ∈ (linked b M C A t).C_X) : x ∈ C.C_X := by
  rw [← LinearCode.dual_dual C.C_X, LinearCode.mem_dual]
  intro z hz
  have hh := LinearCode.mem_dual.mp
    (straight_dual (t := t) hA hz (0 : State b M)) _ hx
  rwa [cross_dot, read_straight, dotProduct_comm] at hh

theorem xDistance (hA : LinearCode.ofGenerator A = C.C_X) :
    (linked b M C A t).xDistance = C.xDistance * ↑(b ^ M : ℕ) := by
  apply le_antisymm
  · unfold CSSCode.xDistance
    rw [ENat.iInf_mul_of_ne (by have := NeZero.pos b; positivity : (↑(b ^ M : ℕ) : ℕ∞) ≠ 0)]
    refine le_iInf fun ⟨x, hx, hn⟩ => ?_
    have h := CSSCode.xDistance_le (cross_dual (b := b) (M := M) (t := t) (A := A) hx)
      (fun he => hn (cross_trivial hA he))
    rwa [cross, LinearCode.hammingNorm_tensor, weight_section, Nat.cast_mul] at h
  · refine le_iInf fun ⟨x, hx, hn⟩ => ?_
    calc
      _ = ∑ _ : State b M, C.xDistance := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
        simp [State, ZMod.card]
      _ ≤ ∑ s : State b M, (hammingNorm (along x s) : ℕ∞) :=
        sum_le_sum fun s _ => CSSCode.xDistance_le (along_dual hA hx s)
          fun he => hn (along_trivial hA hx he)
      _ ≤ _ := by rw [← Nat.cast_sum]; exact_mod_cast weight_along x

/-! ## Check weights -/

theorem copies_rows {I J : Type*} [Fintype J] {H : Matrix I J F2} {r : ℕ}
    (h : H.RowWeightLe r) : (copies V H).RowWeightLe r := by
  rintro ⟨v, i⟩
  have he : hammingNorm ((copies V H).row (v, i)) = hammingNorm (H.row i) := by
    rw [hammingNorm, card_filter, Fintype.sum_prod_type_right, hammingNorm, card_filter]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single v]
    · by_cases h0 : H i j = 0 <;> simp [copies, h0]
    · intro u _ hu
      simp [copies, hu.symm]
    · simp
  exact he.trans_le (h i)

theorem copies_cols {I J : Type*} [Fintype I] {H : Matrix I J F2} {r : ℕ}
    (h : H.ColWeightLe r) : (copies V H).ColWeightLe r := by
  rintro ⟨v, j⟩
  have he : hammingNorm ((copies V H).col (v, j)) = hammingNorm (H.col j) := by
    rw [hammingNorm, card_filter, Fintype.sum_prod_type_right, hammingNorm, card_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single v]
    · by_cases h0 : H i j = 0 <;> simp [copies, h0]
    · intro u _ hu
      simp [copies, hu]
    · simp
  exact he.trans_le (h j)

omit [NeZero M] [NeZero n] [DecidableEq V] in
theorem link_rows {r : ℕ} (h : A.RowWeightLe r) : (link b M A t).RowWeightLe r := by
  rintro ⟨x, s⟩
  refine le_trans ?_ (h x)
  rw [hammingNorm, card_filter, Fintype.sum_prod_type, hammingNorm, card_filter]
  refine sum_le_sum fun v _ => ?_
  rw [sum_eq_single (t x, s)]
  · by_cases h0 : A x v = 0 <;> simp [link, h0]
  · intro u _ hu
    simp [link, hu]
  · simp

omit [NeZero M] [NeZero n] [DecidableEq V] [Fintype V] in
theorem link_cols [Fintype X] {r : ℕ} (h : A.ColWeightLe r) :
    (link b M A t).ColWeightLe r := by
  rintro ⟨v, i, s⟩
  refine le_trans ?_ (h v)
  rw [hammingNorm, card_filter, Fintype.sum_prod_type, hammingNorm, card_filter]
  refine sum_le_sum fun x _ => ?_
  rw [sum_eq_single s]
  · by_cases hi : i = t x <;> by_cases h0 : A x v = 0 <;> simp [link, hi, h0]
  · intro u _ hu
    simp [link, hu.symm]
  · simp

omit [NeZero n] in
theorem checks_rows {r : ℕ} (h : A.RowWeightLe r) :
    (checks b M A t).RowWeightLe (max (2 * b) r) := by
  rintro (a | a)
  · exact (copies_rows (V := V) (bit_rows (M := M) (n := n)) a).trans (le_max_left _ _)
  · exact (link_rows h a).trans (le_max_right _ _)

omit [NeZero n] in
theorem checks_cols [Fintype X] {r : ℕ} (h : A.ColWeightLe r) :
    (checks b M A t).ColWeightLe (2 + r) := by
  intro a
  have he : (checks b M A t).col a =
      Sum.elim ((copies V (bit b M n)).col a) ((link b M A t).col a) := by
    funext i; cases i <;> rfl
  rw [he, F2.hammingNorm_sumElim]
  exact Nat.add_le_add (copies_cols bit_cols a) (link_cols h a)

end WindowCode.Linked

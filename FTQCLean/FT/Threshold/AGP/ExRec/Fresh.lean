/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.ExRec.LeadingEC
import FTQCLean.FT.Tower.CSS.Circuits.PauliLocality

/-!
# The ancilla blocks of an exRec of `FT(C)` are fresh

In the simulation `FT(C)` (`AGP.Compile.ft`) the EC gadget of a link `k` runs in the part replacing
the producer `l` of `k`, right after the gadget of `l`; the gadget of a preparation `j` has its own
verifier block. Before these, no location of `FT(C)` acts on their ancilla blocks
(`AGP.Compile.notMem_supp_eb`, `AGP.Compile.notMem_supp_gb`): the gadgets act on the data blocks
of their qubits and on their own verifier blocks, and the EC gadgets of the other links on the data
blocks and on their own ancilla blocks. So the ancilla blocks still hold their initial values
(`AGP.Compile.run_eb_eq`, `AGP.Compile.run_gb_eq`), zero in a run from the zero state, as in the
run of the certificate of the exRec, whose input error sits on its data blocks only.

## Main statements

* `AGP.Compile.notMem_supp_eb`, `AGP.Compile.run_eb_eq`: the ancilla blocks of an EC gadget.
* `AGP.Compile.notMem_supp_gb`, `AGP.Compile.run_gb_eq`: the verifier block of a gadget.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Section 14.7.4.
-/

namespace AGP

namespace Compile

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}
  (β : L → Bool) (zf : CSSTower.Lnk P → Bool)

/-- A gadget acts on no ancilla block of an EC gadget. -/
theorem gadProg_ne_eb {j : L} {op : CSSTower.Op Q} (hj : P.lookup j = some op)
    {y : Site P × CSSTower.Op (CSSTower.FQ P)} (hy : y ∈ gadProg P β zf j)
    {a : CSSTower.FQ P} (ha : a ∈ y.2.supp) (k : CSSTower.Lnk P) (h : Bool) (c : Fin 3) :
    a.1 ≠ CSSTower.eb k h c := by
  rcases gadProg_footprint β zf hj hy ha with ⟨c', hc⟩ | ⟨q, -, hq⟩
  · rw [hc]
    simp [CSSTower.eb, CSSTower.gb]
  · rw [hq]
    simp [CSSTower.eb]

/-- **The ancilla blocks of an EC gadget are fresh**: up to the gadget of the producer `P[i]` of
the link `k`, no location of `FT(C)` acts on the ancilla blocks of the EC gadget of `k`. -/
theorem notMem_supp_eb (hP : (P.map Prod.fst).Nodup) (k : CSSTower.Lnk P) {i : ℕ}
    (hi : i < P.length) (hk : P[i].1 = k.val.1) {y : Site P × CSSTower.Op (CSSTower.FQ P)}
    (hy : y ∈ prefixProg P β zf i ++ gadProg P β zf k.val.1) {a : CSSTower.FQ P}
    (ha : a ∈ y.2.supp) (h : Bool) (c : Fin 3) : a.1 ≠ CSSTower.eb k h c := by
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
    have hxP : x ∈ P := List.mem_of_mem_take hx
    rcases List.mem_append.mp hy with hy | hy
    · exact gadProg_ne_eb β zf (lookup_eq_of_mem hP hxP) hy ha k h c
    · obtain ⟨k', hk', -, hy⟩ := mem_trailingECs_ecProg β zf hy
      rcases ecProg_footprint β zf hy ha with he | ⟨h', c', he⟩
      · rw [he]
        simp [CSSTower.eb]
      · rw [he]
        intro heq
        simp only [CSSTower.eb, Sum.inr.injEq, Prod.mk.injEq] at heq
        refine notMem_take hP hi ?_
        rw [hk, ← heq.1, hk']
        exact List.mem_map_of_mem hx
  · rw [← hk] at hy
    exact gadProg_ne_eb β zf (lookup_eq_of_mem hP (List.getElem_mem hi)) hy ha k h c

/-- **The verifier block of a gadget is fresh**: before the part replacing `P[i]`, no location of
`FT(C)` acts on the verifier block of the gadget of `P[i]`. -/
theorem notMem_supp_gb (hP : (P.map Prod.fst).Nodup) {i : ℕ} (hi : i < P.length)
    {y : Site P × CSSTower.Op (CSSTower.FQ P)} (hy : y ∈ prefixProg P β zf i)
    {a : CSSTower.FQ P} (ha : a ∈ y.2.supp) (c : Fin 3) : a.1 ≠ CSSTower.gb P[i].1 c := by
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
  have hxP : x ∈ P := List.mem_of_mem_take hx
  rcases List.mem_append.mp hy with hy | hy
  · rcases gadProg_footprint β zf (lookup_eq_of_mem hP hxP) hy ha with ⟨c', hc⟩ | ⟨q, -, hq⟩
    · rw [hc]
      intro heq
      simp only [CSSTower.gb, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at heq
      refine notMem_take hP hi ?_
      rw [← heq.1]
      exact List.mem_map_of_mem hx
    · rw [hq]
      simp [CSSTower.gb]
  · obtain ⟨k', -, -, hy⟩ := mem_trailingECs_ecProg β zf hy
    rcases ecProg_footprint β zf hy ha with he | ⟨h', c', he⟩
    · rw [he]
      simp [CSSTower.gb]
    · rw [he]
      simp [CSSTower.eb, CSSTower.gb]

/-- **The ancilla blocks of an EC gadget keep their initial values** up to the gadget of the
producer of its link. -/
theorem run_eb_eq (hP : (P.map Prod.fst).Nodup) (k : CSSTower.Lnk P) {i : ℕ} (hi : i < P.length)
    (hk : P[i].1 = k.val.1) (β' : Site P → Bool) (G : Site P → CSSTower.PF) (ω : Site P → Bool)
    (s : CSSTower.PSt (CSSTower.FQ P) (Site P)) (h : Bool) (c : Fin 3) (n : Fin 7) :
    (CSSTower.run β' (prefixProg P β zf i ++ gadProg P β zf k.val.1) G ω s).v
      (CSSTower.eb k h c, n) = s.v (CSSTower.eb k h c, n) :=
  CSSTower.run_v_of_notMem (fun _ hy ha => notMem_supp_eb β zf hP k hi hk hy ha h c rfl) s

/-- **The verifier block of a gadget keeps its initial value** before the part replacing its
location. -/
theorem run_gb_eq (hP : (P.map Prod.fst).Nodup) {i : ℕ} (hi : i < P.length)
    (β' : Site P → Bool) (G : Site P → CSSTower.PF) (ω : Site P → Bool)
    (s : CSSTower.PSt (CSSTower.FQ P) (Site P)) (c : Fin 3) (n : Fin 7) :
    (CSSTower.run β' (prefixProg P β zf i) G ω s).v (CSSTower.gb P[i].1 c, n) =
      s.v (CSSTower.gb P[i].1 c, n) :=
  CSSTower.run_v_of_notMem (fun _ hy ha => notMem_supp_gb β zf hP hi hy ha c rfl) s

end Compile

end AGP

import ResidualSemanticSupportSplitDecodeNative
import ResidualSemanticSupportMatchedBatches

namespace CanonicalResidual.SemanticSupport.SplitDecode

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.BitString Finset
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (nameFormula)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BlindTriples (read_word)

section Names

variable {E : Type*}

private noncomputable def scope (name : E ↪ Nat) (s : Finset E) : List Nat := s.toList.map name

private theorem scope_nodup (name : E ↪ Nat) (s : Finset E) : (scope name s).Nodup :=
  s.nodup_toList.map name.injective

private theorem scope_parity (name : E ↪ Nat) (s : Finset E) (a : Nat → Bool) :
    wordParity ((scope name s).map a) = parityOn s (a ∘ name) := by
  simp [scope,wordParity_eq_sum,parityOn_eq_sum,List.map_map]

private theorem encoded_names (name : E ↪ Nat) (s : Finset E) (y : E → Bool) :
    ParityCatalog.names ((Clause.exclude s y).relabel name) = scope name s := by
  have row : ((Clause.exclude s y).relabel name).map Prod.fst = scope name s := by
    simp [Clause.exclude,Clause.relabel,scope,List.map_map,Function.comp_def]
  rw [ParityCatalog.names,row,List.dedup_eq_self.mpr (scope_nodup name s)]

private theorem encoded_fit (name : E ↪ Nat) (s : Finset E) (y : E → Bool) :
    ParityCatalog.fitsScope (scope name s) ((Clause.exclude s y).relabel name) = true := by
  have literal (v : Nat) (b : Bool) : (v,b) ∈ (Clause.exclude s y).relabel name ↔
      ∃ e ∈ s, name e = v ∧ b = !y e := by
    constructor
    · intro hit
      obtain ⟨⟨e,sign⟩,hm,eq⟩ := List.mem_map.mp hit
      obtain ⟨hs,hb⟩ := Clause.mem_exclude.mp hm
      obtain ⟨hn,hsgn⟩ := Prod.mk.inj eq
      exact ⟨e,hs,hn,hsgn.symm.trans hb⟩
    · rintro ⟨e,he,hn,hs⟩
      exact List.mem_map.mpr ⟨(e,b),Clause.mem_exclude.mpr ⟨he,hs⟩,Prod.ext hn rfl⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
  · rintro ⟨v,b⟩ hl
    obtain ⟨e,he,rfl,_⟩ := (literal v b).mp hl
    exact List.contains_iff_mem.mpr (List.mem_map_of_mem (Finset.mem_toList.mpr he))
  · intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    have sign (b : Bool) : (name e,b) ∈ (Clause.exclude s y).relabel name ↔ b = !y e := by
      rw [literal]
      constructor
      · rintro ⟨d,_,hn,hb⟩
        exact (name.injective hn) ▸ hb
      · exact fun hb => ⟨e,Finset.mem_toList.mp he,rfl,hb⟩
    cases h : y e <;> simp [sign,h]

variable [DecidableEq E]

private theorem excluded_charge (s : Finset E) (c : Bool) (y : E → Bool)
    (hr : Clause.exclude s y ∈ CNF.parityOnEq s c) : parityOn s y = !c := by
  have no : parityOn s y ≠ c := by
    intro he
    have model := (CNF.eval_parityOnEq_eq_true_iff s c y).mpr he
    obtain ⟨e,_,diff⟩ := (Clause.eval_exclude_eq_true_iff s y y).mp
      ((CNF.eval_eq_true_iff y _).mp model _ hr)
    exact diff rfl
  cases c <;> cases hp : parityOn s y <;> simp_all

private theorem complete_encoded (f : CNF Nat) (name : E ↪ Nat) (s : Finset E) (c : Bool)
    (nonempty : s.Nonempty) (inside : (CNF.parityOnEq s c).relabel name ⊆ f) :
    ParityCatalog.complete f (scope name s) (!c) = true := by
  apply (ParityCatalog.complete_iff _ _ _).mpr
  refine ⟨?_,fun w hw => ?_⟩
  · obtain ⟨e,he⟩ := nonempty
    have live : name e ∈ scope name s := List.mem_map_of_mem (Finset.mem_toList.mpr he)
    intro empty
    rw [empty] at live
    exact List.not_mem_nil live
  · obtain ⟨len,tag⟩ := (ParityCatalog.mem_parityWords _ _ _).mp hw
    let a := SAT.assignment (nameFormula (scope name s)) w
    have aligned : (scope name s).map a = w := read_word (scope_nodup name s) len
    have no : ¬∀ r ∈ CNF.parityOnEq s c, r.eval (a ∘ name) = true := by
      intro h
      have sat := (CNF.eval_eq_true_iff (a ∘ name) _).mpr h
      have same := (CNF.eval_parityOnEq_eq_true_iff s c _).mp sat
      rw [← scope_parity,aligned,tag] at same
      cases c <;> contradiction
    push Not at no
    obtain ⟨r,hr,hbad⟩ := no
    obtain ⟨y,rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hr
    let row := (Clause.exclude s y).relabel name
    have bad : row.eval a = false :=
      (Clause.eval_relabel (name : E → Nat) a _).trans (Bool.eq_false_iff.mpr hbad)
    have whereRow : row ∈ f := inside (List.mem_map_of_mem hr)
    have fit := encoded_fit name s y
    have fp := (ParityCatalog.fingerprint_exact fit a).mp bad
    exact (ParityCatalog.mem_forbidden f _ _ w).mpr ⟨tag,row,whereRow,fit,fp.symm.trans aligned⟩

private theorem encoded_row_covered (f : CNF Nat) (name : E ↪ Nat) (s : Finset E) (c : Bool)
    (nonempty : s.Nonempty) (inside : (CNF.parityOnEq s c).relabel name ⊆ f)
    {r : Clause E} (hr : r ∈ CNF.parityOnEq s c) : r.relabel name ∉ ParityCatalog.residue f := by
  obtain ⟨y,rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hr
  let row := (Clause.exclude s y).relabel name
  have key : (scope name s,!c) ∈ ParityCatalog.selected f := by
    rw [← encoded_names name s y]
    apply ParityCatalog.selected_of_scope (inside (List.mem_map_of_mem hr))
    rw [encoded_names name s y]
    exact complete_encoded f name s c nonempty inside
  let a := Function.extend name y (fun _ => false)
  have aligned : a ∘ name = y := Function.extend_comp name.injective _ _
  have bad : row.eval a = false := by
    rw [Clause.eval_relabel,aligned]
    apply Bool.eq_false_iff.mpr
    simp [Clause.eval_exclude_eq_true_iff]
  have fit := encoded_fit name s y
  have tag : wordParity (ParityCatalog.fingerprint (scope name s) row) = !c := by
    rw [← (ParityCatalog.fingerprint_exact fit a).mp bad,scope_parity,aligned]
    exact excluded_charge s c y hr
  have covered : ((ParityCatalog.selected f).any fun q => ParityCatalog.excludes q row) = true :=
    List.any_eq_true.mpr ⟨_,key,Bool.and_eq_true_iff.mpr ⟨fit,beq_iff_eq.mpr tag⟩⟩
  intro remains
  have kept := (List.mem_filter.mp remains).2
  change (!((ParityCatalog.selected f).any fun q => ParityCatalog.excludes q row)) = true at kept
  rw [covered] at kept
  contradiction

theorem attempt_named_parityBlocks (name : E ↪ Nat) (bs : List (Finset E × Bool)) :
    ∃ b, ParityCatalog.attempt (CNF.relabel name (bs.flatMap fun p => CNF.parityOnEq p.1 p.2)) = some b := by
  let f := CNF.relabel name (bs.flatMap fun p => CNF.parityOnEq p.1 p.2)
  change ∃ b, ParityCatalog.attempt f = some b
  by_cases empty : f.any List.isEmpty = true
  · exact ⟨false,by simp [ParityCatalog.attempt,empty]⟩
  · have clear : ParityCatalog.residue f = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r hr
      obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
      obtain ⟨p,hp,used⟩ := List.mem_flatMap.mp hrow
      have nonempty : p.1.Nonempty := by
        by_contra h
        have hz : p.1.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
        have len := CNF.length_of_mem_parityOnEq used
        have nil : row = [] := List.length_eq_zero_iff.mp (len.trans hz)
        have yes : f.any List.isEmpty = true :=
          List.any_eq_true.mpr ⟨row.relabel name,List.mem_map_of_mem hrow,by simp [nil,Clause.relabel]⟩
        exact empty yes
      have inside : (CNF.parityOnEq p.1 p.2).relabel name ⊆ f := by
        intro q hq
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
        exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨p,hp,hd⟩)
      exact encoded_row_covered f name p.1 p.2 nonempty inside used hr
    cases solve : XORSAT.solve (ParityCatalog.extract f) <;>
      simp [ParityCatalog.attempt,empty,solve,clear]

end Names

theorem attempt_tseitin {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (charge : V → Bool) (name : E ↪ Nat)
    (connected : (Multigraph.toSimpleGraph ends).Connected) :
    attempt (toThreeSAT ((CNF.tseitinFormula ends charge).relabel name)) =
      some (!(parityOn univ charge)) := by
  let bs := (univ : Finset V).toList.map fun v => (Multigraph.incidence ends v,charge v)
  have form : (bs.flatMap fun p => CNF.parityOnEq p.1 p.2) = CNF.tseitinFormula ends charge := by
    simp [bs,CNF.tseitinFormula,List.flatMap_map]
  obtain ⟨b,ans⟩ := attempt_named_parityBlocks name bs
  rw [form] at ans
  have found := (attempt_roundtrip ((CNF.tseitinFormula ends charge).relabel name)).trans ans
  have sound := (ParityCatalog.attempt_sound ans).trans (CNF.satisfiable_relabel name.injective _)
  have same := sound.trans (CNF.satisfiable_tseitinFormula_iff connected)
  have ansBit : b = !(parityOn univ charge) := by
    cases b <;> cases h : parityOn univ charge <;> simp_all
  rw [found,ansBit]

theorem attempt_expander (n : Nat) (two : 2 ≤ n) (charge : Fin n → Bool)
    (name : (RotationMap.expander (Fin n)).edges ↪ Nat) :
    let g := RotationMap.expander (Fin n)
    attempt (toThreeSAT ((CNF.tseitinFormula g.edgeEnds charge).relabel name)) =
      some (!(parityOn univ charge)) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr two
  let g := RotationMap.expander (Fin n)
  have lower : (1:ℝ)/6000 ≤ g.edgeExpansion := RotationMap.le_edgeExpansion_expander (Fin n)
  have connected : (Multigraph.toSimpleGraph g.edgeEnds).Connected := by
    rw [g.toSimpleGraph_edgeEnds]
    exact g.connected_toSimpleGraph_of_edgeExpansion_pos (lt_of_lt_of_le (by norm_num) lower)
  exact attempt_tseitin g.edgeEnds charge name connected

private def orderedControl : CNF Nat := toThreeSAT (ParityCatalog.block [4,1,9,2] false)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The exact inverse needs the order of the rows. Local single-pair elimination can still
handle this reversed instance. -/
theorem reordered_split_control :
    attempt orderedControl = some true ∧ checkedRecover orderedControl.reverse = none ∧
      ParityCatalog.attemptSplit orderedControl.reverse = some true := by
  decide

private def disjunctionControl : CNF Nat := [[(4,true),(1,true),(9,true),(2,true)]]

theorem recovered_disjunction_control :
    checkedRecover (toThreeSAT disjunctionControl) = some disjunctionControl ∧
    attempt (toThreeSAT disjunctionControl) = none ∧
    toThreeSAT disjunctionControl ∈ ThreeSAT := by
  refine ⟨checkedRecover_roundtrip _,by decide,(mem_ThreeSAT_toThreeSAT_iff _).mpr ?_⟩
  exact ⟨fun _ => true,by decide⟩

end CanonicalResidual.SemanticSupport.SplitDecode

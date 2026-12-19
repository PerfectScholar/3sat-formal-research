import ResidualPhaseComponentDiscover

namespace CanonicalResidual.ProjectionWidth.Component

open Cslib.Logic.PL
open Unate (Phases)

set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

private def eqBlock (x y : Nat) : CNF Nat :=
  [[(x,false),(y,true)],[(y,false),(x,true)]]

private def commonFour : Phases :=
  (eqBlock 0 1 ++ eqBlock 2 3, eqBlock 0 1 ++ eqBlock 2 3)

private def separator (v : Nat) : Bool := decide (v < 2)

private theorem linked_on_four (f : CNF Nat)
    (small : ∀ v ∈ f.distinctVars, v < 4)
    (first : [(0,false),(1,true)] ∈ f) (last : [(2,false),(3,true)] ∈ f)
    (splits : (links f).eval separator = true)
    {u v : Nat} (hu : u ∈ f.distinctVars) (hv : v ∈ f.distinctVars) :
    linked (links f) u v = decide (separator u = separator v) := by
  apply Bool.eq_iff_iff.mpr
  rw [linked_spec (links_binary f),decide_eq_true_eq]
  refine ⟨fun h => h separator splits,fun h a ok => ?_⟩
  have together (x y : Nat) (seen : [(x,false),(y,true)] ∈ f) : a x = a y := by
    have seed : x ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,seen,false,by simp⟩)
    have along : y ∈ zone f (links f) x :=
      zone_holds_row (l := (x,false)) (m := (y,true)) seen (by simp) (by simp) (zone_seed seed)
    exact (zone_mem.mp along).2 a ok
  have h01 := together 0 1 first
  have h23 := together 2 3 last
  have low := small u hu
  have high := small v hv
  interval_cases u <;> interval_cases v <;> simp [separator] at h <;>
    first | rfl | exact h01 | exact h01.symm | exact h23 | exact h23.symm

private theorem zones_on_four (f : CNF Nat)
    (small : ∀ v ∈ f.distinctVars, v < 4)
    (first : [(0,false),(1,true)] ∈ f) (last : [(2,false),(3,true)] ∈ f)
    (splits : (links f).eval separator = true) :
    zones f = (f.distinctVars.map (fun u => f.distinctVars.filter (fun v => decide (separator u = separator v)))).dedup := by
  unfold zones
  apply congrArg List.dedup
  apply List.map_congr_left
  intro u hu
  exact List.filter_congr (fun v hv => linked_on_four f small first last splits hu hv)

private theorem bounded_names (f : CNF Nat)
    (h : f.distinctVars.all (fun v => decide (v < 4)) = true) : ∀ v ∈ f.distinctVars, v < 4 :=
  fun v hv => of_decide_eq_true (List.all_eq_true.mp h v hv)

private theorem discover_common :
    discover commonFour = [(eqBlock 0 1,eqBlock 0 1),(eqBlock 2 3,eqBlock 2 3)] := by
  unfold discover
  rw [zones_on_four (union commonFour) (bounded_names _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)]
  decide +kernel

private theorem keep_original {f : CNF Nat} {ls r : Clause Nat}
    (binary : ∀ c ∈ f, c.length ≤ 2) (scope : r ⊆ ls)
    (falseModel : f.eval (fun _ => false) = true) (trueModel : f.eval (fun _ => true) = true)
    (inF : r ∈ f) (len : r.length = 2) (nodup : r.Nodup) (consistent : Unate.consistent r = true) :
    r ∈ Implicate.basis ls f := by
  let table := PhaseSubclause.table ls f
  have inTable : r ∈ table := (PhaseSubclause.table_spec binary).mpr
    ⟨len.le,scope,fun a yes => (CNF.eval_eq_true_iff ..).mp yes r inF⟩
  have empty : table.contains [] = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    have entails := ((PhaseSubclause.table_spec binary).mp (List.contains_iff_mem.mp found)).2.2
    exact Bool.false_ne_true (entails _ falseModel)
  have noUnit (l : Literal Nat) : (Implicate.unaryRows table).contains [l] = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    have inTable := (List.mem_filter.mp (List.contains_iff_mem.mp found)).1
    have entails := ((PhaseSubclause.table_spec binary).mp inTable).2.2
    rcases l with ⟨v,b⟩
    cases b
    · simpa [Clause.eval_cons,Literal.eval] using entails _ trueModel
    · simpa [Clause.eval_cons,Literal.eval] using entails _ falseModel
  change r ∈ Implicate.reduceTable table
  rw [Implicate.reduceTable, empty]
  apply List.mem_append_right
  apply List.mem_filter.mpr
  refine ⟨inTable,?_⟩
  have noAny : (r.any fun l => (Implicate.unaryRows table).contains [l]) = false := by
    apply Bool.eq_false_iff.mpr
    intro claimed
    obtain ⟨l,_,hit⟩ := List.any_eq_true.mp claimed
    exact Bool.false_ne_true ((noUnit l).symm.trans hit)
  simp only [Implicate.binaryRow,len,nodup,consistent,noAny,beq_self_eq_true,decide_true,
    Bool.not_false,Bool.and_self]

private theorem global_above_cap : Mixed.recognize 2 commonFour = none := by
  have width : Implicate.Binary commonFour := (Mixed.binary_spec _).mp (by decide +kernel)
  have kept {l : Literal Nat} (seen : l ∈ commonFour.1.flatten) :
      l ∈ (Implicate.pair commonFour).1.flatten := by
    obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp seen
    have shape : r.length = 2 ∧ r.Nodup ∧ Unate.consistent r = true :=
      of_decide_eq_true (List.all_eq_true.mp
        (show commonFour.1.all (fun r => decide (r.length = 2 ∧ r.Nodup ∧ Unate.consistent r = true)) = true
          by decide +kernel) r hr)
    have scope : r ⊆ Implicate.alphabet commonFour := fun v hv =>
      Implicate.mem_alphabet.mpr (name_side (b := false) (CNF.mem_vars.mpr ⟨r,hr,v.2,hv⟩))
    exact List.mem_flatten.mpr ⟨r,keep_original width.1 scope (by decide +kernel) (by decide +kernel) hr
      shape.1 shape.2.1 shape.2.2,hl⟩
  have all : ([0,1,2,3] : List Nat) ⊆ Mixed.impure (Implicate.pair commonFour) := by
    intro v used
    have limit : v < 4 := by simp at used; omega
    have yes : (v,true) ∈ commonFour.1.flatten := by interval_cases v <;> decide +kernel
    have no : (v,false) ∈ commonFour.1.flatten := by interval_cases v <;> decide +kernel
    have plus := kept yes
    have minus := kept no
    apply Mixed.mem_impure.mpr
    exact ⟨(v,true),Mixed.mem_shared.mpr ⟨plus,plus⟩,rfl,List.mem_append_left _ minus⟩
  have limit := (show ([0,1,2,3] : List Nat).Nodup from by decide).length_le_of_subset all
  have over : ¬ (Mixed.impure (Implicate.pair commonFour)).length ≤ 2 := by simp at limit; omega
  rw [Mixed.recognize,ite_eq_left ((Mixed.binary_spec _).mpr width),Mixed.recognizeBasis,ite_eq_right over]

theorem separate_budget :
    (discover commonFour).length = 2 ∧ Mixed.recognize 2 commonFour = none ∧ recognize 2 commonFour = some true := by
  have width : Implicate.Binary commonFour := (Mixed.binary_spec _).mp (by decide +kernel)
  have fits : ∀ p ∈ discover commonFour, (Mixed.impure (Implicate.pair p)).length ≤ 2 := by
    rw [discover_common]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | tail
    · decide +kernel
    · cases List.mem_singleton.mp tail
      decide +kernel
  obtain ⟨b,yes⟩ := Option.isSome_iff_exists.mp (recognize_total width fits)
  have modelWidth : Unate.WidthThree commonFour := by
    refine ⟨commonFour.1,fun r hr => (width.1 r hr).trans (by decide),
      fun _ h => name_side (b := false) h, fun a => ?_⟩
    change commonFour.1.eval a = true ↔ (commonFour.1.eval a = true ∨ commonFour.1.eval a = true)
    exact ⟨Or.inl,fun h => h.elim id id⟩
  have truth := (recognize_exact yes).mpr modelWidth
  exact ⟨by rw [discover_common]; rfl,global_above_cap,by simpa only [truth] using yes⟩

private def fragment (x y : Nat) : Phases := (eqBlock x y,[[(x,true),(y,true)]])

private def oppositePieces : Phases := join [fragment 0 1,fragment 2 3]

private theorem discover_opposite : discover oppositePieces = [fragment 0 1,fragment 2 3] := by
  unfold discover
  rw [zones_on_four (union oppositePieces) (bounded_names _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem no_search_cross_failure :
    (discover oppositePieces).length = 2 ∧ recognize 0 (fragment 0 1) = none ∧
      recognize 0 oppositePieces = some false := by
  have count : (discover oppositePieces).length = 2 := by rw [discover_opposite]; rfl
  have single : recognize 0 (fragment 0 1) = none := by decide +kernel
  refine ⟨count,single,?_⟩
  have accepts : Mixed.binary oppositePieces = true := by decide +kernel
  have sat : both oppositePieces = true := (both_exact ((Mixed.binary_spec _).mp accepts)).mpr
    ⟨⟨fun _ => true,by decide +kernel⟩,⟨fun _ => true,by decide +kernel⟩⟩
  rw [recognize,ite_eq_left accepts,ite_eq_left sat,discover_opposite]
  decide +kernel

private def unitsBoard : Board := [([[(0,true)]],[]),([], [[(1,true),(2,true)]])]

theorem unit_interface_matters :
    (unitsBoard.all (fun p => p.1.eval (fun _ => false) || p.2.eval (fun _ => false))) = true ∧
      status (join unitsBoard) (fun _ => false) = full ∧ recognize 0 (join unitsBoard) = some true := by
  decide +kernel

end CanonicalResidual.ProjectionWidth.Component

#print axioms CanonicalResidual.ProjectionWidth.Component.separate_budget
#print axioms CanonicalResidual.ProjectionWidth.Component.no_search_cross_failure
#print axioms CanonicalResidual.ProjectionWidth.Component.unit_interface_matters

import ResidualPairProjectionSupportEntry

namespace CanonicalResidual.PairProjectionSupport.Controls

open Cslib.Logic.PL

set_option maxRecDepth 15000
set_option maxHeartbeats 2400000

private def source (sign : Bool) : CNF Nat :=
  [[(0,false),(2,sign),(4,true)],[(0,false),(2,true),(4,false)],
   [(0,true),(2,true),(4,true)],[(0,true),(2,true),(4,false)],
   [(1,false),(3,true),(5,true)],[(1,false),(3,true),(5,false)],
   [(1,true),(3,true),(5,true)],[(1,true),(3,true),(5,false)]]

private def query (sign : Bool) : PairProjection.Input := (source sign,(0,1))

theorem same_syntactic_names :
    (source true).distinctVars = (source false).distinctVars ∧
    (source true).distinctVars.length = 6 := by
  decide +kernel

theorem syntactically_present_in_banks :
    (JointPivot.pool (query true)).all (fun g => g.distinctVars.contains 4 && g.distinctVars.contains 5) = true := by
  decide +kernel

private theorem width (sign : Bool) : ∀ r ∈ source sign,r.length ≤ 3 := by
  intro r hr
  have well : (source sign).IsExactThreeDistinct :=
    (Cslib.Complexity.EUThreeSAT.syntaxCheck_iff _).mp (by cases sign <;> decide +kernel)
  obtain ⟨_,_,_,rfl,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp (well r hr)
  exact le_rfl

private def desired (sign : Bool) : CNF Nat :=
  [[(3,true)],if sign then [(2,true)] else [(2,true),(4,false)]]

private theorem projection_control_eval (sign : Bool) (a : Nat → Bool) :
    (desired sign).eval a = (PairProjection.localProjection (query sign)).eval a := by
  rw [← eval_eq]
  cases sign <;> cases z : a 2 <;> cases w : a 3 <;> cases j : a 4 <;> cases t : a 5 <;>
    simp [desired,eval,query,source,JointPivot.pool,PairProjection.phase,PairProjection.localRows,
      PairProjection.touches,CNF.restrict,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
      Literal.eval,z,w,j,t]

private theorem value (sign : Bool) (a : Nat → Bool) :
    eval (query sign) a = (a 3 && (a 2 || (!sign && !a 4))) := by
  rw [eval_eq,← projection_control_eval]
  cases sign <;> simp [desired,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]

private theorem exactly_support (sign : Bool) (v : Nat) :
    v ∈ support (query sign) ↔ v ∈ (if sign then [2,3] else [2,3,4]) := by
  constructor
  · intro used
    have sits : v ∈ (desired sign).vars := support_contained (width sign)
      (fun a => (projection_control_eval sign a).trans (eval_eq _ a).symm) used
    cases sign <;> simpa [desired,CNF.vars,or_assoc,or_left_comm,or_comm] using sits
  · cases sign
    · intro hv
      simp only [Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact (support_exact (width false) 2).mpr ⟨fun _ => true,by simp [value]⟩
      · exact (support_exact (width false) 3).mpr ⟨fun _ => true,by simp [value]⟩
      · exact (support_exact (width false) 4).mpr ⟨fun x => x == 3,by simp [value]⟩
    · intro hv
      simp only [ite_true,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact (support_exact (width true) 2).mpr ⟨fun _ => true,by simp [value]⟩
      · exact (support_exact (width true) 3).mpr ⟨fun _ => true,by simp [value]⟩

theorem support_changes_on_one_sign :
    (support (query true)).length = 2 ∧ (support (query false)).length = 3 ∧
      4 ∉ support (query true) ∧ 4 ∈ support (query false) ∧
      5 ∉ support (query true) ∧ 5 ∉ support (query false) := by
  have count (sign : Bool) :
      (support (query sign)).length = (if sign then [2,3] else [2,3,4] : List Nat).length := by
    have nodup : (if sign then [2,3] else [2,3,4] : List Nat).Nodup := by cases sign <;> decide
    exact Nat.le_antisymm ((support_nodup _).length_le_of_subset (fun v => (exactly_support sign v).mp))
      (nodup.length_le_of_subset (fun v => (exactly_support sign v).mpr))
  simp [count,exactly_support]

private theorem no_single (sign : Bool) (r : Clause Nat) :
    ¬ ∀ a : Nat → Bool, (eval (query sign) a = true ↔ r.eval a = true) := by
  intro h
  have model : r.eval (fun _ => true) = true := (h _).mp (by simp [value])
  obtain ⟨l,used,_⟩ := (Clause.eval_eq_true_iff ..).mp model
  by_cases same : l.1 = 3
  · let a : Nat → Bool := fun v => if v = 3 then l.2 else v == 4
    have live : r.eval a = true := (Clause.eval_eq_true_iff ..).mpr ⟨l,used,by simp [a,same]⟩
    have hit := (h a).mpr live
    simp [value,a] at hit
  · let a : Nat → Bool := fun v => if v = l.1 then l.2 else false
    have live : r.eval a = true := (Clause.eval_eq_true_iff ..).mpr ⟨l,used,by simp [a]⟩
    have hit := (h a).mpr live
    simp [value,a,Ne.symm same] at hit

private theorem no_fewer_than_two {sign : Bool} {g : CNF Nat}
    (rep : ∀ a : Nat → Bool,g.eval a = (PairProjection.localProjection (query sign)).eval a) :
    2 ≤ g.length := by
  by_contra small
  have few : g.length ≤ 1 := by omega
  have relation : ∃ r : Clause Nat, ∀ a : Nat → Bool,
      (PairProjection.localProjection (query sign)).eval a = true ↔ r.eval a = true := by
    cases g with
    | nil =>
      refine ⟨[(0,true),(0,false)],fun a => ?_⟩
      rw [← rep a]
      cases h : a 0 <;> simp [CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h]
    | cons r withRows =>
      have empty : withRows = [] := List.length_eq_zero_iff.mp (by simpa using few)
      subst withRows
      exact ⟨r,fun a => by rw [← rep a]; simp [CNF.eval_cons,CNF.eval_nil]⟩
  obtain ⟨r,h⟩ := relation
  exact no_single sign r (fun a => by rw [eval_eq]; exact h a)

theorem bounded_decisions :
    (synthesize 1 2 (query true)).isSome = false ∧
    (synthesize 2 1 (query true)).isSome = true ∧
    (synthesize 2 1 (query false)).isSome = false ∧
    (synthesize 2 2 (query false)).isSome = true := by
  refine ⟨?_,?_,?_,?_⟩
  · cases h : synthesize 1 2 (query true)
    · rfl
    · rename_i g
      have ⟨amount,_,rep⟩ := synthesize_exact (width true) h
      have strict := no_fewer_than_two rep
      omega
  · apply synthesize_complete (g:=desired true) (width true) (by decide +kernel) _
      (projection_control_eval true)
    intro r hr
    simp [desired] at hr
    rcases hr with rfl | rfl <;> decide
  · have large := support_changes_on_one_sign.2.1
    simp [synthesize,synthesizeOn,large]
  · apply synthesize_complete (g:=desired false) (width false) (by decide +kernel) _
      (projection_control_eval false)
    intro r hr
    simp [desired] at hr
    rcases hr with rfl | rfl <;> decide

private theorem retained_empty (sign : Bool) : PairProjection.outsideRows (query sign) = [] := by
  cases sign <;> decide +kernel

private theorem improve_found (sign : Bool) : (improve 2 (query sign)).isSome = true := by
  apply improve_complete (g:=desired sign) (width sign) (by cases sign <;> decide +kernel) _ _
    (projection_control_eval sign)
  · intro r hr
    cases sign <;> simp [desired] at hr <;> rcases hr with rfl | rfl <;> decide
  · cases sign <;> decide +kernel

theorem compact_reductions (sign : Bool) :
    (improve 2 (query sign)).map List.length = some 2 := by
  have existsOut := improve_found sign
  cases found : improve 2 (query sign) with
  | none => simp [found] at existsOut
  | some out =>
    obtain ⟨g,form,few,_,_,rep⟩ := improve_has_summary (width sign) found
    have amount : g.length = 2 := Nat.le_antisymm few (no_fewer_than_two rep)
    simp [form,retained_empty sign,amount]

theorem automatic_reduction : (step 2 (source true)).length < (source true).length := by
  cases selected : pick 2 (source true) with
  | none =>
    have absent := List.find?_eq_none.mp selected (0,1) (by decide +kernel)
    exact (absent (improve_found true)).elim
  | some p =>
    have good : (improve 2 (source true,p)).isSome = true :=
      List.find?_some (p:=fun q : Nat × Nat => (improve 2 (source true,q)).isSome) selected
    cases found : improve 2 (source true,p) with
    | none => simp [found] at good
    | some out =>
      obtain ⟨_,_,_,_,short,_⟩ := improve_has_summary (width true) found
      simpa only [step,selected,Option.elim_some,found,id_eq] using short

theorem four_or_eight_rows (cap : Nat) (enough : 3 ≤ cap) :
    (masks cap (support (query true))).length = 4 ∧ (masks cap (support (query false))).length = 8 := by
  rw [masks_count,masks_count,support_changes_on_one_sign.1,support_changes_on_one_sign.2.1]
  have two : min cap 2 = 2 := Nat.min_eq_right (by omega)
  have three : min cap 3 = 3 := Nat.min_eq_right enough
  simp [two,three]

end CanonicalResidual.PairProjectionSupport.Controls

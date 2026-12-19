import ResidualPhaseRelativeBorderPortChainRowChoiceSolve

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.RowPair

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open ProjectedPins (shadow shadow_binary viable viable_exact)

private def even : Constraint Table Nat :=
  ⟨⟨3,[[false,false,false],[false,true,true],[true,false,true],[true,true,false]]⟩,[0,1,2]⟩

private def odd : Constraint Table Nat :=
  ⟨⟨3,[[false,false,true],[false,true,false],[true,false,false],[true,true,true]]⟩,[0,1,2]⟩

def clash : Tables := [even,odd]

private def tautAt (v : Nat) : CNF Nat := [[(v,true),(v,false)],[(v,false),(v,true)]]

private theorem shadow_value (a : Nat → Bool) : (shadow clash).eval a=true := by
  have formula : shadow clash=([0,1,2] : List Nat).flatMap tautAt ++ [0,1,2].flatMap tautAt := by decide
  have atName (v : Nat) : (tautAt v).eval a=true := by
    cases h : a v <;> simp [tautAt,Clause.eval_cons,h]
  have all : CNF.eval a (([0,1,2] : List Nat).flatMap tautAt)=true :=
    (CNF.eval_flatMap_eq_true_iff ..).mpr fun v _ => atName v
  rw [formula,CNF.eval_append,all]
  rfl

attribute [local irreducible] BinaryInterface.exterior

private theorem frame_value (a : Nat → Bool) : (BinaryInterface.boundary clash).eval a=true :=
  (BinaryInterface.exterior_exact (shadow_binary clash) _ a).mpr ⟨a,shadow_value a,fun _ _ => rfl⟩

private theorem clash_shape : shaped clash := by
  intro c hc
  simp only [clash,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> decide

private theorem clash_scope {c : Constraint Table Nat} (hc : c∈clash) : c.scope=[0,1,2] := by
  simp only [clash,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> rfl

private theorem preserves_row {c : Constraint Table Nat} (hc : c∈clash)
    {w : List Bool} (used : w∈c.rel.rows) :
    BinaryInterface.trimRow (BinaryInterface.boundary clash) c w=true := by
  have scope := clash_scope hc
  have len := (Table.wellFormed_eq_true.mp (clash_shape c hc).1 _ used).trans (clash_shape c hc).2
  rw [scope] at len
  rcases w with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · omega
  · omega
  · omega
  have nil : rest=[] := List.length_eq_zero_iff.mp (by omega)
  subst rest
  let a (v : Nat) := if v=0 then x else if v=1 then y else z
  unfold BinaryInterface.trimRow
  rw [scope]
  apply (viable_exact (q := BinaryInterface.boundary clash) (BinaryInterface.prepare_binary clash) _).mpr
  refine ⟨a,frame_value a,?_⟩
  intro l hl
  change l∈[(0,x),(1,y),(2,z)] at hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl <;> rfl

theorem clash_rows_survive : (BinaryInterface.prepare clash).2=clash := by
  have hard : BinaryInterface.hard clash=clash := by decide
  change (BinaryInterface.hard clash).map (BinaryInterface.trimTable (BinaryInterface.boundary clash))=clash
  rw [hard]
  have stays (c : Constraint Table Nat) (hc : c∈clash) :
      BinaryInterface.trimTable (BinaryInterface.boundary clash) c=id c := by
    have same := List.filter_eq_self.mpr (fun w hw => preserves_row hc hw)
    obtain ⟨⟨arity,rows⟩,scope⟩ := c
    change rows.filter (BinaryInterface.trimRow (BinaryInterface.boundary clash) ⟨⟨arity,rows⟩,scope⟩)=rows at same
    unfold BinaryInterface.trimTable
    rw [same]
    rfl
  exact (List.map_congr_left stays).trans (List.map_id _)

theorem earlier_screen_declines : BinaryInterface.screen (BinaryInterface.prepare clash)=none := by
  have nonempty : hasEmpty clash=false := by decide
  have irreducible : BinaryExact.ready clash=false := by decide
  have binary : ∀ c∈(BinaryInterface.boundary clash)++shadow clash, c.length≤2 :=
    fun c hc => (List.mem_append.mp hc).elim (BinaryInterface.prepare_binary clash c) (shadow_binary clash c)
  have sat : TwoSAT.solve ((BinaryInterface.boundary clash)++shadow clash)=true := by
    apply (TwoSAT.solve_eq_true_iff _).mpr
    exact ⟨binary,fun _ => false,by simp [frame_value,shadow_value]⟩
  unfold BinaryInterface.screen
  rw [clash_rows_survive]
  change (if hasEmpty clash then some false else if !TwoSAT.solve ((BinaryInterface.boundary clash)++shadow clash)
    then some false else if BinaryExact.ready clash then some true else none)=none
  simp [nonempty,irreducible,sat]

theorem clash_unsatisfiable : ¬ clash.Satisfiable Table.sem := by
  rintro ⟨a,model⟩
  have e := (Table.sem_eq_true.mp (List.all_eq_true.mp model even (by simp [clash]))).2
  have o := (Table.sem_eq_true.mp (List.all_eq_true.mp model odd (by simp [clash]))).2
  have empty : even.rel.rows.filter (fun w => odd.rel.rows.contains w)=[] := by decide
  have impossible : ([0,1,2] : List Nat).map a ∈ even.rel.rows.filter (fun w => odd.rel.rows.contains w) :=
    List.mem_filter.mpr ⟨e,List.contains_iff_mem.mpr o⟩
  rw [empty] at impossible
  exact List.not_mem_nil impossible

theorem pair_contraction_rejects : execute (BinaryInterface.prepare clash)=some false := by
  have size : (BinaryInterface.prepare clash).2.length≤3 := by rw [clash_rows_survive]; decide
  have shape : shaped (BinaryInterface.prepare clash).2 := prepare_shaped clash_shape
  have width : ∀ c∈clash, c.scope.length≤3 := fun c hc => by rw [clash_scope hc]; decide
  have no : ¬ BinaryInterface.FeasiblePrepared (BinaryInterface.prepare clash) := by
    intro got
    exact clash_unsatisfiable ((BinaryInterface.prepare_exact width (fun c hc => (clash_shape c hc).1)).mp got)
  obtain ⟨b,result⟩ := execute_small size
  cases b
  · exact result
  · exact (no ((execute_sound (BinaryInterface.prepare_binary clash) shape (prepare_live clash) result).mp rfl)).elim

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.RowPair

import ResidualLinearPacketSyndromePartialCut

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity
open _root_.BooleanWitnessAlgebra.Conditional.Syndrome
open NonzeroReflection

set_option maxHeartbeats 1600000
set_option maxRecDepth 11000

def Allows (r : MarkedRow) (label : Labels) : Prop :=
  label r.menu.1.1 = true ∨ label r.menu.2.1 = true

def contribution {m : Nat} (cols : Edge → BitString m) (r : MarkedRow) (label : Labels) :
    BitString m :=
  label r.menu.1.1 • cols r.menu.1.1 + label r.menu.2.1 • cols r.menu.2.1

theorem contribution_total {m : Nat} (cols : Edge → BitString m) (r : MarkedRow) (label : Labels) :
    contribution cols r label = total (endpoints r) cols label := by
  simp only [contribution,endpoints,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

theorem reflected_choice_codes {t : Bits} {r : MarkedRow} {cols : Edge → Bits}
    (form : r.pair.1.Perm [zeroWord t,cols r.menu.1.1,cols r.menu.2.1])
    (apart : r.menu.1.1 ≠ r.menu.2.1) (z : BitString t.length) :
    z ∈ (reflectRow t.length r.pair.1).map (ofList t.length) ↔
      ∃ label, Allows r label ∧ contribution (fun e => ofList t.length (cols e)) r label = z := by
  let a := ofList t.length (cols r.menu.1.1)
  let b := ofList t.length (cols r.menu.2.1)
  have prior : (r.pair.1.map (ofList t.length)).Perm [0,a,b] := by
    simpa only [List.map_cons,List.map_nil,read_zero,a,b] using form.map (ofList t.length)
  rw [(reflectRow_three prior).mem_iff]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  let assign (x y : Bool) : Labels := fun e => if e = r.menu.1.1 then x else y
  have first (x y : Bool) : assign x y r.menu.1.1 = x := ite_eq_left rfl
  have second (x y : Bool) : assign x y r.menu.2.1 = y := ite_eq_right apart.symm
  constructor
  · rintro (rfl | rfl | rfl)
    · refine ⟨assign true true,Or.inl (first _ _),?_⟩
      change assign true true r.menu.1.1 • a + assign true true r.menu.2.1 • b = a + b
      rw [first,second,← Bool.one_eq_true,one_smul,one_smul]
    · refine ⟨assign false true,Or.inr (second _ _),?_⟩
      change assign false true r.menu.1.1 • a + assign false true r.menu.2.1 • b = b
      rw [first,second,← Bool.zero_eq_false,← Bool.one_eq_true,zero_smul,one_smul,zero_add]
    · refine ⟨assign true false,Or.inl (first _ _),?_⟩
      change assign true false r.menu.1.1 • a + assign true false r.menu.2.1 • b = a
      rw [first,second,← Bool.zero_eq_false,← Bool.one_eq_true,zero_smul,one_smul,add_zero]
  · rintro ⟨label,allowed,rfl⟩
    unfold Allows at allowed
    change label r.menu.1.1 • a + label r.menu.2.1 • b = a + b ∨
      label r.menu.1.1 • a + label r.menu.2.1 • b = b ∨
      label r.menu.1.1 • a + label r.menu.2.1 • b = a
    cases x : label r.menu.1.1 <;> cases y : label r.menu.2.1
    · simp [x,y] at allowed
    · exact Or.inr (Or.inl (by rw [← Bool.zero_eq_false,← Bool.one_eq_true,zero_smul,one_smul,zero_add]))
    · exact Or.inr (Or.inr (by rw [← Bool.zero_eq_false,← Bool.one_eq_true,zero_smul,one_smul,add_zero]))
    · exact Or.inl (by rw [← Bool.one_eq_true,one_smul,one_smul])

theorem tracks_permute {t : Bits} {rs ss : List MarkedRow} {cols : Edge → Bits}
    (perm : rs.Perm ss) (tracks : Tracks t ss cols) : Tracks t rs cols := by
  have edges : (support rs).Perm (support ss) := perm.flatMap_right endpoints
  refine ⟨edges.symm.nodup tracks.distinct,fun r hr => tracks.rows r (perm.mem_iff.mp hr),?_⟩
  intro label
  have eq : total (support rs) (fun e => ofList t.length (cols e)) label =
      total (support ss) (fun e => ofList t.length (cols e)) label :=
    (edges.map _).sum_eq
  rw [eq,tracks.cut label]
  exact exists_congr (fun p => ⟨fun h e he => h e (edges.mem_iff.mp he),
    fun h e he => h e (edges.mem_iff.mpr he)⟩)

theorem rejected_no_completion {t : Bits} {fixed free : List MarkedRow} {cols : Edge → Bits}
    (tracks : Tracks t (fixed ++ free) cols) (label : Labels)
    (rejected : check ((support fixed).map (fun e => (e,label e))) = false)
    {z : BitString t.length} (chosen : z ∈ Closure.Algebra.choices t.length (reflectedLeft t.length free)) :
    total (support fixed) (fun e => ofList t.length (cols e)) label + z ≠ 0 := by
  intro zero
  let fixedSum := total (support fixed) (fun e => ofList t.length (cols e)) label
  have same : fixedSum = z := by
    change fixedSum + z = 0 at zero
    calc
      fixedSum = (fixedSum + z) + z := by rw [add_assoc,FiberMass.vector_double,add_zero]
      _ = z := by rw [zero,zero_add]
  have feasible : fixedSum ∈ span t.length (reflectedLeft t.length free).flatten := by
    rw [same]
    exact choices_span chosen
  have accepted := (check_reserved_rows tracks label).mpr feasible
  rw [rejected] at accepted
  contradiction

def Describes (q : Instance) (rs : List MarkedRow) (cols : Edge → Bits) : Prop :=
  q.2 = (DensePair.unpack (rs.map MarkedRow.pair)).map (reflectRow q.1.length) ∧
    (∀ r ∈ rs, ∀ z : BitString q.1.length,
      z ∈ (reflectRow q.1.length r.pair.1).map (ofList q.1.length) ↔
        ∃ label, Allows r label ∧ contribution (fun e => ofList q.1.length (cols e)) r label = z) ∧
    ∀ fixed free, (fixed ++ free).Perm rs → ∀ label,
      check ((support fixed).map (fun e => (e,label e))) = true ↔
        total (support fixed) (fun e => ofList q.1.length (cols e)) label ∈
          span q.1.length (reflectedLeft q.1.length free).flatten

private theorem close_describes {ms : Menus} (distinct : (allEdges ms).Nodup) :
    ∃ rs cols, Describes (reflect (Closure.closed ms)) rs cols := by
  obtain ⟨rs,cols,outEq,_,tracks⟩ := close_tracks (ms := ms) distinct
  dsimp only [Describes,reflect,Closure.closed,PairClosure.asInstance]
  let out := PairClosure.close (Closure.staged ms)
  rw [length_listXor]
  refine ⟨rs,cols,?_,?_,?_⟩
  · have pairs := congrArg (fun state : SpanQuotient.Mixed => state.2) outEq
    dsimp only [unmark] at pairs
    rw [congrArg Prod.fst pairs,congrArg Prod.snd pairs,List.append_nil]
  · intro r hr z
    have hp : r.pair ∈ out.2.1 := by
      rw [show out = unmark out.1 rs from outEq]
      exact List.mem_map_of_mem hr
    have nodup := (closed_left_uniform (Closure.staged ms) r.pair hp).1
    have quiet := (PairClosure.quiet_iff out).mp
      (PairClosure.close_quiet (Closure.staged ms)) r.pair hp
    have form := quiet_row_perm (tracks.rows r hr) nodup quiet
    have sub : (endpoints r).Sublist (support rs) :=
      List.sublist_flatten_of_mem (List.mem_map_of_mem hr)
    have nd : (endpoints r).Nodup := tracks.distinct.sublist sub
    have apart : r.menu.1.1 ≠ r.menu.2.1 := by
      simpa [endpoints] using nd
    exact reflected_choice_codes form apart z
  · intro fixed free perm label
    exact check_reserved_rows (tracks_permute perm tracks) label

theorem cnf_reserved_rows (f : CNF Nat) : ∃ rs cols, Describes (reflectCNF f) rs cols := by
  have distinct := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  unfold reflectCNF
  exact close_describes (ms := menusFor f) distinct

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut

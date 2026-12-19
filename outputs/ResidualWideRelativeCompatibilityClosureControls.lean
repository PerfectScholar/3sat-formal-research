import ResidualWideRelativeContextElimination
import ResidualWideRelativeComponentsControls

namespace CanonicalResidual.WideRelativeCompletion.CompatibilityClosure.Controls

open Cslib.Logic.PL
open Entry.Exterior (Batch Ready Report)
open PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

def exterior (sign : Bool) : CNF Nat :=
  [[(0,true),(3,true)],[(1,true),(3,false)],
   [(1,true),(4,true)],[(2,true),(4,false)],
   [(2,true),(5,true)],[(0,true),(5,sign)]]

def choice (v : Nat) : Domain := [[(v,false)],[(v,true)]]

def report (v : Nat) : Report := ([v],choice v,choice v)

def fixture (sign : Bool) : Batch := (exterior sign,[report 0,report 1,report 2])

private def extend (sign : Bool) (v : Nat) (b : Bool) (w : Nat) : Bool :=
  if w < 3 then if w == v then b else true
  else if w == 3 then !(v == 1 && !b)
  else if w == 4 then !(v == 2 && !b)
  else if v == 0 && !b then sign else true

private theorem extend_model (sign : Bool) {v : Nat} (small : v < 3) (b : Bool) :
    (exterior sign).eval (extend sign v b) = true := by
  obtain h | h | h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  all_goals subst v; cases sign <;> cases b <;> decide

private theorem exterior_binary (sign : Bool) : ProjectedPins.Binary (exterior sign) := by
  intro c used
  simp only [exterior,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem fixture_ready (sign : Bool) : Ready (fixture sign) := by
  refine ⟨exterior_binary sign,?_⟩
  suffices ∀ v < 3, ∀ p, p ∈ (report v).2.1 ↔
      p ∈ ProjectedPins.projection (exterior sign) (report v).1 by
    intro r seen
    change r ∈ [report 0,report 1,report 2] at seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl
    · exact ⟨this 0 (by decide),fun _ h => h⟩
    · exact ⟨this 1 (by decide),fun _ h => h⟩
    · exact ⟨this 2 (by decide),fun _ h => h⟩
  intro v small p
  change p ∈ [[(v,false)],[(v,true)]] ↔ p ∈ ProjectedPins.projection (exterior sign) [v]
  rw [ProjectedPins.projection_exact (exterior_binary sign)]
  constructor
  · intro known
    have witness (b : Bool) : ∃ a : Nat → Bool, (exterior sign).eval a = true ∧
        [(v,b)] = List.map (fun x => (x,a x)) [v] :=
      ⟨_,extend_model sign small b,by simp [extend,small]⟩
    rcases List.mem_pair.mp known with rfl | rfl <;> apply witness
  · rintro ⟨a,_,rfl⟩
    cases h : a v <;> simp [h]

def degrees (base : CNF Nat) (ds : Domains) : List Nat :=
  let o := build base
  ds.map fun d => (neighbors o ds d).length

/-- info: ([0, 6], [0, 6], [1, 2, 1], [2, 2, 2], some true, none) -/
#guard_msgs in
#eval
  let ds := [choice 0,choice 1,choice 2]
  ((Components.blocks (fixture true)).map List.length,(Components.blocks (fixture false)).map List.length,
    degrees (exterior true) ds,degrees (exterior false) ds,
    CompatibilityClosure.decide (fixture true),CompatibilityClosure.decide (fixture false))

def railChoices (v : Nat) : Domain :=
  [[(v,true),(v+3,false)],[(v,false),(v+3,true)]]

def path : CNF Nat := [[(0,false),(4,false)],[(3,false),(1,false)],
  [(1,false),(5,false)],[(4,false),(2,false)]]

def twisted : CNF Nat := path ++ [[(2,false),(0,false)],[(5,false),(3,false)]]

def rails : Domains := [railChoices 0,railChoices 1,railChoices 2]

private theorem twisted_binary : ProjectedPins.Binary twisted := by
  intro c used
  simp only [twisted,path,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem twisted_base_sat : twisted.Satisfiable := ⟨fun _ => false,rfl⟩

theorem twisted_unsat : ¬ Feasible (build twisted) rails := by
  rintro ⟨pins,h,rows⟩
  rw [ProjectedPins.Shared.pairwise_extend twisted_binary,ProjectedPins.viable_exact twisted_binary] at h
  obtain ⟨a,base,fit⟩ := h
  have signs (v : Nat) (present : railChoices v ∈ rails) : a (v+3) = !a v := by
    obtain ⟨p,hp,hasP⟩ := rows _ present
    rcases List.mem_pair.mp hp with rfl | rfl
    · have u : a v = true := fit _ (hasP List.mem_cons_self)
      have w : a (v+3) = false := fit _ (hasP (List.mem_cons_of_mem _ List.mem_cons_self))
      simp [u,w]
    · have u : a v = false := fit _ (hasP List.mem_cons_self)
      have w : a (v+3) = true := fit _ (hasP (List.mem_cons_of_mem _ List.mem_cons_self))
      simp [u,w]
  have a3 : a 3 = !a 0 := signs 0 List.mem_cons_self
  have a4 : a 4 = !a 1 := signs 1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have a5 : a 5 = !a 2 := signs 2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;>
    simp [twisted,path,CNF.eval_cons,Clause.eval_cons,Literal.eval,x,y,z,a3,a4,a5] at base

/-- info: ([1, 2, 2], [1, 1, 2], [1, 1, 1], some true, true, [2, 2, 2], none) -/
#guard_msgs in
#eval
  let ds := [(railChoices 0).take 1,railChoices 1,railChoices 2]
  let o := build path
  let first := sweep o ds
  let second := sweep o first
  let bad := build twisted
  (ds.map List.length,first.map List.length,second.map List.length,inspect o (close o ds),
    sweep bad rails == rails,degrees twisted rails,inspect bad (close bad rails))

def padded (ns : List Nat) : Report :=
  let feasible := Components.Controls.freeRows ns
  (ns,feasible,feasible.filter fun p =>
    SharedPivot.Controls.hardRows.contains (Entry.word (p.take 3)) && (p.drop 3).all Prod.snd)

def overlapping : Batch := ([],[padded [0,1,2,6,7,8],padded [3,4,5,6,7,8]])

theorem overlapping_ready : Ready overlapping := by
  refine ⟨(by intro _ h; exact (List.not_mem_nil h).elim),?_⟩
  intro r seen
  change r ∈ [padded [0,1,2,6,7,8],padded [3,4,5,6,7,8]] at seen
  have ready (ns : List Nat) (unique : ns.Nodup) :
      (∀ p,p ∈ (padded ns).2.1 ↔ p ∈ ProjectedPins.projection [] ns) ∧ (padded ns).2.2 ⊆ (padded ns).2.1 :=
    ⟨fun p => by
        change p ∈ Components.Controls.freeRows ns ↔ p ∈ ProjectedPins.projection [] ns
        rw [Components.Controls.free_rows_exact unique],
      fun _ hp => (List.mem_filter.mp hp).1⟩
  rcases List.mem_pair.mp seen with rfl | rfl <;> exact ready _ (by decide)

/-- info: ([4, 4], [0, 9], 0, 0, true, true, some true) -/
#guard_msgs in
#eval ((overlapping.2.map (fun r => r.2.2.length)),(Components.blocks overlapping).map List.length,
  (Articulation.catalogue overlapping).length,(PairCut.catalogue overlapping).length,
  (Entry.assemble overlapping).isNone,
  (overlapping.2.all fun r => !(ReportElimination.separated overlapping r)),
  CompatibilityClosure.decide overlapping)

end CanonicalResidual.WideRelativeCompletion.CompatibilityClosure.Controls

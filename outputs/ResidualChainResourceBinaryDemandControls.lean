import ResidualChainResourceBinaryDemandNative
import ResidualChainResourceHardnessNative
import ResidualChainResourceDemandTrimBarrier
import ResidualChainResourceMatchingOrder

namespace CanonicalResidual.ChainMatching.Resources.Lifting.BinaryDemand.Controls

open Cslib.Logic.PL Cslib.Complexity
open Hardness (ticket)
open CanonicalResidual.ProjectionWidth

set_option maxHeartbeats 240000
set_option maxRecDepth 7500

attribute [local irreducible] TwoSAT.solve

def source (sign : Bool) : CNF Nat :=
  [[(0,true),(1,true),(3,true)],[(1,true),(3,false),(4,true)],
   [(2,true),(4,false),(5,true)],[(1,true),(2,true),(5,sign)],
   [(0,true),(1,true),(2,true)],[(0,false),(6,true),(7,true)]]

def raw (sign : Bool) : CNF Nat := Hardness.encode (source sign)

def target : List Nat := [ticket (2,true),ticket (1,true),ticket (0,true)]

def earlier (sign : Bool) : Demands := (demands (raw sign)).take 4

private theorem cannot_both {a : Nat → Bool} {x : Nat}
    (model : (collisionTable (raw false)).eval a = true) (used : x ∈ (source false).distinctVars)
    (lo : a (ticket (x,false)) = true) (hi : a (ticket (x,true)) = true) : False := by
  rw [raw,Hardness.table_encode] at model
  have row := (CNF.eval_eq_true_iff ..).mp model (Hardness.conflict x) (List.mem_map_of_mem used)
  simp [Hardness.conflict,Clause.eval_cons,Literal.eval,lo,hi] at row

private theorem one_ticket {a : Nat → Bool} {x : Nat} (h : DemandTrim.Holds a [x]) : a x = true := by
  obtain ⟨y,hy,on⟩ := h
  simpa only [List.mem_singleton.mp hy] using on

private theorem two_tickets {a : Nat → Bool} {x y : Nat} (h : DemandTrim.Holds a [x,y]) :
    a x = true ∨ a y = true := by
  obtain ⟨z,hz,on⟩ := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl
  · exact .inl on
  · exact .inr on

theorem target_discharge : discharge (collisionTable (raw false)) (earlier false) target = true := by
  have cut : binaryRows target (earlier false) =
      [[ticket (3,true)],[ticket (4,true),ticket (3,false)],
       [ticket (5,true),ticket (4,false)],[ticket (5,false)]] := by
    rw [earlier,raw,Hardness.demands_encode]
    decide +kernel
  apply Bool.eq_true_of_not_eq_false
  intro rejects
  have yes : TwoSAT.solve (query (collisionTable (raw false)) (earlier false) target) = true := by
    cases test : TwoSAT.solve (query (collisionTable (raw false)) (earlier false) target)
    · simp [discharge,test] at rejects
    · rfl
  obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff _).mp yes).2
  rw [query,CNF.eval_append,Bool.and_eq_true,positiveRows_eval,cut] at model
  have p3 := one_ticket (model.2 [ticket (3,true)] (by simp))
  have p4 := (two_tickets (model.2 [ticket (4,true),ticket (3,false)] (by simp))).resolve_right
    (fun n => cannot_both model.1 (by decide +kernel) n p3)
  have p5 := (two_tickets (model.2 [ticket (5,true),ticket (4,false)] (by simp))).resolve_right
    (fun n => cannot_both model.1 (by decide +kernel) n p4)
  exact cannot_both model.1 (by decide +kernel) (one_ticket (model.2 [ticket (5,false)] (by simp))) p5

private theorem no_discharge {table : CNF Nat} {rows : Demands} {goal : List Nat} {a : Nat → Bool}
    (small : ∀ r ∈ table,r.length ≤ 2) (model : (query table rows goal).eval a = true) :
    discharge table rows goal = false := by
  have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨width_query small,⟨a,model⟩⟩
  simp [discharge,yes]

private def withoutOne (i : Nat) (x : Nat) : Bool :=
  ((List.range 3).map fun j => ticket (j+3,decide (j < i))).contains x

theorem four_rows_necessary_in_pool :
    (earlier false).length = 4 ∧ discharge (collisionTable (raw false)) (earlier false) target = true ∧
    (List.range 4).all (fun i => !discharge (collisionTable (raw false))
      ((earlier false).take i ++ (earlier false).drop (i+1)) target) = true := by
  have replay : (List.range 4).all (fun i =>
      (query (collisionTable (raw false)) ((earlier false).take i ++ (earlier false).drop (i+1)) target).eval
        (withoutOne i)) = true := by
    simp only [earlier,raw,Hardness.demands_encode,Hardness.table_encode]
    decide +kernel
  refine ⟨by decide +kernel,target_discharge,List.all_eq_true.mpr ?_⟩
  intro i hi
  rw [no_discharge (table_width (raw false)) (List.all_eq_true.mp replay i hi)]
  rfl

private theorem repeated_clash (b : Bool) : attempt (raw b) (demands (raw b)) = none := by
  have first : (0,ticket (0,true),true) ∈ offerPool (demands (raw b)) := by
    cases b <;> simp only [raw,Hardness.demands_encode] <;> decide +kernel
  have middle : (5,ticket (0,false),true) ∈ offerPool (demands (raw b)) := by
    cases b <;> simp only [raw,Hardness.demands_encode] <;> decide +kernel
  have last : (4,ticket (0,true),true) ∈ offerPool (demands (raw b)) := by
    cases b <;> simp only [raw,Hardness.demands_encode] <;> decide +kernel
  have direct : clash (collisionTable (raw b)) (ticket (0,true)) (ticket (0,false)) = true := by
    cases b <;> simp only [raw,Hardness.table_encode] <;> decide +kernel
  have reverse : clash (collisionTable (raw b)) (ticket (0,false)) (ticket (0,true)) = true := by
    cases b <;> simp only [raw,Hardness.table_encode] <;> decide +kernel
  have compatible : clash (collisionTable (raw b)) (ticket (0,true)) (ticket (0,true)) = false := by
    cases b <;> simp only [raw,Hardness.table_encode] <;> decide +kernel
  exact inconsistent_classes_decline first middle last (by decide) (by decide) (by decide) direct reverse compatible

theorem prior_rule_stalls :
    DemandTrim.trimmed (raw false) = demands (raw false) ∧ DemandTrim.inspect (raw false) = none := by
  have exactThree : (source false).IsExactThreeDistinct :=
    (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)
  have fixed : DemandTrim.trimmed (raw false) = demands (raw false) := DemandTrim.exact_three_fixed _ exactThree
  exact ⟨fixed,by rw [DemandTrim.inspect,fixed,repeated_clash]; rfl⟩

def countermodel (x : Nat) : Bool :=
  [ticket (0,false),ticket (3,true),ticket (4,true),ticket (5,true)].contains x

theorem flip_has_countermodel :
    (collisionTable (raw true)).eval countermodel = true ∧
    (positiveRows (earlier true)).eval countermodel = true ∧ (positiveRows [target]).eval countermodel = false := by
  decide +kernel

private def prefixWitness (i x : Nat) : Bool :=
  (([[],[ticket (0,true)],[],[ticket (0,true),ticket (3,false),ticket (4,false)],
    [ticket (3,true),ticket (4,true),ticket (5,true)],[]] : Demands).getD i []).contains x

private theorem demandCount (b : Bool) : (demands (raw b)).length = 6 := by
  rw [raw,Hardness.demands_encode]
  rfl

private theorem prefix_replay (b : Bool) : (List.range 6).all (fun i =>
    if !b && i == 4 then true else
      (query (collisionTable (raw b)) ((demands (raw b)).take i) ((demands (raw b)).getD i [])).eval
        (prefixWitness i)) = true := by
  cases b <;> simp only [raw,Hardness.demands_encode,Hardness.table_encode] <;> decide +kernel

attribute [local irreducible] discharge keep in
theorem trim_replay (b : Bool) : trimmed (raw b) =
    ((demands (raw b)).zipIdx.filter fun p => b || p.2 != 4).map Prod.fst := by
  unfold trimmed trim
  refine congrArg (List.map (Prod.fst : List Nat × Nat → List Nat)) ?_
  apply List.filter_congr
  rintro ⟨r,i⟩ member
  obtain ⟨hi,hr⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp member)
  have range : i ∈ List.range 6 := List.mem_range.mpr (demandCount b ▸ hi)
  have pos : (demands (raw b)).getD i [] = r := by rw [List.getD_eq_getElem _ _ hi,hr]
  have replay := List.all_eq_true.mp (prefix_replay b) i range
  rw [keep]
  change (!discharge (collisionTable (raw b)) ((demands (raw b)).take i) r) = (b || i != 4)
  by_cases stop : b = false ∧ i = 4
  · obtain ⟨rfl,rfl⟩ := stop
    have rIs : r = target := by
      rw [← pos]
      rw [raw,Hardness.demands_encode]
      decide +kernel
    rw [rIs]
    exact congrArg Bool.not target_discharge
  · have marks : (!b && i == 4) = false := by
      apply Bool.eq_false_of_not_eq_true
      intro on
      exact stop (by simpa using on)
    rw [marks,ite_eq_right Bool.false_ne_true,pos] at replay
    rw [no_discharge (table_width (raw b)) replay]
    cases b <;> simp_all

private def label (p : ChoicePair.Choice) : ChoicePair.Choice :=
  let name := (p.2.1 / 2).unpair.1
  if [0,3,4,5].contains name then (0,name,true) else (p.1+1,p.2)

private def retained : Demands :=
  ((source false).take 4 ++ (source false).drop 5).map fun r => (r.map ticket).reverse

private theorem retained_exact : trimmed (raw false) = retained := by
  rw [trim_replay]
  simp only [raw,Hardness.demands_encode,retained]
  rfl

attribute [local irreducible] trimmed attempt checked in
theorem binary_pool_recovers :
    (trimmed (raw false)).length = 5 ∧ (trimmed (raw false)).contains target = false ∧
      inspect (raw false) = some true := by
  let pool := offerPool retained
  have labels : pool.all (fun a => pool.all (fun b => a.1 == b.1 ||
      clash (collisionTable (raw false)) a.2.1 b.2.1 == decide (label a = label b))) = true := by
    dsimp only [pool]
    simp only [raw,Hardness.table_encode]
    decide +kernel
  have scheme : (attempt (raw false) (trimmed (raw false))).isSome = true := by
    rw [retained_exact]
    apply recognizes_collision_classes (color := label)
    intro a ha b hb apart
    have test := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp labels a ha) b hb))
    exact beq_iff_eq.mp (test.resolve_left (fun eq => apart (beq_iff_eq.mp eq)))
  obtain ⟨answer,found⟩ := Option.isSome_iff_exists.mp scheme
  have sourceSat : (source false).Satisfiable := ⟨fun _ => true,by decide +kernel⟩
  obtain ⟨a,model⟩ := (Hardness.encode_sat (source false)).mpr sourceSat
  have modelTrim : (project (raw false) (trimmed (raw false))).Satisfiable := by
    simpa only [trimmed] using (project_trim_sat (raw false) (demands (raw false))).mpr ⟨a,project_model model⟩
  have answerYes : answer = true := (attempt_exact found).mpr modelTrim
  rw [answerYes] at found
  have ready : checked (raw false) = true := Hardness.checked_encode _
  refine ⟨?_,?_,by simp [inspect,found,DemandTrim.accept,ready]⟩
  all_goals
    rw [retained_exact]
    decide +kernel

theorem flip_leaves_target :
    discharge (collisionTable (raw true)) (earlier true) target = false ∧
    (trimmed (raw true)).contains target = true ∧ inspect (raw true) = none := by
  have witness : (query (collisionTable (raw true)) (earlier true) target).eval countermodel = true := by
    rw [earlier,raw,Hardness.demands_encode]
    decide +kernel
  have same : trimmed (raw true) = demands (raw true) := by
    rw [trim_replay]
    simp
  refine ⟨no_discharge (table_width (raw true)) witness,?_,by rw [inspect,same,repeated_clash]; rfl⟩
  rw [same,raw,Hardness.demands_encode]
  decide +kernel

theorem duplicate_keeps_one : trim [] [[9],[9]] = [[9]] := by decide +kernel

end CanonicalResidual.ChainMatching.Resources.Lifting.BinaryDemand.Controls

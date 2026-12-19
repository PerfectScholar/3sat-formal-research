import ResidualSignedChoiceCyclicSupportNative
import ResidualSignedChoiceCyclicSupportReduction
import ResidualSignedIncidenceCoreHardness

/-! Independent three-cycles leave the entire original 3-CNF as the residual formula. -/
namespace CanonicalResidual.SignedChoice.CyclicSupport.IndependentCycles

open Cslib.Logic.PL Cslib.Complexity

abbrev Held := List (Nat × Clause Nat)
abbrev Query := Held × CNF Nat

def name (v slot : Nat) : Nat := 3*v+slot

def block (v : Nat) : Held :=
  [(name v 0,[(name v 0,false),(name v 2,true)]),
   (name v 1,[(name v 1,false),(name v 0,true)]),
   (name v 2,[(name v 2,false),(name v 1,true)])]

def instanceFor (f : CNF Nat) : Query :=
  (f.distinctVars.flatMap block,f.relabel (fun v => name v 0))

def formula (q : Query) : CNF Nat := q.1.map Prod.snd ++ q.2

def graphOf (q : Query) : Graph :=
  (q.1.map Prod.fst,q.1.flatMap fun row => row.2.map fun l => (l.1,row.1))

def advance (v : Nat) : Nat := if v % 3 = 2 then v-2 else v+1

def root (v : Nat) : Nat := name (v/3) 0

theorem advance_names (v : Nat) :
    advance (name v 0) = name v 1 ∧ advance (name v 1) = name v 2 ∧ advance (name v 2) = name v 0 := by
  refine ⟨?_,?_,?_⟩ <;> unfold advance name <;> split <;> omega

theorem name_root (v : Nat) {slot : Nat} (small : slot < 3) : root (name v slot) = name v 0 := by
  unfold root name
  omega

theorem graph_nodes (f : CNF Nat) : (graphOf (instanceFor f)).1 =
    f.distinctVars.flatMap (fun v => [name v 0,name v 1,name v 2]) := by
  simp [graphOf,instanceFor,List.map_flatMap,block]

def arcs (v : Nat) : Edges :=
  [(name v 0,name v 0),(name v 2,name v 0),(name v 1,name v 1),
   (name v 0,name v 1),(name v 2,name v 2),(name v 1,name v 2)]

theorem graph_edges (f : CNF Nat) : (graphOf (instanceFor f)).2 = f.distinctVars.flatMap arcs := by
  simp [graphOf,instanceFor,List.flatMap_assoc,block]
  rfl

theorem layout_size (f : CNF Nat) :
    (graphOf (instanceFor f)).1.length = 3*f.numVars ∧
    (graphOf (instanceFor f)).2.length = 6*f.numVars ∧ (instanceFor f).2.length = f.length := by
  rw [graph_nodes,graph_edges]
  simp [arcs,instanceFor,CNF.relabel,List.length_flatMap,CNF.length_distinctVars,Nat.mul_comm]

theorem closed_graph (f : CNF Nat) : Closed (graphOf (instanceFor f)) := by
  unfold Closed
  rw [graph_nodes,graph_edges]
  constructor
  · intro e used
    obtain ⟨v,live,there⟩ := List.mem_flatMap.mp used
    simp only [arcs,List.mem_cons,List.not_mem_nil,or_false] at there
    rcases there with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨List.mem_flatMap.mpr ⟨v,live,by simp⟩,List.mem_flatMap.mpr ⟨v,live,by simp⟩⟩
  · intro n used
    obtain ⟨v,live,there⟩ := List.mem_flatMap.mp used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at there
    rcases there with rfl | rfl | rfl <;> exact List.mem_flatMap.mpr ⟨v,live,by simp [arcs]⟩

theorem each_arc_forward {f : CNF Nat} {v w : Nat} (e : (v,w) ∈ (graphOf (instanceFor f)).2) :
    w = v ∨ w = advance v := by
  rw [graph_edges] at e
  obtain ⟨u,_,atBlock⟩ := List.mem_flatMap.mp e
  simp only [arcs,List.mem_cons,List.not_mem_nil,or_false] at atBlock
  have ⟨a,b,c⟩ := advance_names u
  rcases atBlock with h | h | h | h | h | h <;>
    cases h <;> simp [a,b,c]

theorem compressed_exists (f : CNF Nat) : (compress (graphOf (instanceFor f))).isSome = true := by
  apply (compress_detects (closed_graph f)).mpr
  intro v x y dx dy hx hy
  have stepX := (each_arc_forward hx.1).resolve_left (fun h => dx (Subtype.ext h))
  have stepY := (each_arc_forward hy.1).resolve_left (fun h => dy (Subtype.ext h))
  exact Subtype.ext (stepX.trans stepY.symm)

private theorem node_origin {f : CNF Nat} {v : Nat} (listed : v ∈ (graphOf (instanceFor f)).1) :
    ∃ x ∈ f.distinctVars,v = name x 0 ∨ v = name x 1 ∨ v = name x 2 := by
  rw [graph_nodes] at listed
  obtain ⟨x,live,h⟩ := List.mem_flatMap.mp listed
  exact ⟨x,live,by simpa only [List.mem_cons,List.not_mem_nil,or_false] using h⟩

theorem advance_arc {f : CNF Nat} {v : Nat} (listed : v ∈ (graphOf (instanceFor f)).1) :
    (v,advance v) ∈ (graphOf (instanceFor f)).2 := by
  rw [graph_edges]
  obtain ⟨x,live,h⟩ := node_origin listed
  have ⟨first,second,last⟩ := advance_names x
  rcases h with rfl | rfl | rfl <;> exact List.mem_flatMap.mpr ⟨x,live,by simp [arcs,first,second,last]⟩

theorem advance_period {f : CNF Nat} {v : Nat} (listed : v ∈ (graphOf (instanceFor f)).1) :
    advance (advance (advance v)) = v ∧ advance v ≠ v := by
  obtain ⟨x,_,h⟩ := node_origin listed
  have ⟨first,second,last⟩ := advance_names x
  rcases h with rfl | rfl | rfl
  · exact ⟨by rw [first,second,last],by rw [first]; unfold name; omega⟩
  · exact ⟨by rw [second,last,first],by rw [second]; unfold name; omega⟩
  · exact ⟨by rw [last,first,second],by rw [last]; unfold name; omega⟩

theorem all_arcs_supported (f : CNF Nat) : supported (graphOf (instanceFor f)) = (graphOf (instanceFor f)).2 := by
  let g := graphOf (instanceFor f)
  have closed := closed_graph f
  let step (v : Node g.1) : Node g.1 :=
    ⟨advance v.val,List.mem_toFinset.mpr (closed.1 _ (advance_arc (List.mem_toFinset.mp v.property))).2⟩
  have follows (v : Node g.1) : arc g v (step v) := advance_arc (List.mem_toFinset.mp v.property)
  have period (v : Node g.1) : step (step (step v)) = v :=
    Subtype.ext (advance_period (List.mem_toFinset.mp v.property)).1
  change supported g = g.2
  apply List.filter_eq_self.mpr
  intro e used
  obtain ⟨u,w⟩ := e
  obtain ⟨inU,inW⟩ := closed.1 (u,w) used
  let v : Node g.1 := ⟨u,List.mem_toFinset.mpr inU⟩
  let z : Node g.1 := ⟨w,List.mem_toFinset.mpr inW⟩
  have supportedPair : Allowed (arc g) v z := by
    rcases each_arc_forward used with loop | moves
    · have same : z = v := Subtype.ext loop
      rw [same]
      exact ⟨closed.2 _ inU,.refl⟩
    · have same : z = step v := Subtype.ext moves
      rw [same]
      refine ⟨follows v,?_⟩
      have backward : Reach (arc g) (step v) (step (step (step v))) :=
        (Relation.ReflTransGen.single (follows (step v))).tail (follows (step (step v)))
      rwa [period v] at backward
  exact (List.mem_filter.mp ((supported_exact closed).mpr supportedPair)).2

theorem compress_returns_cycles (f : CNF Nat) : compress (graphOf (instanceFor f)) =
    some ((graphOf (instanceFor f)).1.map (fun v => (v,advance v))) := by
  let g := graphOf (instanceFor f)
  have success : overflow (groups g) = false := by
    have yes : (compress g).isSome = true := compressed_exists f
    cases h : overflow (groups g)
    · rfl
    · simp [compress,h] at yes
  have options (v : Nat) (live : v ∈ g.1) : alternatives (supported g) v = [advance v] := by
    have small : (alternatives (supported g) v).length ≤ 1 := by
      have every : ∀ x ∈ g.1,(alternatives (supported g) x).length ≤ 1 := by
        simpa [overflow,groups,List.any_eq_false] using success
      exact every v live
    have useful : advance v ∈ alternatives (supported g) v := alternatives_mem.mpr
      ⟨(all_arcs_supported f).symm ▸ advance_arc live,(advance_period live).2⟩
    cases values : alternatives (supported g) v with
    | nil => simp [values] at useful
    | cons picked tail =>
      cases tail with
      | nil => simp [values] at useful; simp [useful]
      | cons next rest => simp [values] at small
  change compress g = _
  rw [compress,show overflow (groups g) = false from success]
  simp only [Bool.false_eq_true,↓reduceIte,Option.some.injEq,proposed,groups,List.map_map]
  apply List.map_congr_left
  intro v live
  simp [options v live,g]

theorem graph_covers_source {f : CNF Nat} {v : Nat} (active : v ∈ f.distinctVars) :
    name v 0 ∈ (graphOf (instanceFor f)).1 := by
  rw [graph_nodes]
  exact List.mem_flatMap.mpr ⟨v,active,by simp⟩

private theorem name_quotient (v : Nat) {slot : Nat} (small : slot < 3) : name v slot / 3 = v := by
  unfold name
  omega

theorem advance_preserves_owner {f : CNF Nat} {v : Nat} (listed : v ∈ (graphOf (instanceFor f)).1) :
    advance v / 3 = v / 3 := by
  obtain ⟨x,_,atBlock⟩ := node_origin listed
  have ⟨a,b,c⟩ := advance_names x
  have q0 := name_quotient x (by decide : 0 < 3)
  have q1 := name_quotient x (by decide : 1 < 3)
  have q2 := name_quotient x (by decide : 2 < 3)
  rcases atBlock with rfl | rfl | rfl
  · rw [a,q0,q1]
  · rw [b,q1,q2]
  · rw [c,q2,q0]

theorem every_model_lifts_to_reserved_matching {f : CNF Nat} {a : Nat → Bool} (yes : f.eval a = true) :
    let q := instanceFor f
    ∃ model : Nat → Bool, q.2.eval model = true ∧ ∃ assign : Nat → Nat,
      Set.InjOn assign {v | v ∈ (graphOf q).1} ∧ ∀ v ∈ (graphOf q).1,
        ∃ row ∈ q.1,row.1 = assign v ∧ (v,model v) ∈ row.2 := by
  let q := instanceFor f
  let model (v : Nat) := a (v/3)
  let assign (v : Nat) := if model v then advance v else v
  refine ⟨model,?_,assign,?_,?_⟩
  · have same : model ∘ (fun v => name v 0) = a := funext (fun v => by
      simp [model,name_quotient v (by decide : 0 < 3)])
    simpa only [instanceFor,CNF.eval_relabel,same] using yes
  · intro v hv w hw collision
    have stays (u : Nat) (listed : u ∈ (graphOf q).1) : assign u / 3 = u/3 := by
      cases h : model u <;> simp [assign,h,advance_preserves_owner listed]
    have same : v/3 = w/3 := (stays v hv).symm.trans ((congrArg (fun x => x/3) collision).trans (stays w hw))
    have read : model v = model w := congrArg a same
    cases hvSign : model v
    · have hwSign := read.symm.trans hvSign
      simpa [assign,hvSign,hwSign] using collision
    · have hwSign := read.symm.trans hvSign
      have successors : advance v = advance w := by simpa [assign,hvSign,hwSign] using collision
      have direct := congrArg (fun n => advance (advance n)) successors
      rw [(advance_period hv).1,(advance_period hw).1] at direct
      exact direct
  · intro v live
    obtain ⟨x,used,inCycle⟩ := node_origin live
    have ⟨first,second,last⟩ := advance_names x
    have q0 := name_quotient x (by decide : 0 < 3)
    have q1 := name_quotient x (by decide : 1 < 3)
    have q2 := name_quotient x (by decide : 2 < 3)
    have inBlock : ∃ row ∈ block x,row.1 = assign v ∧ (v,model v) ∈ row.2 := by
      rcases inCycle with rfl | rfl | rfl <;> cases truth : a x <;>
        simp [block,assign,model,q0,q1,q2,truth,first,second,last]
    obtain ⟨row,listed,eq,sign⟩ := inBlock
    exact ⟨row,List.mem_flatMap.mpr ⟨x,used,listed⟩,eq,sign⟩

theorem residual_unchanged (f : CNF Nat) :
    Alternating.cycleFormula root (fun _ => false) (fun _ => true) (instanceFor f).2 = (instanceFor f).2 := by
  have rows (r : Clause Nat) : Alternating.cycleClause root (fun _ => false) (fun _ => true)
      (r.relabel (fun v => name v 0)) = some (r.relabel (fun v => name v 0)) := by
    induction r with
    | nil => rfl
    | cons l tail ih =>
      obtain ⟨v,b⟩ := l
      change Alternating.cycleClause root (fun _ => false) (fun _ => true)
        ((name v 0,b) :: Clause.relabel (fun w => name w 0) tail) =
        some ((name v 0,b) :: Clause.relabel (fun w => name w 0) tail)
      cases b <;> simp [Alternating.cycleClause,name_root v (by decide : 0 < 3),ih]
  have all (g : CNF Nat) : (g.relabel (fun v => name v 0)).filterMap
      (Alternating.cycleClause root (fun _ => false) (fun _ => true)) = g.relabel (fun v => name v 0) := by
    induction g with
    | nil => rfl
    | cons r tail ih =>
      change (r.relabel (fun v => name v 0) :: CNF.relabel (fun v => name v 0) tail).filterMap _ = _ :: _
      simp only [List.filterMap_cons,rows r,ih]
      rfl
  exact all f

theorem lifted_satisfiable (f : CNF Nat) : (formula (instanceFor f)).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    have both : CNF.eval a ((instanceFor f).1.map Prod.snd) = true ∧ ((instanceFor f).2).eval a = true := by
      simpa only [formula,CNF.eval_append,Bool.and_eq_true] using yes
    refine ⟨a ∘ (fun v => name v 0),?_⟩
    simpa only [instanceFor,CNF.eval_relabel] using both.2
  · rintro ⟨a,yes⟩
    let lift (v : Nat) := a (v/3)
    have reads (v slot : Nat) (low : slot < 3) : lift (name v slot) = a v := by
      have quotient : name v slot / 3 = v := by unfold name; omega
      simp only [lift,quotient]
    have held : CNF.eval lift ((instanceFor f).1.map Prod.snd) = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨⟨key,row⟩,used,rfl⟩ := List.mem_map.mp hr
      obtain ⟨v,_,ins⟩ := List.mem_flatMap.mp used
      simp only [block,List.mem_cons,List.not_mem_nil,or_false] at ins
      have h0 := reads v 0 (by decide)
      have h1 := reads v 1 (by decide)
      have h2 := reads v 2 (by decide)
      rcases ins with h | h | h <;> cases h <;>
        cases b : a v <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,h0,h1,h2,b]
    have same : lift ∘ (fun v => name v 0) = a := funext (fun v => reads v 0 (by decide))
    refine ⟨lift,?_⟩
    rw [formula,CNF.eval_append,held]
    simp only [Bool.true_and,instanceFor,CNF.eval_relabel,same,yes]

theorem lifted_width {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ formula (instanceFor f),r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with held | rest
  · obtain ⟨⟨key,row⟩,there,rfl⟩ := List.mem_map.mp held
    obtain ⟨v,_,ins⟩ := List.mem_flatMap.mp there
    simp only [block,List.mem_cons,List.not_mem_nil,or_false] at ins
    rcases ins with h | h | h <;> cases h <;> exact Nat.le_succ 2
  · obtain ⟨source,here,rfl⟩ := List.mem_map.mp rest
    simpa [Clause.relabel] using small source here

end CanonicalResidual.SignedChoice.CyclicSupport.IndependentCycles

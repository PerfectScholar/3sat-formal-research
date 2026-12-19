import ResidualCommonNeighborContext

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence (Formula)

set_option maxRecDepth 22500
set_option maxHeartbeats 13000000

abbrev State := Bool × Bool × Bool
abbrev Bag := Nat × Nat × Nat × Nat

def states : List State :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem states_complete (s : State) : s ∈ states := by
  obtain ⟨a,b,c⟩ := s
  cases a <;> cases b <;> cases c <;> decide

def nameAt (order : List Nat) (i : Nat) : Nat := order.getD (i % order.length) 0

def bagAt (order : List Nat) (i : Nat) : Bag :=
  (nameAt order i,nameAt order (i+1),nameAt order (i+2),nameAt order (i+3))

def bags (order : List Nat) : List Bag := (List.range order.length).map (bagAt order)

def names (q : Bag) : List Nat := [q.1,q.2.1,q.2.2.1,q.2.2.2]

def contained (q : Bag) (r : Clause Nat) : Bool := r.all (fun l => (names q).contains l.1)

def inside (f : Formula) (q : Bag) : Formula := f.filter (contained q)

def covers (f : Formula) (order : List Nat) : Bool :=
  f.all (fun r => (bags order).any (fun q => contained q r))

def valuation (q : Bag) (left right : State) (v : Nat) : Bool :=
  if v = q.1 then left.1
  else if v = q.2.1 then left.2.1
  else if v = q.2.2.1 then left.2.2
  else if v = q.2.2.2 then right.2.2 else false

def transition (f : Formula) (q : Bag) (left right : State) : Bool :=
  ((left.2.1 == right.1) && (left.2.2 == right.2.1)) &&
    (inside f q).eval (valuation q left right)

abbrev Table := List (State × State)

def moves : Table := states.flatMap (fun left => states.map (left,·))

def table (f : Formula) (q : Bag) : Table := moves.filter (fun p => transition f q p.1 p.2)

def preimage (target : Table × List State) : List State :=
  states.filter (fun a => target.2.any (fun b => target.1.contains (a,b)))

def follows (code : List Table) (start : State) : Bool :=
  (code.reverse.foldl (fun seen t => preimage (t,seen)) [start]).contains start

def compile (f : Formula) (order : List Nat) : List Table := (bags order).map (table f)

def exhaust (f : Formula) (order : List Nat) : Bool :=
  let code := compile f order
  states.any (follows code)

def valid (f : Formula) (order : List Nat) : Bool :=
  decide (4 ≤ order.length) && (order.dedup == order) && covers f order

def inspect (f : Formula) (order : List Nat) : Option Bool :=
  if valid f order then some (exhaust f order) else none

def Route (f : Formula) : List Bag → State → State → Prop
  | [],left,right => left = right
  | q :: rest,left,right => ∃ next,transition f q left next = true ∧ Route f rest next right

private theorem reverse_fold_preimage (code : List Table) (initial : List State) :
    code.reverse.foldl (fun seen t => preimage (t,seen)) initial =
      code.foldr (fun t seen => preimage (t,seen)) initial := by
  induction code with
  | nil => rfl
  | cons t ts ih => simp [List.foldl_append,ih]

private theorem table_mem {f : Formula} {q : Bag} {a b : State} :
    (a,b) ∈ table f q ↔ transition f q a b = true := by
  have all : (a,b) ∈ moves :=
    List.mem_flatMap.mpr ⟨a,states_complete a,List.mem_map_of_mem (states_complete b)⟩
  simp [table,all]

private theorem route_membership (f : Formula) (jobs : List Bag) (left right : State) :
    left ∈ (jobs.map (table f)).foldr (fun t seen => preimage (t,seen)) [right] ↔ Route f jobs left right := by
  induction jobs generalizing left with
  | nil => simp [Route]
  | cons q qs ih =>
    simp only [List.map_cons,List.foldr_cons,preimage,List.mem_filter,states_complete,true_and,List.any_eq_true,
      Route,List.contains_iff_mem,table_mem]
    constructor
    · rintro ⟨b,hb,step⟩
      exact ⟨b,step,(ih b).mp hb⟩
    · rintro ⟨b,step,tail⟩
      exact ⟨b,(ih b).mpr tail,step⟩

theorem route_trace (f : Formula) (jobs : List Bag) (left right : State) :
    Route f jobs left right ↔ ∃ s : Nat → State, s 0 = left ∧ s jobs.length = right ∧
      ∀ i < jobs.length, transition f (jobs.getD i (0,0,0,0)) (s i) (s (i+1)) = true := by
  induction jobs generalizing left with
  | nil =>
    constructor
    · intro same
      exact ⟨fun _ => left,rfl,same,by simp⟩
    · rintro ⟨s,first,last,_⟩
      exact first.symm.trans last
  | cons q qs ih =>
    constructor
    · rintro ⟨next,legal,rest⟩
      obtain ⟨s,first,last,step⟩ := (ih next).mp rest
      let full : Nat → State
        | 0 => left
        | k+1 => s k
      refine ⟨full,rfl,last,?_⟩
      intro i hi
      cases i with
      | zero => simpa [full,first] using legal
      | succ k => exact step k (by simpa using hi)
    · rintro ⟨s,first,last,step⟩
      refine ⟨s 1,?_ ,(ih (s 1)).mpr ⟨fun k => s (k+1),rfl,last,?_⟩⟩
      · simpa [first] using step 0 (by simp)
      · intro i hi
        exact step (i+1) (by simpa using hi)

private theorem bags_length (order : List Nat) : (bags order).length = order.length := by
  simp [bags]

private theorem bags_getD {order : List Nat} {i : Nat} (live : i < order.length) :
    (bags order).getD i (0,0,0,0) = bagAt order i := by
  have within : i < (bags order).length := by simpa [bags_length] using live
  rw [List.getD_eq_getElem _ _ within]
  simp [bags]

private theorem state_cycle_iff (f : Formula) (order : List Nat) :
    exhaust f order = true ↔ ∃ s : Nat → State, s order.length = s 0 ∧
      ∀ i < order.length, transition f (bagAt order i) (s i) (s (i+1)) = true := by
  simp only [exhaust,List.any_eq_true,follows,compile,List.contains_iff_mem,reverse_fold_preimage,route_membership,
    states_complete,true_and,route_trace,bags_length]
  constructor
  · rintro ⟨left,s,first,last,step⟩
    exact ⟨s,last.trans first.symm,fun i hi => by simpa only [← List.getD_eq_getElem?_getD,bags_getD hi] using step i hi⟩
  · rintro ⟨s,loop,step⟩
    exact ⟨s 0,s,rfl,loop,fun i hi => by simpa only [← List.getD_eq_getElem?_getD,bags_getD hi] using step i hi⟩

private theorem local_agrees (q : Bag) (a : Nat → Bool)
    {left right : State} (x : left.1 = a q.1) (y : left.2.1 = a q.2.1)
    (z : left.2.2 = a q.2.2.1) (w : right.2.2 = a q.2.2.2) {v : Nat} (seen : v ∈ names q) :
    valuation q left right v = a v := by
  simp only [names,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  · simp [valuation,x]
  · simp only [valuation,x,y,ite_true]
    split
    · rename_i eq
      exact congrArg a eq.symm
    · rfl
  · simp only [valuation,x,y,z,ite_true]
    split
    · rename_i eq
      exact congrArg a eq.symm
    · split
      · rename_i eq
        exact congrArg a eq.symm
      · rfl
  · simp only [valuation,x,y,z,w,ite_true]
    split
    · rename_i eq
      exact congrArg a eq.symm
    · split
      · rename_i eq
        exact congrArg a eq.symm
      · split
        · rename_i eq
          exact congrArg a eq.symm
        · rfl

private theorem forward_from_model {f : Formula} {order : List Nat} {a : Nat → Bool} (model : f.eval a = true) :
    exhaust f order = true := by
  let s (i : Nat) : State := (a (nameAt order i),a (nameAt order (i+1)),a (nameAt order (i+2)))
  apply (state_cycle_iff f order).mpr
  refine ⟨s,?_,?_⟩
  · have wrap (j : Nat) : nameAt order (order.length+j) = nameAt order j := by simp [nameAt,Nat.add_mod_left]
    have start : nameAt order order.length = nameAt order 0 := by simpa only [Nat.add_zero] using wrap 0
    simp [s,wrap,start]
  · intro i hi
    have localModel : (inside f (bagAt order i)).eval (valuation (bagAt order i) (s i) (s (i+1))) = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r listed
      obtain ⟨used,span⟩ := List.mem_filter.mp listed
      have which := (CNF.eval_eq_true_iff ..).mp model r used
      rw [Clause.eval_congr (fun l hl => ?_)]
      · exact which
      · exact local_agrees _ a rfl rfl rfl
          (by simp [bagAt,s,Nat.add_assoc])
          (List.contains_iff_mem.mp (List.all_eq_true.mp span l hl))
    simp [transition,s,Nat.add_assoc,localModel]

private theorem conservation {order : List Nat} (clean : order.Nodup) (i : Nat) (active : 0 < order.length)
    (s : Nat → State) :
    (s (order.idxOf (nameAt order i))).1 = (s (i % order.length)).1 := by
  have hr := Nat.mod_lt i active
  have idx : order.idxOf (nameAt order i) = i%order.length := by
    rw [nameAt,List.getD_eq_getElem _ _ hr,clean.idxOf_getElem]
  rw [idx]

private theorem back_to_model {f : Formula} {order : List Nat} (clean : order.Nodup)
    (positive : 0 < order.length) (coverage : covers f order = true)
    (pass : exhaust f order = true) : f.Satisfiable := by
  obtain ⟨s,loop,step⟩ := (state_cycle_iff f order).mp pass
  let n := order.length
  let a (v : Nat) := (s (order.idxOf v)).1
  have stateWrap (i : Nat) (hi : i<n) : s ((i+1)%n) = s (i+1) := by
    by_cases small : i+1<n
    · rw [Nat.mod_eq_of_lt small]
    · rw [show i+1=n by omega,Nat.mod_self,loop]
  have shifts (i : Nat) (hi : i<n) : (s i).2.1 = (s (i+1)).1 ∧ (s i).2.2 = (s (i+1)).2.1 := by
    have h := (Bool.and_eq_true_iff.mp (step i hi)).1
    exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1,beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2⟩
  have atFirst (i : Nat) : a (nameAt order i) = (s (i%n)).1 :=
    conservation clean i positive s
  have atSecond (i : Nat) (hi : i<n) : (s i).2.1 = a (nameAt order (i+1)) := by
    rw [atFirst,stateWrap i hi]
    exact (shifts i hi).1
  have atThird (i : Nat) (hi : i<n) : (s i).2.2 = a (nameAt order (i+2)) := by
    have next : (i+1)%n<n := Nat.mod_lt _ positive
    calc
      _ = (s (i+1)).2.1 := (shifts i hi).2
      _ = (s ((i+1)%n)).2.1 := by rw [stateWrap i hi]
      _ = a (nameAt order ((i+1)%n+1)) := atSecond _ next
      _ = a (nameAt order (i+2)) := by simp [nameAt,n,Nat.mod_add_mod,Nat.add_assoc]
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨q,hq,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp coverage r hr)
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  have live := List.mem_range.mp hi
  have localModel := (Bool.and_eq_true_iff.mp (step i live)).2
  have vr := (CNF.eval_eq_true_iff ..).mp localModel r (List.mem_filter.mpr ⟨hr,yes⟩)
  rw [Clause.eval_congr (fun l hl => ?_)] at vr
  · exact vr
  · apply local_agrees (bagAt order i) a
    · rw [bagAt,atFirst,Nat.mod_eq_of_lt live]
    · exact atSecond i live
    · exact atThird i live
    · have next : (i+1)%n<n := Nat.mod_lt _ positive
      calc
        _ = (s ((i+1)%n)).2.2 := by rw [stateWrap i live]
        _ = a (nameAt order ((i+1)%n+2)) := atThird _ next
        _ = a (nameAt order (i+3)) := by simp [nameAt,n,Nat.mod_add_mod,Nat.add_assoc]
    · exact List.contains_iff_mem.mp (List.all_eq_true.mp yes l hl)

theorem exhaust_exact {f : Formula} {order : List Nat} (ready : valid f order = true) :
    exhaust f order = true ↔ f.Satisfiable := by
  obtain ⟨⟨size,unique⟩,coverage⟩ := Bool.and_eq_true_iff.mp ready |>.imp
    (fun h => Bool.and_eq_true_iff.mp h) id
  have enough := of_decide_eq_true size
  have clean : order.Nodup := List.dedup_eq_self.mp (beq_iff_eq.mp unique)
  exact ⟨back_to_model clean (by omega) coverage,fun ⟨a,model⟩ => forward_from_model (order := order) model⟩

theorem inspect_exact {f : Formula} {order : List Nat} {b : Bool} (result : inspect f order = some b) :
    b = true ↔ f.Satisfiable := by
  unfold inspect at result
  split at result
  · rename_i ready
    exact (Option.some.inj result) ▸ exhaust_exact ready
  · cases result

#print axioms route_trace
#print axioms exhaust_exact
#print axioms inspect_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow

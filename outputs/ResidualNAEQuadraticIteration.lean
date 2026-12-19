import ResidualNAEQuadraticBatchDiscover
import ResidualProbeSharedSeedPairPendantProfile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Iteration

open Cslib.Logic.PL
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Pendant (alternatives alternatives_complete)
open scoped BigOperators

set_option maxHeartbeats 1700000

abbrev Round := Centres × Energy

def couplingOf (t : Term) : Coupling := ((t.1.getD 0 0,t.1.getD 1 0),t.2)

def pairs (ts : Terms) : List Coupling :=
  (ts.filter (fun t => t.1.length == 2)).map couplingOf

def resume (target : Int) (ts : Terms) : Energy := (8*target - weightAt ts [],pairs ts)

def advance (e : Energy) : Option Round := do
  let cs ← pickCentres e.2
  let reduced ← batchReduce (cs,e.2)
  return (cs,resume e.1 reduced)

def tick (e : Energy) : Energy := ((advance e).map Prod.snd).getD e

def fuel (e : Energy) : Nat := (liveNames e.2).length

def close (e : Energy) : Energy := tick^[fuel e] e

def Feasible (e : Energy) : Prop := ∃ a : Nat → Bool, energyCost a e.2 ≤ (e.1 : ℚ)

theorem advance_data {e : Energy} {cs : Centres} {next : Energy}
    (h : advance e = some (cs,next)) :
    pickCentres e.2 = some cs ∧ ∃ ts, batchReduce (cs,e.2) = some ts ∧ resume e.1 ts = next := by
  cases hp : pickCentres e.2 with
  | none => simp [advance,hp] at h
  | some names =>
    cases hb : batchReduce (names,e.2) with
    | none => simp [advance,hp,hb] at h
    | some ts =>
      have eq : names = cs ∧ resume e.1 ts = next := by simpa [advance,hp,hb] using h
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨rfl,ts,hb,rfl⟩

theorem reduced_data {p : Input} {ts : Terms} (h : batchReduce p = some ts) :
    checkedInput p = true ∧ pairwiseOnly (aggregate (polynomial p)) = true ∧
      aggregate (polynomial p) = ts := by
  have ready : checkedInput p = true := by cases g : checkedInput p <;> simp_all [batchReduce]
  have size : pairwiseOnly (aggregate (polynomial p)) = true := by
    cases g : pairwiseOnly (aggregate (polynomial p)) <;> simp_all [batchReduce]
  exact ⟨ready,size,by simpa [batchReduce,ready,size] using h⟩

private theorem edge_shape (u v : Nat) : edgeSupport u v = [] ∨ (edgeSupport u v).length = 2 := by
  by_cases h : u = v
  · exact Or.inl (by simp [edgeSupport,h])
  · exact Or.inr (by rw [edgeSupport,ite_eq_right h,ordered,List.length_insertionSort]; rfl)

private theorem key_shape (q : Four) (m : Face) :
    key q m = [] ∨ (key q m).length = 2 ∨ (key q m).length = 4 := by
  rcases m with ⟨_ | _,_ | _,_ | _⟩
  · exact Or.inl rfl
  · exact (edge_shape ..).imp id Or.inl
  · exact (edge_shape ..).imp id Or.inl
  · exact (edge_shape ..).imp id Or.inl
  · exact (edge_shape ..).imp id Or.inl
  · exact (edge_shape ..).imp id Or.inl
  · exact (edge_shape ..).imp id Or.inl
  · right
    right
    change (ordered (names q)).length = 4
    rw [ordered,List.length_insertionSort]
    rfl

theorem key_from_polynomial {p : Input} {t : Term} (used : t ∈ polynomial p) :
    (∃ e ∈ exterior p.1 p.2, t.1 = edgeSupport e.1.1 e.1.2) ∨
      ∃ v ∈ p.1, ∃ m : Face, t.1 = key (atFour (spokes v p.2)) m := by
  rcases List.mem_append.mp used with first | second
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp first
    exact Or.inl ⟨e,he,rfl⟩
  · obtain ⟨v,hv,localHit⟩ := List.mem_flatMap.mp second
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp localHit
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hs
    exact Or.inr ⟨v,hv,m,rfl⟩

theorem reduced_shape {p : Input} {ts : Terms} (h : batchReduce p = some ts) {t : Term} (ht : t ∈ ts) :
    t.1 = [] ∨ t.1.length = 2 := by
  obtain ⟨_,short,eq⟩ := reduced_data h
  subst ts
  have len := of_decide_eq_true (List.all_eq_true.mp short t ht)
  obtain ⟨⟨s,hs,he⟩,_⟩ := mem_aggregate ht
  rcases key_from_polynomial hs with ⟨e,_,hk⟩ | ⟨v,_,m,hk⟩
  · rw [← he,hk]
    exact edge_shape ..
  · have shape := key_shape (atFour (spokes v p.2)) m
    rw [← hk,he] at shape
    rcases shape with zero | two | four
    · exact Or.inl zero
    · exact Or.inr two
    · omega

theorem pairs_origin {ts : Terms} {e : Coupling} (he : e ∈ pairs ts) :
    ∃ t ∈ ts, t.1 = [e.1.1,e.1.2] ∧ t.2 = e.2 := by
  obtain ⟨⟨s,k⟩,used,rfl⟩ := List.mem_map.mp he
  obtain ⟨yes,size⟩ := List.mem_filter.mp used
  have two : s.length = 2 := beq_iff_eq.mp size
  obtain _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩ := s <;> simp_all [couplingOf]

theorem packed_value (a : Nat → Bool) (ts : Terms) (good : ∀ t ∈ ts, t.1 = [] ∨ t.1.length = 2) :
    value a ts = (weightAt ts [] : ℚ) + energyCost a (pairs ts) := by
  induction ts with
  | nil => simp [value,weightAt,pairs,energyCost]
  | cons t ts ih =>
    have h := good _ List.mem_cons_self
    have rest := ih (fun e he => good e (List.mem_cons_of_mem _ he))
    obtain ⟨s,k⟩ := t
    change (k : ℚ) * monomial a s + value a ts = _
    rw [rest]
    rcases h with empty | two
    · change s = [] at empty
      subst s
      simp [pairs,energyCost,weightAt,monomial,add_assoc]
    · change s.length = 2 at two
      obtain _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩ := s
      all_goals simp at two
      simp [pairs,couplingOf,energyCost,couplingCost,weightAt,monomial,product]
      ring

theorem advance_projection (a : Nat → Bool) {e : Energy} {cs : Centres} {next : Energy}
    (h : advance e = some (cs,next)) :
    energyCost a next.2 ≤ (next.1 : ℚ) ↔ ∃ b, energyCost (extension cs a b) e.2 ≤ (e.1 : ℚ) := by
  obtain ⟨_,ts,hb,rfl⟩ := advance_data h
  obtain ⟨_,every,⟨b,best⟩⟩ := batchReduce_exact a hb
  have cost := packed_value a ts (fun t ht => reduced_shape hb ht)
  simp only [resume,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  constructor
  · intro le
    refine ⟨b,?_⟩
    linarith only [le,best,cost]
  · rintro ⟨c,yes⟩
    have le := every c
    linarith only [le,cost,yes]

theorem tick_exact (e : Energy) : Feasible (tick e) ↔ Feasible e := by
  cases h : advance e with
  | none => simp [tick,h]
  | some r =>
    obtain ⟨cs,next⟩ := r
    simp only [tick,h,Option.map_some,Option.getD_some]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨b,hb⟩ := (advance_projection a h).mp ha
      exact ⟨extension cs a b,hb⟩
    · rintro ⟨a,ha⟩
      refine ⟨a,(advance_projection a h).mpr ⟨a,?_⟩⟩
      have same : extension cs a a = a := funext (fun v => by simp [extension])
      rwa [same]

theorem iterate_exact (e : Energy) (n : Nat) : Feasible (tick^[n] e) ↔ Feasible e := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',tick_exact,ih]

theorem live_hit {v : Nat} {es : List Coupling} :
    v ∈ liveNames es ↔ ∃ e ∈ es, v = e.1.1 ∨ v = e.1.2 := by
  simp only [liveNames,List.mem_eraseDups,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]

theorem live_nodup (es : List Coupling) : (liveNames es).Nodup :=
  List.nodup_eraseDups ..

theorem picked_profile {es : List Coupling} {cs : Centres} (h : pickCentres es = some cs) :
    cs ≠ [] ∧ ∀ v ∈ cs, v ∈ liveNames es ∧ (spokes v es).length = 4 := by
  cases h' : chooseKey (catalogue es) with
  | none => simp [pickCentres,h'] at h
  | some s =>
    have eq : groupMembers (catalogue es) s = cs := by simpa [pickCentres,h'] using h
    subst cs
    obtain ⟨⟨r,hr,hr'⟩,_⟩ := chooseKey_exact h'
    have existsMember : r.1 ∈ groupMembers (catalogue es) s :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,beq_iff_eq.mpr hr'⟩)
    refine ⟨fun empty => by simp [empty] at existsMember,?_⟩
    intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    have hrow := (List.mem_filter.mp (List.mem_filter.mp he).1)
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hrow.1
    by_cases guard : ((spokes w es).length == 4 && eligible (spokes w es)) = true
    · have four := beq_iff_eq.mp (Bool.and_eq_true_iff.mp guard).1
      simpa only [centreReport,guard,ite_true] using And.intro hw four
    · have no : ((centreReport w (spokes w es)).2.2 != 0) = true := hrow.2
      simp [centreReport,guard] at no

private theorem edgeSupport_mem {x y v : Nat} (h : v ∈ edgeSupport x y) : x ≠ y ∧ (v = x ∨ v = y) := by
  by_cases same : x = y
  · simp [edgeSupport,same] at h
  · rw [edgeSupport,ite_eq_right same] at h
    have used := (List.perm_insertionSort (· ≤ ·) [x,y]).mem_iff.mp h
    exact ⟨same,by simpa using used⟩

private theorem key_mem_names {q : Four} {m : Face} {v : Nat} (h : v ∈ key q m) : v ∈ names q := by
  rcases m with ⟨_ | _,_ | _,_ | _⟩
  · simp [key] at h
  all_goals try
    simp only [key] at h
    rcases (edgeSupport_mem h).2 with eq | eq
    all_goals rw [eq]; simp [names]
  exact (List.perm_insertionSort (· ≤ ·) _).mem_iff.mp h

private theorem names_full (ss : List Spoke) (four : ss.length = 4) :
    names (atFour ss) = ss.map Prod.fst := by
  obtain _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,_ | ⟨k,tail⟩⟩⟩⟩⟩ := ss <;>
    simp [names,atFour] at four ⊢

theorem output_names {e : Energy} {cs : Centres} {next : Energy} (h : advance e = some (cs,next)) :
    ∀ v ∈ liveNames next.2, v ∈ liveNames e.2 ∧ v ∉ cs := by
  obtain ⟨picked,ts,hb,rfl⟩ := advance_data h
  have prof := (picked_profile picked).2
  obtain ⟨ready,_,eq⟩ := reduced_data hb
  have independent' : independent cs e.2 = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).1).2
  intro v hv
  obtain ⟨k,hk,whereAt⟩ := live_hit.mp hv
  obtain ⟨t,ht,keyEq,_⟩ := pairs_origin hk
  have atKey : v ∈ t.1 := by rw [keyEq]; simpa using whereAt
  rw [← eq] at ht
  obtain ⟨⟨s,hs,se⟩,_⟩ := mem_aggregate ht
  have inTerm : v ∈ s.1 := by rwa [se]
  rcases key_from_polynomial hs with ⟨r,hr,shape⟩ | ⟨pivot,hp,m,shape⟩
  · obtain ⟨used,clear⟩ := List.mem_filter.mp hr
    rw [shape] at inTerm
    obtain ⟨ne,loc⟩ := edgeSupport_mem inTerm
    have outer : r.1.1 ∉ cs ∧ r.1.2 ∉ cs := by simpa [hasCentre,ne] using clear
    exact ⟨live_hit.mpr ⟨r,used,loc⟩,by rcases loc with rfl | rfl; exact outer.1; exact outer.2⟩
  · rw [shape] at inTerm
    have inSpokes := key_mem_names inTerm
    rw [names_full _ (prof pivot hp).2] at inSpokes
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp inSpokes
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    obtain ⟨used,touch⟩ := List.mem_filter.mp hr
    obtain ⟨⟨x,y⟩,k⟩ := r
    have shape : x ≠ y ∧ (x = pivot ∨ y = pivot) := by simpa [touches] using touch
    rcases shape.2 with rfl | rfl
    · have h' := List.all_eq_true.mp independent' _ used
      have absent : y ∉ cs := by simpa [shape.1,hp] using h'
      change other x ((x,y),k) ∈ _ ∧ other x ((x,y),k) ∉ _
      simpa [other] using And.intro (live_hit.mpr ⟨((x,y),k),used,Or.inr rfl⟩ : y ∈ liveNames e.2) absent
    · have h' := List.all_eq_true.mp independent' _ used
      have absent : x ∉ cs := by simpa [shape.1,hp] using h'
      change other y ((x,y),k) ∈ _ ∧ other y ((x,y),k) ∉ _
      simpa [other,shape.1] using And.intro (live_hit.mpr ⟨((x,y),k),used,Or.inl rfl⟩ : x ∈ liveNames e.2) absent

theorem advance_strict {e : Energy} {cs : Centres} {next : Energy} (h : advance e = some (cs,next)) :
    fuel next < fuel e := by
  have picked := (advance_data h).1
  obtain ⟨nonempty,here⟩ := picked_profile picked
  have incl : (liveNames next.2).toFinset ⊆ (liveNames e.2).toFinset := fun v hv =>
    List.mem_toFinset.mpr (output_names h v (List.mem_toFinset.mp hv)).1
  have proper : (liveNames next.2).toFinset ⊂ (liveNames e.2).toFinset := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨incl,?_⟩
    obtain ⟨v,vs,rfl⟩ := List.exists_cons_of_ne_nil nonempty
    intro eq
    have hin := List.mem_toFinset.mpr (here v List.mem_cons_self).1
    rw [← eq] at hin
    exact (output_names h v (List.mem_toFinset.mp hin)).2 List.mem_cons_self
  have short := Finset.card_lt_card proper
  simpa only [fuel,List.toFinset_card_of_nodup (live_nodup next.2),
    List.toFinset_card_of_nodup (live_nodup e.2)] using short

theorem tick_live (e : Energy) : liveNames (tick e).2 ⊆ liveNames e.2 := by
  cases h : advance e with
  | none => simp [tick,h]
  | some r =>
    obtain ⟨cs,next⟩ := r
    intro v hv
    simp only [tick,h,Option.map_some,Option.getD_some] at hv
    exact (output_names h v hv).1

theorem close_fixed (e : Energy) : advance (close e) = none := by
  have stabilize (n : Nat) (e : Energy) (enough : fuel e ≤ n) : advance (tick^[n] e) = none := by
    induction n generalizing e with
    | zero =>
      cases h : advance e with
      | none => exact h
      | some r =>
        obtain ⟨cs,next⟩ := r
        have short := advance_strict h
        omega
    | succ n ih =>
      cases h : advance e with
      | none =>
        have stable : tick e = e := by simp [tick,h]
        simpa only [Function.iterate_fixed stable] using h
      | some r =>
        obtain ⟨cs,next⟩ := r
        have short := advance_strict h
        have step : tick e = next := by simp [tick,h]
        rw [Function.iterate_succ_apply,step]
        exact ih next (by omega)
  exact stabilize _ e le_rfl

def evalInteger (es : List Coupling) (a : Nat → Bool) : Int :=
  (es.map (fun e => intSpin (a e.1.1 == a e.1.2) e.2)).sum

theorem evalInteger_exact (es : List Coupling) (a : Nat → Bool) :
    (evalInteger es a : ℚ) = energyCost a es := by
  induction es with
  | nil => simp [evalInteger,energyCost]
  | cons e es ih =>
    have item : (intSpin (a e.1.1 == a e.1.2) e.2 : ℚ) = couplingCost a e := by
      cases ha : a e.1.1 <;> cases hb : a e.1.2 <;> simp [intSpin,couplingCost,product,spin,ha,hb]
    change ((intSpin (a e.1.1 == a e.1.2) e.2 + evalInteger es a : Int) : ℚ) =
      couplingCost a e + energyCost a es
    rw [Int.cast_add,item,ih]

def terminalWithin (limit : Nat) (e : Energy) : Option Bool :=
  let ns := liveNames e.2
  if ns.length ≤ limit then
    some ((alternatives limit ns).any (fun chosen => decide (evalInteger e.2 chosen.contains ≤ e.1)))
  else none

def terminal (e : Energy) : Option Bool := terminalWithin 4 e

private theorem eval_live (es : List Coupling) (a b : Nat → Bool)
    (same : ∀ v ∈ liveNames es, a v = b v) : evalInteger es a = evalInteger es b := by
  unfold evalInteger
  congr 1
  apply List.map_congr_left
  intro e he
  rw [same _ (live_hit.mpr ⟨e,he,Or.inl rfl⟩),same _ (live_hit.mpr ⟨e,he,Or.inr rfl⟩)]

theorem terminal_within_exact {limit : Nat} {e : Energy} {ans : Bool} (h : terminalWithin limit e = some ans) :
    ans = true ↔ Feasible e := by
  by_cases fit : (liveNames e.2).length ≤ limit
  · have result : ((alternatives limit (liveNames e.2)).any
      (fun chosen => decide (evalInteger e.2 chosen.contains ≤ e.1))) = ans := by
      simpa [terminalWithin,fit] using h
    rw [← result,List.any_eq_true]
    constructor
    · rintro ⟨chosen,_,good⟩
      refine ⟨chosen.contains,?_⟩
      rw [← evalInteger_exact]
      exact_mod_cast (of_decide_eq_true good)
    · rintro ⟨a,ha⟩
      let chosen := (liveNames e.2).filter a
      have member : chosen ∈ alternatives limit (liveNames e.2) := by
        rw [alternatives_complete fit,List.mem_sublists']
        exact List.filter_sublist
      have same (v : Nat) (hv : v ∈ liveNames e.2) : chosen.contains v = a v := by
        apply Bool.eq_iff_iff.mpr
        simp [chosen,hv]
      refine ⟨chosen,member,decide_eq_true_eq.mpr ?_⟩
      rw [eval_live _ _ _ same]
      rw [← evalInteger_exact] at ha
      exact_mod_cast ha
  · simp [terminalWithin,fit] at h

theorem terminal_within_none {limit : Nat} {e : Energy} :
    terminalWithin limit e = none ↔ limit < (liveNames e.2).length := by
  by_cases fit : (liveNames e.2).length ≤ limit
  · simp [terminalWithin,fit,Nat.not_lt_of_ge fit]
  · simp [terminalWithin,fit,Nat.lt_of_not_ge fit]

theorem terminal_exact {e : Energy} {ans : Bool} (h : terminal e = some ans) :
    ans = true ↔ Feasible e := terminal_within_exact h

def solveEnergy (e : Energy) : Option Bool := terminal (close e)

def solve (f : CNF Nat) : Option Bool := (compile f).bind solveEnergy

theorem solve_exact {f : CNF Nat} {ans : Bool} (h : solve f = some ans) :
    ans = true ↔ f.Satisfiable := by
  cases hb : compile f with
  | none => simp [solve,hb] at h
  | some e =>
    have solved : terminal (close e) = some ans := by simpa [solve,hb,solveEnergy] using h
    rw [terminal_exact solved,close,iterate_exact]
    exact ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a hb).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a hb).2.mpr ha⟩⟩

#print axioms advance_projection
#print axioms output_names
#print axioms advance_strict
#print axioms close_fixed
#print axioms terminal_within_exact
#print axioms terminal_within_none
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.Iteration

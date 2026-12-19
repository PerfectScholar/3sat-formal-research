import ResidualCyclicWindowSupportGroup
import ResidualCyclicWindowDegreeBarrier

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CommonNeighbors (adjacent adjacent_iff cycleProbe)

set_option maxRecDepth 22500
set_option maxHeartbeats 13500000

abbrev DegreeEntry := Nat × List Nat

def neighborNames (f : Formula) (u : Nat) : List Nat :=
  f.distinctVars.filter (adjacent f u)

def highDegrees (f : Formula) : List DegreeEntry :=
  (f.distinctVars.map (fun u => (u,neighborNames f u))).filter (fun e => decide (6 < e.2.length))

def tooMany (profile : List DegreeEntry) : Bool := profile.any (fun e => decide (8 < e.2.length))

def outsideScope (key : Scope) (xs : List Nat) : List Nat :=
  xs.filter (fun v => !(scopeNames key).contains v)

def fitsDegree (profile : List DegreeEntry) (key : Scope) : Bool :=
  profile.all (fun e => decide ((outsideScope key e.2).length ≤ 6))

def completeScopes (xs : List Nat) : List Nat → List Scope
  | [] => scopeKeys xs
  | [u] => xs.flatMap (fun v => xs.map (fun w => (u,v,w)))
  | [u,v] => xs.map (fun w => (u,v,w))
  | [u,v,w] => [(u,v,w)]
  | _ :: _ :: _ :: _ :: _ => []

def degreeKeys (f : Formula) : List Scope :=
  let profile := highDegrees f
  if tooMany profile then []
  else (completeScopes f.distinctVars (profile.map Prod.fst)).filter (fitsDegree profile)

def degreeProbe (f : Formula) : Option Bool :=
  (degreeKeys f).findSome? (fun key => recoverGroup (groupSplit f key))

theorem neighbor_outside_support {f : Formula} {xs : List Nat} {u v : Nat}
    (outside : u ∉ xs ∨ v ∉ xs) :
    adjacent (f.filter (fun r => !(supportedBy xs r))) u v = adjacent f u v := by
  rw [Bool.eq_iff_iff,adjacent_iff,adjacent_iff]
  constructor
  · rintro ⟨ne,r,used,hu,hv⟩
    exact ⟨ne,r,(List.mem_filter.mp used).1,hu,hv⟩
  · rintro ⟨ne,r,used,hu,hv⟩
    have reject : supportedBy xs r = false := by
      apply Bool.eq_false_of_not_eq_true
      intro ok
      rcases outside with left | right
      · obtain ⟨b,hb⟩ := hu
        exact left (List.contains_iff_mem.mp (List.all_eq_true.mp ok (u,b) hb))
      · obtain ⟨b,hb⟩ := hv
        exact right (List.contains_iff_mem.mp (List.all_eq_true.mp ok (v,b) hb))
    exact ⟨ne,r,List.mem_filter.mpr ⟨used,by simp [reject]⟩,hu,hv⟩

theorem neighbor_outside_invariant {f : Formula} {key : Scope} {u v : Nat}
    (outside : u ∉ scopeNames key ∨ v ∉ scopeNames key) :
    adjacent (groupSplit f key).2.2 u v = adjacent f u v :=
  neighbor_outside_support outside

private theorem highDegrees_entry {f : Formula} {e : DegreeEntry} (used : e ∈ highDegrees f) :
    e.1 ∈ f.distinctVars ∧ e.2 = neighborNames f e.1 ∧ 6 < e.2.length := by
  obtain ⟨inMap,large⟩ := List.mem_filter.mp used
  obtain ⟨u,live,rfl⟩ := List.mem_map.mp inMap
  exact ⟨live,rfl,of_decide_eq_true large⟩

theorem high_names (f : Formula) :
    (highDegrees f).map Prod.fst = f.distinctVars.filter (fun u => decide (6 < (neighborNames f u).length)) := by
  simp [highDegrees,List.filter_map,List.map_map,Function.comp_def]

private theorem high_unique (f : Formula) : ((highDegrees f).map Prod.fst).Nodup := by
  rw [high_names]
  exact (CNF.nodup_distinctVars f).filter _

private theorem neighbor_unique (f : Formula) (u : Nat) : (neighborNames f u).Nodup :=
  (CNF.nodup_distinctVars f).filter _

private theorem near_of_list {f : Formula} {u v : Nat} (used : v ∈ neighborNames f u) :
    adjacent f u v = true := (List.mem_filter.mp used).2

private theorem outside_bound {f : Formula} {key : Scope} {order : List Nat}
    (ready : valid (groupSplit f key).2.2 order = true) (u : Nat) :
    (outsideScope key (neighborNames f u)).length ≤ 6 := by
  apply valid_neighbor_bound ready ((neighbor_unique f u).filter _)
  intro v hv
  obtain ⟨prior,fresh⟩ := List.mem_filter.mp hv
  have outside : v ∉ scopeNames key := fun h => by
    rw [List.contains_iff_mem.mpr h] at fresh
    cases fresh
  rw [neighbor_outside_invariant (Or.inr outside)]
  exact near_of_list prior

private theorem inside_bound {f : Formula} {key : Scope} {u : Nat} (member : u ∈ scopeNames key) :
    ((neighborNames f u).filter (fun v => (scopeNames key).contains v)).length ≤ 2 := by
  let inside := (neighborNames f u).filter (fun v => (scopeNames key).contains v)
  have fresh : u ∉ inside := by
    intro inSelf
    exact (adjacent_iff.mp (near_of_list (List.mem_filter.mp inSelf).1)).1 rfl
  have unique : (u :: inside).Nodup := List.nodup_cons.mpr ⟨fresh,(neighbor_unique f u).filter _⟩
  have subset : u :: inside ⊆ scopeNames key := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | seen
    · exact member
    · exact List.contains_iff_mem.mp (List.mem_filter.mp seen).2
  have count := unique.length_le_of_subset subset
  simp only [scopeNames,List.length_cons,List.length_nil] at count
  change inside.length ≤ 2
  omega

theorem successful_scope_requires_degrees {f : Formula} {key : Scope} {b : Bool}
    (result : cycleProbe (groupSplit f key).2.2 = some b) :
    (highDegrees f).map Prod.fst ⊆ scopeNames key ∧
      tooMany (highDegrees f) = false ∧ fitsDegree (highDegrees f) key = true := by
  obtain ⟨ord,_,verdict⟩ := first_some result
  unfold inspect at verdict
  split at verdict
  · rename_i ready
    have mandatory {u : Nat} (hu : 6 < (neighborNames f u).length) : u ∈ scopeNames key := by
      by_contra outside
      have after (v : Nat) (used : v ∈ neighborNames f u) : adjacent (groupSplit f key).2.2 u v = true := by
        rw [neighbor_outside_invariant (Or.inl outside)]
        exact near_of_list used
      exact (Nat.not_le_of_lt hu) (valid_neighbor_bound ready (neighbor_unique f u) after)
    have totalBound {e : DegreeEntry} (he : e ∈ highDegrees f) : e.2.length ≤ 8 := by
      obtain ⟨_,eq,large⟩ := highDegrees_entry he
      have chosen : e.1 ∈ scopeNames key := mandatory (by simpa only [eq] using large)
      have partition := List.length_eq_length_filter_add (l := neighborNames f e.1) (fun v => (scopeNames key).contains v)
      have outer := outside_bound ready e.1
      have inner := inside_bound (f := f) chosen
      rw [eq]
      change _ ≤ 8
      change ((neighborNames f e.1).filter (fun v => !(scopeNames key).contains v)).length ≤ 6 at outer
      omega
    refine ⟨?_,?_,?_⟩
    · intro u hu
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
      obtain ⟨_,eq,large⟩ := highDegrees_entry he
      exact mandatory (by simpa only [eq] using large)
    · apply Bool.eq_false_of_not_eq_true
      intro found
      obtain ⟨e,he,above⟩ := List.any_eq_true.mp found
      exact (Nat.not_le_of_lt (of_decide_eq_true above)) (totalBound he)
    · apply List.all_eq_true.mpr
      intro e he
      obtain ⟨_,eq,_⟩ := highDegrees_entry he
      exact decide_eq_true (by simpa only [eq] using outside_bound ready e.1)
  · cases verdict

private theorem key_coordinates {xs : List Nat} {key : Scope} (used : key ∈ scopeKeys xs) :
    key.1 ∈ xs ∧ key.2.1 ∈ xs ∧ key.2.2 ∈ xs := by
  obtain ⟨u,hu,rest⟩ := List.mem_flatMap.mp used
  obtain ⟨v,hv,last⟩ := List.mem_flatMap.mp rest
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp last
  exact ⟨hu,hv,hw⟩

private theorem coordinates_cover {xs : List Nat} {key : Scope} (used : key ∈ scopeKeys xs) :
    scopeNames key ⊆ xs := by
  obtain ⟨u,v,w⟩ := key_coordinates used
  intro x h
  simp only [scopeNames,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact u
  · exact v
  · exact w

private theorem three_cover {xs : List Nat} (key : Scope) (nd : xs.Nodup)
    (small : xs.length = 3) (included : xs ⊆ scopeNames key) : scopeNames key ⊆ xs := by
  intro u used
  by_contra absent
  have nodup : (u :: xs).Nodup := List.nodup_cons.mpr ⟨absent,nd⟩
  have sub : u :: xs ⊆ scopeNames key := List.cons_subset.mpr ⟨used,included⟩
  have count := nodup.length_le_of_subset sub
  simp [scopeNames,small] at count

private theorem complete_listed {xs mandatory : List Nat} {key : Scope}
    (used : key ∈ scopeKeys xs) (nd : mandatory.Nodup) (forced : mandatory ⊆ scopeNames key) :
    ∃ picked ∈ completeScopes xs mandatory, ∀ v, v ∈ scopeNames picked ↔ v ∈ scopeNames key := by
  have live := coordinates_cover used
  cases mandatory with
  | nil => exact ⟨key,used,fun _ => Iff.rfl⟩
  | cons u rest =>
    have first := forced List.mem_cons_self
    cases rest with
    | nil =>
      obtain ⟨a,b,c⟩ := key
      simp only [scopeNames,List.mem_cons,List.not_mem_nil,or_false] at first
      rcases first with rfl | rfl | rfl
      · exact ⟨(u,b,c),List.mem_flatMap.mpr ⟨b,live (by simp [scopeNames]),
          List.mem_map_of_mem (live (by simp [scopeNames]))⟩,fun _ => Iff.rfl⟩
      · exact ⟨(u,a,c),List.mem_flatMap.mpr ⟨a,live (by simp [scopeNames]),
          List.mem_map_of_mem (live (by simp [scopeNames]))⟩,fun x => by simp [scopeNames,or_left_comm]⟩
      · exact ⟨(u,a,b),List.mem_flatMap.mpr ⟨a,live (by simp [scopeNames]),
          List.mem_map_of_mem (live (by simp [scopeNames]))⟩,fun x => by simp [scopeNames]; tauto⟩
    | cons v tail =>
      have second := forced (List.mem_cons_of_mem _ List.mem_cons_self)
      cases tail with
      | nil =>
        have uv : u ≠ v := by simpa using nd
        by_cases extra : ∃ w ∈ scopeNames key, w ≠ u ∧ w ≠ v
        · obtain ⟨w,here,wu,wv⟩ := extra
          have sub : [u,v,w] ⊆ scopeNames key := by
            simp only [List.cons_subset,List.nil_subset,and_true]
            exact ⟨first,second,here⟩
          have distinct : ([u,v,w] : List Nat).Nodup := by
            simp [List.nodup_cons,uv,Ne.symm wu,Ne.symm wv]
          exact ⟨(u,v,w),List.mem_map_of_mem (live here),
            fun _ => ⟨fun h => sub h,fun h => three_cover key distinct rfl sub h⟩⟩
        · refine ⟨(u,v,u),List.mem_map_of_mem (live first),?_⟩
          intro x
          constructor
          · intro h
            simp only [scopeNames,List.mem_cons,List.not_mem_nil,or_false] at h
            rcases h with rfl | rfl | rfl
            · exact first
            · exact second
            · exact first
          · intro h
            by_cases eq : x = u ∨ x = v
            · rcases eq with rfl | rfl <;> simp [scopeNames]
            · exact (extra ⟨x,h,fun e => eq (.inl e),fun e => eq (.inr e)⟩).elim
      | cons w tail =>
        cases tail with
        | nil => exact ⟨(u,v,w),List.mem_cons_self,fun _ => ⟨fun h => forced h,fun h => three_cover key nd rfl forced h⟩⟩
        | cons z zs =>
          have count := nd.length_le_of_subset forced
          simp only [scopeNames,List.length_cons,List.length_nil] at count
          omega

private theorem candidates_subset (xs mandatory : List Nat) (haveNames : mandatory ⊆ xs) :
    completeScopes xs mandatory ⊆ scopeKeys xs := by
  intro key used
  cases mandatory with
  | nil => exact used
  | cons u rest =>
    have hu := haveNames List.mem_cons_self
    cases rest with
    | nil =>
      obtain ⟨v,hv,last⟩ := List.mem_flatMap.mp used
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp last
      exact key_listed hu hv hw
    | cons v tail =>
      have hv := haveNames (List.mem_cons_of_mem _ List.mem_cons_self)
      cases tail with
      | nil =>
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp used
        exact key_listed hu hv hw
      | cons w tail =>
        cases tail with
        | nil =>
          have eq : key = (u,v,w) := List.mem_singleton.mp used
          rw [eq]
          exact key_listed hu hv (haveNames (by simp))
        | cons z zs => exact (List.not_mem_nil used).elim

private theorem same_core {f : Formula} {x y : Scope}
    (same : ∀ v, v ∈ scopeNames x ↔ v ∈ scopeNames y) :
    (groupSplit f x).2.2 = (groupSplit f y).2.2 := by
  apply List.filter_congr
  intro row _
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [onScope,supportedBy,List.all_eq_true,List.contains_iff_mem]
  exact forall_congr' (fun l => imp_congr_right (fun _ => same l.1))

theorem degreeKeys_subset (f : Formula) : degreeKeys f ⊆ scopeKeys f.distinctVars := by
  intro key
  by_cases cap : tooMany (highDegrees f) = true
  · simp [degreeKeys,cap]
  · intro used
    have capFalse := Bool.eq_false_of_not_eq_true cap
    have keep : key ∈ (completeScopes f.distinctVars ((highDegrees f).map Prod.fst)).filter
        (fitsDegree (highDegrees f)) := by
      simpa only [degreeKeys,capFalse,Bool.false_eq_true,ite_false] using used
    apply candidates_subset _ _ _ (List.mem_filter.mp keep).1
    intro u h
    rw [high_names] at h
    exact (List.mem_filter.mp h).1

theorem degreeKeys_complete {f : Formula} {key : Scope} {b : Bool} (used : key ∈ scopeKeys f.distinctVars)
    (result : cycleProbe (groupSplit f key).2.2 = some b) :
    ∃ picked ∈ degreeKeys f, cycleProbe (groupSplit f picked).2.2 = some b := by
  have ⟨forced,_,_⟩ := successful_scope_requires_degrees result
  obtain ⟨picked,listed,rel⟩ := complete_listed used (high_unique f) forced
  have same : cycleProbe (groupSplit f picked).2.2 = some b := by rw [same_core rel,result]
  have ⟨_,noCap,accept⟩ := successful_scope_requires_degrees same
  refine ⟨picked,?_,same⟩
  unfold degreeKeys
  simp only [noCap,Bool.false_eq_true,ite_false]
  exact List.mem_filter.mpr ⟨listed,accept⟩

theorem degreeProbe_exact {f : Formula} {b : Bool} (found : degreeProbe f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨key,_,result⟩ := first_some found
  exact recover_split_exact result

theorem degreeProbe_agrees (f : Formula) : degreeProbe f = groupProbe f := by
  have scopes : (∃ b, degreeProbe f = some b) ↔ ∃ b, groupProbe f = some b := by
    rw [groupProbe_scope]
    unfold degreeProbe
    rw [first_exists]
    constructor
    · rintro ⟨key,used,which⟩
      exact ⟨key,degreeKeys_subset f used,(recover_group_scope _).mp which⟩
    · rintro ⟨key,used,b,verdict⟩
      obtain ⟨picked,listed,result⟩ := degreeKeys_complete used verdict
      exact ⟨picked,listed,(recover_group_scope _).mpr ⟨b,result⟩⟩
  cases before : groupProbe f with
  | none =>
    cases new : degreeProbe f with
    | none => rfl
    | some b =>
      obtain ⟨c,wrong⟩ := scopes.mp ⟨b,new⟩
      simp [before] at wrong
  | some answer =>
    obtain ⟨b,new⟩ := scopes.mpr ⟨answer,before⟩
    have same := Bool.eq_iff_iff.mpr ((degreeProbe_exact new).trans (groupProbe_exact before).symm)
    rw [new,same]

theorem many_forced_scopes_impossible {f : Formula} (many : 3 < (highDegrees f).length) :
    groupProbe f = none := by
  cases found : groupProbe f with
  | none => rfl
  | some b =>
    obtain ⟨key,_,_,works⟩ := (groupProbe_scope f).mp ⟨b,found⟩
    have required := (successful_scope_requires_degrees works).1
    have count := (high_unique f).length_le_of_subset required
    simp only [scopeNames,List.length_map,List.length_cons,List.length_nil] at count
    omega

theorem completeScopes_count (xs mandatory : List Nat) :
    (completeScopes xs mandatory).length =
      match mandatory.length with
      | 0 => xs.length * (xs.length * xs.length)
      | 1 => xs.length * xs.length
      | 2 => xs.length
      | 3 => 1
      | _ + 4 => 0 := by
  have pairs (u : Nat) (ys : List Nat) :
      (ys.flatMap (fun v => xs.map (fun w => (u,v,w)))).length = ys.length * xs.length := by
    induction ys with
    | nil => simp
    | cons v tail ih => simp [ih,Nat.add_mul,Nat.add_comm]
  have triples (ys : List Nat) :
      (ys.flatMap (fun u => xs.flatMap (fun v => xs.map (fun w => (u,v,w))))).length =
        ys.length * (xs.length * xs.length) := by
    induction ys with
    | nil => simp
    | cons u tail ih => simp [pairs,ih,Nat.add_mul,Nat.add_comm]
  rcases mandatory with _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨z,tail⟩⟩⟩⟩
  · exact triples xs
  · exact pairs u xs
  · simp [completeScopes]
  · rfl
  · rfl

theorem degreeKeys_count_le (f : Formula) :
    (degreeKeys f).length ≤
      match (highDegrees f).length with
      | 0 => f.distinctVars.length * (f.distinctVars.length * f.distinctVars.length)
      | 1 => f.distinctVars.length * f.distinctVars.length
      | 2 => f.distinctVars.length
      | 3 => 1
      | _ + 4 => 0 := by
  have total := completeScopes_count f.distinctVars ((highDegrees f).map Prod.fst)
  rw [List.length_map] at total
  rw [← total]
  cases cap : tooMany (highDegrees f) with
  | true => simp [degreeKeys,cap]
  | false =>
    simpa only [degreeKeys,cap,Bool.false_eq_true,ite_false] using
      List.length_filter_le (fitsDegree (highDegrees f)) (completeScopes f.distinctVars ((highDegrees f).map Prod.fst))

theorem excessive_degree_impossible {f : Formula} {u : Nat}
    (live : u ∈ f.distinctVars) (large : 8 < (neighborNames f u).length) : groupProbe f = none := by
  have included : (u,neighborNames f u) ∈ highDegrees f :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem live,decide_eq_true (lt_trans (by decide : 6 < 8) large)⟩
  have cap : tooMany (highDegrees f) = true :=
    List.any_eq_true.mpr ⟨_,included,decide_eq_true large⟩
  rw [← degreeProbe_agrees f]
  simp [degreeProbe,degreeKeys,cap]

#print axioms completeScopes_count
#print axioms degreeKeys_count_le
#print axioms excessive_degree_impossible
#print axioms neighbor_outside_support
#print axioms neighbor_outside_invariant
#print axioms successful_scope_requires_degrees
#print axioms degreeKeys_subset
#print axioms degreeKeys_complete
#print axioms degreeProbe_exact
#print axioms degreeProbe_agrees
#print axioms many_forced_scopes_impossible

end CanonicalResidual.SettledCutBarriers.CyclicWindow

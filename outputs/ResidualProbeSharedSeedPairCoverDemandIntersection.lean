import ResidualProbeSharedSeedPairCoverSharedDemandPlan

/-! Split a common part of several different port requirements behind one extra signal. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection

open Cslib.Logic.PL Cslib.Complexity

def shares (common : List Nat) (r : Requirement) : Bool :=
  !r.1 && common.all r.2.contains

theorem shares_iff {common : List Nat} {r : Requirement} :
    shares common r = true ↔ r.1 = false ∧ common ⊆ r.2 := by
  simp [shares,List.all_eq_true,Bool.and_eq_true]
  intro _
  exact ⟨fun rules _ present => rules _ present,fun sub _ present => sub present⟩

def bridge (keys : List Requirement) : Nat := 2*keys.length+1

theorem bridge_not_original (keys : List Requirement) (x : Nat) :
    original x ≠ bridge keys := by
  unfold original bridge
  omega

theorem bridge_not_flag {keys : List Requirement} {r : Requirement} (hr : r ∈ keys) :
    flag keys r ≠ bridge keys := by
  have early := List.idxOf_lt_length_iff.mpr hr
  unfold flag bridge
  omega

def ports (keys : List Requirement) (common : List Nat) : Edges :=
  common.map fun z => (original z,bridge keys)

def direct (keys : List Requirement) (common : List Nat) (r : Requirement) : Edges :=
  if shares common r then
    (r.2.filter fun x => !common.contains x).map fun z => (original z,flag keys r)
  else forceEdges keys r

def coverEdges (keys : List Requirement) (common : List Nat) : Edges :=
  ports keys common ++ keys.flatMap (direct keys common)

def arrows (keys : List Requirement) (common : List Nat) : Edges :=
  (keys.filter (shares common)).map fun r => (bridge keys,flag keys r)

def Fires (links : Edges) (picked : List Nat) : Prop :=
  ∀ e ∈ links, e.1 ∈ picked → e.2 ∈ picked

def missing (common picked : List Nat) : Bool := common.any fun x => !picked.contains (original x)

def extendBridge (keys : List Requirement) (common picked : List Nat) : List Nat :=
  if missing common picked then bridge keys :: picked
  else picked.filter fun x => x != bridge keys

theorem extend_other {keys : List Requirement} {common picked : List Nat} {x : Nat}
    (away : x ≠ bridge keys) : x ∈ extendBridge keys common picked ↔ x ∈ picked := by
  cases h : missing common picked <;> simp [extendBridge,h,away]

theorem extend_bridge (keys : List Requirement) (common picked : List Nat) :
    bridge keys ∈ extendBridge keys common picked ↔ missing common picked = true := by
  cases h : missing common picked <;> simp [extendBridge,h]

theorem expand_forces {keys : List Requirement} {common picked : List Nat}
    (covered : edgeCover (coverEdges keys common) picked.toFinset)
    (firing : Fires (arrows keys common) picked) :
    edgeCover (obligations keys) picked.toFinset := by
  intro e present
  obtain ⟨r,hr,edge⟩ := List.mem_flatMap.mp present
  have fromDirect (h : e ∈ direct keys common r) := covered e
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,hr,h⟩))
  by_cases owner : shares common r = true
  · have kinds := (shares_iff.mp owner).1
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (by simpa [forceEdges,kinds] using edge)
    by_cases commonZ : z ∈ common
    · have need := covered (original z,bridge keys)
        (List.mem_append_left _ (List.mem_map_of_mem commonZ))
      rcases need with chosen | signal
      · exact .inl chosen
      · have link : (bridge keys,flag keys r) ∈ arrows keys common :=
          List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,owner⟩)
        exact .inr (List.mem_toFinset.mpr (firing (bridge keys,flag keys r) link (List.mem_toFinset.mp signal)))
    · apply fromDirect
      rw [direct,ite_eq_left owner]
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hz,by simp [commonZ]⟩)
  · exact fromDirect (by simpa [direct,owner] using edge)

theorem obligations_extendBridge {keys : List Requirement} {common picked : List Nat}
    (old : edgeCover (obligations keys) picked.toFinset) :
    edgeCover (coverEdges keys common) (extendBridge keys common picked).toFinset ∧
      Fires (arrows keys common) (extendBridge keys common picked) := by
  have orig (x : Nat) := extend_other (keys := keys) (common := common) (picked := picked)
    (bridge_not_original keys x)
  have active {r : Requirement} (hr : r ∈ keys) := extend_other (common := common) (picked := picked)
    (bridge_not_flag hr)
  constructor
  · intro e he
    rcases List.mem_append.mp he with input | leftover
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp input
      by_cases found : original x ∈ picked
      · exact .inl (List.mem_toFinset.mpr ((orig x).mpr found))
      · have need : missing common picked = true :=
          List.any_eq_true.mpr ⟨x,hx,by simp [found]⟩
        exact .inr (List.mem_toFinset.mpr ((extend_bridge keys common picked).mpr need))
    · obtain ⟨r,hr,there⟩ := List.mem_flatMap.mp leftover
      by_cases owner : shares common r = true
      · have shape : e ∈ (r.2.filter fun x => !common.contains x).map
            (fun z => (original z,flag keys r)) := by simpa only [direct,owner,ite_true] using there
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp shape
        have oldEdge : (original x,flag keys r) ∈ forceEdges keys r := by
          simp only [forceEdges,(shares_iff.mp owner).1,Bool.false_eq_true,ite_false]
          exact List.mem_map_of_mem (List.mem_filter.mp hx).1
        exact (old _ (List.mem_flatMap.mpr ⟨r,hr,oldEdge⟩)).imp
          (fun h => List.mem_toFinset.mpr ((orig x).mpr (List.mem_toFinset.mp h)))
          (fun h => List.mem_toFinset.mpr ((active hr).mpr (List.mem_toFinset.mp h)))
      · have existing : e ∈ forceEdges keys r := by simpa [direct,owner] using there
        have found := old e (List.mem_flatMap.mpr ⟨r,hr,existing⟩)
        cases kind : r.1 with
        | true =>
          have ee : e = (flag keys r,flag keys r) := by simpa [forceEdges,kind] using existing
          subst e
          exact .inr (List.mem_toFinset.mpr ((active hr).mpr (List.mem_toFinset.mp (found.elim id id))))
        | false =>
          obtain ⟨x,_,rfl⟩ := List.mem_map.mp (by simpa [forceEdges,kind] using existing)
          exact found.imp
            (fun h => List.mem_toFinset.mpr ((orig x).mpr (List.mem_toFinset.mp h)))
            (fun h => List.mem_toFinset.mpr ((active hr).mpr (List.mem_toFinset.mp h)))
  · intro e he h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    obtain ⟨member,usage⟩ := List.mem_filter.mp hr
    have found := (extend_bridge keys common picked).mp h
    obtain ⟨x,hx,on⟩ := List.any_eq_true.mp found
    have inOld : (original x,flag keys r) ∈ forceEdges keys r := by
      simp only [forceEdges,(shares_iff.mp usage).1,Bool.false_eq_true,ite_false]
      exact List.mem_map_of_mem ((shares_iff.mp usage).2 hx)
    have absent : original x ∉ picked.toFinset := by
      simpa using on
    exact (active member).mpr (List.mem_toFinset.mp
      ((old _ (List.mem_flatMap.mpr ⟨r,member,inOld⟩)).resolve_left absent))

def participantCount (keys : List Requirement) (common : List Nat) : Nat :=
  (keys.filter (shares common)).length

theorem arrows_length (keys : List Requirement) (common : List Nat) :
    (arrows keys common).length = participantCount keys common := List.length_map ..

theorem direct_removed {keys : List Requirement} {common : List Nat} {r : Requirement}
    (simple : common.Nodup) (keySimple : r.2.Nodup) (on : shares common r = true) :
    (direct keys common r).length + common.length = (forceEdges keys r).length := by
  have part := shares_iff.mp on
  let hit := r.2.filter common.contains
  have sub1 : hit ⊆ common :=
    fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have sub2 : common ⊆ hit :=
    fun _ h => List.mem_filter.mpr ⟨part.2 h,List.contains_iff_mem.mpr h⟩
  have size : hit.length = common.length :=
    Nat.le_antisymm ((keySimple.filter _).length_le_of_subset sub1) (simple.length_le_of_subset sub2)
  have count (rs : List Nat) :
      (rs.filter (fun x => !common.contains x)).length + (rs.filter common.contains).length = rs.length := by
    induction rs with
    | nil => rfl
    | cons x xs ih =>
      cases b : common.contains x <;>
        simp only [List.filter_cons,b,Bool.not_true,Bool.not_false,Bool.false_eq_true,
          ite_false,ite_true,List.length_cons] at ih ⊢ <;> omega
  rw [direct,ite_eq_left on,List.length_map,forceEdges,part.1]
  simp only [Bool.false_eq_true,ite_false,List.length_map]
  have total := count r.2
  change (r.2.filter fun x => !common.contains x).length + hit.length = r.2.length at total
  rwa [size] at total

theorem total_removed {keys : List Requirement} {common : List Nat} (simple : common.Nodup)
    (keySimple : ∀ r ∈ keys, r.2.Nodup) :
    (coverEdges keys common).length + common.length*participantCount keys common =
      common.length+(obligations keys).length := by
  have core (rs : List Requirement) (pieces : ∀ r ∈ rs, r.2.Nodup) :
      (rs.flatMap (direct keys common)).length + common.length*participantCount rs common =
        (rs.flatMap (forceEdges keys)).length := by
    induction rs with
    | nil => simp [participantCount]
    | cons r tail prior =>
      have kept := prior (fun x hx => pieces x (List.mem_cons_of_mem _ hx))
      cases test : shares common r with
      | false =>
        simp only [participantCount,List.filter_cons,test,Bool.false_eq_true,ite_false,List.flatMap_cons,
          List.length_append,direct] at kept ⊢
        omega
      | true =>
        have counted := direct_removed (keys := keys) simple (pieces r List.mem_cons_self) test
        simp only [participantCount,List.filter_cons,test,ite_true,List.flatMap_cons,List.length_append,
          List.length_cons,Nat.mul_succ] at kept ⊢
        omega
  simpa only [coverEdges,ports,obligations,List.length_append,List.length_map,Nat.add_assoc] using
    congrArg (common.length + ·) (core keys keySimple)

theorem total_saves {keys : List Requirement} {common : List Nat} (simple : common.Nodup)
    (keySimple : ∀ r ∈ keys, r.2.Nodup)
    (profitable : common.length+participantCount keys common < common.length*participantCount keys common) :
    (coverEdges keys common).length + (arrows keys common).length < (obligations keys).length := by
  have eq := total_removed simple keySimple
  rw [arrows_length]
  omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection

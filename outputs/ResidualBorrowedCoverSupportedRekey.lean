import ResidualBorrowedCoverRekeyedComponentsNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases lookup representative representative_exact)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge (Walk walk_eq)

set_option maxRecDepth 19500
set_option maxHeartbeats 1200000

abbrev Pair := Indexed × Indexed
abbrev Record := (Nat × Nat) × Bool
abbrev Request := (Rows × Nat) × List Job

def kind (table : Rows) (count : Nat) (live : List Job) (a b : Job) : Option Bool :=
  if leftKey a == leftKey b then none
  else if rightKey a == rightKey b then some true
  else if coSupports count live (a.2,b.2) then some (blocked table a b)
  else none

def pairs (entries : List Indexed) : List Pair :=
  entries.flatMap fun a => (entries.filter fun b => decide (a.2 < b.2)).map (fun b => (a,b))

def classify (q : Request) (p : Pair) : Option Record :=
  (kind q.1.1 q.1.2 q.2 p.1.1 p.2.1).map fun flag => ((p.1.2,p.2.2),flag)

def cached (q : Request) : List Record :=
  (pairs q.2.zipIdx).filterMap (classify q)

def joined (records : List Record) : Edges :=
  (records.filter Prod.snd).map Prod.fst

def checked (labels : Edges) (records : List Record) : Bool :=
  records.all fun r => r.2 || (lookup labels r.1.1 != lookup labels r.1.2)

def Assignment (records : List Record) (color : Nat → Nat) : Prop :=
  ∀ r ∈ records, (color r.1.1 = color r.1.2 ↔ r.2 = true)

theorem pairs_exact {entries : List Indexed} {a b : Indexed} :
    (a,b) ∈ pairs entries ↔ a ∈ entries ∧ b ∈ entries ∧ a.2 < b.2 := by
  simp only [pairs,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨u,hu,v,⟨hv,order⟩,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨hu,hv,order⟩
  · rintro ⟨ha,hb,order⟩
    exact ⟨a,ha,b,⟨hb,order⟩,rfl⟩

theorem record_exact {q : Request} {u v : Nat} {flag : Bool} :
    ((u,v),flag) ∈ cached q ↔
      ∃ a ∈ q.2.zipIdx, ∃ b ∈ q.2.zipIdx, a.2 = u ∧ b.2 = v ∧ a.2 < b.2 ∧
        kind q.1.1 q.1.2 q.2 a.1 b.1 = some flag := by
  constructor
  · intro listed
    obtain ⟨⟨a,b⟩,found,seen⟩ := List.mem_filterMap.mp listed
    obtain ⟨ha,hb,lt⟩ := pairs_exact.mp found
    obtain ⟨bit,eq,same⟩ := Option.map_eq_some_iff.mp seen
    have shape : (a.2,b.2) = (u,v) := congrArg Prod.fst same
    exact ⟨a,ha,b,hb,congrArg Prod.fst shape,congrArg Prod.snd shape,lt,
      eq.trans (congrArg some (congrArg Prod.snd same))⟩
  · rintro ⟨a,ha,b,hb,rfl,rfl,lt,answer⟩
    exact List.mem_filterMap.mpr ⟨(a,b),pairs_exact.mpr ⟨ha,hb,lt⟩,
      Option.map_eq_some_iff.mpr ⟨flag,answer,rfl⟩⟩

theorem record_true_forces {records : List Record} {u v : Nat}
    (r : ((u,v),true) ∈ records) :
    representative (joined records) u = representative (joined records) v := by
  apply (representative_exact ..).mpr
  exact .single (.inl (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨r,rfl⟩,rfl⟩))

theorem checked_exact {records : List Record} :
    checked (aliases (joined records)) records = true ↔ ∃ color, Assignment records color := by
  constructor
  · intro pass
    refine ⟨representative (joined records),?_⟩
    rintro ⟨⟨u,v⟩,flag⟩ hr
    cases flag
    · have dis := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp pass _ hr)).resolve_left Bool.false_ne_true
      exact ⟨fun same => (bne_iff_ne.mp dis same).elim,fun eq => (Bool.false_ne_true eq).elim⟩
    · exact ⟨fun _ => rfl,fun _ => record_true_forces hr⟩
  · rintro ⟨color,fit⟩
    have onEdge {u v : Nat} (edge : (u,v) ∈ joined records) : color u = color v := by
      obtain ⟨r,inR,same⟩ := List.mem_map.mp edge
      obtain ⟨listed,yes⟩ := List.mem_filter.mp inR
      have equal := (fit r listed).mpr yes
      rw [same] at equal
      exact equal
    apply List.all_eq_true.mpr
    rintro ⟨⟨u,v⟩,flag⟩ hr
    apply Bool.or_eq_true_iff.mpr
    cases flag
    · right
      apply bne_iff_ne.mpr
      intro joinedEq
      have route := (representative_exact ..).mp joinedEq
      have equal := walk_eq color (fun _ _ a => a.elim onEdge (fun rev => (onEdge rev).symm)) route
      exact Bool.false_ne_true ((fit _ hr).mp equal)
    · exact Or.inl rfl

theorem supports_swap (count : Nat) (live : List Job) (a b : Job) :
    coSupports count live (a.2,b.2) = coSupports count live (b.2,a.2) := by
  simp only [coSupports,pin]
  rw [show (fun j => honors a.2 j && honors b.2 j) = (fun j => honors b.2 j && honors a.2 j) from
    funext fun _ => Bool.and_comm ..]

private theorem blocked_swap (table : Rows) (a b : Job) : blocked table a b = blocked table b a := by
  apply Bool.eq_iff_iff.mpr
  simp only [blocked_iff,clash,Bool.or_eq_true]
  constructor <;> rintro ⟨apart,e | forward | reverse⟩
  · exact ⟨apart.symm,Or.inl e.symm⟩
  · exact ⟨apart.symm,Or.inr (Or.inr forward)⟩
  · exact ⟨apart.symm,Or.inr (Or.inl reverse)⟩
  · exact ⟨apart.symm,Or.inl e.symm⟩
  · exact ⟨apart.symm,Or.inr (Or.inr forward)⟩
  · exact ⟨apart.symm,Or.inr (Or.inl reverse)⟩

theorem kind_swap (table : Rows) (count : Nat) (live : List Job) (a b : Job) :
    kind table count live a b = kind table count live b a := by
  unfold kind
  rw [Bool.beq_comm (a := leftKey a) (b := leftKey b),
    Bool.beq_comm (a := rightKey a) (b := rightKey b), supports_swap count live a b,
    blocked_swap table a b]

theorem index_unique (live : List Job) : (live.zipIdx.map Prod.snd).Nodup := by
  simp [List.zipIdx_map_snd,List.nodup_range']

theorem recorded_relation {table : Rows} {count : Nat} {live : List Job} {color : Nat → Nat}
    (fit : Assignment (cached ((table,count),live)) color)
    {a b : Indexed} (ha : a ∈ live.zipIdx) (hb : b ∈ live.zipIdx) (distinct : a ≠ b)
    {flag : Bool} (query : kind table count live a.1 b.1 = some flag) :
    color a.2 = color b.2 ↔ flag = true := by
  rcases lt_trichotomy a.2 b.2 with order | eq | reverse
  · exact fit _ (record_exact.mpr ⟨a,ha,b,hb,rfl,rfl,order,query⟩)
  · exact (distinct (List.inj_on_of_nodup_map (index_unique live) ha hb eq)).elim
  · have outcome := fit _ (record_exact.mpr ⟨b,hb,a,ha,rfl,rfl,reverse,
      (kind_swap table count live a.1 b.1).symm.trans query⟩)
    exact ⟨fun h => outcome.mp h.symm,fun h => (outcome.mpr h).symm⟩

theorem prior_scheme_lifts {table : Rows} (count : Nat) {live : List Job} {color : Nat → Nat}
    (fit : Represents table live.zipIdx color) : Assignment (cached ((table,count),live)) color := by
  rintro ⟨⟨u,v⟩,flag⟩ hr
  obtain ⟨a,ha,b,hb,rfl,rfl,_,record⟩ := record_exact.mp hr
  unfold kind at record
  split at record
  next same => cases record
  next cross =>
    have apart : leftKey a.1 ≠ leftKey b.1 := fun eq => cross (beq_iff_eq.mpr eq)
    split at record
    next same =>
      have was : blocked table a.1 b.1 = true := blocked_iff.mpr ⟨apart,Or.inl (beq_iff_eq.mp same)⟩
      cases record
      exact (fit a ha b hb apart).trans ⟨fun _ => rfl,fun _ => was⟩
    next =>
      split at record
      next yes =>
        cases record
        exact fit a ha b hb apart
      next no => cases record

#print axioms record_exact
#print axioms checked_exact
#print axioms recorded_relation
#print axioms prior_scheme_lifts

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport

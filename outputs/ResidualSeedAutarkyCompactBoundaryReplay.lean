import ResidualSeedAutarkyCompactBoundaryReplaySlices

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Replay

open Cslib.Logic.PL
open TwoTerminal (Names localRows mem_local)
open GuardedRegions (collectAll collected)
open Paired.RegionalProjection (Zone Prepared Bank buildBank live SlicesExact QueryPhases live_phase_query)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open Symbolic (Entry)

set_option maxRecDepth 24000
set_option maxHeartbeats 8400000

abbrev Region := CNF Nat × List Zone × List Entry
abbrev Route := CNF Nat × Bank × List Entry

def region (q : Query) (s : Names) : Option Region :=
  let f := localRows q.1 s
  match slices f with
  | some bs => (summary f q.2 bs).map fun g => (g,[(s,g,bs)],[])
  | none => (Symbolic.region q s).map fun r => (r.1,[],r.2)

def core (q : Query) (rs : List Region) : CNF Nat := guard q ++ rs.flatMap Prod.fst
def zones (rs : List Region) : List Zone := rs.flatMap fun r => r.2.1
def entries (rs : List Region) : List Entry := rs.flatMap fun r => r.2.2

def assembled (q : Query) (rs : List Region) : Route :=
  (core q rs,buildBank (core q rs,zones rs),entries rs)

def compile (q : Query) : Option Route :=
  if ClauseMinimum.narrow (guard q) then
    (collectAll ((regions q).map (region q))).map (assembled q)
  else none

def lookup (ps : List Entry) (v : Nat) : Option Entry := ps.find? fun e => e.1 == v

def reach (r : Route) (v : Nat) : Bool :=
  match lookup r.2.2 v with
  | some e => ProjectedPins.Shared.check (GuardImplicationTable.build (r.1 ++ e.2)) []
  | none => live r.2.1 v

def attempt (f : CNF Nat) : Option Route := compile (f,Symbolic.repeated f)

private structure RegionLaw (q : Query) (s : Names) (r : Region) : Prop where
  binary : ∀ row ∈ r.1,row.length ≤ 2
  base : ∀ mode : Nat → Bool,r.1.eval mode = true ↔ ∃ a : Nat → Bool,Fits (localRows q.1 s) q.2 mode a
  zone : ∀ z ∈ r.2.1,z.1 = s ∧ SlicesExact (localRows q.1 s) z.2.2
  entry : ∀ e ∈ r.2.2,e.1 ∈ s ∧ (∀ row ∈ e.2,row.length ≤ 2) ∧
    ∀ mode : Nat → Bool,e.2.eval mode = true ↔
      ∃ a : Nat → Bool,Fits (localRows q.1 s) q.2 mode a ∧ a e.1 = true
  covers : ∀ v ∈ s, (∃ z ∈ r.2.1,v ∈ z.1) ∨ ∃ e ∈ r.2.2,e.1 = v
  budget : (r.2.1.map fun z => z.2.2.length).sum ≤ 3

private theorem region_law {q : Query} {s : Names} {r : Region} (ready : region q s = some r) :
    RegionLaw q s r := by
  unfold region at ready
  cases choice : slices (localRows q.1 s) with
  | none =>
    obtain ⟨b,old,rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [choice] using ready)
    have picked := (Symbolic.packet_exact (Symbolic.piece_exact old).1)
    refine ⟨picked.1,picked.2,by simp,?_,fun v hv => Or.inr (Symbolic.entry_installed old hv),by simp⟩
    intro e he
    obtain ⟨there,hit⟩ := Symbolic.entry_exact old he
    exact ⟨there,(Symbolic.packet_exact hit).1,Symbolic.observed_packet_exact hit⟩
  | some bs =>
    obtain ⟨g,found,rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [choice] using ready)
    obtain ⟨cover,count⟩ := slices_exact choice
    obtain ⟨width,model⟩ := summary_exact cover found
    refine ⟨width,model,?_,by simp,?_,by simpa using count⟩
    · intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact ⟨rfl,cover⟩
    · intro v hv
      exact Or.inl ⟨(s,g,bs),List.mem_cons_self,hv⟩

private theorem region_located {q : Query} {rs : List Region}
    (packed : collectAll ((regions q).map (region q)) = some rs) {r : Region} (found : r ∈ rs) :
    ∃ s ∈ regions q,region q s = some r :=
  List.mem_map.mp ((collected packed).2 r |>.mp found)

private theorem region_installed {q : Query} {rs : List Region}
    (packed : collectAll ((regions q).map (region q)) = some rs) (s : Names) (hs : s ∈ regions q) :
    ∃ r ∈ rs,region q s = some r := by
  have installed := (collected packed).1 _ (List.mem_map_of_mem hs)
  cases h : region q s with
  | none => simp [h] at installed
  | some r => exact ⟨r,(collected packed).2 r |>.mpr (List.mem_map.mpr ⟨s,hs,h⟩),rfl⟩

private theorem zone_located {q : Query} {rs : List Region}
    (packed : collectAll ((regions q).map (region q)) = some rs) {z : Zone} (seen : z ∈ zones rs) :
    z.1 ∈ regions q ∧ SlicesExact (localRows q.1 z.1) z.2.2 := by
  obtain ⟨r,hr,here⟩ := List.mem_flatMap.mp seen
  obtain ⟨s,hs,chosen⟩ := region_located packed hr
  obtain ⟨name,law⟩ := (region_law chosen).zone z here
  exact ⟨name.symm ▸ hs,name.symm ▸ law⟩

private theorem entry_located {q : Query} {rs : List Region}
    (packed : collectAll ((regions q).map (region q)) = some rs) {e : Entry} (seen : e ∈ entries rs) :
    ∃ s ∈ regions q,e.1 ∈ s ∧ (∀ r ∈ e.2,r.length ≤ 2) ∧
      ∀ mode : Nat → Bool,e.2.eval mode = true ↔
        ∃ a : Nat → Bool,Fits (localRows q.1 s) q.2 mode a ∧ a e.1 = true := by
  obtain ⟨r,hr,present⟩ := List.mem_flatMap.mp seen
  obtain ⟨s,hs,chosen⟩ := region_located packed hr
  exact ⟨s,hs,(region_law chosen).entry e present⟩

private theorem observation_installed {q : Query} {rs : List Region}
    (packed : collectAll ((regions q).map (region q)) = some rs) {s : Names} (hs : s ∈ regions q)
    {v : Nat} (here : v ∈ s) :
    (∃ z ∈ zones rs,z.1 = s ∧ v ∈ z.1) ∨ ∃ e ∈ entries rs,e.1 = v := by
  obtain ⟨r,hr,chosen⟩ := region_installed packed s hs
  have law := region_law chosen
  rcases law.covers v here with ⟨z,hz,owned⟩ | ⟨e,he,key⟩
  · exact Or.inl ⟨z,List.mem_flatMap.mpr ⟨r,hr,hz⟩,(law.zone z hz).1,owned⟩
  · exact Or.inr ⟨e,List.mem_flatMap.mpr ⟨r,hr,he⟩,key⟩

private theorem core_binary {q : Query} {rs : List Region}
    (packed : collectAll ((regions q).map (region q)) = some rs)
    (guardWidth : ∀ r ∈ guard q,r.length ≤ 2) :
    ∀ r ∈ core q rs,r.length ≤ 2 := by
  intro row included
  rcases List.mem_append.mp included with old | local_
  · exact guardWidth row old
  · obtain ⟨r,hr,rowIn⟩ := List.mem_flatMap.mp local_
    obtain ⟨s,hs,found⟩ := region_located packed hr
    exact (region_law found).binary row rowIn

private theorem core_exact {q : Query} {rs : List Region}
    (packed : collectAll ((regions q).map (region q)) = some rs) (mode : Nat → Bool) :
    (core q rs).eval mode = true ↔ (guard q).eval mode = true ∧
      ∀ s ∈ regions q,∃ a : Nat → Bool,Fits (localRows q.1 s) q.2 mode a := by
  rw [core,CNF.eval_append,Bool.and_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro model s hs
    obtain ⟨r,hr,choice⟩ := region_installed packed s hs
    exact (region_law choice).base mode |>.mp
      ((CNF.eval_eq_true_iff ..).mpr fun row seen => (CNF.eval_eq_true_iff ..).mp model row
        (List.mem_flatMap.mpr ⟨r,hr,seen⟩))
  · intro all
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row seen
    obtain ⟨r,hr,here⟩ := List.mem_flatMap.mp seen
    obtain ⟨s,hs,selected⟩ := region_located packed hr
    exact (CNF.eval_eq_true_iff ..).mp ((region_law selected).base mode |>.mpr (all s hs)) row here

private theorem phase_observed {q : Query} {rs : List Region}
    (packed : collectAll ((regions q).map (region q)) = some rs)
    (guardWidth : ∀ r ∈ guard q,r.length ≤ 2) (v : Nat) :
    live (assembled q rs).2.1 v = true ↔
      ∃ a : Nat → Bool,(core q rs).eval a = true ∧ a v = true ∧ QueryPhases (zones rs) a v := by
  apply live_phase_query (core_binary packed guardWidth)
  · intro z hz b hb
    exact (ClauseMinimum.narrow_exact b).mp ((zone_located packed hz).2.1 b hb)
  · intro z hz t ht w hw wt
    obtain ⟨r,hr,zHere⟩ := List.mem_flatMap.mp hz
    obtain ⟨p,hp,tHere⟩ := List.mem_flatMap.mp ht
    obtain ⟨s,hs,zPart⟩ := region_located packed hr
    obtain ⟨u,hu,tPart⟩ := region_located packed hp
    have zName := ((region_law zPart).zone z zHere).1
    have tName := ((region_law tPart).zone t tHere).1
    obtain rfl := agree hs hu (zName ▸ hw) (tName ▸ wt)
    have same : r = p := Option.some.inj (zPart.symm.trans tPart)
    subst p
    unfold region at zPart
    cases choice : slices (localRows q.1 s) with
    | none =>
      obtain ⟨x,old,rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [choice] using zPart)
      contradiction
    | some bs =>
      obtain ⟨g,ok,rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [choice] using zPart)
      rw [List.mem_singleton.mp zHere,List.mem_singleton.mp tHere]

private def Conditions (q : Query) (v : Nat) (mode : Nat → Bool) : Prop :=
  (guard q).eval mode = true ∧ (v ∈ q.2 → mode v = true) ∧
    ∀ s ∈ regions q,∃ a : Nat → Bool,Fits (localRows q.1 s) q.2 mode a ∧ (v ∈ s → a v = true)

private theorem conditions_iff (q : Query) (v : Nat) (mode : Nat → Bool) :
    Conditions q v mode ↔ ∃ a : Nat → Bool,Fits q.1 q.2 mode a ∧ a v = true := by
  symm
  simpa only [Conditions,List.mem_singleton,forall_eq] using observed_iff q mode [v] (fun _ => true)

private theorem assembled_exact {q : Query} {rs : List Region}
    (packed : collectAll ((regions q).map (region q)) = some rs)
    (guardWidth : ∀ r ∈ guard q,r.length ≤ 2) (v : Nat) :
    reach (assembled q rs) v = true ↔ ∃ a : Nat → Bool,q.1.eval a = true ∧ a v = true := by
  have complete (a : Nat → Bool) (h : q.1.eval a = true) (on : a v = true) :
      Conditions q v a := (conditions_iff q v a).mpr ⟨a,⟨h,fun _ _ => rfl⟩,on⟩
  have feasible {a : Nat → Bool} (ok : Conditions q v a) : (core q rs).eval a = true := by
    apply (core_exact packed a).mpr
    refine ⟨ok.1,?_⟩
    intro s hs
    obtain ⟨w,fit,_⟩ := ok.2.2 s hs
    exact ⟨w,fit⟩
  unfold reach
  change (match lookup (entries rs) v with
    | some e => ProjectedPins.Shared.check (GuardImplicationTable.build (core q rs ++ e.2)) []
    | none => live (assembled q rs).2.1 v) = true ↔ _
  cases chosen : lookup (entries rs) v with
  | none =>
    rw [phase_observed packed guardWidth]
    constructor
    · rintro ⟨a,model,on,phases⟩
      obtain ⟨guardOK,allLocal⟩ := (core_exact packed a).mp model
      have cond : Conditions q v a := by
        refine ⟨guardOK,fun _ => on,?_⟩
        intro s hs
        by_cases here : v ∈ s
        · rcases observation_installed packed hs here with ⟨z,hz,name,present⟩ | ⟨e,he,key⟩
          · obtain ⟨branch,hb,passed⟩ := phases z hz present
            have exactBranch := (zone_located packed hz).2.2 a
            have localModel := exactBranch.mpr ⟨branch,hb,passed⟩
            rw [name] at localModel
            exact ⟨a,⟨localModel,fun _ _ => rfl⟩,fun _ => on⟩
          · exact (List.find?_eq_none.mp chosen e he (by simp [key])).elim
        · obtain ⟨w,fit⟩ := allLocal s hs
          exact ⟨w,fit,fun no => (here no).elim⟩
      obtain ⟨w,localModel,hit⟩ := (conditions_iff q v a).mp cond
      exact ⟨w,localModel.1,hit⟩
    · rintro ⟨a,model,on⟩
      refine ⟨a,feasible (complete a model on),on,?_⟩
      intro z hz _
      have source : (localRows q.1 z.1).eval a = true := (CNF.eval_eq_true_iff ..).mpr
        fun row hr => (CNF.eval_eq_true_iff ..).mp model _ (mem_local.mp hr).1
      exact (zone_located packed hz).2.2 a |>.mp source
  | some e =>
    have equal : e.1 = v := beq_iff_eq.mp (List.find?_some (p := fun el : Entry => el.1 == v) chosen)
    obtain ⟨s,hs,owned,binary,exactQuery⟩ := entry_located packed (List.mem_of_find?_eq_some chosen)
    have width : ∀ r ∈ core q rs ++ e.2,r.length ≤ 2 := fun r hr =>
      (List.mem_append.mp hr).elim (core_binary packed guardWidth r) (binary r)
    have here : v ∈ s := equal ▸ owned
    have off := excludes hs here
    rw [ImplicationCover.check_model width []]
    simp only [List.not_mem_nil,false_implies,implies_true,and_true,CNF.eval_append,Bool.and_eq_true]
    constructor
    · rintro ⟨a,model,queryOK⟩
      obtain ⟨guardOK,ordinary⟩ := (core_exact packed a).mp model
      obtain ⟨m,fit,on⟩ := (exactQuery a).mp queryOK
      have cond : Conditions q v a := by
        refine ⟨guardOK,fun no => (off no).elim,?_⟩
        intro t ht
        by_cases present : v ∈ t
        · obtain rfl := agree ht hs present here
          exact ⟨m,fit,fun _ => equal ▸ on⟩
        · obtain ⟨b,fit⟩ := ordinary t ht
          exact ⟨b,fit,fun no => (present no).elim⟩
      obtain ⟨w,localModel,hit⟩ := (conditions_iff q v a).mp cond
      exact ⟨w,localModel.1,hit⟩
    · rintro ⟨a,model,on⟩
      have ok := complete a model on
      obtain ⟨w,fit,hit⟩ := ok.2.2 s hs
      exact ⟨a,feasible ok,(exactQuery a).mpr ⟨w,fit,equal.symm ▸ (hit here)⟩⟩

private theorem unpack {q : Query} {r : Route} (h : compile q = some r) :
    ∃ rs : List Region,collectAll ((regions q).map (region q)) = some rs ∧ r = assembled q rs ∧
      ∀ row ∈ guard q,row.length ≤ 2 := by
  unfold compile at h
  split at h
  · rename_i narrow
    obtain ⟨rs,packed,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rs,packed,rfl,(ClauseMinimum.narrow_exact _).mp narrow⟩
  · contradiction

theorem compile_exact {q : Query} {r : Route} (ready : compile q = some r) (v : Nat) :
    reach r v = true ↔ ∃ a : Nat → Bool,q.1.eval a = true ∧ a v = true := by
  obtain ⟨rs,packed,rfl,binary⟩ := unpack ready
  exact assembled_exact packed binary v

theorem attempt_exact {f : CNF Nat} {r : Route} (ready : attempt f = some r) (v : Nat) :
    reach r v = true ↔ ∃ a : Nat → Bool,f.eval a = true ∧ a v = true :=
  compile_exact ready v

theorem covers_prior {q : Query} {r : Symbolic.Route} (old : Symbolic.compile q = some r) :
    (compile q).isSome = true := by
  have guardOK : ClauseMinimum.narrow (guard q) = true := by
    unfold Symbolic.compile at old
    split at old
    · assumption
    · contradiction
  have prior : ((collectAll ((regions q).map (Symbolic.region q))).map (Symbolic.assembled q)) = some r := by
    have narrow : (guard q).all (fun r => decide (r.length ≤ 2)) = true := guardOK
    simpa only [Symbolic.compile,narrow,ite_true] using old
  obtain ⟨rs,packed,_⟩ := Option.map_eq_some_iff.mp prior
  have admitted (s : Names) (hs : s ∈ regions q) : (region q s).isSome = true := by
    have found := (collected packed).1 _ (List.mem_map_of_mem hs)
    obtain ⟨b,earlier⟩ := Option.isSome_iff_exists.mp found
    have neutral := (Symbolic.piece_exact earlier).1
    unfold region
    cases choice : slices (localRows q.1 s) with
    | none => simp only [choice,earlier,Option.map_some,Option.isSome_some]
    | some bs =>
      simp only [choice,Option.isSome_map]
      exact summary_admits (by simp only [neutral,Option.isSome_some])
  have allOK : (((regions q).map (region q)).all Option.isSome) = true := by
    apply List.all_eq_true.mpr
    intro item chosen
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp chosen
    exact admitted s hs
  simp only [compile,guardOK,ite_true,collectAll,allOK,Option.map_some,Option.isSome_some]

theorem phase_budget {q : Query} {r : Route} (ready : compile q = some r) :
    (r.2.1.2.map fun panel => panel.2.length).sum ≤ 3 * (regions q).length := by
  obtain ⟨rs,packed,rfl,_⟩ := unpack ready
  have count : rs.length ≤ (regions q).length := by
    unfold collectAll at packed
    split at packed
    · cases packed
      simpa only [List.length_map] using
        (List.length_filterMap_le id ((regions q).map (region q)))
    · contradiction
  have budget (p : Region) (hp : p ∈ rs) : (p.2.1.map fun z => z.2.2.length).sum ≤ 3 := by
    obtain ⟨s,hs,selected⟩ := region_located packed hp
    exact (region_law selected).budget
  have sum (ps : List Region) (ok : ∀ p ∈ ps,(p.2.1.map fun z => z.2.2.length).sum ≤ 3) :
      ((zones ps).map fun z => z.2.2.length).sum ≤ 3 * ps.length := by
    induction ps with
    | nil => simp [zones]
    | cons p rest ih =>
      have head := ok p List.mem_cons_self
      have tail := ih (fun t ht => ok t (List.mem_cons_of_mem p ht))
      change ((p.2.1 ++ zones rest).map fun z => z.2.2.length).sum ≤ 3 * (p :: rest).length
      rw [List.map_append,List.sum_append]
      simp only [List.length_cons,Nat.mul_succ]
      omega
  have inside := sum rs budget
  simp only [assembled,buildBank,List.map_map,Function.comp_def,Paired.RegionalProjection.phasePanel,
    List.length_map]
  exact inside.trans (Nat.mul_le_mul_left 3 count)

#print axioms compile_exact
#print axioms attempt_exact
#print axioms covers_prior
#print axioms phase_budget

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Replay

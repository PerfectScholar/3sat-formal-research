import ResidualSeedAutarkyCompactPaired
import ResidualSeedAutarkyCompactComponentScan

namespace CanonicalResidual.SeedAutarky.Compact.Paired

open Cslib.Logic.PL Cslib.Complexity
open AutarkyWidth (Autarky rail)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome
  (parts parts_cover)
open CanonicalResidual.SeedAutarky.Compact.Components (Attainable LocallyPossible)

set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

abbrev Panel := List Nat × List Oracle

abbrev Planner := CNF Nat → Option (List (CNF Nat))

def ExactPlans (pick : Planner) : Prop :=
  ∀ {g bs}, pick g = some bs →
    (∀ h ∈ bs, ClauseMinimum.narrow h = true) ∧
    ∀ c : Nat → Bool, g.eval c = true ↔ ∃ h ∈ bs, h.eval c = true

def buildPanel (g : CNF Nat) (bs : List (CNF Nat)) : Panel :=
  (g.distinctVars,bs.map GuardImplicationTable.build)

def atPartWith (pick : Planner) (g : CNF Nat) : Option Panel := (pick g).map (buildPanel g)

def panelsWith (pick : Planner) (f : CNF Nat) : List Panel :=
  (parts (frame f)).filterMap (atPartWith pick)

def atPart := atPartWith plan

def panels := panelsWith plan

def reachable (os : List Oracle) (v : Nat) : Bool := os.any (fun o => possible o v)

def testName (ps : List Panel) (v : Nat) : Bool :=
  (Components.owner ps v).elim false (fun p => reachable p.2 v)

def collect (f : CNF Nat) (ps : List Panel) : List Nat := f.distinctVars.filter (testName ps)

def foundWith (pick : Planner) (f : CNF Nat) : List Nat := collect f (panelsWith pick f)

def found := foundWith plan

private theorem panel_hosts {g : CNF Nat} {bs : List (CNF Nat)} {v : Nat} :
    Components.hosts v (buildPanel g bs) = true ↔ rail (v,true) ∈ g.vars := by
  simp [Components.hosts,buildPanel,CNF.mem_distinctVars]

theorem panel_mem {pick : Planner} {f : CNF Nat} {p : Panel} : p ∈ panelsWith pick f ↔
    ∃ g ∈ parts (frame f), ∃ bs, pick g = some bs ∧ buildPanel g bs = p := by
  rw [panelsWith,List.mem_filterMap]
  apply exists_congr
  intro g
  apply and_congr_right
  intro _
  cases choice : pick g with
  | none => simp [atPartWith,choice]
  | some bs => simp [atPartWith,choice]

private theorem owner_specs {pick : Planner} {f : CNF Nat} {v : Nat} {p : Panel}
    (hit : Components.owner (panelsWith pick f) v = some p) :
    ∃ g ∈ parts (frame f), ∃ bs, pick g = some bs ∧ rail (v,true) ∈ g.vars ∧ buildPanel g bs = p := by
  obtain ⟨g,hg,bs,ok,rfl⟩ := panel_mem.mp (List.mem_of_find?_eq_some hit)
  exact ⟨g,hg,bs,ok,panel_hosts.mp (List.find?_some hit),rfl⟩

private theorem owner_of_plan {pick : Planner} {f g : CNF Nat} (hg : g ∈ parts (frame f))
    {bs : List (CNF Nat)} (ok : pick g = some bs) {v : Nat} (seen : rail (v,true) ∈ g.vars) :
    Components.owner (panelsWith pick f) v = some (buildPanel g bs) := by
  cases hit : Components.owner (panelsWith pick f) v with
  | none =>
    have entry := panel_mem.mpr ⟨g,hg,bs,ok,rfl⟩
    exact ((List.find?_eq_none.mp hit _ entry) (panel_hosts.mpr seen)).elim
  | some p =>
    obtain ⟨h,hh,ds,hplan,has,rfl⟩ := owner_specs hit
    obtain rfl := Components.part_eq_of_shared hh hg has seen
    obtain rfl := Option.some.inj (hplan.symm.trans ok)
    rfl

theorem reachable_exact_with {pick : Planner} (exactPlans : ExactPlans pick)
    {g : CNF Nat} {bs : List (CNF Nat)} (ok : pick g = some bs) (v : Nat) :
    reachable (bs.map GuardImplicationTable.build) v = true ↔ Attainable g v := by
  have ⟨binary,cover⟩ := exactPlans ok
  rw [reachable,List.any_eq_true]
  constructor
  · rintro ⟨o,ho,yes⟩
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp ho
    obtain ⟨b,c,hc,on⟩ := (Components.possible_local_model (binary h hh) v).mp yes
    exact ⟨b,c,(cover c).mpr ⟨h,hh,hc⟩,on⟩
  · rintro ⟨b,c,hc,on⟩
    obtain ⟨h,hh,fit⟩ := (cover c).mp hc
    exact ⟨_,List.mem_map_of_mem hh,(Components.possible_local_model (binary h hh) v).mpr ⟨b,c,fit,on⟩⟩

theorem found_iff_with {pick : Planner} (exactPlans : ExactPlans pick) {f : CNF Nat} {v : Nat} :
    v ∈ foundWith pick f ↔ LocallyPossible f (fun g => ∃ bs, pick g = some bs) v := by
  rw [foundWith,collect,List.mem_filter,CNF.mem_distinctVars]
  constructor
  · rintro ⟨seen,yes⟩
    cases hit : Components.owner (panelsWith pick f) v with
    | none => simp [testName,hit] at yes
    | some p =>
      obtain ⟨g,hg,bs,ok,owned,rfl⟩ := owner_specs hit
      exact ⟨seen,g,hg,⟨bs,ok⟩,owned,(reachable_exact_with exactPlans ok v).mp
        (by simpa only [testName,hit,Option.elim_some,buildPanel] using yes)⟩
  · rintro ⟨seen,g,hg,⟨bs,ok⟩,owned,yes⟩
    exact ⟨seen,by simpa only [testName,owner_of_plan hg ok owned,Option.elim_some,buildPanel] using
      (reachable_exact_with exactPlans ok v).mpr yes⟩

theorem reachable_exact {g : CNF Nat} {bs : List (CNF Nat)} (ok : plan g = some bs) (v : Nat) :
    reachable (bs.map GuardImplicationTable.build) v = true ↔ Attainable g v :=
  reachable_exact_with (pick := plan) (fun used => plan_exact used) ok v

theorem found_iff {f : CNF Nat} {v : Nat} :
    v ∈ found f ↔ LocallyPossible f (fun g => ∃ bs, plan g = some bs) v :=
  found_iff_with (pick := plan) (fun used => plan_exact used)

theorem foundWith_mono {old new : Planner} (oldExact : ExactPlans old) (newExact : ExactPlans new)
    (extendsPlans : ∀ {g bs}, old g = some bs → ∃ ds, new g = some ds) (f : CNF Nat) :
    foundWith old f ⊆ foundWith new f := by
  intro v hit
  obtain ⟨live,g,hg,⟨bs,ok⟩,owned,yes⟩ := (found_iff_with oldExact).mp hit
  exact (found_iff_with newExact).mpr ⟨live,g,hg,extendsPlans ok,owned,yes⟩

theorem found_covers_binary (f : CNF Nat) : Components.found f ⊆ found f := by
  intro v hit
  obtain ⟨live,g,hg,small,owned,yes⟩ := Components.found_iff.mp hit
  have ok : plan g = some [g] := by simp [plan,small]
  exact found_iff.mpr ⟨live,g,hg,⟨[g],ok⟩,owned,(Components.possible_local_model small v).mp yes⟩

theorem panel_table_bound {f : CNF Nat} {p : Panel} (used : p ∈ panels f) : p.2.length ≤ 3 := by
  obtain ⟨g,_,bs,ok,rfl⟩ := panel_mem.mp used
  simpa [buildPanel] using plan_three_bound ok

theorem owner_candidates_le_three {f g : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (part : g ∈ parts (frame f)) : (candidates g).length ≤ 3 :=
  candidates_le_three (fun r used => frame_width width r
    ((parts_cover _).mem_iff.mp (List.mem_flatten.mpr ⟨g,part,used⟩)))

theorem total_tables_le (f : CNF Nat) :
    ((panels f).map (fun p => p.2.length)).sum ≤ 3*(parts (frame f)).length := by
  have each : ∀ p ∈ panels f, (fun p : Panel => p.2.length) p ≤ (fun _ : Panel => 3) p :=
    fun _ used => panel_table_bound used
  have total := List.sum_le_sum each
  rw [List.map_const',List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_comm _ 3] at total
  exact total.trans (Nat.mul_le_mul_left 3 (List.length_filterMap_le ..))

def stepWith (pick : Planner) (f : CNF Nat) : CNF Nat :=
  UniformAutarky.erase (foundWith pick f) (SeedAutarky.step f)

def step := stepWith plan

theorem stepWith_sublist (pick : Planner) (f : CNF Nat) : (stepWith pick f).Sublist f :=
  (UniformAutarky.erase_sublist _ _).trans (SeedAutarky.step_sublist f)

theorem stepWith_sat {pick : Planner} (exactPlans : ExactPlans pick) (f : CNF Nat) :
    (stepWith pick f).Satisfiable ↔ f.Satisfiable :=
  Components.erase_seed_sat
    (fun _ hit => Components.local_certificate (fun _ => found_iff_with exactPlans) hit)

theorem step_sublist (f : CNF Nat) : (step f).Sublist f := stepWith_sublist plan f

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable :=
  stepWith_sat (pick := plan) (fun used => plan_exact used) f

theorem erase_sublist_of_subset {old new : List Nat} (inside : old ⊆ new) (seed : CNF Nat) :
    (UniformAutarky.erase new seed).Sublist (UniformAutarky.erase old seed) := by
  have same (v : Nat) : (old ++ new).contains v = new.contains v :=
    Bool.eq_iff_iff.mpr (by
      simp only [List.contains_iff_mem,List.mem_append]
      exact ⟨fun h => h.elim (fun used => inside used) id,Or.inr⟩)
  have erase : UniformAutarky.erase (old ++ new) seed = UniformAutarky.erase new seed := by
    simp only [UniformAutarky.erase,UniformAutarky.touches,same]
  rw [← erase,AutarkyProfile.erase_append]
  exact UniformAutarky.erase_sublist _ _

theorem step_sublist_binary (f : CNF Nat) : (step f).Sublist (Components.step f) :=
  erase_sublist_of_subset (found_covers_binary f) (SeedAutarky.step f)

#print axioms reachable_exact
#print axioms found_iff
#print axioms found_covers_binary
#print axioms owner_candidates_le_three
#print axioms total_tables_le
#print axioms step_sat
#print axioms step_sublist_binary

end CanonicalResidual.SeedAutarky.Compact.Paired

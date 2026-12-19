import ResidualConditionalHornRegional
import ResidualSeedAutarkyCompactRegionalProjection
import ResidualSeedAutarkyCompactPairedScan

namespace CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection

open Cslib.Logic.PL
open CanonicalResidual.ConditionalHornPairs.Regional
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (boundary boundary_mem)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoTerminal (localRows mem_local)
open AutarkyWidth (rail Autarky)

set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

abbrev Zone := Names × RegionalPlan
abbrev Prepared := CNF Nat × List Zone

def localPackage (p : Parts) (b : Names) : Option Zone :=
  (package (localRows p.2 b) (boundary p.1.distinctVars b)).map (b,·)

def reports (p : Parts) : List (Option Zone) := (sourceRegions p.2).map (localPackage p)

def prepare (p : Parts) : Option Prepared :=
  let checks := reports p
  let ready := checks.filterMap id
  if checks.all Option.isSome then some (p.1 ++ (ready.map fun z => z.2.1).flatten,ready) else none

theorem zone_mem {p : Parts} {q : Prepared} (ready : prepare p = some q) {z : Zone} :
    z ∈ q.2 ↔ z.1 ∈ sourceRegions p.2 ∧
      package (localRows p.2 z.1) (boundary p.1.distinctVars z.1) = some z.2 := by
  have shape : q.2 = (reports p).filterMap id := by
    simp only [prepare] at ready
    split at ready
    · cases ready; rfl
    · contradiction
  rw [shape,List.mem_filterMap]
  constructor
  · rintro ⟨o,listed,rfl⟩
    simp only [reports] at listed
    obtain ⟨b,hb,picked⟩ := List.mem_map.mp listed
    simp only [localPackage] at picked
    obtain ⟨plan,hit,eq⟩ := Option.map_eq_some_iff.mp picked
    cases eq
    exact ⟨hb,hit⟩
  · rintro ⟨hb,hit⟩
    refine ⟨some z,?_,rfl⟩
    rw [reports,List.mem_map]
    exact ⟨z.1,hb,by simp [localPackage,hit]⟩

theorem prepare_covers {p : Parts} {q : Prepared} (ready : prepare p = some q)
    {b : Names} (seen : b ∈ sourceRegions p.2) : ∃ t : RegionalPlan,(b,t) ∈ q.2 := by
  have allReady : (reports p).all Option.isSome = true := by
    simp only [prepare] at ready
    split at ready
    · assumption
    · contradiction
  have listed : localPackage p b ∈ reports p := by
    simpa only [reports] using List.mem_map_of_mem (f := localPackage p) seen
  have computed := List.all_eq_true.mp allReady _ listed
  cases chosen : package (localRows p.2 b) (boundary p.1.distinctVars b) with
  | none => simp [localPackage,chosen] at computed
  | some t => exact ⟨t,(zone_mem ready).mpr ⟨seen,chosen⟩⟩

theorem prepare_iff (p : Parts) :
    (prepare p).isSome = true ↔
      ∀ b ∈ sourceRegions p.2,
        (package (localRows p.2 b) (boundary p.1.distinctVars b)).isSome = true := by
  constructor
  · intro yes b hb
    cases ready : prepare p with
    | none => simp [ready] at yes
    | some q =>
      obtain ⟨t,found⟩ := prepare_covers ready hb
      simp [((zone_mem ready).mp found).2]
  · intro all
    have allReady : (reports p).all Option.isSome = true := List.all_eq_true.mpr (by
      intro value used
      simp only [reports] at used
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp used
      simpa [localPackage] using all b hb)
    simp [prepare,allReady]

private theorem prepare_core {p : Parts} {q : Prepared} (ready : prepare p = some q) :
    q.1 = p.1 ++ (q.2.map fun z => z.2.1).flatten := by
  simp only [prepare] at ready
  split at ready
  · cases ready; rfl
  · contradiction

theorem core_binary {p : Parts} {q : Prepared} (ready : prepare p = some q)
    (binary : ∀ r ∈ p.1,r.length ≤ 2) : ∀ r ∈ q.1,r.length ≤ 2 := by
  intro r seen
  rw [prepare_core ready] at seen
  rcases List.mem_append.mp seen with base | localHit
  · exact binary r base
  · obtain ⟨s,listed,hr⟩ := List.mem_flatten.mp localHit
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp listed
    exact (package_exact ((zone_mem ready).mp hz).2).1 r hr

theorem core_eval {p : Parts} {q : Prepared} (ready : prepare p = some q) (a : Nat → Bool) :
    q.1.eval a = true ↔ RegionalModels p a := by
  rw [prepare_core ready,CNF.eval_append,Bool.and_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro all b hb
    obtain ⟨t,used⟩ := prepare_covers ready hb
    apply ((package_exact ((zone_mem ready).mp used).2).2.2.2 a).mp
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp all r (List.mem_flatten.mpr ⟨t.1,List.mem_map_of_mem used,hr⟩)
  · intro locals
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨s,seen,used⟩ := List.mem_flatten.mp hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp seen
    have ⟨hb,chosen⟩ := (zone_mem ready).mp hz
    exact (CNF.eval_eq_true_iff ..).mp
      (((package_exact chosen).2.2.2 a).mpr (locals z.1 hb)) r used

def phasePanel (core : CNF Nat) (z : Zone) : Panel :=
  (z.1,z.2.2.map fun s => GuardImplicationTable.build (core ++ s))

abbrev Bank := Oracle × List Panel

def buildBank (q : Prepared) : Bank :=
  (GuardImplicationTable.build q.1,q.2.map (phasePanel q.1))

def owner (ps : List Panel) (v : Nat) : Option Panel :=
  ps.find? (fun panel => panel.1.contains v)

def live (t : Bank) (v : Nat) : Bool :=
  (owner t.2 v).elim (ClauseMinimum.live t.1 (v,true))
    (fun p => p.2.any fun o => ClauseMinimum.live o (v,true))

def Off (names : Names) (a : Nat → Bool) : Prop := ∀ v ∈ names,a v = false

def LocalModel (p : Parts) (b locks : Names) (a : Nat → Bool) : Prop :=
  (localRows p.2 b).eval a = true ∧ Off locks a

def Respects (p : Parts) (locks : Names → Names) (a : Nat → Bool) : Prop :=
  ∀ b ∈ sourceRegions p.2, Off (locks b) a

structure LocalLaw (p : Parts) (b locks : Names) (r : RegionalPlan) : Prop where
  summary_binary : ∀ row ∈ r.1,row.length ≤ 2
  phase_binary : ∀ s ∈ r.2,∀ row ∈ s,row.length ≤ 2
  phases : ∀ a : Nat → Bool,r.1.eval a = true →
    (LocalModel p b locks a ↔ ∃ s ∈ r.2,s.eval a = true)
  summary : ∀ a : Nat → Bool,r.1.eval a = true ↔ ∃ w : Nat → Bool,
    LocalModel p b locks w ∧ ∀ v ∈ boundary p.1.distinctVars b,w v = a v

structure PreparedLaw (p : Parts) (locks : Names → Names) (q : Prepared) : Prop where
  core : q.1 = p.1 ++ (q.2.map fun z => z.2.1).flatten
  zone : ∀ z ∈ q.2,z.1 ∈ sourceRegions p.2 ∧ LocalLaw p z.1 (locks z.1) z.2
  covers : ∀ b ∈ sourceRegions p.2,∃ r : RegionalPlan,(b,r) ∈ q.2
  lock_scope : ∀ b ∈ sourceRegions p.2, locks b ⊆ b

private theorem prepared_no_locks {p : Parts} {q : Prepared} (ready : prepare p = some q) :
    PreparedLaw p (fun _ => []) q := by
  refine ⟨prepare_core ready,?_,fun _ hb => prepare_covers ready hb,fun _ _ _ h => (List.not_mem_nil h).elim⟩
  intro z hz
  obtain ⟨seen,chosen⟩ := (zone_mem ready).mp hz
  obtain ⟨binary,each,phases,summary⟩ := package_exact chosen
  refine ⟨seen,binary,each,?_,?_⟩
  · intro a _
    simpa only [LocalModel,Off,List.not_mem_nil,false_implies,implies_true, and_true] using phases a
  · intro a
    simpa only [LocalModel,Off,List.not_mem_nil,false_implies,implies_true, and_true,GuardedCoreProjection.Projects,GuardedCoreProjection.Agree] using summary a

private theorem locked_core_binary {p : Parts} {locks : Names → Names} {q : Prepared}
    (known : PreparedLaw p locks q) (binary : ∀ r ∈ p.1,r.length ≤ 2) :
    ∀ r ∈ q.1,r.length ≤ 2 := by
  intro r seen
  rw [known.core] at seen
  rcases List.mem_append.mp seen with original | summary
  · exact binary r original
  · obtain ⟨g,hg,hr⟩ := List.mem_flatten.mp summary
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg
    exact (known.zone z hz).2.summary_binary r hr

private theorem core_entails_summary {p : Parts} {locks : Names → Names} {q : Prepared}
    (known : PreparedLaw p locks q) {a : Nat → Bool} (model : q.1.eval a = true)
    {z : Zone} (hz : z ∈ q.2) : z.2.1.eval a = true := by
  rw [known.core,CNF.eval_append,Bool.and_eq_true] at model
  exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp model.2 r (List.mem_flatten.mpr ⟨z.2.1,List.mem_map_of_mem hz,hr⟩)

private theorem locked_core_eval {p : Parts} {locks : Names → Names} {q : Prepared}
    (known : PreparedLaw p locks q) (a : Nat → Bool) :
    q.1.eval a = true ↔ p.1.eval a = true ∧
      ∀ b ∈ sourceRegions p.2,∃ m : Nat → Bool, LocalModel p b (locks b) m ∧
        ∀ v ∈ boundary p.1.distinctVars b,m v = a v := by
  rw [known.core,CNF.eval_append,Bool.and_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro yes b hb
    obtain ⟨r,used⟩ := known.covers b hb
    apply ((known.zone (b,r) used).2.summary a).mp
    exact (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp yes c (List.mem_flatten.mpr
        ⟨r.1,List.mem_map_of_mem used,hc⟩)
  · intro locals
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨g,hg,hr⟩ := List.mem_flatten.mp hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg
    obtain ⟨found,valid⟩ := known.zone z hz
    exact (CNF.eval_eq_true_iff ..).mp ((valid.summary a).mpr (locals z.1 found)) c hr

private theorem unit_exact {f : CNF Nat} (binary : ∀ r ∈ f,r.length ≤ 2) (v : Nat) :
    ClauseMinimum.live (GuardImplicationTable.build f) (v,true) = true ↔
      ∃ a, f.eval a = true ∧ a v = true := by
  simpa [ClauseMinimum.live] using ImplicationCover.check_model binary [(v,true)]

private theorem owner_some {p : Parts} {locks : Names → Names} {q : Prepared}
    (known : PreparedLaw p locks q) {v : Nat} {panel : Panel} (hit : owner (buildBank q).2 v = some panel) :
    ∃ z ∈ q.2, v ∈ z.1 ∧ z.1 ∈ sourceRegions p.2 ∧ panel = phasePanel q.1 z := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
  exact ⟨z,hz,List.contains_iff_mem.mp (List.find?_some (p := fun p : Panel => p.1.contains v) hit),
    (known.zone z hz).1,rfl⟩

private theorem owner_none {p : Parts} {locks : Names → Names} {q : Prepared}
    (known : PreparedLaw p locks q) {v : Nat} (hit : owner (buildBank q).2 v = none) :
    ∀ b ∈ sourceRegions p.2, v ∉ b := by
  intro b hb hv
  obtain ⟨t,ht⟩ := known.covers b hb
  have panel : phasePanel q.1 (b,t) ∈ (buildBank q).2 := List.mem_map_of_mem ht
  exact (List.find?_eq_none.mp hit _ panel) (List.contains_iff_mem.mpr hv)

private theorem glue_locked {p : Parts} {locks : Names → Names}
    (lock_scope : ∀ b ∈ sourceRegions p.2,locks b ⊆ b)
    (nonempty : ∀ r ∈ p.2,r ≠ []) {a : Nat → Bool} (base : p.1.eval a = true)
    (w : Names → Nat → Bool)
    (locals : ∀ b ∈ sourceRegions p.2,LocalModel p b (locks b) (w b) ∧
      ∀ x ∈ boundary p.1.distinctVars b,w b x = a x) :
    ∃ glued : Nat → Bool,(p.1 ++ p.2).eval glued = true ∧ Respects p locks glued ∧
      (∀ b ∈ sourceRegions p.2,∀ v ∈ b,glued v = w b v) ∧
      ∀ v,(∀ b ∈ sourceRegions p.2,v ∉ b) → glued v = a v := by
  obtain ⟨glued,yes,_,agrees,outside⟩ := glue_regions p nonempty base w
    (fun b hb => ⟨(locals b hb).1.1,(locals b hb).2⟩)
  exact ⟨glued,yes,fun b hb v hv => (agrees b hb v (lock_scope b hb hv)).trans ((locals b hb).1.2 v hv),
    agrees,outside⟩

theorem live_exact_with_locks {p : Parts} {locks : Names → Names} {q : Prepared}
    (known : PreparedLaw p locks q) (nonempty : ∀ r ∈ p.2,r ≠ [])
    (binary : ∀ r ∈ p.1,r.length ≤ 2) (v : Nat) :
    live (buildBank q) v = true ↔
      ∃ a : Nat → Bool,(p.1 ++ p.2).eval a = true ∧ Respects p locks a ∧ a v = true := by
  classical
  have everyCore := locked_core_binary known binary
  have fromModel {a : Nat → Bool} (model : (p.1 ++ p.2).eval a = true)
      (locked : Respects p locks a) (b : Names) (hb : b ∈ sourceRegions p.2) :
      LocalModel p b (locks b) a :=
    ⟨(CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model r
      (List.mem_append_right _ (mem_local.mp hr).1)),locked b hb⟩
  have globalCore {a : Nat → Bool} (model : (p.1 ++ p.2).eval a = true)
      (locked : Respects p locks a) : q.1.eval a = true :=
    (locked_core_eval known a).mpr
      ⟨(Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using model)).1,
        fun b hb => ⟨a,fromModel model locked b hb,fun _ _ => rfl⟩⟩
  cases hit : owner (buildBank q).2 v with
  | none =>
    rw [live,hit,Option.elim_none,show (buildBank q).1 = GuardImplicationTable.build q.1 from rfl,
      unit_exact everyCore]
    constructor
    · rintro ⟨a,model,on⟩
      obtain ⟨base,locals⟩ := (locked_core_eval known a).mp model
      let w (b : Names) := if hb : b ∈ sourceRegions p.2 then (locals b hb).choose else a
      obtain ⟨glued,yes,locked,_,outside⟩ := glue_locked known.lock_scope nonempty base w
        (fun b hb => by simpa only [w,dite_eq_left hb] using (locals b hb).choose_spec)
      exact ⟨glued,yes,locked,(outside v (owner_none known hit)).trans on⟩
    · exact fun ⟨a,model,locked,on⟩ => ⟨a,globalCore model locked,on⟩
  | some panel =>
    obtain ⟨z,hz,located,region,rfl⟩ := owner_some known hit
    have packageInfo := (known.zone z hz).2
    have phaseBinary (s : CNF Nat) (hs : s ∈ z.2.2) : ∀ r ∈ q.1 ++ s,r.length ≤ 2 :=
      fun r hr => (List.mem_append.mp hr).elim (everyCore r) (packageInfo.phase_binary s hs r)
    rw [live,hit,Option.elim_some,phasePanel,List.any_eq_true]
    constructor
    · rintro ⟨o,ho,yes⟩
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ho
      obtain ⟨a,model,on⟩ := (unit_exact (phaseBinary s hs) v).mp yes
      rw [CNF.eval_append,Bool.and_eq_true] at model
      obtain ⟨base,locals⟩ := (locked_core_eval known a).mp model.1
      have chosen := (packageInfo.phases a (core_entails_summary known model.1 hz)).mpr ⟨s,hs,model.2⟩
      let w (b : Names) := if b = z.1 then a else
        if hb : b ∈ sourceRegions p.2 then (locals b hb).choose else a
      have fit (b : Names) (hb : b ∈ sourceRegions p.2) :
          LocalModel p b (locks b) (w b) ∧ ∀ x ∈ boundary p.1.distinctVars b,w b x = a x := by
        by_cases same : b = z.1
        · subst b
          simpa [w] using chosen
        · simpa only [w,ite_eq_right same,dite_eq_left hb] using (locals b hb).choose_spec
      obtain ⟨glued,yes,locked,agrees,_⟩ := glue_locked known.lock_scope nonempty base w fit
      have fixed := agrees z.1 region v located
      exact ⟨glued,yes,locked,(show glued v = a v by simpa [w] using fixed).trans on⟩
    · rintro ⟨a,model,locked,on⟩
      have core := globalCore model locked
      obtain ⟨s,hs,yes⟩ := (packageInfo.phases a (core_entails_summary known core hz)).mp
        (fromModel model locked z.1 region)
      exact ⟨_,List.mem_map_of_mem hs,(unit_exact (phaseBinary s hs) v).mpr
        ⟨a,by simp [CNF.eval_append,core,yes],on⟩⟩

theorem live_exact {p : Parts} {q : Prepared} (ready : prepare p = some q)
    (nonempty : ∀ r ∈ p.2,r ≠ []) (binary : ∀ r ∈ p.1,r.length ≤ 2) (v : Nat) :
    live (buildBank q) v = true ↔ ∃ a, (p.1 ++ p.2).eval a = true ∧ a v = true := by
  simpa only [Respects,Off,List.not_mem_nil,false_implies,implies_true,true_and] using
    live_exact_with_locks (prepared_no_locks ready) nonempty binary v

theorem bank_tables_le {p : Parts} {q : Prepared} (ready : prepare p = some q) :
    1 + (((buildBank q).2).map fun panel => panel.2.length).sum ≤ 1 + 3 * (sourceRegions p.2).length := by
  have each : ∀ z ∈ q.2, (phasePanel q.1 z).2.length ≤ 3 := by
    intro z hz
    simpa [phasePanel] using package_slices_le ((zone_mem ready).mp hz).2
  have total := List.sum_le_sum (f := fun z => (phasePanel q.1 z).2.length)
    (g := fun _ => 3) each
  rw [List.map_const',List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_comm _ 3] at total
  have count : q.2.length ≤ (sourceRegions p.2).length := by
    simp only [prepare] at ready
    split at ready
    · cases ready
      simpa only [reports,List.length_map] using List.length_filterMap_le id (reports p)
    · contradiction
  simp only [buildBank,List.map_map,Function.comp_def]
  exact Nat.add_le_add_left (total.trans (Nat.mul_le_mul_left 3 count)) 1

def scan (f : CNF Nat) : Option (List Nat) :=
  let g := frame f
  if CoverSearch.widthThree g then
    (prepare (partition g)).map fun q =>
      let bank := buildBank q
      f.distinctVars.filter (fun v => live bank (rail (v,true)) || live bank (rail (v,false)))
  else none

theorem scan_exact {f : CNF Nat} {names : List Nat} (hit : scan f = some names) (v : Nat) :
    v ∈ names ↔ ∃ (d : Finset Nat) (a : Nat → Bool),
      v ∈ d ∧ d ⊆ f.vars.toFinset ∧ Autarky f d a := by
  simp only [scan] at hit
  split at hit
  next valid =>
    obtain ⟨q,ready,rfl⟩ := Option.map_eq_some_iff.mp hit
    let g := frame f
    let p := partition g
    have three : ∀ r ∈ g,r.length ≤ 3 := by
      simpa [g,CoverSearch.widthThree,List.all_eq_true] using valid
    have lit (w : Nat) : live (buildBank q) w = true ↔
        ∃ a, (compile f).eval a = true ∧ a w = true := by
      rw [live_exact ready (fun r hr => (partition_body g r hr).1) (partition_binary g)]
      simp only [CNF.eval_append,Bool.and_eq_true,← partition_eval three, g,frame_model]
    rw [List.mem_filter,CNF.mem_distinctVars,Bool.or_eq_true,lit,lit]
    constructor
    · rintro ⟨seen,win⟩
      obtain ⟨b,c,hc,on⟩ : ∃ (b : Bool) (c : Nat → Bool),
          (compile f).eval c = true ∧ c (rail (v,b)) = true := by
        rcases win with ⟨c,hc,on⟩ | ⟨c,hc,on⟩
        · exact ⟨true,c,hc,on⟩
        · exact ⟨false,c,hc,on⟩
      exact ⟨decoded f c,value c,(decoded_mark hc seen on).1,decoded_live f c,decode_autarky hc⟩
    · rintro ⟨d,a,hv,inside,safe⟩
      obtain ⟨c,model,marks⟩ := encode_autarky safe
      have on := (marks (v,a v)).mpr ⟨hv,rfl⟩
      refine ⟨List.mem_toFinset.mp (inside hv),?_⟩
      cases sign : a v with
      | false => exact Or.inr ⟨c,model,by simpa only [sign] using on⟩
      | true => exact Or.inl ⟨c,model,by simpa only [sign] using on⟩
  · contradiction

def step (f : CNF Nat) : CNF Nat :=
  (scan f).elim (Paired.stepWith (CoverSearch.plan 2) f) (fun names => UniformAutarky.erase names (SeedAutarky.step f))

theorem step_improves_cover (f : CNF Nat) : (step f).Sublist (Paired.stepWith (CoverSearch.plan 2) f) := by
  cases result : scan f with
  | none => simp [step,result]
  | some names =>
    simp only [step,result,Option.elim_some,Paired.stepWith]
    apply Paired.erase_sublist_of_subset
    intro v hv
    have exactNames (u : Nat) := @Paired.found_iff_with (CoverSearch.plan 2)
      (fun used => CoverSearch.plan_exact used) f u
    obtain ⟨d,a,member,inside,safe⟩ := Components.local_certificate exactNames hv
    exact (scan_exact result v).mpr ⟨d,a,member,fun u hu =>
      List.mem_toFinset.mpr ((exactNames u).mp (List.mem_toFinset.mp (inside hu))).1,safe⟩

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases result : scan f with
  | none =>
    simpa only [step,result,Option.elim_none] using
      (Paired.stepWith_sat (pick := CoverSearch.plan 2) (fun ready => CoverSearch.plan_exact ready) f)
  | some names =>
    simp only [step,result,Option.elim_some]
    apply Components.erase_seed_sat
    intro v hv
    obtain ⟨d,a,member,inside,safe⟩ := (scan_exact result v).mp hv
    refine ⟨d,a,member,?_,safe⟩
    intro u hu
    exact List.mem_toFinset.mpr ((scan_exact result u).mpr ⟨d,a,hu,inside,safe⟩)

#print axioms zone_mem
#print axioms prepare_iff
#print axioms core_eval
#print axioms live_exact_with_locks
#print axioms live_exact
#print axioms bank_tables_le
#print axioms scan_exact
#print axioms step_improves_cover
#print axioms step_sat

end CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection

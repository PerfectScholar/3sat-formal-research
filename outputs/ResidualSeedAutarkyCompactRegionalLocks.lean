import ResidualSeedAutarkyCompactRegionalBank

namespace CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection.Partial

open Cslib.Logic.PL
open CanonicalResidual.ConditionalHornPairs.Regional (Names Parts partition partition_eval partition_body partition_binary)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (boundary boundary_mem region_closed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoTerminal (localRows mem_local)
open AutarkyWidth (rail Autarky)

set_option maxRecDepth 16000
set_option maxHeartbeats 4800000

def zeroUnits (names : Names) : CNF Nat := names.map fun v => [(v,false)]

theorem zeroUnits_eval (names : Names) (a : Nat → Bool) :
    (zeroUnits names).eval a = true ↔ Off names a := by
  simp [zeroUnits,Off,CNF.eval_map_eq_true_iff,Clause.eval_cons,Clause.eval_nil]

private theorem zeroUnits_binary (names : Names) : ∀ row ∈ zeroUnits names,row.length ≤ 2 := by
  intro row hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  simp

/-- An unrepresentable boundary is fixed to zero. Available binary phases still query its interior. -/
def classifyLocal (b ports : Names) : Option (List (CNF Nat)) → RegionalPlan × Bool
  | none => ((zeroUnits ports,[zeroUnits b]),false)
  | some bs =>
    match fromSlices bs ports with
    | none => ((zeroUnits ports,bs),true)
    | some r => (r,false)

def completeLocal (b ports : Names) (cut : Option (List (CNF Nat))) : RegionalPlan :=
  (classifyLocal b ports cut).1

def locksOf (b ports : Names) : Option (List (CNF Nat)) → Names
  | none => b
  | some bs => if (fromSlices bs ports).isSome then [] else ports

def locksFor (p : Parts) (b : Names) : Names :=
  locksOf b (boundary p.1.distinctVars b) (CoverSearch.plan 1 (localRows p.2 b))

def atRegion (p : Parts) (b : Names) : Zone :=
  (b,completeLocal b (boundary p.1.distinctVars b) (CoverSearch.plan 1 (localRows p.2 b)))

def prepare (p : Parts) : Prepared :=
  let plans := (sourceRegions p.2).map (atRegion p)
  (p.1 ++ (plans.map fun z => z.2.1).flatten,plans)

theorem locked_scope (p : Parts) (b : Names) : locksFor p b ⊆ b := by
  unfold locksFor locksOf
  split
  · exact fun _ hv => hv
  · split
    · intro v hv
      exact (List.not_mem_nil hv).elim
    · intro v hv
      exact (boundary_mem.mp hv).1

private theorem local_zero {p : Parts} (zero : p.2.eval (fun _ => false) = true) (b : Names) :
    (localRows p.2 b).eval (fun _ => false) = true :=
  (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp zero r (mem_local.mp hr).1

private theorem forced_summary {p : Parts} {b locks : Names}
    (zero : p.2.eval (fun _ => false) = true)
    (within : boundary p.1.distinctVars b ⊆ locks) (a : Nat → Bool) :
    (zeroUnits (boundary p.1.distinctVars b)).eval a = true ↔
      ∃ w : Nat → Bool,LocalModel p b locks w ∧ ∀ v ∈ boundary p.1.distinctVars b,w v = a v := by
  rw [zeroUnits_eval]
  constructor
  · intro pins
    exact ⟨fun _ => false,⟨local_zero zero b,fun _ _ => rfl⟩,fun v hv => (pins v hv).symm⟩
  · rintro ⟨w,⟨_,off⟩,agree⟩ v hv
    exact (agree v hv).symm.trans (off v (within hv))

/-- A fallback pins the interface. It needs to pin the interior only without local phases. -/
theorem local_law {p : Parts} (zero : p.2.eval (fun _ => false) = true)
    {b : Names} (here : b ∈ sourceRegions p.2) (plan : Option (List (CNF Nat)))
    (sound : ∀ bs,plan = some bs → SlicesExact (localRows p.2 b) bs) :
    LocalLaw p b (locksOf b (boundary p.1.distinctVars b) plan)
      (completeLocal b (boundary p.1.distinctVars b) plan) := by
  let ports := boundary p.1.distinctVars b
  have portSub : ports ⊆ b := fun _ hv => (boundary_mem.mp hv).1
  change LocalLaw p b (locksOf b ports plan) (completeLocal b ports plan)
  cases cut : plan with
  | none =>
    simp only [locksOf,completeLocal,classifyLocal]
    refine ⟨zeroUnits_binary _,?_,?_,forced_summary zero portSub⟩
    · intro s hs
      rw [List.mem_singleton.mp hs]
      exact zeroUnits_binary _
    · intro a _
      simp only [List.mem_singleton,exists_eq_left,zeroUnits_eval,LocalModel]
      refine ⟨And.right,fun zeros => ⟨?_,zeros⟩⟩
      rw [CNF.eval_congr (τ := fun _ => false) ?_]
      · exact local_zero zero b
      · intro v hv
        obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp hv
        exact zeros v (region_closed here hr (l := (v,bit)) hl)
  | some bs =>
    cases summarized : fromSlices bs ports with
    | none =>
      have ⟨width,cover⟩ := sound bs cut
      simp only [locksOf,completeLocal,classifyLocal,summarized,Option.isSome_none,Bool.false_eq_true,ite_false]
      refine ⟨zeroUnits_binary _,fun s hs => (ClauseMinimum.narrow_exact s).mp (width s hs),?_,
        forced_summary zero (fun _ hv => hv)⟩
      intro a boundaryModel
      exact (and_iff_left ((zeroUnits_eval ports a).mp boundaryModel)).trans (cover a)
    | some r =>
      obtain ⟨binary,phasesBinary,phases,summary⟩ := fromSlices_exact (sound bs cut) summarized
      simp only [locksOf,completeLocal,classifyLocal,summarized,Option.isSome_some,ite_true]
      refine ⟨binary,phasesBinary,?_,?_⟩
      · intro a _
        simpa [LocalModel,Off] using phases a
      · intro a
        simpa [LocalModel,Off,GuardedCoreProjection.Projects,GuardedCoreProjection.Agree] using summary a

theorem atRegion_law {p : Parts} (zero : p.2.eval (fun _ => false) = true)
    {b : Names} (here : b ∈ sourceRegions p.2) :
    LocalLaw p b (locksFor p b) (atRegion p b).2 :=
  local_law zero here _ (fun _ => CoverSearch.plan_exact)

theorem locked_exact_if_summarized {p : Parts} {b : Names} {r : RegionalPlan}
    (old : RegionalProjection.package (localRows p.2 b) (boundary p.1.distinctVars b) = some r) :
    locksFor p b = [] ∧ atRegion p b = (b,r) := by
  obtain ⟨bs,cut,got⟩ := Option.bind_eq_some_iff.mp old
  simp [locksFor,atRegion,completeLocal,classifyLocal,locksOf,cut,got]

theorem prepare_law (p : Parts) (zero : p.2.eval (fun _ => false) = true) :
    PreparedLaw p (locksFor p) (prepare p) := by
  refine ⟨rfl,?_,?_,fun b _ => locked_scope p b⟩
  · intro z hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    exact ⟨hb,atRegion_law zero hb⟩
  · intro b hb
    exact ⟨(atRegion p b).2,List.mem_map_of_mem hb⟩

theorem atRegion_slices_le (p : Parts) (b : Names) : (atRegion p b).2.2.length ≤ 3 := by
  unfold atRegion
  cases cut : CoverSearch.plan 1 (localRows p.2 b) with
  | none => simp [completeLocal,classifyLocal]
  | some bs =>
    cases checked : fromSlices bs (boundary p.1.distinctVars b) with
    | none =>
      simpa only [completeLocal,classifyLocal,checked,pow_one] using CoverSearch.plan_table_bound cut
    | some r =>
      simpa only [completeLocal,classifyLocal,checked,fromSlices_retains checked,pow_one] using CoverSearch.plan_table_bound cut

theorem bank_tables_le (p : Parts) :
    1 + (((buildBank (prepare p)).2).map fun panel => panel.2.length).sum ≤
      1 + 3 * (sourceRegions p.2).length := by
  have each : ∀ b ∈ sourceRegions p.2,(phasePanel (prepare p).1 (atRegion p b)).2.length ≤ 3 := by
    intro b _
    simpa [phasePanel] using atRegion_slices_le p b
  have total := List.sum_le_sum (f := fun b => (phasePanel (prepare p).1 (atRegion p b)).2.length)
    (g := fun _ => 3) each
  rw [List.map_const',List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_comm _ 3] at total
  simpa only [buildBank,prepare,List.map_map,Function.comp_def] using Nat.add_le_add_left total 1

def found (f : CNF Nat) : List Nat :=
  let g := frame f
  if CoverSearch.widthThree g then
    let bank := buildBank (prepare (partition g))
    f.distinctVars.filter (fun v => live bank (rail (v,true)) || live bank (rail (v,false)))
  else []

def FrameModel (f : CNF Nat) (a : Nat → Bool) : Prop :=
  (frame f).eval a = true ∧ Respects (partition (frame f)) (locksFor (partition (frame f))) a

attribute [local irreducible] frame partition prepare

theorem found_iff {f : CNF Nat} {v : Nat} :
    v ∈ found f ↔ CoverSearch.widthThree (frame f) = true ∧ v ∈ f.vars ∧
      ∃ (b : Bool) (a : Nat → Bool),FrameModel f a ∧ a (rail (v,b)) = true := by
  let g := frame f
  let p := partition g
  by_cases width : CoverSearch.widthThree (frame f) = true
  · have shape : ∀ r ∈ g,r.length ≤ 3 := by
      simpa [CoverSearch.widthThree,List.all_eq_true] using width
    have zero := ((partition_eval shape (fun _ => false)).mp (Components.frame_zero f)).2
    have bit (n : Nat) : live (buildBank (prepare p)) n = true ↔
        ∃ a : Nat → Bool,FrameModel f a ∧ a n = true := by
      apply (live_exact_with_locks (prepare_law p zero) (fun r hr => (partition_body g r hr).1)
        (partition_binary g) n).trans
      apply exists_congr
      intro a
      have whole : (p.1 ++ p.2).eval a = true ↔ g.eval a = true := by
        rw [CNF.eval_append,Bool.and_eq_true]
        exact (partition_eval shape a).symm
      rw [whole]
      exact and_assoc.symm
    simp only [found,ite_eq_left width,List.mem_filter,CNF.mem_distinctVars,Bool.or_eq_true]
    change (v ∈ f.vars ∧ (live (buildBank (prepare p)) (rail (v,true)) = true ∨
      live (buildBank (prepare p)) (rail (v,false)) = true)) ↔ _
    rw [bit (rail (v,true)),bit (rail (v,false))]
    constructor
    · rintro ⟨seen,h⟩
      rcases h with ⟨a,yes,on⟩ | ⟨a,yes,on⟩
      · exact ⟨width,seen,true,a,yes,on⟩
      · exact ⟨width,seen,false,a,yes,on⟩
    · rintro ⟨_,seen,b,a,yes,on⟩
      cases b
      · exact ⟨seen,Or.inr ⟨a,yes,on⟩⟩
      · exact ⟨seen,Or.inl ⟨a,yes,on⟩⟩
  · simp [found,width]

theorem found_certificate {f : CNF Nat} {v : Nat} (seen : v ∈ found f) :
    ∃ (d : Finset Nat) (a : Nat → Bool), v ∈ d ∧ d ⊆ (found f).toFinset ∧ Autarky f d a := by
  obtain ⟨width,appears,b,c,model,on⟩ := found_iff.mp seen
  have compiled : (compile f).eval c = true := (frame_model f c).symm.trans model.1
  refine ⟨decoded f c,value c,(decoded_mark compiled appears on).1,?_,decode_autarky compiled⟩
  intro x hx
  obtain ⟨present,marked⟩ := Finset.mem_filter.mp hx
  apply List.mem_toFinset.mpr
  apply found_iff.mpr
  rcases marked with yes | yes
  · exact ⟨width,List.mem_toFinset.mp present,true,c,model,yes⟩
  · exact ⟨width,List.mem_toFinset.mp present,false,c,model,yes⟩

theorem retains_exact_scan {f : CNF Nat} {names : List Nat}
    (old : RegionalProjection.scan f = some names) : names ⊆ found f := by
  have width : CoverSearch.widthThree (frame f) = true := by
    by_contra bad
    simp [RegionalProjection.scan,bad] at old
  have ready : (RegionalProjection.prepare (partition (frame f))).isSome = true := by
    cases h : RegionalProjection.prepare (partition (frame f)) with
    | none => simp [RegionalProjection.scan,width,h] at old
    | some q => rfl
  have every := (prepare_iff (partition (frame f))).mp ready
  intro v seen
  obtain ⟨d,a,hv,inside,safe⟩ := (RegionalProjection.scan_exact old v).mp seen
  obtain ⟨c,compiled,marks⟩ := encode_autarky safe
  refine found_iff.mpr ⟨width,List.mem_toFinset.mp (inside hv),a v,c,?_ ,
    (marks (v,a v)).mpr ⟨hv,rfl⟩⟩
  refine ⟨(frame_model f c).trans compiled,?_⟩
  intro b hb
  cases result : RegionalProjection.package (localRows (partition (frame f)).2 b)
      (boundary (partition (frame f)).1.distinctVars b) with
  | none => have impossible := every b hb; simp [result] at impossible
  | some r => simp only [(locked_exact_if_summarized result).1,Off,List.not_mem_nil,
      false_implies,implies_true]

def combined (f : CNF Nat) : List Nat := Paired.foundWith (CoverSearch.plan 2) f ++ found f

def step (f : CNF Nat) : CNF Nat := UniformAutarky.erase (combined f) (SeedAutarky.step f)

theorem step_sublist_previous (f : CNF Nat) : (step f).Sublist (RegionalProjection.step f) := by
  cases old : RegionalProjection.scan f with
  | none =>
    simp only [step,RegionalProjection.step,old,Option.elim_none,Paired.stepWith]
    exact Paired.erase_sublist_of_subset (fun _ h => List.mem_append_left _ h) _
  | some names =>
    simp only [step,RegionalProjection.step,old,Option.elim_some]
    exact Paired.erase_sublist_of_subset
      (fun _ h => List.mem_append_right _ (retains_exact_scan old h)) _

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  apply Components.erase_seed_sat
  intro v hit
  have addCert {names : List Nat} (subset : names ⊆ combined f)
      (cert : ∃ (d : Finset Nat) (a : Nat → Bool),v ∈ d ∧ d ⊆ names.toFinset ∧ Autarky f d a) :
      ∃ (d : Finset Nat) (a : Nat → Bool),v ∈ d ∧ d ⊆ (combined f).toFinset ∧ Autarky f d a := by
    obtain ⟨d,a,hv,inside,safe⟩ := cert
    exact ⟨d,a,hv,fun _ hx => List.mem_toFinset.mpr (subset (List.mem_toFinset.mp (inside hx))),safe⟩
  rcases List.mem_append.mp hit with earlier | here
  · exact addCert (fun _ h => List.mem_append_left _ h) (Components.local_certificate
      (fun _ => Paired.found_iff_with (fun ready => CoverSearch.plan_exact ready)) earlier)
  · exact addCert (fun _ h => List.mem_append_right _ h) (found_certificate here)

#print axioms local_law
#print axioms atRegion_law
#print axioms locked_exact_if_summarized
#print axioms prepare_law
#print axioms bank_tables_le
#print axioms found_iff
#print axioms found_certificate
#print axioms retains_exact_scan
#print axioms step_sublist_previous
#print axioms step_sat

end CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection.Partial

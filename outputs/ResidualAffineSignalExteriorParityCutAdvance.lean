import ResidualAffineSignalExteriorParityCutSummary

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.ParityCut

open Cslib Cslib.Logic.PL PhaseJoin
open FreeProjection (Formula)
open TwoTerminal (Names outsideRows mem_outside mem_local)
open TwoTerminal.SignedIncidence.Components (discover_mem)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (region_unique componentQuery)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
  (Phases)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (sites incidence prepare replies positives positives_subset positives_iff phase phase_exact Extends)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (localState scaffold rowSupport)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.LeafPeel (retire)
open MixedSummary.Small (Stamped)

set_option maxRecDepth 7100
set_option maxHeartbeats 3300000

abbrev PhaseInput := Nat × State × Names × Phases
abbrev InspectInput := CNF Nat × Nat × State × Names

def summarizeAnswered (k : Nat) (q : PhaseInput) : Option State :=
  let answers := replies k (prepare q.2.1 q.2.2.1) q.2.2.2
  if answers.all (fun r => r.2.isSome) then
    summarizeWithParity (q.1,q.2.2.1,q.2.2.2,positives answers)
  else none

def inspect (k : Nat) (q : InspectInput) : Option State :=
  (ProjectedPins.run (q.1,5) q.2.2.2).bind fun ps => summarizeAnswered k (q.2.1,q.2.2.1,q.2.2.2,ps)

private theorem inspect_data {k : Nat} {base : CNF Nat} {q : State} {ns : Names} {h : Nat} {g : State}
    (hit : inspect k (base,h,q,ns) = some g) :
    ∃ ps,ProjectedPins.run (base,5) ns = some ps ∧
      (replies k (prepare q ns) ps).all (fun r => r.2.isSome) = true ∧
      summarizeWithParity (h,ns,ps,positives (replies k (prepare q ns) ps)) = some g := by
  obtain ⟨ps,listed,result⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only [summarizeAnswered] at result
  split at result
  · exact ⟨ps,listed,by assumption,result⟩
  · contradiction

theorem inspect_shape {k : Nat} {base : CNF Nat} {q : State} {ns : Names} {h : Nat} {g : State}
    (thin : ProjectedPins.Binary base) (hit : inspect k (base,h,q,ns) = some g) :
    Scoped g (h::ns) ∧ g.1.length + g.2.length ≤ 5 := by
  obtain ⟨_,listed,_,done⟩ := inspect_data hit
  obtain ⟨scope,count⟩ := summarizeWithParity_shape done
  exact ⟨scope,count.trans (max_le (ProjectedPins.run_some thin listed).2 (by decide))⟩

theorem inspect_affine_width {k : Nat} {base : CNF Nat} {q : State} {ns : Names} {h : Nat} {g : State}
    (hit : inspect k (base,h,q,ns) = some g) : ∀ e ∈ g.1,e.vars.length ≤ max ns.length 3 := by
  obtain ⟨_,_,_,done⟩ := inspect_data hit
  exact summarizeWithParity_affine_width done

theorem inspect_exact {k : Nat} {base : CNF Nat} {q : State} {ns : Names} {h : Nat} {g : State}
    (thin : ProjectedPins.Binary base) (binary : ProjectedPins.Binary q.2) (fresh : h ∉ ns)
    (hit : inspect k (base,h,q,ns) = some g) (a : Nat → Bool) (valid : base.eval a = true) :
    (∃ b,Model g (setSignal h b a)) ↔ Extends q ns a := by
  obtain ⟨ps,listed,answered,done⟩ := inspect_data hit
  let p := ns.map fun v => (v,a v)
  have present : p ∈ ps := (ProjectedPins.run_some thin listed).1.symm ▸
    (ProjectedPins.projection_exact thin ns p).mpr ⟨a,valid,rfl⟩
  let saved := prepare q ns
  have test : (p,phase k saved p) ∈ replies k saved ps := List.mem_map_of_mem present
  obtain ⟨b,reply⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp answered _ test)
  change phase k saved p = some b at reply
  have inScope : ∀ l ∈ p,l.1 ∈ ns := by simp [p]
  have localAnswer := phase_exact binary inScope reply
  rw [summarizeWithParity_exact fresh done a present,positives_iff present,reply,Option.some.injEq,localAnswer]
  simp [Extends,p]

private theorem positives_sublist (k : Nat) (saved : Option State) (ps : Phases) :
    (positives (replies k saved ps)).Sublist ps := by
  simpa only [positives,replies,List.map_map,Function.comp_def,List.map_id'] using
    (List.filter_sublist (l := replies k saved ps) (p := fun r => r.2 == some true)).map Prod.fst

theorem inspect_isSome_iff {k : Nat} {base : CNF Nat} {q : State} {ns : Names} {h : Nat}
    (thin : ProjectedPins.Binary base) :
    (inspect k (base,h,q,ns)).isSome = true ↔ (ProjectedPins.projection base ns).length ≤ 5 ∧
      ∀ p ∈ ProjectedPins.projection base ns,(phase k (prepare q ns) p).isSome = true := by
  constructor
  · intro yes
    obtain ⟨g,found⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨ps,listed,all,_⟩ := inspect_data found
    obtain ⟨rfl,cap⟩ := ProjectedPins.run_some thin listed
    exact ⟨cap,fun p hp => List.all_eq_true.mp all (p,_) (List.mem_map_of_mem hp)⟩
  · rintro ⟨cap,all⟩
    let ps := ProjectedPins.projection base ns
    have listed : ProjectedPins.run (base,5) ns = some ps := ProjectedPins.run_complete thin cap
    have stamped : ∀ p ∈ ps,Stamped ns p := by
      intro p used
      obtain ⟨a,_,rfl⟩ := (ProjectedPins.projection_exact thin ns p).mp used
      exact Small.stamped_map ns a
    have sub := positives_sublist k (prepare q ns) ps
    have answered : (replies k (prepare q ns) ps).all (fun r => r.2.isSome) = true := by
      simpa only [replies,List.all_eq_true,List.forall_mem_map] using all
    have done := summarizeWithParity_complete (h := h) stamped sub.subset
      (sub.nodup (ProjectedPins.projection_nodup base ns)) cap
    unfold inspect
    rw [listed,Option.bind_some,summarizeAnswered,ite_eq_left answered]
    exact done

theorem replace_project {s : State} {b : Names} {g : State} {h : Nat} (site : b ∈ sites s.1) (inSite : h ∈ b)
    (summary : ∀ a : Nat → Bool,(outsideRows s.2 b).eval a = true →
      ((∃ v, Model g (setSignal h v a)) ↔ Extends (localState s b) (ports s b) a)) (a : Nat → Bool) :
    (∃ v,Model (replaceMixed s (b,g)) (setSignal h v a)) ↔ ∃ w,(∀ x ∉ b,w x = a x) ∧ Model s w := by
  have off (v : Bool) (x : Nat) (hx : x ∉ b) : setSignal h v a x = a x :=
    ite_eq_right (fun eq : x = h => hx (eq ▸ inSite))
  have aff (v : Bool) : (retire s b).1.Holds (setSignal h v a) ↔ (retire s b).1.Holds a := by
    apply forall_congr'
    intro e
    apply forall_congr'
    intro he
    have away {x : Nat} (hx : x ∈ e.vars) : x ∉ b := by
      intro touch
      have yes := List.any_eq_true.mpr ⟨x,hx,List.contains_iff_mem.mpr touch⟩
      simpa [yes] using (List.mem_filter.mp he).2
    unfold AffineEquation.Holds
    rw [List.map_congr_left (fun x hx => off v x (away hx))]
  have ext (v : Bool) : (outsideRows s.2 b).eval (setSignal h v a) = (outsideRows s.2 b).eval a :=
    CNF.eval_congr fun x used => by
      obtain ⟨r,hr,sign,near⟩ := CNF.mem_vars.mp used
      exact off v x ((mem_outside.mp hr).2 (x,sign) near)
  rw [← local_extension_project site a]
  constructor
  · rintro ⟨v,yes⟩
    obtain ⟨kept,outside,good⟩ := (replaceMixed_parts s b g _).mp yes
    have valid := (ext v) ▸ outside
    exact ⟨(aff v).mp kept,valid,(summary a valid).mp ⟨v,good⟩⟩
  · rintro ⟨kept,valid,inside⟩
    obtain ⟨v,good⟩ := (summary a valid).mpr inside
    exact ⟨v,(replaceMixed_parts s b g _).mpr ⟨(aff v).mpr kept,(ext v).symm ▸ valid,good⟩⟩

theorem replacement_sat {s : State} {b : Names} {g : State} {h : Nat} (site : b ∈ sites s.1) (inSite : h ∈ b)
    (summary : ∀ a : Nat → Bool,(outsideRows s.2 b).eval a = true →
      ((∃ v, Model g (setSignal h v a)) ↔ Extends (localState s b) (ports s b) a)) :
    Satisfiable (replaceMixed s (b,g)) ↔ Satisfiable s := by
  have projected := replace_project site inSite summary
  constructor
  · rintro ⟨a,model⟩
    have own : setSignal h (a h) a = a := by
      funext x
      unfold setSignal
      split
      · rename_i eq
        exact congrArg a eq.symm
      · rfl
    obtain ⟨w,_,good⟩ := (projected a).mp ⟨a h,own.symm ▸ model⟩
    exact ⟨w,good⟩
  · rintro ⟨a,model⟩
    obtain ⟨v,good⟩ := (projected a).mpr ⟨a,fun _ _ => rfl,model⟩
    exact ⟨setSignal h v a,good⟩

def offer (k : Nat) (s : State) (b : Names) : Option MixedPacket :=
  if 2 ≤ b.length then
    (inspect k (outsideRows s.2 b,b.headD 0,localState s b,ports s b)).map (b,·)
  else none

def select (k : Nat) (s : State) : Option MixedPacket :=
  if fits s.2 then (sites s.1).findSome? (offer k s) else none

def advance (k : Nat) (s : State) : Option State := (select k s).map (replaceMixed s)

theorem select_data {k : Nat} {s : State} {p : MixedPacket} (found : select k s = some p) :
    ProjectedPins.Binary s.2 ∧ ∃ b ∈ sites s.1,∃ g,p = (b,g) ∧ 2 ≤ b.length ∧
      inspect k (outsideRows s.2 b,b.headD 0,localState s b,ports s b) = some g := by
  unfold select at found
  split at found
  · rename_i fit
    have thin : ProjectedPins.Binary s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp fit r hr)
    obtain ⟨b,site,hit⟩ := List.exists_of_findSome?_eq_some found
    unfold offer at hit
    split at hit
    · rename_i size
      obtain ⟨g,done,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨thin,b,site,g,rfl,size,done⟩
    · contradiction
  · contradiction

theorem head_mem {b : Names} (size : 2 ≤ b.length) : b.headD 0 ∈ b := by
  cases b with
  | nil => contradiction
  | cons x rest => exact List.mem_cons_self

theorem advance_exact {k : Nat} {s t : State} (found : advance k s = some t) :
    Satisfiable t ↔ Satisfiable s := by
  obtain ⟨p,selected,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨thin,b,site,g,rfl,size,hit⟩ := select_data selected
  have inside := head_mem size
  exact replacement_sat site inside fun a valid => inspect_exact
    (fun r hr => thin r (mem_outside.mp hr).1) (fun r hr => thin r (mem_local.mp hr).1)
    (fun used => (ports_exact.mp used).2 inside) hit a valid

theorem scaffold_mem {s : State} {x : Nat} : x ∈ (scaffold s).vars ↔
    x ∈ s.2.vars ∨ ∃ e ∈ s.1,x ∈ e.vars := by
  simp only [scaffold,CNF.mem_vars,List.mem_append,List.mem_map]
  constructor
  · rintro ⟨r,used,sign,seen⟩
    rcases used with base | ⟨e,he,rfl⟩
    · exact .inl ⟨r,base,sign,seen⟩
    · obtain ⟨v,hv,same⟩ := List.mem_map.mp seen
      have eq : v = x := congrArg Prod.fst same
      exact .inr ⟨e,he,eq ▸ hv⟩
  · rintro (⟨r,used,sign,seen⟩ | ⟨e,he,seen⟩)
    · exact ⟨r,.inl used,sign,seen⟩
    · exact ⟨rowSupport e,.inr ⟨e,he,rfl⟩,true,List.mem_map_of_mem seen⟩

private theorem site_live {s : State} {b : Names} (site : b ∈ sites s.1) {x : Nat} (seen : x ∈ b) :
    x ∈ (scaffold s).vars := by
  have listed := discover_mem.mp site
  have active := (PhaseJoin.Cofactor.Blocks.block_scope listed seen)
  have incidenceLive : x ∈ (incidence s.1).vars := CNF.mem_distinctVars.mp
    (PhaseJoin.Cofactor.Blocks.mem_active.mp active).1
  obtain ⟨r,hr,sign,hs⟩ := CNF.mem_vars.mp incidenceLive
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hs
  have same : v = x := congrArg Prod.fst eq
  exact scaffold_mem.mpr (.inr ⟨e,he,same ▸ hv⟩)

private theorem replacement_support {s : State} {b : Names} {g : State}
    (site : b ∈ sites s.1) (size : 2 ≤ b.length) (scope : Scoped g (b.headD 0 :: ports s b)) :
    ∀ x ∈ (scaffold (replaceMixed s (b,g))).vars,
      x ∈ (scaffold s).vars ∧ (x ∈ b → x = b.headD 0) := by
  have retained {x : Nat} (used : x ∈ b.headD 0 :: ports s b) :
      x ∈ (scaffold s).vars ∧ (x ∈ b → x = b.headD 0) := by
    rcases List.mem_cons.mp used with rfl | port
    · exact ⟨site_live site (head_mem size),fun _ => rfl⟩
    · obtain ⟨localVar,off⟩ := ports_exact.mp port
      obtain ⟨r,hr,sign,present⟩ := CNF.mem_vars.mp localVar
      exact ⟨scaffold_mem.mpr (.inl (CNF.mem_vars.mpr ⟨r,(mem_local.mp hr).1,sign,present⟩)),
        fun hx => (off hx).elim⟩
  intro x used
  rcases scaffold_mem.mp used with cl | ⟨e,he,near⟩
  · obtain ⟨r,hr,sign,present⟩ := CNF.mem_vars.mp cl
    rcases List.mem_append.mp hr with old | new
    · exact ⟨scaffold_mem.mpr (.inl (CNF.mem_vars.mpr ⟨r,(mem_outside.mp old).1,sign,present⟩)),
        fun hx => (((mem_outside.mp old).2 (x,sign) present) hx).elim⟩
    · exact retained ((scope.2 r new).2 (x,sign) present)
  · rcases List.mem_append.mp he with old | new
    · have rest := List.mem_filter.mp old
      exact ⟨scaffold_mem.mpr (.inr ⟨e,rest.1,near⟩),fun hx => by
        have touch := List.any_eq_true.mpr ⟨x,near,List.contains_iff_mem.mpr hx⟩
        simp [touch] at rest⟩
    · exact retained (scope.1 e new near)

theorem replacement_decreases {s : State} {b : Names} {g : State}
    (site : b ∈ sites s.1) (size : 2 ≤ b.length) (scope : Scoped g (b.headD 0 :: ports s b)) :
    (scaffold (replaceMixed s (b,g))).distinctVars.length < (scaffold s).distinctVars.length := by
  have different : ∃ x ∈ b,x ≠ b.headD 0 := by
    have unique := region_unique site
    rcases b with _ | ⟨h,_ | ⟨x,tail⟩⟩
    · contradiction
    · contradiction
    · exact ⟨x,by simp,fun eq => (List.nodup_cons.mp unique).1 (eq ▸ List.mem_cons_self)⟩
  obtain ⟨drop,used,apart⟩ := different
  let old := (scaffold s).distinctVars
  let next := (scaffold (replaceMixed s (b,g))).distinctVars
  have subset : next ⊆ old.filter (· != drop) := by
    intro x seen
    obtain ⟨present,remain⟩ := replacement_support site size scope x (CNF.mem_distinctVars.mp seen)
    exact List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr present,by
      have different : x ≠ drop := fun eq => apart (eq ▸ remain (eq ▸ used))
      simpa using different⟩
  have strict : (old.filter (· != drop)).length < old.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨drop,CNF.mem_distinctVars.mpr (site_live site used),by simp⟩
  exact ((CNF.nodup_distinctVars _).length_le_of_subset subset).trans_lt strict

theorem advance_decreases {k : Nat} {s t : State} (found : advance k s = some t) :
    (scaffold t).distinctVars.length < (scaffold s).distinctVars.length := by
  obtain ⟨p,selected,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨thin,b,site,g,rfl,size,hit⟩ := select_data selected
  exact replacement_decreases site size (inspect_shape (fun r hr => thin r (mem_outside.mp hr).1) hit).1

theorem advance_scope {k : Nat} {s t : State} (found : advance k s = some t) :
    (scaffold t).vars ⊆ (scaffold s).vars := by
  obtain ⟨p,selected,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨thin,b,site,g,rfl,size,hit⟩ := select_data selected
  have scope := (inspect_shape (fun r hr => thin r (mem_outside.mp hr).1) hit).1
  exact fun x hx => (replacement_support site size scope x hx).1

theorem advance_width {k : Nat} {s t : State} (found : advance k s = some t) : ProjectedPins.Binary t.2 := by
  obtain ⟨p,selected,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨thin,b,_,g,rfl,_,hit⟩ := select_data selected
  have scope := (inspect_shape (fun r hr => thin r (mem_outside.mp hr).1) hit).1
  intro r used
  exact (List.mem_append.mp used).elim (fun old => thin r (mem_outside.mp old).1) (fun new => (scope.2 r new).1)

def solveClosed (k rank : Nat) (s : State) : Option Bool :=
  (MixedSummary.solveClosed k rank s).orElse fun _ => (advance k s).bind (finishMixed k rank)

def solve (k rank : Nat) (s : State) : Option Bool :=
  if fits s.2 then solveClosed k rank (Relative.close k s) else none

def solveSignals (k rank : Nat) (f : Formula) : Option Bool := solve k rank (compile f)

theorem solveClosed_exact {k rank : Nat} {s : State} {b : Bool} (thin : ProjectedPins.Binary s.2)
    (hit : solveClosed k rank s = some b) : b = true ↔ Satisfiable s := by
  cases old : MixedSummary.solveClosed k rank s with
  | some previous =>
    have eq : previous = b := Option.some.inj (by simpa only [solveClosed,old,Option.orElse_some] using hit)
    subst previous
    exact MixedSummary.solveClosed_exact thin old
  | none =>
    have next : (advance k s).bind (finishMixed k rank) = some b := by
      simpa only [solveClosed,old,Option.orElse_none] using hit
    obtain ⟨t,found,verdict⟩ := Option.bind_eq_some_iff.mp next
    exact (finishMixed_exact verdict).trans (advance_exact found)

theorem solve_exact {k rank : Nat} {s : State} {b : Bool} (hit : solve k rank s = some b) :
    b = true ↔ Satisfiable s := by
  unfold solve at hit
  split at hit
  · rename_i good
    have thin : ProjectedPins.Binary s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp good r hr)
    have closed := Relative.iter_valid k s.1.length thin
    exact (solveClosed_exact closed.1 hit).trans closed.2
  · contradiction

theorem solveSignals_exact {k rank : Nat} {f : Formula} {b : Bool} (hit : solveSignals k rank f = some b) :
    b = true ↔ ∃ a,f.eval (value a) = true :=
  (solve_exact hit).trans (compile_exact f)

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.ParityCut

import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNetwork
import ResidualPhaseRelativeBorderForcedBatchNative
import ResidualSemanticSupportFloodClosureNative

/-! A boundary phase can force an exterior value even when no individual binary clause does. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus

open Cslib.Logic.PL
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.SemanticSupport
open PhaseJoin.AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 1400000

def condition (base : CNF Nat) (pins : Pins) : CNF Nat := base ++ ProjectedPins.units pins

theorem condition_exact (base : CNF Nat) (pins : Pins) (a : Nat → Bool) :
    (condition base pins).eval a = true ↔ base.eval a = true ∧ ∀ l ∈ pins, a l.1 = l.2 := by
  simp only [condition,CNF.eval_append,Bool.and_eq_true,ProjectedPins.units_exact]

theorem condition_binary {base : CNF Nat} (thin : ProjectedPins.Binary base) (pins : Pins) :
    ProjectedPins.Binary (condition base pins) := by
  intro r hr
  rcases List.mem_append.mp hr with old | added
  · exact thin r old
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp added
    simp

def common (choices : Phases) : Pins :=
  (choices.headD []).filter fun l => choices.all fun pins => pins.contains l

theorem mem_common_of_mem {choices : Phases} {p : Pins} (h : p ∈ choices)
    {x : Literal Nat} (used : x ∈ common choices) : x ∈ p :=
  List.contains_iff_mem.mp (List.all_eq_true.mp (List.mem_filter.mp used).2 p h)

def reportForced (base : CNF Nat) (r : Report) : Pins :=
  common (r.2.2.map fun p => ForcedBatch.forced (condition base p))

def learn (batch : Batch) : Pins :=
  ForcedBatch.forced batch.1 ++ batch.2.flatMap (reportForced batch.1)

theorem learns_only_fixed {batch : Batch} {a : Nat → Bool} (h : Model batch a)
    {l : Literal Nat} (hl : l ∈ learn batch) : a l.1 = l.2 := by
  have forced {f : CNF Nat} (used : l ∈ ForcedBatch.forced f) (model : f.eval a = true) :
      a l.1 = l.2 := ForcedBatch.rejects_sound (ForcedBatch.mem_forced.mp used).2 model
  rcases List.mem_append.mp hl with exterior | inside
  · exact forced exterior h.1
  · obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp inside
    refine forced (mem_common_of_mem (List.mem_map_of_mem (h.2 r hr)) used) ?_
    apply (condition_exact ..).mpr
    refine ⟨h.1,?_⟩
    intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    rfl

def keep (fixed : Names) (p : Pins) : Pins := p.filter fun l => !fixed.contains l.1

def trimmed (conditioned : CNF Nat) (fixed : Names) (r : Report) : Report :=
  let feasible := r.2.1.filter (ProjectedPins.viable conditioned)
  let accepting := feasible.filter (r.2.2.contains)
  (r.1.filter (fun v => !fixed.contains v),feasible.map (keep fixed),accepting.map (keep fixed))

def restrict (batch : Batch) (pins : Pins) : Batch :=
  (batch.1.restrictList pins,batch.2.map (trimmed (condition batch.1 pins) (pins.map Prod.fst)))

private theorem keep_stamp (ns fixed : Names) (a : Nat → Bool) :
    keep fixed (stamp ns a) = stamp (ns.filter fun v => !fixed.contains v) a := by
  simp [keep,stamp,List.filter_map,Function.comp_def]

private theorem stamp_at {ns : Names} {a b : Nat → Bool} (same : stamp ns a = stamp ns b)
    {v : Nat} (inScope : v ∈ ns) : a v = b v := by
  have used : (v,a v) ∈ stamp ns a := List.mem_map_of_mem inScope
  rw [same] at used
  obtain ⟨w,_,hit⟩ := List.mem_map.mp used
  have eq : w = v := congrArg Prod.fst hit
  subst w
  exact (congrArg Prod.snd hit).symm

theorem binary_restrict {base : CNF Nat} (pins : Pins) (thin : ProjectedPins.Binary base) :
    ProjectedPins.Binary (base.restrictList pins) := by
  induction pins generalizing base with
  | nil => exact thin
  | cons l ls ih =>
    apply ih
    intro r hr
    obtain ⟨c,hc,_,rfl⟩ := CNF.mem_restrict.mp hr
    exact (List.length_filter_le ..).trans (thin c hc)

private theorem collision_free {pins : Pins} {a : Nat → Bool}
    (fixed : ∀ l ∈ pins, a l.1 = l.2) : FloodClosure.collision pins = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨l,hl,opposite⟩ := List.any_eq_true.mp bad
  have clash := (fixed (l.1,!l.2) (List.contains_iff_mem.mp opposite)).symm.trans (fixed l hl)
  change (!l.2) = l.2 at clash
  cases l.2 <;> simp_all

private theorem assign_off (pins : Pins) (a : Nat → Bool) {v : Nat}
    (off : v ∉ pins.map Prod.fst) : CNF.applyAssignList pins a v = a v := by
  induction pins with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at off
    rw [CNF.applyAssignList_cons,Function.update_of_ne off.1,ih off.2]

private theorem assign_on (pins : Pins) (a : Nat → Bool)
    (safe : FloodClosure.collision pins = false) {l : Literal Nat} (hl : l ∈ pins) :
    CNF.applyAssignList pins a l.1 = l.2 := by
  induction pins with
  | nil => simp at hl
  | cons x xs ih =>
    rw [CNF.applyAssignList_cons]
    rcases List.mem_cons.mp hl with rfl | used
    · exact Function.update_self _ _ _
    · by_cases eq : l.1 = x.1
      · rw [eq,Function.update_self]
        by_contra bits
        have val : l.2 = !x.2 := by
          cases h₁ : l.2 <;> cases h₂ : x.2 <;> simp_all
        have flip : (x.1,!x.2) = l := Prod.ext eq.symm val.symm
        have opposite : (x.1,!x.2) ∈ x :: xs := flip ▸ List.mem_cons_of_mem x used
        have bad : FloodClosure.collision (x :: xs) = true :=
          List.any_eq_true.mpr ⟨x,List.mem_cons_self,List.contains_iff_mem.mpr opposite⟩
        simp [safe] at bad
      · rw [Function.update_of_ne eq]
        apply ih _ used
        apply Bool.eq_false_iff.mpr
        intro bad
        obtain ⟨p,hp,pos⟩ := List.any_eq_true.mp bad
        have pos' := List.mem_cons_of_mem x (List.contains_iff_mem.mp pos)
        have big : FloodClosure.collision (x :: xs) = true := List.any_eq_true.mpr
          ⟨p,List.mem_cons_of_mem x hp,List.contains_iff_mem.mpr pos'⟩
        simp [safe] at big

private theorem outside_stamp (pins : Pins) (ns : Names) (a : Nat → Bool) :
    stamp (ns.filter (fun v => !(pins.map Prod.fst).contains v)) (CNF.applyAssignList pins a) =
    stamp (ns.filter (fun v => !(pins.map Prod.fst).contains v)) a := by
  apply List.map_congr_left
  intro v hv
  have off : v ∉ pins.map Prod.fst := by
    simpa using (List.mem_filter.mp hv).2
  exact congrArg (v,·) (assign_off pins a off)

private theorem surviving_stamp {base : CNF Nat} {r : Report} {p pins : Pins}
    (thin : ProjectedPins.Binary base)
    (table : ∀ q, q ∈ r.2.1 ↔ q ∈ ProjectedPins.projection base r.1)
    (used : p ∈ r.2.1) (viable : ProjectedPins.viable (condition base pins) p = true) :
    ∃ a, (condition base pins).eval a = true ∧ p = stamp r.1 a := by
  obtain ⟨b,_,shape⟩ := (ProjectedPins.projection_exact thin r.1 p).mp ((table p).mp used)
  obtain ⟨a,ha,agrees⟩ := (ProjectedPins.viable_exact (condition_binary thin pins) p).mp viable
  refine ⟨a,ha,shape.trans ?_⟩
  apply List.map_congr_left
  intro v hv
  have here : (v,b v) ∈ p := shape.symm ▸ List.mem_map_of_mem hv
  exact congrArg (v,·) (agrees (v,b v) here).symm

private theorem exists_lift {base : CNF Nat} {pins : Pins}
    (safe : FloodClosure.collision pins = false) {a : Nat → Bool}
    (ha : (base.restrictList pins).eval a = true) :
    (condition base pins).eval (CNF.applyAssignList pins a) = true :=
  (condition_exact ..).mpr ⟨(CNF.eval_restrictList ..).symm.trans ha,fun _ h => assign_on pins a safe h⟩

private theorem exact_prune {base : CNF Nat} {r : Report} {pins : Pins}
    (thin : ProjectedPins.Binary base) (safe : FloodClosure.collision pins = false)
    (table : ∀ q, q ∈ r.2.1 ↔ q ∈ ProjectedPins.projection base r.1) :
    let t := trimmed (condition base pins) (pins.map Prod.fst) r
    (∀ q, q ∈ t.2.1 ↔ q ∈ ProjectedPins.projection (base.restrictList pins) t.1) ∧ t.2.2 ⊆ t.2.1 := by
  dsimp only
  constructor
  · intro q
    rw [ProjectedPins.projection_exact (binary_restrict pins thin)]
    change q ∈ List.map (keep (pins.map Prod.fst))
      (r.2.1.filter (ProjectedPins.viable (condition base pins))) ↔ _
    constructor
    · intro listed
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp listed
      obtain ⟨old,still⟩ := List.mem_filter.mp hp
      obtain ⟨a,ha,rfl⟩ := surviving_stamp thin table old still
      obtain ⟨baseOK,fixed⟩ := (condition_exact ..).mp ha
      have next : (base.restrictList pins).eval a = true := by
        rw [CNF.eval_restrictList, SourceBackdoor.assignment_fixes pins a fixed]
        exact baseOK
      exact ⟨a,next,keep_stamp ..⟩
    · rintro ⟨a,ha,rfl⟩
      let b := CNF.applyAssignList pins a
      have hb : (condition base pins).eval b = true := exists_lift safe ha
      have present := (table (stamp r.1 b)).mpr
        ((ProjectedPins.projection_exact thin r.1 _).mpr ⟨b,((condition_exact ..).mp hb).1,rfl⟩)
      have still := (ProjectedPins.viable_exact (condition_binary thin pins) (stamp r.1 b)).mpr
        ⟨b,hb,by intro l hl; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl; rfl⟩
      exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨present,still⟩,
        (keep_stamp ..).trans (outside_stamp pins r.1 a)⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact List.mem_map_of_mem (List.mem_filter.mp hq).1

theorem restrict_ready {batch : Batch} {pins : Pins} (ready : Ready batch)
    (safe : FloodClosure.collision pins = false) : Ready (restrict batch pins) := by
  refine ⟨binary_restrict pins ready.1,?_⟩
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  exact exact_prune ready.1 safe (ready.2 r hr).1

private theorem trimmed_model {base : CNF Nat} {r : Report} {pins : Pins} {a : Nat → Bool}
    (thin : ProjectedPins.Binary base) (safe : FloodClosure.collision pins = false)
    (table : ∀ q, q ∈ r.2.1 ↔ q ∈ ProjectedPins.projection base r.1)
    (accepting : r.2.2 ⊆ r.2.1) (ha : (base.restrictList pins).eval a = true) :
    let t := trimmed (condition base pins) (pins.map Prod.fst) r
    stamp t.1 a ∈ t.2.2 ↔ stamp r.1 (CNF.applyAssignList pins a) ∈ r.2.2 := by
  dsimp only
  let b := CNF.applyAssignList pins a
  have hb : (condition base pins).eval b = true := exists_lift safe ha
  constructor
  · intro listed
    obtain ⟨p,hp,projected⟩ := List.mem_map.mp listed
    obtain ⟨feasible,accepted⟩ := List.mem_filter.mp hp
    obtain ⟨old,still⟩ := List.mem_filter.mp feasible
    obtain ⟨c,hc,shape⟩ := surviving_stamp thin table old still
    have seen := (keep_stamp r.1 (pins.map Prod.fst) c).symm.trans
      ((congrArg (keep (pins.map Prod.fst)) shape).symm.trans projected)
    have hcPins := ((condition_exact ..).mp hc).2
    have hbPins := ((condition_exact ..).mp hb).2
    have same : stamp r.1 c = stamp r.1 b := by
      apply List.map_congr_left
      intro v hv
      apply congrArg (v,·)
      by_cases fixed : v ∈ pins.map Prod.fst
      · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp fixed
        exact (hcPins l hl).trans (hbPins l hl).symm
      · have used : v ∈ r.1.filter (fun v => !(pins.map Prod.fst).contains v) :=
          List.mem_filter.mpr ⟨hv,by simpa using fixed⟩
        exact (stamp_at seen used).trans (assign_off pins a fixed).symm
    rw [← same,← shape]
    exact List.contains_iff_mem.mp accepted
  · intro accepted
    have still := (ProjectedPins.viable_exact (condition_binary thin pins) (stamp r.1 b)).mpr
      ⟨b,hb,by intro l hl; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl; rfl⟩
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨accepting accepted,still⟩,List.contains_iff_mem.mpr accepted⟩,
      (keep_stamp ..).trans (outside_stamp pins r.1 a)⟩

theorem restrict_model {batch : Batch} {pins : Pins} (ready : Ready batch)
    (safe : FloodClosure.collision pins = false) (a : Nat → Bool) :
    Model (restrict batch pins) a ↔ Model batch (CNF.applyAssignList pins a) := by
  have base := CNF.eval_restrictList batch.1 pins a
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨base.symm.trans ha,?_⟩
    intro r hr
    exact (trimmed_model ready.1 safe (ready.2 r hr).1 (ready.2 r hr).2 ha).mp
      (h _ (List.mem_map_of_mem hr))
  · rintro ⟨ha,h⟩
    refine ⟨base.trans ha,?_⟩
    intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact (trimmed_model ready.1 safe (ready.2 r hr).1 (ready.2 r hr).2 (base.trans ha)).mpr (h r hr)

def compact (batch : Batch) : Batch :=
  let pins := learn batch
  if FloodClosure.collision pins then ([[]],[])
  else if pins.isEmpty then batch else restrict batch pins

theorem compact_spec {batch : Batch} (ready : Ready batch) :
    Ready (compact batch) ∧ ((∃ a, Model (compact batch) a) ↔ ∃ a, Model batch a) := by
  by_cases bad : FloodClosure.collision (learn batch) = true
  · have no : ¬ ∃ a, Model batch a := by
      rintro ⟨a,ha⟩
      simp [collision_free (fun _ hl => learns_only_fixed ha hl)] at bad
    have dead : Ready (([[]] : CNF Nat),[]) := by simp [Ready,ProjectedPins.Binary]
    have rejects : ¬ ∃ a, Model (([[]] : CNF Nat),[]) a := by simp [Model,CNF.eval_cons]
    exact (show compact batch = ([[]],[]) by simp [compact,bad]) ▸
      ⟨dead,iff_of_false rejects no⟩
  by_cases empty : (learn batch).isEmpty = true
  · simpa [compact,bad,empty] using ready
  have safe := Bool.eq_false_iff.mpr bad
  simp only [compact,bad,empty]
  refine ⟨restrict_ready ready safe,?_⟩
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_,(restrict_model ready safe a).mp ha⟩
  · rintro ⟨a,ha⟩
    have same := SourceBackdoor.assignment_fixes (learn batch) a (fun _ hl => learns_only_fixed ha hl)
    exact ⟨a,(restrict_model ready safe a).mpr (same.symm ▸ ha)⟩

def decide (held width : Nat) (batch : Batch) : Option Bool :=
  (Tables.decide held width batch).orElse fun _ => Tables.decide held width (compact batch)

theorem decide_exact {held width : Nat} {batch : Batch} {b : Bool} (ready : Ready batch)
    (answer : decide held width batch = some b) : b = true ↔ ∃ a, Model batch a := by
  cases prior : Tables.decide held width batch with
  | none =>
    obtain ⟨next,law⟩ := compact_spec ready
    exact (Tables.decide_exact next (by simpa [decide,prior] using answer)).trans law
  | some a =>
    have same : a = b := by simpa [decide,prior] using answer
    exact same ▸ Tables.decide_exact ready prior

theorem decide_retains {held width : Nat} {batch : Batch} {b : Bool}
    (h : Tables.decide held width batch = some b) : decide held width batch = some b := by
  simp [decide,h]

def attempt (rankCap phaseCap held width : Nat) (s : Mixed) : Option Bool :=
  (collect rankCap phaseCap s).bind (decide held width)

theorem attempt_exact {rankCap phaseCap held width : Nat} {s : Mixed} {b : Bool}
    (found : attempt rankCap phaseCap held width s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨batch,collected,answer⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ready,law⟩ := collect_spec collected
  exact (decide_exact ready answer).trans law

theorem attempt_retains {rankCap phaseCap held width : Nat} {s : Mixed} {b : Bool}
    (h : Tables.attempt rankCap phaseCap held width s = some b) :
    attempt rankCap phaseCap held width s = some b := by
  obtain ⟨batch,collected,answer⟩ := Option.bind_eq_some_iff.mp h
  simp [attempt,collected,decide_retains answer]

def solveMixed (rankCap phaseCap held width : Nat) (s : Mixed) : Option Bool :=
  (AffineRelativeBasis.solveRank rankCap s).orElse fun _ => attempt rankCap phaseCap held width s

theorem solve_mixed_exact {k cap held width : Nat} {s : Mixed} {b : Bool}
    (found : solveMixed k cap held width s = some b) : b = true ↔ Satisfiable s := by
  cases prior : AffineRelativeBasis.solveRank k s with
  | none => exact attempt_exact (by simpa [solveMixed,prior] using found)
  | some a =>
    have eq : a = b := by simpa [solveMixed,prior] using found
    exact eq ▸ AffineRelativeBasis.solveRank_exact prior

def solveCNF (rankCap phaseCap held width : Nat) (f : CNF Nat) : Option Bool :=
  (Affine.compile f).bind (solveMixed rankCap phaseCap held width)

theorem solve_cnf_exact {k cap held width : Nat} {f : CNF Nat} {b : Bool}
    (found : solveCNF k cap held width f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨s,compiled,answer⟩ := Option.bind_eq_some_iff.mp found
  exact (solve_mixed_exact answer).trans (Affine.compile_exact compiled)

def fromSAT (rankCap phaseCap held width cap oldCap : Nat) (f : CNF Nat) : Option Bool :=
  (Horn.fromSAT cap oldCap f).orElse fun _ => solveCNF rankCap phaseCap held width f

theorem from_sat_exact {k phases held width cap oldCap : Nat} {f : CNF Nat} {b : Bool}
    (found : fromSAT k phases held width cap oldCap f = some b) : b = true ↔ f.Satisfiable := by
  cases prior : Horn.fromSAT cap oldCap f with
  | none => exact solve_cnf_exact (by simpa [fromSAT,prior] using found)
  | some a =>
    have eq : a = b := by simpa [fromSAT,prior] using found
    exact eq ▸ Horn.from_sat_exact prior

theorem preserves_answer {k phases held width cap oldCap : Nat} {f : CNF Nat} {b : Bool}
    (old : Tables.fromSAT k phases held width cap oldCap f = some b) :
    fromSAT k phases held width cap oldCap f = some b := by
  cases prior : Horn.fromSAT cap oldCap f with
  | some a => simpa [Tables.fromSAT,fromSAT,prior] using old
  | none =>
    have viaRank : Tables.solveCNF k phases held width f = some b := by
      simpa [Tables.fromSAT,prior] using old
    obtain ⟨s,compiled,priorMixed⟩ := Option.bind_eq_some_iff.mp viaRank
    cases global : AffineRelativeBasis.solveRank k s with
    | some a =>
      have eq : a = b := by simpa [Tables.solveMixed,global] using priorMixed
      simp [fromSAT,prior,solveCNF,compiled,solveMixed,global,eq]
    | none =>
      have oldLocal : Tables.attempt k phases held width s = some b := by
        simpa [Tables.solveMixed,global] using priorMixed
      simp [fromSAT,prior,solveCNF,compiled,solveMixed,global,attempt_retains oldLocal]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus


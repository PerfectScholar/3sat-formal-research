import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundFixedSplit
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedUnitGround

/-! Ground binary-frame units, then choose splits separately on the resulting mixed components. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open TwoTerminal (localRows mem_local)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

set_option maxHeartbeats 750000
attribute [local irreducible] Split.onPrepared Split.narrowAnswer

def learned (s : Mixed) : Clause Nat := UnitGround.learn (s.2.filter AffineBinaryAbsorption.binary)

theorem learned_sound {s : Mixed} {a : Nat → Bool} (h : s.2.eval a = true) :
    ∀ l ∈ learned s, a l.1 = l.2 := by
  have thin : ProjectedPins.Binary (s.2.filter AffineBinaryAbsorption.binary) :=
    fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2
  have binaryModel : CNF.eval a (s.2.filter AffineBinaryAbsorption.binary) = true :=
    (CNF.eval_eq_true_iff _ _).mpr fun r hr => (CNF.eval_eq_true_iff _ _).mp h r (List.mem_filter.mp hr).1
  exact fun l used => ((UnitGround.learn_exact thin l).mp used).2 a binaryModel

def ground (s : Mixed) : Mixed := ContextGround.rewrite s (learned s)

theorem ground_exact (s : Mixed) (a : Nat → Bool) :
    (ground s).1.Holds a ∧ (ground s).2.eval a = true ↔ s.1.Holds a ∧ s.2.eval a = true := by
  rw [ground,ContextGround.rewrite_exact]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,learned_sound h.2⟩⟩

def incidenceGraph (s : Mixed) : CNF Nat := incidence s.1 ++ s.2

def scopes (s : Mixed) : List Names := regions (incidenceGraph s)

def part (s : Mixed) (b : Names) : Mixed := (s.1.filter (touches b),localRows s.2 b)

def constants (s : Mixed) : Mixed := (ComponentBinary.constants s.1,s.2.filter List.isEmpty)

def pieces (s : Mixed) : List Mixed := constants s :: (scopes s).map (part s)

private theorem occurs_affine {s : Mixed} {e : AffineEquation Nat} (used : e ∈ s.1) :
    incidenceRow e ∈ incidenceGraph s :=
  List.mem_append_left _ (List.mem_map_of_mem used)

private theorem occurs_clause {s : Mixed} {r : Clause Nat} (used : r ∈ s.2) :
    r ∈ incidenceGraph s := List.mem_append_right _ used

private theorem affine_local {s : Mixed} {b : Names} {e : AffineEquation Nat} (used : e ∈ s.1)
    (seen : touches b e = true) : incidenceRow e ∈ localRows (incidenceGraph s) b := by
  obtain ⟨v,inRow,inBlock⟩ := List.any_eq_true.mp seen
  exact mem_local.mpr ⟨occurs_affine used,(v,true),List.mem_map_of_mem inRow,List.contains_iff_mem.mp inBlock⟩

private theorem clause_local {s : Mixed} {b : Names} {r : Clause Nat}
    (used : r ∈ localRows s.2 b) : r ∈ localRows (incidenceGraph s) b := by
  obtain ⟨hr,l,hl,place⟩ := mem_local.mp used
  exact mem_local.mpr ⟨occurs_clause hr,l,hl,place⟩

private theorem affine_owner {s : Mixed} {e : AffineEquation Nat} (used : e ∈ s.1)
    (nonempty : e.vars ≠ []) : ∃ b ∈ scopes s, e ∈ (part s b).1 := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨b,found,inBlock⟩ := region_cover (f := incidenceGraph s)
    (CNF.mem_vars.mpr ⟨incidenceRow e,occurs_affine used,true,List.mem_map_of_mem hv⟩)
  exact ⟨b,found,List.mem_filter.mpr ⟨used,List.any_eq_true.mpr ⟨v,hv,List.contains_iff_mem.mpr inBlock⟩⟩⟩

private theorem clause_owner {s : Mixed} {r : Clause Nat} (used : r ∈ s.2)
    (nonempty : r ≠ []) : ∃ b ∈ scopes s, r ∈ (part s b).2 := by
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨b,found,inBlock⟩ := region_cover (f := incidenceGraph s)
    (CNF.mem_vars.mpr ⟨r,occurs_clause used,l.2,hl⟩)
  exact ⟨b,found,mem_local.mpr ⟨used,l,hl,inBlock⟩⟩

private theorem affine_scope {s : Mixed} {b : Names} (hb : b ∈ scopes s)
    {e : AffineEquation Nat} (used : e ∈ (part s b).1) : e.vars ⊆ b := by
  obtain ⟨prior,seen⟩ := List.mem_filter.mp used
  intro v hv
  exact region_closed hb (affine_local prior seen) (List.mem_map_of_mem (f := fun v => (v,true)) hv)

private theorem ordinary_scope {s : Mixed} {b : Names} (hb : b ∈ scopes s) :
    (part s b).2.vars ⊆ b := by
  intro v hv
  obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp hv
  exact region_closed hb (clause_local hr) hl

private theorem candidate_scope {s : Mixed} {b : Names} (hb : b ∈ scopes s) :
    Split.candidates (part s b) ⊆ b := by
  intro v listed
  rcases Split.mem_candidates.mp listed with ordinary | affine
  · exact ordinary_scope hb ordinary
  · obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp affine
    exact affine_scope hb he hv

theorem candidate_pool_exact (s : Mixed) :
    ((scopes s).flatMap fun b => Split.candidates (part s b)).Perm (incidenceGraph s).distinctVars := by
  have unique : (scopes s).Nodup := TwoTerminal.SignedIncidence.Components.discover_nodup _
  have once : ((scopes s).flatMap fun b => Split.candidates (part s b)).Nodup :=
    List.nodup_flatMap.mpr ⟨fun _ _ => List.nodup_dedup _,unique.imp_of_mem
      (fun hb hc apart => List.disjoint_left.mpr fun _ hv hw =>
        apart (region_agree hb hc (candidate_scope hb hv) (candidate_scope hc hw)))⟩
  apply (List.perm_ext_iff_of_nodup once (CNF.nodup_distinctVars _)).mpr
  intro v
  constructor
  · intro counted
    obtain ⟨b,_,hit⟩ := List.mem_flatMap.mp counted
    apply CNF.mem_distinctVars.mpr
    rcases Split.mem_candidates.mp hit with ordinary | affine
    · obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp ordinary
      exact CNF.mem_vars.mpr ⟨r,occurs_clause (mem_local.mp hr).1,bit,hl⟩
    · obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp affine
      exact CNF.mem_vars.mpr ⟨incidenceRow e,occurs_affine (List.mem_filter.mp he).1,
        true,List.mem_map_of_mem (f := fun x => (x,true)) hv⟩
  · intro visible
    have existsInGraph := CNF.mem_distinctVars.mp visible
    obtain ⟨b,found,place⟩ := region_cover existsInGraph
    obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp existsInGraph
    refine List.mem_flatMap.mpr ⟨b,found,Split.mem_candidates.mpr ?_⟩
    rcases List.mem_append.mp hr with left | right
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp left
      obtain ⟨x,hx,equal⟩ := List.mem_map.mp hl
      have same : x = v := congrArg Prod.fst equal
      have occurs : v ∈ e.vars := same ▸ hx
      exact .inr (XORSAT.mem_labels.mpr ⟨e,List.mem_filter.mpr
        ⟨he,List.any_eq_true.mpr ⟨v,occurs,List.contains_iff_mem.mpr place⟩⟩,occurs⟩)
    · exact .inl (CNF.mem_vars.mpr ⟨r,mem_local.mpr ⟨right,(v,bit),hl,place⟩,bit,hl⟩)

theorem candidate_count (s : Mixed) :
    ((scopes s).map fun b => (Split.candidates (part s b)).length).sum = (incidenceGraph s).distinctVars.length := by
  rw [← List.length_flatMap]
  exact (candidate_pool_exact s).length_eq

theorem pieces_sat (s : Mixed) : Satisfiable s ↔ ∀ p ∈ pieces s, Satisfiable p := by
  constructor
  · rintro ⟨a,affine,ordinary⟩ p used
    have ordinary := (CNF.eval_eq_true_iff _ _).mp ordinary
    rcases List.mem_cons.mp used with rfl | rest
    · exact ⟨a,fun e he => affine e (List.mem_filter.mp he).1,
        (CNF.eval_eq_true_iff _ _).mpr fun r hr => ordinary r (List.mem_filter.mp hr).1⟩
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp rest
      exact ⟨a,fun e he => affine e (List.mem_filter.mp he).1,
        (CNF.eval_eq_true_iff _ _).mpr fun r hr => ordinary r (mem_local.mp hr).1⟩
  · intro each
    classical
    obtain ⟨zero,zeroAffine,zeroOrdinary⟩ := each (constants s) List.mem_cons_self
    have model (b : Names) (hb : b ∈ scopes s) : Satisfiable (part s b) :=
      each _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hb))
    let witness (b : Names) (hb : b ∈ scopes s) := (model b hb).choose
    let assigned (v : Nat) := ∃ b ∈ scopes s, v ∈ b
    let joined : Nat → Bool := fun v => if h : assigned v then
      witness h.choose h.choose_spec.1 v else false
    have agree (b : Names) (hb : b ∈ scopes s) (v : Nat) (seen : v ∈ b) :
        joined v = witness b hb v := by
      have here : assigned v := ⟨b,hb,seen⟩
      have equal : here.choose = b := region_agree here.choose_spec.1 hb here.choose_spec.2 seen
      unfold joined
      rw [dite_eq_left here]
      simp [equal]
    refine ⟨joined,?_,(CNF.eval_eq_true_iff _ _).mpr ?_⟩
    · intro e he
      by_cases empty : e.vars = []
      · have h := zeroAffine e (List.mem_filter.mpr ⟨he,List.isEmpty_iff.mpr empty⟩)
        simpa only [AffineEquation.Holds,empty,List.map_nil] using h
      · obtain ⟨b,hb,placed⟩ := affine_owner he empty
        have legal := (model b hb).choose_spec.1 e placed
        have same : e.vars.map joined = e.vars.map ((model b hb).choose) :=
          List.map_congr_left (fun v hv => agree b hb v (affine_scope hb placed hv))
        simpa only [AffineEquation.Holds,same] using legal
    · intro r hr
      by_cases empty : r = []
      · have h := (CNF.eval_eq_true_iff _ _).mp zeroOrdinary r
          (List.mem_filter.mpr ⟨hr,List.isEmpty_iff.mpr empty⟩)
        simpa only [empty,Clause.eval_nil] using h
      · obtain ⟨b,hb,placed⟩ := clause_owner hr empty
        have lit := (CNF.eval_eq_true_iff _ _).mp ((model b hb).choose_spec.2) r placed
        obtain ⟨l,hl,bit⟩ := (Clause.eval_eq_true_iff _ _).mp lit
        have present : l.1 ∈ (part s b).2.vars := CNF.mem_vars.mpr ⟨r,placed,l.2,hl⟩
        exact (Clause.eval_eq_true_iff _ _).mpr ⟨l,hl,(agree b hb _ (ordinary_scope hb present)).trans bit⟩

def ask (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  (Split.narrowAnswer s).orElse fun _ => Split.onPrepared rank cap held width s

theorem ask_exact {s : Mixed} {rank cap held width : Nat} {b : Bool}
    (hit : ask rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  cases h : Split.narrowAnswer s with
  | none => exact Split.on_prepared_exact (by simpa only [ask,h,Option.orElse_none] using hit)
  | some value =>
    have same : value = b := by simpa only [ask,h,Option.orElse_some,Option.some.injEq] using hit
    exact same ▸ Split.narrow_answer_exact h

private theorem close_keeps_narrow {s : Mixed} (thin : AffineWidthTwo.Narrow s.1) :
    AffineWidthTwo.Narrow (Fixed.close s).1 := by
  have preserve (j : Nat) :
      AffineWidthTwo.Narrow ((Fixed.step^[j]) s).1 := by
    induction j with
    | zero => exact thin
    | succ j ih => rw [Function.iterate_succ_apply']; exact Split.step_narrow ih
  exact preserve _

theorem ask_decides_of_pivot {s : Mixed} {rank cap held width : Nat} {v : Nat}
    (binary : ProjectedPins.Binary s.2) (present : v ∈ XORSAT.labels s.1)
    (fit : ∀ e ∈ s.1, e.vars.length ≤ 2 ∨ (e.vars.length ≤ 3 ∧ v ∈ e.vars)) :
    ∃ b, ask rank cap held width s = some b := by
  have both (bit : Bool) : ∃ b, Split.branch rank cap held width s (v,bit) = some b := by
    refine Split.branch_decided_of_narrow ?_ binary
    apply close_keeps_narrow
    exact Split.rewrite_narrow_of_named fun e he =>
      (fit e he).imp id (fun ⟨w,h⟩ => ⟨w,(v,bit),List.mem_cons_self,h⟩)
  obtain ⟨lo,hlo⟩ := both false
  obtain ⟨hi,hhi⟩ := both true
  have hit : Split.tryAt rank cap held width s v = some (lo || hi) := by
    rw [Split.try_at_pair,hlo,hhi,Split.combine_both]
  have answer := Split.scan_of_trial (Split.mem_candidates.mpr (.inr present)) hit
  cases existing : Split.narrowAnswer s with
  | some b => exact ⟨b,by simp only [ask,existing,Option.orElse_some]⟩
  | none =>
    cases early : Saturation.attempt rank cap held width s with
    | some b => exact ⟨b,by simp only [ask,existing,Option.orElse_none,Split.onPrepared,early,Option.orElse_some]⟩
    | none => exact ⟨lo || hi,by simp only [ask,existing,Option.orElse_none,Split.onPrepared,early,answer]⟩

def meet (p : Option Bool × Option Bool) : Option Bool :=
  if p.1 == some false || p.2 == some false then some false
  else if p.1 == some true && p.2 == some true then some true
  else none

def step (rank cap held width : Nat) (p : Option Bool × Mixed) : Option Bool :=
  if p.1 == some false then some false else meet (p.1,ask rank cap held width p.2)

private theorem step_meet (rank cap held width : Nat) (o : Option Bool) (s : Mixed) :
    step rank cap held width (o,s) = meet (o,ask rank cap held width s) := by
  rcases o with _ | (_ | _) <;> rfl

private theorem meet_false (l r : Option Bool) : meet (l,r) = some false ↔ l = some false ∨ r = some false := by
  rcases l with _ | (_ | _) <;> rcases r with _ | (_ | _) <;> decide

private theorem meet_true (l r : Option Bool) : meet (l,r) = some true ↔ l = some true ∧ r = some true := by
  rcases l with _ | (_ | _) <;> rcases r with _ | (_ | _) <;> decide

def collect (rank cap held width : Nat) (ps : List Mixed) : Option Bool :=
  ps.foldl (fun o s => step rank cap held width (o,s)) (some true)

theorem collect_false (rank cap held width : Nat) (ps : List Mixed) :
    collect rank cap held width ps = some false ↔ ∃ p ∈ ps, ask rank cap held width p = some false := by
  have go (ps : List Mixed) (acc : Option Bool) :
      ps.foldl (fun o s => step rank cap held width (o,s)) acc = some false ↔
        acc = some false ∨ ∃ p ∈ ps, ask rank cap held width p = some false := by
    induction ps generalizing acc with
    | nil => simp
    | cons s ps ih =>
      rw [List.foldl_cons,ih,step_meet,meet_false]
      simp [List.mem_cons,or_and_right,exists_or,or_assoc]
  simpa [collect] using go ps (some true)

theorem collect_true (rank cap held width : Nat) (ps : List Mixed) :
    collect rank cap held width ps = some true ↔ ∀ p ∈ ps, ask rank cap held width p = some true := by
  have go (ps : List Mixed) (acc : Option Bool) :
      ps.foldl (fun o s => step rank cap held width (o,s)) acc = some true ↔
        acc = some true ∧ ∀ p ∈ ps, ask rank cap held width p = some true := by
    induction ps generalizing acc with
    | nil => simp
    | cons s ps ih => rw [List.foldl_cons,ih,step_meet,meet_true,List.forall_mem_cons,and_assoc]
  simpa [collect] using go ps (some true)

def attemptMixed (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  collect rank cap held width (pieces (ground s))

theorem attempt_mixed_exact {s : Mixed} {rank cap held width : Nat} {b : Bool}
    (hit : attemptMixed rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  let t := ground s
  have equivalent : Satisfiable t ↔ Satisfiable s := exists_congr (ground_exact s)
  change collect rank cap held width (pieces t) = some b at hit
  cases b
  · obtain ⟨part,used,no⟩ := (collect_false ..).mp hit
    exact iff_of_false (by decide) fun model =>
      Bool.false_ne_true ((ask_exact no).mpr ((pieces_sat t).mp (equivalent.mpr model) part used))
  · refine iff_of_true rfl (equivalent.mp ((pieces_sat t).mpr fun p hp => ?_))
    exact (ask_exact ((collect_true ..).mp hit p hp)).mp rfl

def attempt (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  attemptMixed rank cap held width (Raw.decode f)

theorem attempt_exact {f : CNF Nat} {rank cap held width : Nat} {b : Bool}
    (hit : attempt rank cap held width f = some b) : b = true ↔ f.Satisfiable :=
  (attempt_mixed_exact hit).trans (Raw.decode_sat _)

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt rank cap held width f).orElse fun _ => Split.solveCNF rank cap held width f

theorem solve_cnf_exact {f : CNF Nat} {rank cap held width : Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  cases h : attempt rank cap held width f with
  | none => exact Split.solve_cnf_exact (by simpa only [solveCNF,h,Option.orElse_none] using hit)
  | some x =>
    have same : x = b := by simpa only [solveCNF,h,Option.orElse_some,Option.some.injEq] using hit
    exact same ▸ attempt_exact h

theorem solve_cnf_retains {f : CNF Nat} {rank cap held width : Nat} {b : Bool}
    (old : Split.solveCNF rank cap held width f = some b) : solveCNF rank cap held width f = some b := by
  cases h : attempt rank cap held width f with
  | none => simp only [solveCNF,h,Option.orElse_none,old]
  | some value =>
    have same := Bool.eq_iff_iff.mpr ((attempt_exact h).trans (Split.solve_cnf_exact old).symm)
    simp only [solveCNF,h,Option.orElse_some,same]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor

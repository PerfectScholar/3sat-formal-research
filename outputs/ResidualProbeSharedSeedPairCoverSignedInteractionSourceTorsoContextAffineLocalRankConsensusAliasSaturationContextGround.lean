import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextComponent
import ResidualAffineSharedEliminationSparse

/-! Learn board pins from a joint affine relaxation and ground them before finding sites. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open PhaseJoin.Cofactor
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 500000
attribute [local irreducible] ContextComponent.frameFacts

def alternatives (v : Nat) : Clause Nat := [(v,false),(v,true)]

def candidates (s : Mixed) : Clause Nat := (XORSAT.labels s.1).flatMap alternatives

def pinRow (l : Lit) : AffineEquation Nat := ⟨[l.1],l.2⟩

def selected (p : Clause Nat × List Bool) : Clause Nat :=
  ((p.1.zip p.2).filter Prod.snd).map Prod.fst

def ambient (s : Mixed) : XORSAT.System := s.1 ++ ContextComponent.frameFacts s.2

def plan (s : Mixed) : Clause Nat :=
  let pins := candidates s
  selected (pins,(AffineSharedElimination.run (ambient s,pins.map pinRow)).2)

theorem pin_row_exact (l : Lit) (a : Nat → Bool) : (pinRow l).Holds a ↔ a l.1 = l.2 := by
  simp only [pinRow,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

private theorem candidates_iff {s : Mixed} {l : Lit} :
    l ∈ candidates s ↔ l.1 ∈ XORSAT.labels s.1 := by
  rcases l with ⟨v,b⟩
  cases b <;> simp [candidates,alternatives,List.mem_flatMap]

private theorem selected_iff {ls : Clause Nat} {bs : List Bool} {l : Lit} :
    l ∈ selected (ls,bs) ↔ ∃ i : Nat, ls[i]? = some l ∧ bs[i]? = some true := by
  simp only [selected,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨c,b⟩,⟨pair,bit⟩,rfl⟩
    change b = true at bit
    subst b
    obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp pair
    exact ⟨i,List.getElem?_zip_eq_some.mp found⟩
  · rintro ⟨i,tag,accepted⟩
    exact ⟨(l,true),⟨List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨tag,accepted⟩),rfl⟩,rfl⟩

theorem plan_exact (s : Mixed) (l : Lit) :
    l ∈ plan s ↔ l.1 ∈ XORSAT.labels s.1 ∧ ∀ a, (ambient s).Holds a → a l.1 = l.2 := by
  rw [plan,selected_iff,←candidates_iff]
  constructor
  · rintro ⟨i,seen,answer⟩
    obtain ⟨e,tag,proof⟩ := (AffineSharedElimination.run_replies
      (ambient s,(candidates s).map pinRow) i).mp answer
    have mapped : ((candidates s).map pinRow)[i]? = some (pinRow l) := by
      simp [List.getElem?_map,seen]
    rw [mapped] at tag
    obtain rfl := Option.some.inj tag
    exact ⟨List.mem_of_getElem? seen,fun a m => (pin_row_exact l a).mp (proof a m)⟩
  · rintro ⟨used,proof⟩
    obtain ⟨i,seen⟩ := List.mem_iff_getElem?.mp used
    exact ⟨i,seen,(AffineSharedElimination.run_replies _ i).mpr
      ⟨pinRow l,by simp [List.getElem?_map,seen],fun a m => (pin_row_exact l a).mpr (proof a m)⟩⟩

theorem plan_sound {s : Mixed} {a : Nat → Bool}
    (parities : s.1.Holds a) (frame : s.2.eval a = true) :
    ∀ l ∈ plan s, a l.1 = l.2 := by
  intro l used
  apply ((plan_exact s l).mp used).2
  exact (AffineRelativeBasis.holds_append ..).mpr ⟨parities,ContextComponent.frame_facts_hold frame⟩

def assigned (ps : Clause Nat) (v : Nat) : Bool := ps.contains (v,true) || ps.contains (v,false)

def contribution (ps : Clause Nat) (v : Nat) : Bool := ps.contains (v,true)

def reduceRow (ps : Clause Nat) (e : AffineEquation Nat) : AffineEquation Nat :=
  ⟨e.vars.filter (fun v => !assigned ps v),e.rhs + (e.vars.map (contribution ps)).sum⟩

private theorem partition_values (ps : Clause Nat) (a : Nat → Bool)
    (fixed : ∀ l ∈ ps, a l.1 = l.2) (vs : List Nat) :
    (vs.map a).sum = ((vs.filter (fun v => !assigned ps v)).map a).sum +
      (vs.map (contribution ps)).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases tagged : assigned ps v
    · have none : contribution ps v = false := by
        exact (Bool.or_eq_false_iff.mp tagged).1
      have zero (b : Bool) : false + b = b := by cases b <;> rfl
      simp only [List.map_cons,List.sum_cons,List.filter_cons,tagged,Bool.not_false,ite_true,none,ih,
        zero,add_assoc]
    · have bit : contribution ps v = a v := by
        rcases (Bool.or_eq_true_iff.mp tagged) with yes | no
        · exact yes.trans (fixed (v,true) (List.contains_iff_mem.mp yes)).symm
        · have val := fixed (v,false) (List.contains_iff_mem.mp no)
          have missing : contribution ps v = false := Bool.eq_false_iff.mpr
            (fun yes => Bool.false_ne_true (val.symm.trans (fixed (v,true) (List.contains_iff_mem.mp yes))))
          exact missing.trans val.symm
      simp only [List.map_cons,List.sum_cons,List.filter_cons,tagged,Bool.not_true,
        Bool.false_eq_true,ite_false,bit,ih,add_left_comm]

theorem reduce_row_exact (ps : Clause Nat) (a : Nat → Bool)
    (fixed : ∀ l ∈ ps, a l.1 = l.2) (e : AffineEquation Nat) :
    (reduceRow ps e).Holds a ↔ e.Holds a := by
  unfold AffineEquation.Holds reduceRow
  simp only
  rw [partition_values ps a fixed e.vars]
  generalize ((e.vars.filter fun v => !assigned ps v).map a).sum = x
  generalize (e.vars.map (contribution ps)).sum = y
  cases x <;> cases y <;> cases e.rhs <;> decide

theorem reduce_row_support (ps : Clause Nat) (e : AffineEquation Nat) (v : Nat) :
    v ∈ (reduceRow ps e).vars ↔ v ∈ e.vars ∧ ¬ ∃ b : Bool, (v,b) ∈ ps := by
  have hit : assigned ps v = true ↔ ∃ b : Bool, (v,b) ∈ ps := by
    constructor
    · intro yes
      rcases Bool.or_eq_true_iff.mp yes with positive | negative
      · exact ⟨true,List.contains_iff_mem.mp positive⟩
      · exact ⟨false,List.contains_iff_mem.mp negative⟩
    · rintro ⟨b,used⟩
      apply Bool.or_eq_true_iff.mpr
      cases b
      · exact .inr (List.contains_iff_mem.mpr used)
      · exact .inl (List.contains_iff_mem.mpr used)
  simp only [reduceRow,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff]
  exact and_congr_right (fun _ => not_congr hit)

private theorem assign_fixed {ps : Clause Nat} {a : Nat → Bool}
    (fixed : ∀ l ∈ ps, a l.1 = l.2) : CNF.applyAssignList ps a = a := by
  induction ps with
  | nil => rfl
  | cons l ls ih =>
    rw [CNF.applyAssignList_cons,ih (fun b hb => fixed b (List.mem_cons_of_mem _ hb)),
      ← fixed l List.mem_cons_self,Function.update_eq_self]

def rewrite (s : Mixed) (ps : Clause Nat) : Mixed :=
  (s.1.map (reduceRow ps),ProjectedPins.units ps ++ s.2.restrictList ps)

theorem rewrite_exact (s : Mixed) (ps : Clause Nat) (a : Nat → Bool) :
    (rewrite s ps).1.Holds a ∧ (rewrite s ps).2.eval a = true ↔
      s.1.Holds a ∧ s.2.eval a = true ∧ ∀ l ∈ ps, a l.1 = l.2 := by
  simp only [rewrite,CNF.eval_append,Bool.and_eq_true,ProjectedPins.units_exact,CNF.eval_restrictList,
    AffineSystem.Holds,List.forall_mem_map]
  constructor
  · rintro ⟨rows,fixed,sat⟩
    rw [assign_fixed fixed] at sat
    exact ⟨fun e he => (reduce_row_exact ps a fixed e).mp (rows e he),sat,fixed⟩
  · rintro ⟨rows,sat,fixed⟩
    exact ⟨fun e he => (reduce_row_exact ps a fixed e).mpr (rows e he),fixed,by rwa [assign_fixed fixed]⟩

private theorem incidence_origin {s : Mixed} {ps : Clause Nat} {r : Clause Nat}
    (used : r ∈ incidence (rewrite s ps).1) :
    ∃ e ∈ s.1, ∀ l ∈ r, l.1 ∈ e.vars ∧ ¬ ∃ bit : Bool, (l.1,bit) ∈ ps := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
  refine ⟨e,he,fun l hl => ?_⟩
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
  exact (reduce_row_support ps e v).mp hv

/-- Grounding can split a site or erase it, and every surviving site stays within an old one. -/
theorem rewritten_site_refines {s : Mixed} {ps : Clause Nat} {b : List Nat}
    (used : b ∈ sites (rewrite s ps).1) :
    ∃ former ∈ sites s.1, ∀ v ∈ b, v ∈ former ∧ ¬ ∃ bit : Bool, (v,bit) ∈ ps := by
  let query := componentQuery (incidence (rewrite s ps).1)
  have listed : b ∈ TwoTerminal.SignedIncidence.Components.catalogue query :=
    TwoTerminal.SignedIncidence.Components.discover_mem.mp used
  obtain ⟨seed,hseed,eq⟩ := Blocks.block_cases listed
  have origin (v : Nat) (present : v ∈ Blocks.active query) :
      ∃ e ∈ s.1, v ∈ e.vars ∧ ¬ ∃ bit : Bool, (v,bit) ∈ ps := by
    obtain ⟨r,hr,t,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (Blocks.mem_active.mp present).1)
    obtain ⟨e,he,hs⟩ := incidence_origin hr
    exact ⟨e,he,hs (v,t) hl⟩
  obtain ⟨e,he,hv,hfree⟩ := origin seed hseed
  have original : seed ∈ (incidence s.1).vars :=
    CNF.mem_vars.mpr ⟨incidenceRow e,List.mem_map_of_mem he,true,List.mem_map_of_mem
      (f := fun x => (x,true)) hv⟩
  obtain ⟨former,prior,atRoot⟩ := region_cover original
  refine ⟨former,prior,fun v hv => ?_⟩
  have walk := TwoTerminal.SignedIncidence.Components.block_walk hseed eq hv
  clear hv
  induction walk with
  | refl => exact ⟨atRoot,hfree⟩
  | @tail x y _ hop ih =>
    obtain ⟨_,r,hr,⟨t,hx⟩,⟨u,hy⟩⟩ := hop
    obtain ⟨row,inSource,trace⟩ := incidence_origin hr
    have touchesFormer := List.any_eq_true.mpr ⟨x,(trace (x,t) hx).1,
      List.contains_iff_mem.mpr ih.1⟩
    exact ⟨affine_region_closed prior inSource touchesFormer (trace (y,u) hy).1,(trace (y,u) hy).2⟩

theorem rewrite_binary {s : Mixed} (thin : ProjectedPins.Binary s.2) (ps : Clause Nat) :
    ProjectedPins.Binary (rewrite s ps).2 := by
  have width (f : CNF Nat) (pins : Clause Nat) (thin : ProjectedPins.Binary f) :
      ProjectedPins.Binary (f.restrictList pins) := by
    induction pins generalizing f with
    | nil => exact thin
    | cons l ls ih =>
      apply ih
      intro c hc
      obtain ⟨old,used,_,rfl⟩ := CNF.mem_restrict.mp hc
      exact (List.length_filter_le ..).trans (thin old used)
  intro r hr
  rcases List.mem_append.mp hr with unit | restricted
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp unit
    exact Nat.le_succ 1
  · exact width s.2 ps thin r restricted

def ground (s : Mixed) : Mixed := rewrite s (plan s)

theorem ground_exact (s : Mixed) (a : Nat → Bool) :
    (ground s).1.Holds a ∧ (ground s).2.eval a = true ↔ s.1.Holds a ∧ s.2.eval a = true := by
  rw [ground,rewrite_exact]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,plan_sound h.1 h.2⟩⟩

def prepare (s : Mixed) : Mixed := ground (LocalRank.project s [])

theorem prepare_sat (s : Mixed) : Satisfiable (prepare s) ↔ Satisfiable s :=
  (exists_congr (ground_exact (LocalRank.project s []))).trans (BeforePhases.project_sat s [])

def attemptMixed (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  Saturation.attempt rank cap held width (prepare s)

theorem attempt_mixed_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (hit : attemptMixed rank cap held width s = some b) : b = true ↔ Satisfiable s :=
  (Saturation.attempt_exact hit).trans (prepare_sat s)

def attempt (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  attemptMixed rank cap held width (Raw.decode f)

theorem attempt_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : attempt rank cap held width f = some b) : b = true ↔ f.Satisfiable :=
  (attempt_mixed_exact hit).trans (Raw.decode_sat f)

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt rank cap held width f).orElse fun _ => ContextComponent.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  cases first : attempt rank cap held width f with
  | none => exact ContextComponent.solve_cnf_exact (by simpa only [solveCNF,first,Option.orElse_none] using hit)
  | some found =>
    have same : found = b := by simpa only [solveCNF,first,Option.orElse_some,Option.some.injEq] using hit
    exact same ▸ attempt_exact first

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (old : ContextComponent.solveCNF rank cap held width f = some b) : solveCNF rank cap held width f = some b := by
  cases first : attempt rank cap held width f with
  | none => simp only [solveCNF,first,Option.orElse_none,old]
  | some found =>
    have same := Bool.eq_iff_iff.mpr ((attempt_exact first).trans (ContextComponent.solve_cnf_exact old).symm)
    simp only [solveCNF,first,Option.orElse_some,same]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround

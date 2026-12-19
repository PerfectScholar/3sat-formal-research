import ResidualColourPaletteBoundaryGateWitnessTwoWayReplacementNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem fixed_point_characterization {o : Oracle} {rs : CNF Nat} {cs : Book}
    (valid : Correct o rs cs) :
    stage o (cs,rs) = rs ↔ Blockers.project cs rs = rs ∧ choose (o,cs) = none := by
  by_cases prior : Blockers.project cs rs = rs
  · constructor
    · intro fixed
      cases found : choose (o,cs) with
      | none => exact ⟨prior,rfl⟩
      | some p =>
        let x := p.1.1.2
        have same : cut rs x = rs := by simpa [stage,prior,found,x] using fixed
        have live : x ∈ alphabet rs := (valid.1 _ _ (choose_some found).1).2.1
        have persisted : x ∈ alphabet (cut rs x) := by rwa [same]
        have stays := (alphabet_narrow (rs := rs) (live := survivors rs x)).mp persisted
        exact ((survivors_exact.mp stays.2).2 rfl).elim
    · rintro ⟨_,failed⟩
      simp [stage,prior,failed]
  · simp [stage,prior]

theorem width_three_alternatives {rs : CNF Nat} (thin : ∀ r ∈ rs,r.length ≤ 3)
    {x y z : Lit} (live : x ∈ alphabet rs) (yx : y ≠ x) (zx : z ≠ x) (yz : y ≠ z)
    (hy : hits rs (y,x) = true) (hz : hits rs (z,x) = true) {v : Lit} (vx : v ≠ x)
    (hv : hits rs (v,x) = true) : v = y ∨ v = z := by
  by_contra! outside
  obtain ⟨r,hr,hx⟩ := List.mem_flatten.mp (alphabet_exact.mp live)
  have all : [x,y,z,v] ⊆ r := by
    intro l hl
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact hx
    · exact hits_exact.mp hy _ hr hx
    · exact hits_exact.mp hz _ hr hx
    · exact hits_exact.mp hv _ hr hx
  have once : [x,y,z,v].Nodup := by
    simp [Ne.symm yx,Ne.symm zx,Ne.symm vx,yz,Ne.symm outside.1,Ne.symm outside.2]
  have tooLong : 4 ≤ r.length := once.length_le_of_subset all
  exact (Nat.not_succ_le_self 3) (tooLong.trans (thin r hr))

def lit (k : Nat) : Lit := (k,true)

def rows (k : Nat) : CNF Nat :=
  [[lit k,lit (k+1),lit (k+2)],[lit (k+5),lit (k+3),lit (k+4)]]

def board (coupled : Bool) (k : Nat) : CNF Nat :=
  [[(k,false),(k+5,false)],[(k+1,false),(k+3,false)],[(k+2,false),(k+4,false)]] ++
    (if coupled then [[(k+3,false),(k+4,false)]] else [])

def query (coupled : Bool) := (build (board coupled 0),rows 0)

def examplePair : Pair := (((lit 1,lit 0),[lit 3]),((lit 2,lit 0),[lit 4]))

def raw (coupled : Bool) : CNF Nat :=
  board coupled 0 ++ rows 0

def rawFrame (coupled : Bool) : Latent.Frame :=
  Exchange.attach (Latent.openFrame (Roots.preparedScope (WitnessSplit.prepare (raw coupled))))

theorem positive_single_fixed :
    Blockers.project (prepare (query true)) (rows 0) = rows 0 := by decide +kernel

theorem negative_single_fixed :
    Blockers.project (prepare (query false)) (rows 0) = rows 0 := by decide +kernel

theorem same_blocker_lists (coupled : Bool) :
    (record (query coupled).1 (alphabet (rows 0)) (lit 1,lit 0)).2 = [lit 3] ∧
    (record (query coupled).1 (alphabet (rows 0)) (lit 2,lit 0)).2 = [lit 4] := by
  cases coupled <;> decide +kernel

theorem positive_choice : choose ((query true).1,prepare (query true)) = some examplePair := by
  apply beq_iff_eq.mp
  decide +kernel

theorem negative_no_choice : choose ((query false).1,prepare (query false)) = none := by
  decide +kernel

theorem negative_retained_counterexample :
    BinaryClauseMinimum.Model (board false 0) [lit 0,lit 3,lit 4] ∧
    ¬ BinaryClauseMinimum.Model (board false 0) [lit 1,lit 3,lit 4] ∧
    ¬ BinaryClauseMinimum.Model (board false 0) [lit 2,lit 3,lit 4] := by
  have thin : Binary (board false 0) := by
    intro r hr
    simp [board] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  have lacks {a b : Lit} (bad : conflict (build (board false 0),a,b) = true)
      {ps : Clause Nat} (ha : a ∈ ps) (hb : b ∈ ps) :
      ¬ BinaryClauseMinimum.Model (board false 0) ps := by
    intro model
    have live : BinaryClauseMinimum.Model (board false 0) [a,b] := by
      obtain ⟨f,valid,all⟩ := model
      refine ⟨f,valid,fun l inPair => ?_⟩
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at inPair
      rcases inPair with rfl | rfl
      · exact all _ ha
      · exact all _ hb
    exact Bool.false_ne_true (((pair_compatible thin a b).mpr live).symm.trans bad)
  refine ⟨⟨fun k => k == 0 || k == 3 || k == 4,by decide,?_⟩,?_,?_⟩
  · intro l hl
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
    rcases hl with rfl | rfl | rfl <;> decide
  · exact lacks (a := lit 1) (b := lit 3) (by decide +kernel) (by decide) (by decide)
  · exact lacks (a := lit 2) (b := lit 4) (by decide +kernel) (by decide) (by decide)

theorem positive_shrinks_to_binary :
    execute (query true) = [[lit 1,lit 2],[lit 5]] := by decide +kernel

theorem negative_fixed : execute (query false) = rows 0 := by decide +kernel

theorem prior_binary_declines : Blockers.tryClosure (rawFrame true) = none := by decide +kernel

theorem positive_raw_isSat : (raw true).Satisfiable :=
  ⟨fun k => k == 1 || k == 5,by decide⟩

theorem positive_raw_binary : (tryClosure (rawFrame true)).isSome = true := by decide +kernel

theorem positive_raw_entry : run (raw true) = some true := by
  obtain ⟨ans,got⟩ := Option.isSome_iff_exists.mp positive_raw_binary
  have open_ : (WitnessSplit.prepare (raw true)).1 = false := by decide +kernel
  have first : run (raw true) = some ans := by
    have hit : tryClosure (Exchange.attach (Latent.openFrame
        (Roots.preparedScope (WitnessSplit.prepare (raw true))))) = some ans := got
    simp [run,attempt,open_,solve,hit]
  have yes := (run_exact first).mpr positive_raw_isSat
  rwa [yes] at first

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.Controls

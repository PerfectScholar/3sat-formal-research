import ResidualColourNeighbourhoodBoundaryNAEAffineGuideResidualProductLower
import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.CoupledComponents

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board BoardSat)
open FourBoundary.Affine.Joint (Holds carrier footprint localBoard mem_local_eq)
open PhaseJoin.Cofactor
open TwoTerminal (Names localRows mem_local)
open ResidualProduct (groups query group_live row_lives_in_group)
open TwoTerminal.SignedIncidence.Components (discover_mem catalogue_ready seed_catalogued seed_hit atSeed)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection
  (projected_exact projected_preserves)

set_option maxRecDepth 22500
set_option maxHeartbeats 9500000

/-- Only the affine relation on names that remain in the NAE rows can couple them. -/
def visibleBoard (s : Board) : Board := (ResidualProduct.visible s,s.2)

theorem visible_sat (s : Board) : BoardSat (visibleBoard s) ↔ BoardSat s := by
  constructor
  · rintro ⟨a,rel,raw⟩
    obtain ⟨b,base,same⟩ := (projected_exact s.1 s.2.distinctVars a).mp rel
    refine ⟨b,base,?_⟩
    exact (CNF.evalNAE_congr (fun v used => same v (CNF.mem_distinctVars.mpr used))).trans raw
  · rintro ⟨a,base,raw⟩
    exact ⟨a,projected_preserves base _,raw⟩

def components (s : Board) : List Names := groups (carrier s)

private theorem group_of_name {f : Formula} {v : Nat} (used : v ∈ f.vars) :
    ∃ h ∈ groups f, v ∈ h := by
  have live : v ∈ Blocks.active (query f) := by
    simpa [query,Blocks.active,CNF.mem_distinctVars] using used
  exact ⟨atSeed (query f) v,discover_mem.mpr (seed_catalogued live),seed_hit live⟩

private theorem groups_agree {f : Formula} {g h : Names} (listed : g ∈ groups f)
    (there : h ∈ groups f) {v : Nat} (inG : v ∈ g) (inH : v ∈ h) : g = h :=
  Blocks.overlap_equal (catalogue_ready (query f)) (discover_mem.mp listed) (discover_mem.mp there) inG inH

private theorem lift_raw {s : Board} {h : Names} {r : Row} (used : r ∈ localRows s.2 h) :
    r ∈ localRows (carrier s) h := by
  obtain ⟨src,touch⟩ := mem_local.mp used
  exact mem_local.mpr ⟨List.mem_append_left _ src,touch⟩

private theorem lift_eq {s : Board} {h : Names} {e : AffineEquation Nat}
    (used : e ∈ FourBoundary.Affine.Joint.localEqs s.1 h) : footprint e ∈ localRows (carrier s) h := by
  obtain ⟨src,v,inE,inH⟩ := mem_local_eq.mp used
  exact mem_local.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem src),
    (v,true),List.mem_map_of_mem inE,inH⟩

/-- Once the remaining affine equations and NAE rows are put in the same
    incidence graph, arbitrary local models glue across its components.
    Affine feasibility also checks support-free equations. -/
theorem component_sat_iff {s : Board} (legal : ∀ r ∈ s.2,r ≠ []) :
    BoardSat s ↔ XORSAT.solve s.1 = true ∧ ∀ h ∈ components s, BoardSat (localBoard s h) := by
  classical
  constructor
  · rintro ⟨a,base,raw⟩
    refine ⟨(XORSAT.solve_eq_true_iff _).mpr ⟨a,base⟩,fun h _ => ⟨a,?_,?_⟩⟩
    · exact fun e used => base e (mem_local_eq.mp used).1
    · exact (models_iff ..).mpr (fun r used => (models_iff ..).mp raw r (mem_local.mp used).1)
  · rintro ⟨feasible,each⟩
    obtain ⟨base,model⟩ := (XORSAT.solve_eq_true_iff _).mp feasible
    let pick (h : Names) (yes : h ∈ components s) : Assignment := (each h yes).choose
    let locate (v : Nat) := ∃ h ∈ components s, v ∈ h
    let result (v : Nat) := if hit : locate v then pick hit.choose hit.choose_spec.1 v else base v
    have agrees (h : Names) (listed : h ∈ components s) (v : Nat) (used : v ∈ h) :
        result v = pick h listed v := by
      have hit : locate v := ⟨h,listed,used⟩
      have same := groups_agree hit.choose_spec.1 listed hit.choose_spec.2 used
      unfold result
      rw [dite_eq_left hit]
      simp only [same]
    refine ⟨result,?_,(models_iff ..).mpr ?_⟩
    · intro e used
      by_cases empty : e.vars = []
      · simpa only [AffineEquation.Holds,empty,List.map_nil] using model e used
      · obtain ⟨v,seen⟩ := List.exists_mem_of_ne_nil _ empty
        have live : v ∈ (carrier s).vars :=
          FourBoundary.Affine.Joint.carrier_vars.mpr (.inr (XORSAT.mem_labels.mpr ⟨e,used,seen⟩))
        obtain ⟨h,listed,near⟩ := group_of_name live
        have inLocal := mem_local_eq.mpr ⟨used,v,seen,near⟩
        have fits := (each h listed).choose_spec.1 e inLocal
        have supports (x : Nat) (inE : x ∈ e.vars) : x ∈ h :=
          row_lives_in_group listed (lift_eq inLocal) (List.mem_map_of_mem inE)
        have same := List.map_congr_left (fun x hx => agrees h listed x (supports x hx))
        change e.Holds (pick h listed) at fits
        simpa only [AffineEquation.Holds,same] using fits
    · intro r used
      obtain ⟨l,seen⟩ := List.exists_mem_of_ne_nil r (legal r used)
      have live : l.1 ∈ (carrier s).vars :=
        FourBoundary.Affine.Joint.carrier_vars.mpr (.inl (CNF.mem_vars.mpr ⟨r,used,l.2,l.eta ▸ seen⟩))
      obtain ⟨h,listed,near⟩ := group_of_name live
      have inLocal := mem_local.mpr ⟨used,l,seen,near⟩
      have raw := (models_iff ..).mp (each h listed).choose_spec.2 r inLocal
      exact (PrefixAutarky.mix_congr (fun x hx => agrees h listed x.1
        (row_lives_in_group listed (lift_raw inLocal) hx))).mpr raw

def bundle (s : Board) : List Board := (components s).map (localBoard s)

def localCheck (k : Nat) (b : Board) : Bool :=
  ResidualProduct.certified k b || RankSearch.check k (ResidualProduct.lift b)

theorem local_sound {k : Nat} {b : Board} (yes : localCheck k b = true) : BoardSat b := by
  rcases Bool.or_eq_true_iff.mp yes with split | direct
  · exact ResidualProduct.certified_sound split
  · obtain ⟨es,_,⟨a,model⟩,valid⟩ := RankSearch.check_sound k _ direct
    exact ⟨a,((RankSearch.append_holds ..).mp ((RankSearch.append_holds ..).mp model).2).2,valid a model⟩

theorem local_complete {k : Nat} {b : Board}
    (width : ∀ r ∈ b.2,r.length ≤ 3) (small : ResidualProduct.ternaryCount b.2 ≤ k)
    (sat : BoardSat (ResidualProduct.lift b)) : localCheck k b = true := by
  have charted : RankSearch.Charted (ResidualProduct.lift b) := fun _ used => List.mem_append_left _ used
  obtain ⟨es,bound,fits⟩ := ResidualProduct.guides_by_ternary_rows charted width sat
  exact Bool.or_eq_true_iff.mpr (.inr (RankSearch.check_complete k _ charted width ⟨es,bound.trans small,fits⟩))

def checkBundle (k : Nat) (s : Board) : Bool :=
  (ResidualProduct.noEmpty s.2 && XORSAT.solve s.1) && (bundle s).all (localCheck k)

def certified (k : Nat) (s : Board) : Bool := checkBundle k (visibleBoard s)

theorem certified_sound {k : Nat} {s : Board} (found : certified k s = true) : BoardSat s := by
  obtain ⟨flags,checked⟩ := Bool.and_eq_true_iff.mp found
  obtain ⟨noEmpty,feasible⟩ := Bool.and_eq_true_iff.mp flags
  have legal : ∀ r ∈ s.2,r ≠ [] := by
    simpa [visibleBoard,ResidualProduct.noEmpty,List.all_eq_true,List.isEmpty_iff,Bool.eq_false_iff] using noEmpty
  apply (visible_sat s).mp
  exact (component_sat_iff (s := visibleBoard s) legal).mpr ⟨feasible,fun h listed =>
    local_sound (List.all_eq_true.mp checked _ (List.mem_map_of_mem listed))⟩

/-- A bound per joint component replaces a bound per input or a requirement
    that all raw components already split independently. -/
theorem complete_at_coupled_width {k : Nat} {s : Board} (charted : RankSearch.Charted s)
    (width : ∀ r ∈ s.2,r.length ≤ 3) (legal : ∀ r ∈ s.2,r ≠ [])
    (small : ∀ h ∈ components (visibleBoard s),ResidualProduct.ternaryCount (localRows s.2 h) ≤ k) :
    certified k s = true ↔ BoardSat s := by
  refine ⟨certified_sound,fun ⟨a,base,raw⟩ => ?_⟩
  have visible : (visibleBoard s).1.Holds a := projected_preserves base _
  have rows : ResidualProduct.noEmpty (visibleBoard s).2 = true := by
    simpa [visibleBoard,ResidualProduct.noEmpty,List.all_eq_true,List.isEmpty_iff,Bool.eq_false_iff] using legal
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨rows,(XORSAT.solve_eq_true_iff _).mpr ⟨a,visible⟩⟩,List.all_eq_true.mpr ?_⟩
  intro b used
  obtain ⟨h,listed,rfl⟩ := List.mem_map.mp used
  refine local_complete (fun r owned => width r (mem_local.mp owned).1) (small h listed) ⟨a,?_,?_⟩
  · apply (RankSearch.append_holds ..).mpr
    refine ⟨?_,fun e near => visible e (mem_local_eq.mp near).1⟩
    intro e eq
    obtain ⟨r,owned,rfl⟩ := List.mem_map.mp eq
    exact base _ (charted (List.mem_map_of_mem (mem_local.mp owned).1))
  · exact (models_iff ..).mpr (fun r owned => (models_iff ..).mp raw r (mem_local.mp owned).1)

#print axioms visible_sat
#print axioms component_sat_iff
#print axioms local_sound
#print axioms local_complete
#print axioms certified_sound
#print axioms complete_at_coupled_width

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.CoupledComponents

import ResidualColourNeighbourhoodBoundaryNAEAffineGuidePropagationDecision
import ResidualAffineParityBoardProjectionNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ResidualProduct

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board BoardSat)
open RankSearch (System Charted Guides)
open PhaseJoin.Cofactor
open TwoTerminal (Names localRows mem_local)
open TwoTerminal.SignedIncidence.Components (discover atSeed discover_mem seed_hit seed_catalogued
  catalogue_closed catalogue_ready)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection
  (projected projected_exact projected_scope projected_preserves)

set_option maxRecDepth 22500
set_option maxHeartbeats 6500000

def query (f : Formula) : Trim.Query := (f,f.distinctVars)
def groups (f : Formula) : List Names := discover (query f)

def visible (s : Board) : System := projected s.1 s.2.distinctVars

def marginal (s : Board) (h : Names) : System := projected s.1 h

def product (s : Board) : System := (groups s.2).flatMap (marginal s)

def independent (s : Board) : Bool :=
  (visible s).all (fun e => PhaseJoin.AffineWidthTwo.implies (product s,e))

def piece (s : Board) (h : Names) : Board := (marginal s h,localRows s.2 h)

def lift (b : Board) : Board := (chart b.2 ++ b.1,b.2)

def localBoard (s : Board) (h : Names) : Board := lift (piece s h)

def bundle (s : Board) : List Board := (groups s.2).map (piece s)

def ProductExact (s : Board) : Prop :=
  ∀ a : Assignment, (product s).Holds a ↔
    ∃ b : Assignment, s.1.Holds b ∧ ∀ v ∈ s.2.distinctVars, b v = a v

private theorem active_iff (f : Formula) (v : Nat) :
    v ∈ Blocks.active (query f) ↔ v ∈ f.distinctVars := by
  simp [query,Blocks.active]

theorem group_live {f : Formula} {h : Names} (listed : h ∈ groups f) : h ⊆ f.distinctVars :=
  fun v used => (active_iff f v).mp (Blocks.block_scope (discover_mem.mp listed) used)

private theorem group_cover {f : Formula} {v : Nat} (used : v ∈ f.distinctVars) :
    ∃ h ∈ groups f, v ∈ h := by
  have live := (active_iff f v).mpr used
  exact ⟨atSeed (query f) v,discover_mem.mpr (seed_catalogued live),seed_hit live⟩

private theorem group_overlap {f : Formula} {g h : Names} (inG : g ∈ groups f)
    (inH : h ∈ groups f) {v : Nat} (left : v ∈ g) (right : v ∈ h) : g = h :=
  Blocks.overlap_equal (catalogue_ready (query f)) (discover_mem.mp inG) (discover_mem.mp inH) left right

theorem row_lives_in_group {f : Formula} {h : Names} (listed : h ∈ groups f)
    {r : Row} (row : r ∈ localRows f h) {l : Lit} (seen : l ∈ r) : l.1 ∈ h := by
  have live : l.1 ∈ f.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_local.mp row).1,l.2,l.eta ▸ seen⟩)
  exact catalogue_closed (discover_mem.mp listed) r row l seen
    (Blocks.mem_active.mp ((active_iff f l.1).mpr live)).2

private theorem row_covered {f : Formula} {r : Row} (row : r ∈ f) (nonempty : r ≠ []) :
    ∃ h ∈ groups f, r ∈ localRows f h := by
  obtain ⟨l,seen⟩ := List.exists_mem_of_ne_nil r nonempty
  have live : l.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨r,row,l.2,l.eta ▸ seen⟩)
  obtain ⟨h,listed,touch⟩ := group_cover live
  exact ⟨h,listed,mem_local.mpr ⟨row,l,seen,touch⟩⟩

theorem independent_exact (s : Board) : independent s = true ↔ ProductExact s := by
  constructor
  · intro guard a
    constructor
    · intro glue
      apply (projected_exact s.1 s.2.distinctVars a).mp
      intro e used
      exact (PhaseJoin.AffineWidthTwo.implies_exact _ _).mp (List.all_eq_true.mp guard e used) a glue
    · rintro ⟨b,board,agrees⟩ e used
      obtain ⟨h,listed,localEq⟩ := List.mem_flatMap.mp used
      exact (projected_exact s.1 h a).mpr ⟨b,board,fun v inH => agrees v (group_live listed inH)⟩ e localEq
  · intro exactProduct
    apply List.all_eq_true.mpr
    intro e used
    apply (PhaseJoin.AffineWidthTwo.implies_exact _ _).mpr
    intro a glue
    exact (projected_exact s.1 s.2.distinctVars a).mpr ((exactProduct a).mp glue) e used

theorem local_of_charted_model {s : Board} {a : Assignment} (charted : Charted s)
    (model : FourBoundary.Affine.Joint.Holds s a) (h : Names) :
    FourBoundary.Affine.Joint.Holds (localBoard s h) a := by
  have raw : (localRows s.2 h).evalNAE a = true := (models_iff ..).mpr
    (fun r used => (models_iff ..).mp model.2 r (mem_local.mp used).1)
  refine ⟨(RankSearch.append_holds ..).mpr ⟨?_,projected_preserves model.1 h⟩,raw⟩
  intro e used
  obtain ⟨r,listed,rfl⟩ := List.mem_map.mp used
  exact model.1 _ (charted (List.mem_map_of_mem (mem_local.mp listed).1))

theorem glue_product {s : Board} (exactProduct : ProductExact s)
    (pick : Names → Assignment) (fits : ∀ h ∈ groups s.2, (marginal s h).Holds (pick h)) :
    ∃ b, s.1.Holds b ∧ ∀ h ∈ groups s.2, ∀ v ∈ h, b v = pick h v := by
  classical
  let locate (v : Nat) := ∃ h ∈ groups s.2, v ∈ h
  let across (v : Nat) : Bool := if q : locate v then pick q.choose v else false
  have agrees (h : Names) (listed : h ∈ groups s.2) (v : Nat) (inH : v ∈ h) :
      across v = pick h v := by
    have hit : locate v := ⟨h,listed,inH⟩
    unfold across
    rw [dite_eq_left hit,group_overlap hit.choose_spec.1 listed hit.choose_spec.2 inH]
  have glued : (product s).Holds across := by
    intro e used
    obtain ⟨h,listed,localEq⟩ := List.mem_flatMap.mp used
    have model := fits h listed e localEq
    have eq : e.vars.map across = e.vars.map (pick h) :=
      List.map_congr_left (fun v member => agrees h listed v (projected_scope e localEq member))
    simpa only [AffineEquation.Holds,eq] using model
  obtain ⟨b,board,same⟩ := (exactProduct across).mp glued
  exact ⟨b,board,fun h listed v inH => (same v (group_live listed inH)).trans (agrees h listed v inH)⟩

/-- The certificate checks that the product of the affine marginals is the
    entire residual relation, so local models can be selected independently. -/
theorem assemble {s : Board} (exactProduct : ProductExact s)
    (nonempty : ∀ r ∈ s.2, r ≠ [])
    (each : ∀ h ∈ groups s.2, BoardSat (localBoard s h)) : BoardSat s := by
  classical
  let pick (h : Names) : Assignment := if listed : h ∈ groups s.2 then (each h listed).choose else fun _ => false
  have fits (h : Names) (listed : h ∈ groups s.2) :
      FourBoundary.Affine.Joint.Holds (localBoard s h) (pick h) := by
    have eq : pick h = (each h listed).choose := by simp [pick,listed]
    rw [eq]
    exact (each h listed).choose_spec
  obtain ⟨b,board,same⟩ := glue_product exactProduct pick
    (fun h listed => ((RankSearch.append_holds ..).mp (fits h listed).1).2)
  refine ⟨b,board,(models_iff ..).mpr ?_⟩
  intro r used
  obtain ⟨h,listed,owned⟩ := row_covered used (nonempty r used)
  have raw := (models_iff ..).mp (fits h listed).2 r owned
  exact (PrefixAutarky.mix_congr (fun l seen => same h listed l.1 (row_lives_in_group listed owned seen))).mpr raw

theorem product_sat_iff {s : Board} (charted : Charted s) (test : independent s = true)
    (nonempty : ∀ r ∈ s.2,r ≠ []) :
    BoardSat s ↔ ∀ h ∈ groups s.2, BoardSat (localBoard s h) := by
  exact ⟨fun ⟨a,model⟩ h _ => ⟨a,local_of_charted_model charted model h⟩,
    assemble ((independent_exact s).mp test) nonempty⟩

def noEmpty (f : Formula) : Bool := f.all (fun r => !r.isEmpty)

def testBundle (k : Nat) (p : System × List Board) : Bool :=
  let joined := p.2.flatMap Prod.fst
  p.1.all (fun e => PhaseJoin.AffineWidthTwo.implies (joined,e)) &&
    p.2.all (fun b => RankSearch.check k (lift b))

def certified (k : Nat) (s : Board) : Bool :=
  noEmpty s.2 && testBundle k (visible s,bundle s)

theorem certified_def (k : Nat) (s : Board) :
    certified k s = (noEmpty s.2 && independent s &&
      (groups s.2).all (fun h => RankSearch.check k (localBoard s h))) := by
  simp [certified,testBundle,bundle,piece,independent,product,localBoard,
    List.flatMap_map,List.all_map,Function.comp_def,Bool.and_assoc]

def preprocess (k : Nat) (f : Formula) : Bool := certified k (Propagation.close (Propagation.init f))

private theorem no_empty_iff (f : Formula) : noEmpty f = true ↔ ∀ r ∈ f, r ≠ [] := by
  simp [noEmpty,List.all_eq_true,List.isEmpty_iff,Bool.eq_false_iff]

theorem certified_sound {k : Nat} {s : Board} (yes : certified k s = true) : BoardSat s := by
  rw [certified_def] at yes
  obtain ⟨flags,all⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨rows,test⟩ := Bool.and_eq_true_iff.mp flags
  refine assemble ((independent_exact s).mp test) ((no_empty_iff _).mp rows) ?_
  intro h listed
  obtain ⟨es,_,⟨a,model⟩,valid⟩ := RankSearch.check_sound k _ (List.all_eq_true.mp all h listed)
  exact ⟨a,((RankSearch.append_holds ..).mp model).2,valid a model⟩

theorem certified_complete {k : Nat} {s : Board} (width : ∀ r ∈ s.2,r.length ≤ 3)
    (legal : ∀ r ∈ s.2,r ≠ []) (test : independent s = true)
    (guides : ∀ h ∈ groups s.2, Guides k (localBoard s h)) : certified k s = true := by
  rw [certified_def]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(no_empty_iff _).mpr legal,test⟩,?_⟩
  apply List.all_eq_true.mpr
  intro h listed
  refine RankSearch.check_complete k _ (fun _ used => List.mem_append_left _ used) (fun r raw => ?_) (guides h listed)
  exact width r (mem_local.mp raw).1

theorem preprocess_sound {k : Nat} {f : Formula} (yes : preprocess k f = true) : f.NAESatisfiable := by
  obtain ⟨a,model⟩ := certified_sound yes
  exact ⟨a,((Propagation.close_exact (Propagation.init f) a).mp model).2⟩

#print axioms independent_exact
#print axioms glue_product
#print axioms assemble
#print axioms product_sat_iff
#print axioms certified_sound
#print axioms certified_complete
#print axioms preprocess_sound

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ResidualProduct

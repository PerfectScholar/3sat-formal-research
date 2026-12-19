import ResidualColourNeighbourhoodBoundaryNAEFiveBoundaryAuxCompile
import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointMixedAuxDecision

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary

open Cslib.Logic.PL Cslib.Complexity PhaseJoin.Cofactor
open TwoTerminal (localRows mem_local)
open TwoTerminal.SignedIncidence.Components (discover discover_mem catalogue_ready catalogue_closed)
open FourBoundary (privateNames mem_private)
open FourBoundary.Affine (Board BoardSat)
open FourBoundary.Affine.Joint (carrier localBoard footprint localEqs mem_local_eq eqs_agree)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)
open ClosedComponentSqueeze (assignments assignments_of_fits)
open SameScopeTrim (value)

set_option maxRecDepth 22000
set_option maxHeartbeats 7600000

abbrev Query := Board × Names
abbrev Arm := Board × Names

def hidden (q : Query) : Trim.Query :=
  (carrier q.1,(carrier q.1).distinctVars.filter fun x => !(q.2.contains x))

def regions (q : Query) : List Names := discover (hidden q)

def selected (q : Query) : List Names := (regions q).filter OneBoundary.fits

theorem hidden_exact (q : Query) (x : Nat) :
    x ∈ (hidden q).2 ↔ x ∈ (carrier q.1).distinctVars ∧ x ∉ q.2 := by
  simp [hidden]

theorem region_private {q : Query} {s : Names} (listed : s ∈ regions q) {x : Nat} (used : x ∈ s) :
    x ∈ (carrier q.1).vars ∧ x ∉ q.2 := by
  have active := Blocks.mem_active.mp (Blocks.block_scope (discover_mem.mp listed) used)
  exact ⟨CNF.mem_distinctVars.mp active.1,((hidden_exact q x).mp active.2).2⟩

theorem selected_private {q : Query} {ns : List Names} (known : ns ⊆ regions q) {x : Nat}
    (used : x ∈ privateNames ns) : x ∈ (carrier q.1).vars ∧ x ∉ q.2 := by
  obtain ⟨s,listed,inS⟩ := mem_private.mp used
  exact region_private (known listed) inS

theorem arm_names {q : Query} {s : Names} (listed : s ∈ regions q) {x : Nat}
    (used : x ∈ (localRows (carrier q.1) s).vars) : x ∈ q.2 ∨ x ∈ s := by
  by_cases pinned : x ∈ q.2
  · exact .inl pinned
  · obtain ⟨r,seen,b,hit⟩ := CNF.mem_vars.mp used
    have permit := (hidden_exact q x).mpr
      ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_local.mp seen).1,b,hit⟩),pinned⟩
    exact .inr (catalogue_closed (discover_mem.mp listed) r seen (x,b) hit permit)

theorem local_raw_names {q : Query} {s : Names} (seen : s ∈ regions q) {x : Nat}
    (used : x ∈ (localRows q.1.2 s).vars) : x ∈ q.2 ∨ x ∈ s := by
  apply arm_names seen
  obtain ⟨r,near,b,inRow⟩ := CNF.mem_vars.mp used
  obtain ⟨src,touched⟩ := mem_local.mp near
  exact CNF.mem_vars.mpr ⟨r,mem_local.mpr ⟨List.mem_append_left _ src,touched⟩,b,inRow⟩

theorem local_eq_names {q : Query} {s : Names} (seen : s ∈ regions q) {r : AffineEquation Nat}
    (used : r ∈ localEqs q.1.1 s) {x : Nat} (inRow : x ∈ r.vars) : x ∈ q.2 ∨ x ∈ s := by
  apply arm_names seen
  obtain ⟨src,v,hv,near⟩ := mem_local_eq.mp used
  have lifted : footprint r ∈ localRows (carrier q.1) s :=
    mem_local.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem src),(v,true),List.mem_map_of_mem hv,near⟩
  exact CNF.mem_vars.mpr ⟨footprint r,lifted,true,List.mem_map_of_mem inRow⟩

private theorem regions_agree {q : Query} {s t : Names} (hs : s ∈ regions q) (ht : t ∈ regions q)
    {x : Nat} (inS : x ∈ s) (inT : x ∈ t) : s = t :=
  Blocks.overlap_equal (catalogue_ready (hidden q)) (discover_mem.mp hs) (discover_mem.mp ht) inS inT

def Extends (s : Board) (xs : Names) (a : Nat → Bool) : Prop :=
  ∃ b : Nat → Bool, (∀ x ∉ xs, b x = a x) ∧ FourBoundary.Affine.Joint.Holds s b

theorem local_glue (q : Query) (ns : List Names) (known : ns ⊆ regions q) (a : Nat → Bool) :
    (∀ s ∈ ns, ∃ b : Nat → Bool, FourBoundary.Affine.Joint.Holds (localBoard q.1 s) b ∧ ∀ x ∈ q.2, b x = a x) ↔
      Extends (localBoard q.1 (privateNames ns)) (privateNames ns) a := by
  classical
  constructor
  · intro possible
    let chosen (s : Names) (hs : s ∈ ns) := (possible s hs).choose
    let result (x : Nat) := if h : ∃ s ∈ ns, x ∈ s then chosen h.choose h.choose_spec.1 x else a x
    have off (x : Nat) (outside : x ∉ privateNames ns) : result x = a x :=
      dite_eq_right (fun h => outside (mem_private.mpr h))
    have agrees (s : Names) (hs : s ∈ ns) (x : Nat) (live : x ∈ q.2 ∨ x ∈ s) :
        result x = chosen s hs x := by
      rcases live with atPort | inside
      · rw [off _ (fun visible => (selected_private known visible).2 atPort)]
        exact ((possible s hs).choose_spec.2 x atPort).symm
      · have loc : ∃ t ∈ ns, x ∈ t := ⟨s,hs,inside⟩
        have equal := regions_agree (known loc.choose_spec.1) (known hs) loc.choose_spec.2 inside
        change (if h : ∃ t ∈ ns, x ∈ t then chosen h.choose h.choose_spec.1 x else a x) = _
        rw [dite_eq_left loc]
        simp only [equal]
    refine ⟨result,off,?_,(CanonicalResidual.NAE.LowOccurrence.models_iff ..).mpr (fun r used => ?_)⟩
    · intro e used
      obtain ⟨src,x,hx,near⟩ := mem_local_eq.mp used
      obtain ⟨s,hs,inS⟩ := mem_private.mp near
      have there := mem_local_eq.mpr ⟨src,x,hx,inS⟩
      have valid : (localEqs q.1.1 s).Holds result :=
        (eqs_agree (fun r hr x hx => agrees s hs x (local_eq_names (known hs) hr hx))).mpr
          (possible s hs).choose_spec.1.1
      exact valid e there
    · obtain ⟨src,l,hl,near⟩ := mem_local.mp used
      obtain ⟨s,hs,inS⟩ := mem_private.mp near
      have valid : (localRows q.1.2 s).evalNAE result = true :=
        (CNF.evalNAE_congr (fun _ seen => agrees s hs _ (local_raw_names (known hs) seen))).trans
          (possible s hs).choose_spec.1.2
      exact (CanonicalResidual.NAE.LowOccurrence.models_iff ..).mp valid r (mem_local.mpr ⟨src,l,hl,inS⟩)
  · rintro ⟨b,off,⟨eqs,raw⟩⟩ s hs
    refine ⟨b,⟨?_,(CanonicalResidual.NAE.LowOccurrence.models_iff ..).mpr (fun r used => ?_)⟩,fun x pin => ?_⟩
    · intro e used
      obtain ⟨src,x,used,inS⟩ := mem_local_eq.mp used
      exact eqs e (mem_local_eq.mpr ⟨src,x,used,mem_private.mpr ⟨s,hs,inS⟩⟩)
    · obtain ⟨src,l,hl,inS⟩ := mem_local.mp used
      exact (CanonicalResidual.NAE.LowOccurrence.models_iff ..).mp raw r (mem_local.mpr ⟨src,l,hl,mem_private.mpr ⟨s,hs,inS⟩⟩)
    · exact off x (fun inside => (selected_private known inside).2 pin)

def portWord (anchor : Bool) (b : Phase) : List Bool :=
  [anchor,anchor ^^ b.1,anchor ^^ b.2.1,anchor ^^ b.2.2.1,anchor ^^ b.2.2.2]

theorem portWord_map {ports : Names} (five : ports.length = 5) (a : Nat → Bool) :
    portWord (a (pin ports 0)) (phase ports a) = ports.map a := by
  obtain ⟨i,ps,rfl,four⟩ := List.length_eq_succ_iff.mp five
  obtain ⟨j,ps,rfl,three⟩ := List.length_eq_succ_iff.mp four
  obtain ⟨k,ps,rfl,two⟩ := List.length_eq_succ_iff.mp three
  obtain ⟨l,ps,rfl,one⟩ := List.length_eq_succ_iff.mp two
  obtain ⟨m,ps,rfl,zero⟩ := List.length_eq_succ_iff.mp one
  have empty : ps = [] := List.length_eq_zero_iff.mp zero
  subst ps
  cases h : a i <;> simp [portWord,pin,phase,h]

def reference (ports : Names) (anchor : Bool) (b : Phase) (x : Nat) : Bool :=
  value ports (portWord anchor b) x

theorem reference_at_pins {ports : Names} (five : ports.length = 5) (a : Nat → Bool)
    {x : Nat} (listed : x ∈ ports) : reference ports (a (pin ports 0)) (phase ports a) x = a x := by
  rw [reference,portWord_map five]
  simp only [value,List.getElem?_map,List.getElem?_idxOf listed,Option.map_some,Option.getD_some]

def assignment (ports ns : Names) (anchor : Bool) (b : Phase) (word : List Bool) (x : Nat) : Bool :=
  if ports.contains x then reference ports anchor b x else value ns word x

def wordAccepts (ports : Names) (arm : Arm) (anchor : Bool) (b : Phase) (w : List Bool) : Bool :=
  FourBoundary.Affine.Joint.evalBoard arm.1 (assignment ports arm.2 anchor b w)

def armAccepts (ports : Names) (arm : Arm) (anchor : Bool) (b : Phase) : Bool :=
  (assignments 8 arm.2).any (wordAccepts ports arm anchor b)

theorem arm_accepts_exact {q : Query} {ns : Names} (seen : ns ∈ selected q) (anchor : Bool) (b : Phase) :
    armAccepts q.2 (localBoard q.1 ns,ns) anchor b = true ↔
      ∃ a : Nat → Bool, FourBoundary.Affine.Joint.Holds (localBoard q.1 ns) a ∧
        ∀ x ∈ q.2, a x = reference q.2 anchor b x := by
  have region := (List.mem_filter.mp seen).1
  have small := (List.mem_filter.mp seen).2
  constructor
  · intro yes
    obtain ⟨word,_,valid⟩ := List.any_eq_true.mp yes
    exact ⟨_,(FourBoundary.Affine.Joint.evalBoard_exact ..).mp valid,fun x atPin => by simp [assignment,atPin]⟩
  · rintro ⟨a,model,align⟩
    have agrees (x : Nat) (hit : x ∈ q.2 ∨ x ∈ ns) :
        assignment q.2 ns anchor b (ns.map a) x = a x := by
      rcases hit with atPin | inside
      · simp [assignment,atPin,← align x atPin]
      · have off : x ∉ q.2 := (region_private region inside).2
        simp only [assignment,List.contains_iff_mem,off,ite_false,value,List.getElem?_map,
          List.getElem?_idxOf inside,Option.map_some,Option.getD_some]
    apply List.any_eq_true.mpr
    refine ⟨ns.map a,?_,(FourBoundary.Affine.Joint.evalBoard_exact ..).mpr ⟨?_,?_⟩⟩
    · rw [assignments_of_fits (of_decide_eq_true small),mem_bitWords,List.length_map]
    · exact (eqs_agree (fun r used x hit => agrees x (local_eq_names region used hit))).mpr model.1
    · exact (CNF.evalNAE_congr (fun x used => agrees x (local_raw_names region used))).trans model.2

def prepare (s : Board) (ns : List Names) : List Arm := ns.map (fun part => (localBoard s part,part))

def permits (ports : Names) (arms : List Arm) (anchor : Bool) (b : Phase) : Bool :=
  arms.all (fun arm => armAccepts ports arm anchor b)

def table (ports : Names) (arms : List Arm) (anchor : Bool) : List Phase :=
  phaseBank.filter (permits ports arms anchor)

theorem table_projects {q : Query} (five : q.2.length = 5) (a : Nat → Bool) :
    phase q.2 a ∈ table q.2 (prepare q.1 (selected q)) (a (pin q.2 0)) ↔
      Extends (localBoard q.1 (privateNames (selected q))) (privateNames (selected q)) a := by
  rw [table,List.mem_filter,and_iff_right (mem_phaseBank _),permits,List.all_eq_true,prepare,List.forall_mem_map]
  have agree (x : Nat) (atPin : x ∈ q.2) := reference_at_pins five a atPin
  have check (s : Names) (seen : s ∈ selected q) :
      armAccepts q.2 (localBoard q.1 s,s) (a (pin q.2 0)) (phase q.2 a) = true ↔
        ∃ b : Nat → Bool, FourBoundary.Affine.Joint.Holds (localBoard q.1 s) b ∧ ∀ x ∈ q.2, b x = a x := by
    rw [arm_accepts_exact seen]
    constructor
    · rintro ⟨b,model,off⟩
      exact ⟨b,model,fun x atPin => (off x atPin).trans (agree x atPin)⟩
    · rintro ⟨b,model,off⟩
      exact ⟨b,model,fun x atPin => (off x atPin).trans (agree x atPin).symm⟩
  exact (forall_congr' (fun s => forall_congr' (fun seen => check s seen))).trans
    (local_glue q _ (fun _ seen => (List.mem_filter.mp seen).1) a)

#print axioms local_glue
#print axioms arm_accepts_exact
#print axioms table_projects

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary

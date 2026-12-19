import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineNative
import ResidualPhaseAffineProjectionNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open PhaseJoin.Cofactor
open TwoTerminal (Names localRows outsideRows mem_local mem_outside)
open CanonicalResidual.TwoTerminal.SignedIncidence.Components (discover_mem catalogue_ready)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)
open ClosedComponentSqueeze (assignments assignments_of_fits)
open SameScopeTrim (value)

set_option maxRecDepth 19500
set_option maxHeartbeats 7700000

def affineOnly (s : Board) : Names :=
  (XORSAT.labels s.1).filter (fun v => !(s.2.vars.contains v))

def normalize (s : Board) : Board := (AffineRows.project s.1 (affineOnly s),s.2)

def Holds (s : Board) (a : Nat → Bool) : Prop := s.1.Holds a ∧ s.2.evalNAE a = true

theorem normalize_exact (s : Board) (a : Nat → Bool) :
    Holds (normalize s) a ↔ ∃ b : Nat → Bool, (∀ x ∉ affineOnly s, b x = a x) ∧ Holds s b := by
  change (AffineRows.project s.1 (affineOnly s)).Holds a ∧ s.2.evalNAE a = true ↔ _
  rw [AffineRows.project_exact]
  have same (b : Nat → Bool) (off : ∀ x ∉ affineOnly s, b x = a x) : s.2.evalNAE b = s.2.evalNAE a :=
    CNF.evalNAE_congr fun x used => off x (by simp [affineOnly,used])
  constructor
  · rintro ⟨⟨b,off,eqs⟩,localGood⟩
    exact ⟨b,off,eqs,(same b off).trans localGood⟩
  · rintro ⟨b,off,eqs,localGood⟩
    exact ⟨⟨b,off,eqs⟩,(same b off).symm.trans localGood⟩

theorem normalize_sat (s : Board) : BoardSat (normalize s) ↔ BoardSat s := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,valid⟩ := (normalize_exact s a).mp model
    exact ⟨b,valid⟩
  · rintro ⟨b,model⟩
    exact ⟨b,(normalize_exact s b).mpr ⟨b,fun _ _ => rfl,model⟩⟩

theorem normalize_support {s : Board} {e : AffineEquation Nat} (used : e ∈ (normalize s).1) :
    e.vars ⊆ XORSAT.labels s.1 :=
  (AffineRows.project_board s.1 (affineOnly s) e used).subset

theorem normalize_labels {s : Board} {v : Nat} (used : v ∈ XORSAT.labels (normalize s).1) :
    v ∈ s.2.vars := by
  obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp used
  by_contra off
  have erased : v ∈ affineOnly s := by
    simp [affineOnly,normalize_support he hv,off]
  exact AffineRows.project_omits s.1 (affineOnly s) erased e he hv

def footprint (e : AffineEquation Nat) : Clause Nat := e.vars.map (fun x => (x,true))

def carrier (s : Board) : Formula := s.2 ++ s.1.map footprint

theorem carrier_vars {s : Board} {x : Nat} : x ∈ (carrier s).vars ↔ x ∈ s.2.vars ∨ x ∈ XORSAT.labels s.1 := by
  constructor
  · intro used
    obtain ⟨r,listed,b,hit⟩ := CNF.mem_vars.mp used
    rcases List.mem_append.mp listed with raw | eqs
    · exact .inl (CNF.mem_vars.mpr ⟨r,raw,b,hit⟩)
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp eqs
      obtain ⟨x',inE,same⟩ := List.mem_map.mp hit
      have eq : x' = x := congrArg Prod.fst same
      exact .inr (XORSAT.mem_labels.mpr ⟨e,he,eq ▸ inE⟩)
  · rintro (raw | tagged)
    · obtain ⟨r,listed,b,hit⟩ := CNF.mem_vars.mp raw
      exact CNF.mem_vars.mpr ⟨r,List.mem_append_left _ listed,b,hit⟩
    · obtain ⟨e,he,inE⟩ := XORSAT.mem_labels.mp tagged
      exact CNF.mem_vars.mpr ⟨footprint e,List.mem_append_right _ (List.mem_map_of_mem he),
        true,List.mem_map_of_mem inE⟩

def qry (j : Job) : Query := (carrier j.1,j.2)

def eqTouches (xs : Names) (e : AffineEquation Nat) : Bool :=
  e.vars.any (fun v => xs.contains v)

def localEqs (e : XORSAT.System) (xs : Names) : XORSAT.System := e.filter (eqTouches xs)

def outsideEqs (e : XORSAT.System) (xs : Names) : XORSAT.System :=
  e.filter (fun r => !(eqTouches xs r))

theorem mem_local_eq {e : XORSAT.System} {xs : Names} {r : AffineEquation Nat} :
    r ∈ localEqs e xs ↔ r ∈ e ∧ ∃ v ∈ r.vars,v ∈ xs := by
  simp [localEqs,eqTouches,List.any_eq_true]

theorem mem_outside_eq {e : XORSAT.System} {xs : Names} {r : AffineEquation Nat} :
    r ∈ outsideEqs e xs ↔ r ∈ e ∧ ∀ v ∈ r.vars,v ∉ xs := by
  simp [outsideEqs,eqTouches]

def localBoard (s : Board) (xs : Names) : Board := (localEqs s.1 xs,localRows s.2 xs)

def outsideBoard (s : Board) (xs : Names) : Board := (outsideEqs s.1 xs,outsideRows s.2 xs)

theorem board_split (s : Board) (xs : Names) (a : Nat → Bool) :
    Holds s a ↔ Holds (localBoard s xs) a ∧ Holds (outsideBoard s xs) a := by
  simp only [Holds,localBoard,outsideBoard,AffineSystem.Holds,models_iff]
  constructor
  · rintro ⟨eqs,raw⟩
    exact ⟨⟨fun e h => eqs e (mem_local_eq.mp h).1,fun r h => raw r (mem_local.mp h).1⟩,
      ⟨fun e h => eqs e (mem_outside_eq.mp h).1,fun r h => raw r (mem_outside.mp h).1⟩⟩
  · rintro ⟨⟨localEq,localRaw⟩,⟨farEq,farRaw⟩⟩
    constructor
    · intro e listed
      by_cases touches : ∃ v ∈ e.vars,v ∈ xs
      · exact localEq e (mem_local_eq.mpr ⟨listed,touches⟩)
      · exact farEq e (mem_outside_eq.mpr ⟨listed,fun v inEq inside => touches ⟨v,inEq,inside⟩⟩)
    · intro r listed
      by_cases touches : ∃ l ∈ r,l.1 ∈ xs
      · exact localRaw r (mem_local.mpr ⟨listed,touches⟩)
      · exact farRaw r (mem_outside.mpr ⟨listed,fun l inRow inside => touches ⟨l,inRow,inside⟩⟩)

theorem local_raw_names {j : Job} {s : Names} (seen : s ∈ regions (qry j)) {x : Nat}
    (used : x ∈ (localRows j.1.2 s).vars) : x ∈ pinNames j.2 ∨ x ∈ s := by
  apply arm_names seen
  obtain ⟨r,near,b,inRow⟩ := CNF.mem_vars.mp used
  obtain ⟨src,touched⟩ := mem_local.mp near
  exact CNF.mem_vars.mpr ⟨r,mem_local.mpr ⟨List.mem_append_left _ src,touched⟩,b,inRow⟩

theorem local_eq_names {j : Job} {s : Names} (seen : s ∈ regions (qry j)) {r : AffineEquation Nat}
    (used : r ∈ localEqs j.1.1 s) {x : Nat} (inRow : x ∈ r.vars) : x ∈ pinNames j.2 ∨ x ∈ s := by
  apply arm_names seen
  obtain ⟨src,v,hv,near⟩ := mem_local_eq.mp used
  have lifted : footprint r ∈ localRows (carrier j.1) s :=
    mem_local.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem src),(v,true),List.mem_map_of_mem hv,near⟩
  exact CNF.mem_vars.mpr ⟨footprint r,lifted,true,List.mem_map_of_mem inRow⟩

private theorem regions_agree {j : Job} {s t : Names} (hs : s ∈ regions (qry j)) (ht : t ∈ regions (qry j))
    {v : Nat} (inS : v ∈ s) (inT : v ∈ t) : s = t :=
  Blocks.overlap_equal (catalogue_ready (hidden (qry j))) (discover_mem.mp hs) (discover_mem.mp ht) inS inT

theorem eqs_agree {e : XORSAT.System} {a b : Nat → Bool}
    (same : ∀ r ∈ e, ∀ x ∈ r.vars, a x = b x) : e.Holds a ↔ e.Holds b := by
  apply forall_congr'
  intro r
  apply imp_congr_right
  intro used
  have equal := List.map_congr_left (same r used)
  simp only [AffineEquation.Holds,equal]

theorem outside_agrees {s : Board} {xs : Names} {a b : Nat → Bool} (off : ∀ x ∉ xs, b x = a x) :
    Holds (outsideBoard s xs) b ↔ Holds (outsideBoard s xs) a := by
  have eqSame : (outsideEqs s.1 xs).Holds b ↔ (outsideEqs s.1 xs).Holds a :=
    eqs_agree (fun r used x listed => off x ((mem_outside_eq.mp used).2 x listed))
  have rawSame : (outsideRows s.2 xs).evalNAE b = (outsideRows s.2 xs).evalNAE a := by
    apply CNF.evalNAE_congr
    intro x used
    obtain ⟨r,listed,c,inRow⟩ := CNF.mem_vars.mp used
    exact off x ((mem_outside.mp listed).2 (x,c) inRow)
  simp only [Holds,outsideBoard,eqSame,rawSame]

theorem local_glue (j : Job) (ns : List Names) (known : ns ⊆ regions (qry j)) (a : Nat → Bool) :
    (∀ s ∈ ns, ∃ b : Nat → Bool, Holds (localBoard j.1 s) b ∧ ∀ x ∈ pinNames j.2, b x = a x) ↔
      ∃ b : Nat → Bool, (∀ x ∉ privateNames ns, b x = a x) ∧ Holds (localBoard j.1 (privateNames ns)) b := by
  classical
  constructor
  · intro possible
    let chosen (s : Names) (hs : s ∈ ns) := (possible s hs).choose
    let result (x : Nat) := if h : ∃ s ∈ ns, x ∈ s then chosen h.choose h.choose_spec.1 x else a x
    have off (x : Nat) (outside : x ∉ privateNames ns) : result x = a x :=
      dite_eq_right (fun h => outside (mem_private.mpr h))
    have agrees (s : Names) (hs : s ∈ ns) (x : Nat) (live : x ∈ pinNames j.2 ∨ x ∈ s) :
        result x = chosen s hs x := by
      rcases live with atPort | inside
      · rw [off _ (fun visible => (selected_private known visible).2 atPort)]
        exact ((possible s hs).choose_spec.2 x atPort).symm
      · have loc : ∃ t ∈ ns, x ∈ t := ⟨s,hs,inside⟩
        have equal := regions_agree (known loc.choose_spec.1) (known hs) loc.choose_spec.2 inside
        change (if h : ∃ t ∈ ns, x ∈ t then chosen h.choose h.choose_spec.1 x else a x) = _
        rw [dite_eq_left loc]
        simp only [equal]
    refine ⟨result,off,?_,(models_iff ..).mpr (fun r used => ?_)⟩
    · intro e used
      obtain ⟨src,x,hx,near⟩ := mem_local_eq.mp used
      obtain ⟨s,hs,inS⟩ := mem_private.mp near
      have there := mem_local_eq.mpr ⟨src,x,hx,inS⟩
      have valid : (localEqs j.1.1 s).Holds result :=
        (eqs_agree (fun r hr x hx => agrees s hs x (local_eq_names (known hs) hr hx))).mpr
          (possible s hs).choose_spec.1.1
      exact valid e there
    · obtain ⟨src,l,hl,near⟩ := mem_local.mp used
      obtain ⟨s,hs,inS⟩ := mem_private.mp near
      have valid : (localRows j.1.2 s).evalNAE result = true :=
        (CNF.evalNAE_congr (fun x seen => agrees s hs x (local_raw_names (known hs) seen))).trans
          (possible s hs).choose_spec.1.2
      exact (models_iff ..).mp valid r (mem_local.mpr ⟨src,l,hl,inS⟩)
  · rintro ⟨b,off,⟨eqs,raw⟩⟩ s hs
    refine ⟨b,⟨?_,(models_iff ..).mpr (fun r used => ?_)⟩,fun x pin => ?_⟩
    · intro e used
      obtain ⟨src,x,used,inS⟩ := mem_local_eq.mp used
      exact eqs e (mem_local_eq.mpr ⟨src,x,used,mem_private.mpr ⟨s,hs,inS⟩⟩)
    · obtain ⟨src,l,hl,inS⟩ := mem_local.mp used
      exact (models_iff ..).mp raw r (mem_local.mpr ⟨src,l,hl,mem_private.mpr ⟨s,hs,inS⟩⟩)
    · exact off x (fun inside => (selected_private known inside).2 pin)

#print axioms normalize_exact
#print axioms normalize_sat
#print axioms normalize_labels
#print axioms carrier_vars
#print axioms board_split
#print axioms local_glue

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint

import ResidualColourNeighbourhoodBoundaryNAEAffineGuideBalancedSectionsNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceBackdoorNative

namespace CanonicalResidual.OrdinaryBalancedBackdoor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open TwoTerminal (Names localRows mem_local)
open TwoTerminal.SignedIncidence.Components (discover discover_mem seed_catalogued seed_hit atSeed catalogue_ready)
open CanonicalResidual.NAE.LowOccurrence (Formula Lit Row)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections
  (Verdict Section Cut Token value ask op sectionCode cutCode boards cutBoards)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor (attempt attempt_exact)

set_option maxRecDepth 23000
set_option maxHeartbeats 9500000

abbrev Packet := CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Board

def packet (f : Formula) : Packet := ([],f)

def Sat (p : Packet) : Prop := p.2.Satisfiable

def parts (f : Formula) : List Packet :=
  (ResidualProduct.groups f).map (fun h => packet (localRows f h))

private theorem active_iff (f : Formula) (v : Nat) :
    v ∈ PhaseJoin.Cofactor.Blocks.active (ResidualProduct.query f) ↔ v ∈ f.distinctVars := by
  simp [ResidualProduct.query,PhaseJoin.Cofactor.Blocks.active]

private theorem cover_name {f : Formula} {v : Nat} (used : v ∈ f.distinctVars) :
    ∃ h ∈ ResidualProduct.groups f,v ∈ h := by
  have active := (active_iff f v).mpr used
  exact ⟨atSeed (ResidualProduct.query f) v,discover_mem.mpr (seed_catalogued active),seed_hit active⟩

theorem same_group {f : Formula} {h g : Names} (hb : h ∈ ResidualProduct.groups f)
    (gb : g ∈ ResidualProduct.groups f) {v : Nat} (inside : v ∈ h) (there : v ∈ g) : h = g :=
  PhaseJoin.Cofactor.Blocks.overlap_equal (catalogue_ready (ResidualProduct.query f))
    (discover_mem.mp hb) (discover_mem.mp gb) inside there

theorem parts_exact {f : Formula} (nonempty : ∀ r ∈ f,r ≠ []) :
    f.Satisfiable ↔ ∀ b ∈ parts f,Sat b := by
  classical
  constructor
  · rintro ⟨a,model⟩ _ listed
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp listed
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (mem_local.mp hr).1)⟩
  · intro independent
    have localSat (h : Names) (listed : h ∈ ResidualProduct.groups f) :
        ∃ a : Nat → Bool,(localRows f h).eval a = true :=
      independent _ (List.mem_map_of_mem listed)
    let pick (h : Names) : Nat → Bool :=
      if hh : h ∈ ResidualProduct.groups f then (localSat h hh).choose else fun _ => false
    let locate (v : Nat) := ∃ h ∈ ResidualProduct.groups f,v ∈ h
    let a (v : Nat) := if p : locate v then pick p.choose v else false
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r (nonempty r hr)
    have live : l.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨r,hr,l.2,l.eta ▸ hl⟩)
    obtain ⟨h,listed,near⟩ := cover_name live
    have isLocal : r ∈ localRows f h := mem_local.mpr ⟨hr,l,hl,near⟩
    have model : (localRows f h).eval (pick h) = true := by
      simpa only [pick,dite_eq_left listed] using (localSat h listed).choose_spec
    have good := (CNF.eval_eq_true_iff ..).mp model r isLocal
    rw [← good]
    apply Clause.eval_congr
    intro m hm
    have here := ResidualProduct.row_lives_in_group listed isLocal hm
    have claimed : locate m.1 := ⟨h,listed,here⟩
    unfold a
    rw [dite_eq_left claimed,same_group claimed.choose_spec.1 listed claimed.choose_spec.2 here]

def separate (f : Formula) : Section :=
  if ResidualProduct.noEmpty f then some (parts f) else none

def restrictSection (p : Packet) (v : Nat) (b : Bool) : Section :=
  separate (p.2.restrict v b)

def cut (p : Packet) (v : Nat) : Cut :=
  (restrictSection p v false,restrictSection p v true)

def Fits : Section → Prop
  | none => False
  | some bs => ∀ b ∈ bs,Sat b

private theorem rows_legal (f : Formula) :
    ResidualProduct.noEmpty f = true ↔ ∀ r ∈ f,r ≠ [] := by
  simp [ResidualProduct.noEmpty,List.all_eq_true,List.isEmpty_iff,Bool.eq_false_iff]

theorem section_exact (f : Formula) : Fits (separate f) ↔ f.Satisfiable := by
  by_cases openRows : ResidualProduct.noEmpty f = true
  · simpa only [separate,openRows,ite_true,Fits] using (parts_exact ((rows_legal f).mp openRows)).symm
  · simp only [separate,ite_eq_right openRows,Fits,false_iff]
    rintro ⟨a,good⟩
    apply openRows
    apply (rows_legal f).mpr
    intro r hr empty
    subst r
    have impossible := (CNF.eval_eq_true_iff ..).mp good [] hr
    simp [Clause.eval_nil] at impossible

theorem cut_exact (p : Packet) (v : Nat) : Fits (cut p v).1 ∨ Fits (cut p v).2 ↔ Sat p :=
  (or_congr (section_exact _) (section_exact _)).trans (CNF.satisfiable_iff_restrict p.2 v).symm

theorem section_member {f : Formula} {b : Packet} (used : b ∈ boards (separate f)) :
    ∃ h ∈ ResidualProduct.groups f,b = packet (localRows f h) := by
  by_cases hc : ResidualProduct.noEmpty f = true
  · obtain ⟨h,listed,eq⟩ := List.mem_map.mp (show b ∈ parts f from by simpa [separate,hc,boards] using used)
    exact ⟨h,listed,eq.symm⟩
  · simp [separate,hc,boards] at used

theorem restrict_size (f : Formula) (v : Nat) (b : Bool) :
    (encCNF (f.restrict v b)).length ≤ (encCNF f).length :=
  (length_encList_map_le _ _ fun _ _ => length_encList_sublist _ List.filter_sublist).trans
    (length_encList_sublist _ List.filter_sublist)

theorem piece_size {f : Formula} {b : Packet} (used : b ∈ boards (separate f)) :
    b.1 = [] ∧ (encCNF b.2).length ≤ (encCNF f).length := by
  obtain ⟨h,_,rfl⟩ := section_member used
  exact ⟨rfl,length_encList_sublist (encClause encNat) List.filter_sublist⟩

def size (b : Packet) : Nat := b.2.distinctVars.length

def budget (b : Packet) : Nat := 8 * max 1 (size b * size b)

def balanced (p : Packet) (c : Cut) : Bool := (cutBoards c).all (fun b => decide (2*size b ≤ size p))

def choose (p : Packet) : Option Nat := p.2.distinctVars.find? (fun v => balanced p (cut p v))

theorem choose_exact {p : Packet} {v : Nat} (found : choose p = some v) :
    v ∈ p.2.distinctVars ∧ ∀ b ∈ cutBoards (cut p v),2*size b ≤ size p := by
  have ok := List.find?_some (p := fun v => balanced p (cut p v)) found
  exact ⟨List.mem_of_find?_eq_some found,fun b hb => of_decide_eq_true (List.all_eq_true.mp ok b hb)⟩

def leaf (p : Packet) : Verdict := attempt p.2

theorem leaf_exact {p : Packet} {b : Bool} (found : leaf p = some b) : b = true ↔ Sat p :=
  attempt_exact found

#print axioms parts_exact
#print axioms section_exact
#print axioms cut_exact
#print axioms restrict_size
#print axioms piece_size
#print axioms choose_exact
#print axioms leaf_exact

end CanonicalResidual.OrdinaryBalancedBackdoor

import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullPairNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Pair

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
open TallyBank (ValidState)
open Period (Mask)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open Periods (linear)
set_option maxHeartbeats 2200000

def invariant (cap : Nat) (r q : TallyRow) (anchor m : Mask) : Prop :=
  ∀ a : Nat→Bool,Direction.Holds a r→Direction.Holds a q→
    linear (visible (pack cap r q) m) a=linear (visible (pack cap r q) m) anchor.contains

theorem invariant_exact (cap : Nat) (r q : TallyRow) (rv : TallyProject.Valid cap r) (qv : TallyProject.Valid cap q)
    (anchor m : Mask) : Constant (pack cap r q) anchor m↔invariant cap r q anchor m := by
  rw [constant_exact]
  constructor
  · intro h a hr hq
    exact h a ((pack_exact cap r q rv qv a).mpr ⟨hr,hq⟩)
  · intro h a both
    obtain ⟨hr,hq⟩ := (pack_exact cap r q rv qv a).mp both
    exact h a hr hq

theorem all_affine_exact (cap : Nat) (r q : TallyRow) (rv : TallyProject.Valid cap r) (qv : TallyProject.Valid cap q)
    (anchor : Mask) (a : Nat→Bool) :
    (signed (hull (budget cap) (pack cap r q) anchor) anchor).Holds a↔
      ∀ m : Mask,invariant cap r q anchor m→linear (visible (pack cap r q) m) a=linear (visible (pack cap r q) m) anchor.contains := by
  rw [hull_exact _ _ _ (pack_valid cap r q rv qv)]
  apply forall_congr'
  intro m
  rw [invariant_exact cap r q rv qv anchor m]

def constraints (cap : Nat) (r q : TallyRow) : Equations :=
  let packed := pack cap r q
  match initial (budget cap) packed with
  | none=>[⟨[],true⟩]
  | some anchor=>signed (hull (budget cap) packed anchor) anchor

theorem constraints_sound (cap : Nat) (r q : TallyRow) (rv : TallyProject.Valid cap r) (qv : TallyProject.Valid cap q)
    (a : Nat→Bool) (hr : Direction.Holds a r) (hq : Direction.Holds a q) : (constraints cap r q).Holds a := by
  let p := pack cap r q
  have valid := pack_valid cap r q rv qv
  have fit := (pack_exact cap r q rv qv a).mpr ⟨hr,hq⟩
  cases h : initial (budget cap) p with
  | none => exact False.elim (((initial_none _ _ valid).mp h) ⟨a,fit⟩)
  | some anchor =>
    have yes := hull_sound (budget cap) p anchor valid a fit
    simpa [constraints,p,h] using yes

theorem constraints_empty (cap : Nat) (r q : TallyRow) (rv : TallyProject.Valid cap r) (qv : TallyProject.Valid cap q)
    (noModel : ¬∃ a,Direction.Holds a r ∧ Direction.Holds a q) :
    constraints cap r q=[⟨[],true⟩] := by
  have empty : initial (budget cap) (pack cap r q)=none :=
    (initial_none _ _ (pack_valid cap r q rv qv)).mpr
      (fun ⟨a,fit⟩=>noModel ⟨a,(pack_exact cap r q rv qv a).mp fit⟩)
  simp [constraints,empty]

theorem constraints_complete (cap : Nat) (r q : TallyRow) (rv : TallyProject.Valid cap r) (qv : TallyProject.Valid cap q)
    (a : Nat→Bool) (fit : (constraints cap r q).Holds a) :
    ∀ anchor : Mask,initial (budget cap) (pack cap r q)=some anchor→
      ∀ m : Mask,invariant cap r q anchor m→linear (visible (pack cap r q) m) a=linear (visible (pack cap r q) m) anchor.contains := by
  intro anchor live
  have yes : (signed (hull (budget cap) (pack cap r q) anchor) anchor).Holds a := by
    simpa [constraints,live] using fit
  exact (all_affine_exact cap r q rv qv anchor a).mp yes

def pairBoard (cap : Nat) (s : TallyState) : Equations :=
  (CliqueBalance.pairs s.2).flatMap fun p=>constraints cap p.1 p.2

def strengthen (cap : Nat) (s : TallyState) : TallyState := (s.1++pairBoard cap s,s.2)

theorem pair_board_sound (cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool)
    (fit : Direction.Models s a) : (pairBoard cap s).Holds a := by
  intro e em
  obtain ⟨p,pm,inside⟩ := List.mem_flatMap.mp em
  have mem := JointShadow.pair_members s.2 p pm
  exact constraints_sound cap p.1 p.2 (valid p.1 mem.1) (valid p.2 mem.2) a (fit.2 p.1 mem.1) (fit.2 p.2 mem.2) e inside

theorem strengthen_exact (cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool) :
    Direction.Models (strengthen cap s) a↔Direction.Models s a := by
  constructor
  · intro fit
    exact ⟨((AffineRelativeBasis.holds_append _ _ _).mp fit.1).1,fit.2⟩
  · intro fit
    exact ⟨(AffineRelativeBasis.holds_append _ _ _).mpr ⟨fit.1,pair_board_sound cap s valid a fit⟩,fit.2⟩

theorem strengthen_valid (cap : Nat) (s : TallyState) (valid : ValidState cap s) : ValidState cap (strengthen cap s) := valid

def solvePair (k cap : Nat) (s : TallyState) : Option Bool := Shared.solve k cap (strengthen cap s)

theorem solve_pair_exact (k cap : Nat) (s : TallyState) (valid : ValidState cap s) (b : Bool)
    (hit : solvePair k cap s=some b) : b=true↔∃ a,Direction.Models s a :=
  (Shared.solve_exact k cap _ b (strengthen_valid cap s valid) hit).trans
    (exists_congr (strengthen_exact cap s valid))

def solve (k cap : Nat) (s : TallyState) : Option Bool :=
  (solvePair k cap s).orElse (fun _=>Shared.solve k cap s)

theorem solve_exact (k cap : Nat) (s : TallyState) (valid : ValidState cap s) (b : Bool)
    (hit : solve k cap s=some b) : b=true↔∃ a,Direction.Models s a := by
  cases h : solvePair k cap s with
  | none => exact Shared.solve_exact k cap s b valid (by simpa [solve,h] using hit)
  | some c =>
    have eq : c=b := by simpa [solve,h] using hit
    subst c
    exact solve_pair_exact k cap s valid b h

#print axioms invariant_exact
#print axioms all_affine_exact
#print axioms constraints_sound
#print axioms constraints_empty
#print axioms constraints_complete
#print axioms strengthen_exact
#print axioms solve_pair_exact
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Pair

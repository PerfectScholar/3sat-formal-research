import ResidualSilentPivotCompact
import ResidualSilentPivotNative
import ResidualSignedPacketClosureNative

namespace CanonicalResidual.SilentPivot.Compact

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxHeartbeats 1000000

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev S := encPair C L
private abbrev X := encPair C R
private abbrev Y := encPair C C

theorem missed_poly : ComputableInPolyTime missed S (encOption R) := by
  let outer := fst S R
  have test : ComputableInPolyTime (fun p : Scan × ClauseRow => !(p.2.contains p.1.2)) (encPair S R) B :=
    bool_not.comp (contains (snd S R) outer.snd')
  exact findWithInput (test := fun (p : Scan) r => !(r.contains p.2)) (fst C L) test

private theorem extend_poly : ComputableInPolyTime extend S C := by
  let first := snd C L
  let singleton := cons' (cons' first (const [])) (const [])
  have pair : ComputableInPolyTime (fun a : (Scan × ClauseRow) × Lit => [a.1.1.2,a.2])
      (encPair (encPair S R) L) R := by
    let ctx := fst (encPair S R) L
    exact cons' ctx.fst'.snd' (cons' (snd (encPair S R) L) (const []))
  have rest := mapWithInput (f := fun (p : Scan × ClauseRow) l => [p.1.2,l]) (snd S R) pair
  exact optionElimWithInput (body := fun (p : Scan) r => r.map (fun l => [p.2,l]))
    missed_poly singleton rest

private theorem options_poly : ComputableInPolyTime options C C := by
  have seed : ComputableInPolyTime (fun rows : CNF Nat => rows.headD []) (encList R) R := headD (encA := R) []
  have work : ComputableInPolyTime (fun rows : CNF Nat => (rows.headD []).flatMap (fun x => extend (rows,x)))
      C (encList R) := flatMapWithInput (encA := L) (encB := R)
        (f := fun (rows : CNF Nat) x => extend (rows,x)) seed extend_poly
  apply ((listIsEmpty' R).ite (const ([[]] : CNF Nat)) work).of_enc_eq
  rintro (_ | ⟨r,rs⟩) <;> rfl

private theorem hits_poly : ComputableInPolyTime (fun p : ClauseRow × ClauseRow => hits p.1 p.2)
    (encPair R R) B := by
  let outer := fst (encPair R R) L
  exact anyWithInput (test := fun (p : ClauseRow × ClauseRow) l => p.1.contains l) (snd R R)
    (contains outer.fst' (snd (encPair R R) L))

theorem covers_poly : ComputableInPolyTime (fun p : CNF Nat × ClauseRow => covers p.1 p.2) X B := by
  let outer := fst X R
  exact allWithInput (test := fun (p : CNF Nat × ClauseRow) r => hits p.2 r) (fst C R)
    (hits_poly.comp (outer.snd'.prod (snd X R)))

theorem compile_poly : ComputableInPolyTime compile C C :=
  filterWithInput (test := fun (rows : CNF Nat) c => covers rows c) options_poly covers_poly

theorem accepts_poly :
    ComputableInPolyTime (fun p : CNF Nat × ClauseRow => accepts p.1 p.2) X B := by
  let outer := fst X R
  let data := (fst (encPair X R) L).fst'.snd'
  have subset : ComputableInPolyTime (fun p : (CNF Nat × ClauseRow) × ClauseRow =>
      p.2.all p.1.2.contains) (encPair X R) B :=
    allWithInput (test := fun (p : (CNF Nat × ClauseRow) × ClauseRow) l => p.1.2.contains l)
      (snd X R) (contains data (snd (encPair X R) L))
  exact anyWithInput (test := fun (p : CNF Nat × ClauseRow) c => c.all p.2.contains) (fst C R) subset

private theorem verifyAll_poly : ComputableInPolyTime verifyAll Y B := by
  let outer := fst Y R
  have negate : ComputableInPolyTime Std.Sat.Literal.negate L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  have test : ComputableInPolyTime
      (fun p : Sides × ClauseRow => accepts p.1.1 (p.2.map Std.Sat.Literal.negate)) (encPair Y R) B :=
    accepts_poly.comp (outer.fst'.prod ((map negate).comp (snd Y R)))
  exact allWithInput (test := fun (p : Sides) r => accepts p.1 (r.map Std.Sat.Literal.negate)) (snd C C) test

theorem check_poly : ComputableInPolyTime check Y B := by
  have cap : ComputableInPolyTime bounded C B := computableInPolyTime_all_length_le 2
  let ready := bool_and' (cap.comp (fst C C)) (cap.comp (snd C C))
  let lookup := verifyAll_poly.comp ((compile_poly.comp (fst C C)).prod (snd C C))
  exact ready.ite lookup SilentPivot.allTautology_poly

theorem safe_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => safe p.1 p.2) (encPair C N) B :=
  check_poly.comp ((SilentPivot.fragments_poly true).prod (SilentPivot.fragments_poly false))

theorem step_poly : ComputableInPolyTime step C C := by
  have choose : ComputableInPolyTime candidates C (encList N) :=
    filterWithInput (test := fun (f : CNF Nat) v => safe f v) (CNF.computableInPolyTime_distinctVars N) safe_poly
  exact UniformAutarky.erase_poly.comp ((id' (encIn := C)).prod choose)

theorem closure_poly : ComputableInPolyTime closure C C :=
  iterate (length_list R) id' step_poly PolyBounded.self (fun f i _ =>
    length_encList_sublist R (by simpa only [step_eq] using SilentPivot.rounds_sublist f i))

def prepare (f : CNF Nat) : CNF Nat := closure (SignedPacket.Closure.finish f)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable :=
  (closure_sat _).trans (SignedPacket.Closure.finish_sat f)

def solve (f : CNF Nat) : Option Bool := SignedPacket.decideNarrow (prepare f)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable :=
  (SignedPacket.decideNarrow_exact hit).trans (prepare_sat f)

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  SignedPacket.decideNarrow_poly.comp (closure_poly.comp SignedPacket.Closure.finish_poly)

theorem extends_packet_closure {f : CNF Nat} {b : Bool}
    (old : SignedPacket.Closure.solve f = some b) : solve f = some b := by
  have small := SignedPacket.decideNarrow_width old
  have retained : prepare f ⊆ SignedPacket.Closure.finish f := by
    rw [prepare,closure_eq,SilentPivot.closure]
    exact (SilentPivot.rounds_sublist _ _).subset
  have ready : ClauseMinimum.narrow (prepare f) = true :=
    (ClauseMinimum.narrow_exact _).mpr fun r used => small r (retained used)
  have new : solve f = some (TwoSAT.solve (prepare f)) := by simp [solve,SignedPacket.decideNarrow,ready]
  have equal := (solve_exact new).trans (SignedPacket.Closure.solve_exact old).symm
  exact new.trans (congrArg some (Bool.eq_iff_iff.mpr equal))

def solvePinned : CNF Nat × ClauseRow → Option Bool := LinearTwoPinMinimum.AnchoredChain.afterUnit solve

theorem solvePinned_exact {f : CNF Nat} {ps : ClauseRow} {b : Bool} (hit : solvePinned (f,ps) = some b) :
    b = true ↔ (f.restrictList ps).Satisfiable :=
  LinearTwoPinMinimum.AnchoredChain.afterUnit_exact (fun h => solve_exact h) hit

theorem solvePinned_poly : ComputableInPolyTime solvePinned (encPair C R) (encOption B) :=
  LinearTwoPinMinimum.AnchoredChain.afterUnit_poly solve_poly

end CanonicalResidual.SilentPivot.Compact

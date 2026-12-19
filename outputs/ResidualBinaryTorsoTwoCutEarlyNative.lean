import ResidualBinaryTorsoTwoCutEarly
import ResidualBinaryTorsoTwoCutActual

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.Early

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor
open Articulation.Contraction
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator (either_poly)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev E := encPair N N
private abbrev Q := encPair C E
private abbrev O := encOption encBool
private abbrev OP := encPair O O
private abbrev P := encPair OP OP
private abbrev D := encPair C (encList C)
private abbrev R := encPair E D
private abbrev W := encPair (encPair E P) C

set_option maxHeartbeats 1900000

theorem value_poly (b : Bits) : ComputableInPolyTime (valueAt b) P O := by
  obtain ⟨x,y⟩ := b
  cases x <;> cases y
  · exact (fst OP OP).fst'
  · exact (fst OP OP).snd'
  · exact (snd OP OP).fst'
  · exact (snd OP OP).snd'

theorem phase_poly (b : Bits) :
    ComputableInPolyTime (fun p : Query => phase p.2 p.1 b) Q O := by
  let pins := snd C E
  let first := cons' (pins.fst'.prod (const b.1 (encOut := encBool))) (const ([] : Clause Nat))
  let second := cons' (pins.snd'.prod (const b.2 (encOut := encBool))) (const ([] : Clause Nat))
  exact Sweep.solve_poly.comp (cons' first (cons' second (fst C E)))

theorem both_poly : ComputableInPolyTime (fun p => both p.1 p.2) OP O := by
  let left := fst O O
  let right := snd O O
  let no := const (some false) (encIn := OP) (encOut := O)
  let yes := const (some true) (encIn := OP) (encOut := O)
  exact (bool_or' (beq left no) (beq right no)).ite no
    ((bool_and' (beq left yes) (beq right yes)).ite yes (const none))

private theorem stepCell_poly (b : Bits) :
    ComputableInPolyTime (fun w : (Pins × Profile) × CNF Nat =>
      lane (valueAt b w.1.2) (fun _ => phase w.1.1 w.2 b)) W O := by
  let input := fst (encPair E P) C
  let current := (value_poly b).comp input.snd'
  let reply := (phase_poly b).comp ((snd (encPair E P) C).prod input.fst')
  let no := const (some false) (encIn := W) (encOut := O)
  exact (beq current no).ite no (both_poly.comp (current.prod reply))

theorem advance_poly : ComputableInPolyTime
    (fun w : (Pins × Profile) × CNF Nat => advance (phase w.1.1) w.1.2 w.2) W P :=
  ((stepCell_poly (false,false)).prod (stepCell_poly (false,true))).prod
    ((stepCell_poly (true,false)).prod (stepCell_poly (true,true)))

private theorem test_poly (b : Bits) :
    ComputableInPolyTime (fun w : Pins × (CNF Nat × List (CNF Nat)) =>
      some (w.2.1.eval (assignment w.1 b))) R O := by
  let header := (snd E D).fst'
  let arg := fst R N
  let name := snd R N
  let bit := (beq name arg.fst'.fst').ite (const b.1 (encOut := encBool)) (const b.2 (encOut := encBool))
  have test := CNF.computableInPolyTime_eval
    (σ := fun (w : Pins × (CNF Nat × List (CNF Nat))) v => assignment w.1 b v) header bit
  exact (optionSome encBool).comp test

theorem start_poly : ComputableInPolyTime
    (fun w : Pins × (CNF Nat × List (CNF Nat)) => start (fun b => w.2.1.eval (assignment w.1 b))) R P :=
  ((test_poly (false,false)).prod (test_poly (false,true))).prod
    ((test_poly (true,false)).prod (test_poly (true,true)))

theorem table_size (p : Profile) : (P p).length ≤ 40 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := p
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    rcases c with _ | (_ | _) <;> rcases d with _ | (_ | _) <;> decide

theorem finish_poly : ComputableInPolyTime
    (fun w : Pins × (CNF Nat × List (CNF Nat)) => finish w.1 w.2) R P :=
  foldlWith (step := fun pins => advance (phase pins))
    (fst E D) (snd E D).snd' start_poly advance_poly (.const 40)
    (fun _ _ _ => table_size _)

theorem prepare_poly : ComputableInPolyTime prepare Q D := TwoCut.guard_poly.prod TwoCut.arms_poly

attribute [local irreducible] finish prepare ComputableInPolyTime encPair encList in
theorem inspect_poly : ComputableInPolyTime inspect Q P := by
  have ready : ComputableInPolyTime (fun q : Query => (q.2,prepare q)) Q R :=
    (snd C E).prod prepare_poly
  exact finish_poly.comp ready

attribute [local irreducible] inspect ComputableInPolyTime encPair encList in
theorem tryPins_poly : ComputableInPolyTime tryPins Q O := by
  let pins := snd C E
  let cell := value_poly
  have values := cons' (cell (false,false)) (cons' (cell (false,true))
    (cons' (cell (true,false)) (cons' (cell (true,true)) (const [] (encOut := encList O)))))
  exact (beq pins.fst' pins.snd').ite (const none) (either_poly.comp (values.comp inspect_poly))

theorem find_bind {A B : Type} (xs : List A) (f : A → Option B) :
    (xs.find? (fun x => (f x).isSome)).bind f = xs.findSome? f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp_all

theorem attempt_poly : ComputableInPolyTime attempt C O := by
  let trial := fun (f : CNF Nat) e => tryPins (f,e)
  have pick := findWithInput (test := fun f e => (trial f e).isSome)
    TwoCut.candidates_poly (optionIsSome tryPins_poly)
  have result := optionElimWithInput (body := trial) pick (const none) tryPins_poly
  apply result.of_enc_eq
  intro f
  rw [attempt,← find_bind]
  cases ((candidates f).find? (fun e => (tryPins (f,e)).isSome)) <;> rfl

def onFixed (f : CNF Nat) : Option Bool := (Sweep.direct f).orElse (fun _ => attempt f)

def solve (f : CNF Nat) : Option Bool := (Sweep.direct f).orElse (fun _ => onFixed (Sweep.run f))

theorem solve_eq (f : CNF Nat) : solve f = TwoCut.solve f := by
  simp only [solve,TwoCut.solve,onFixed,TwoCut.onFixed,attempt_eq]

theorem solve_exact {f : CNF Nat} {b : Bool} (h : solve f = some b) : b = true ↔ f.Satisfiable :=
  TwoCut.solve_exact ((solve_eq f).symm.trans h)

theorem solve_total {f : CNF Nat} (wide : ∀ r ∈ f, r.length ≤ 3) (cover : TwoCut.Coverage f) :
    ∃ b, solve f = some b := by
  rw [solve_eq]
  exact TwoCut.solve_total wide cover

theorem solve_poly : ComputableInPolyTime solve C O :=
  Mixed.orElse_poly Sweep.direct_poly ((Mixed.orElse_poly Sweep.direct_poly attempt_poly).comp Sweep.run_poly)

end CanonicalResidual.BinaryTorsoPath.TwoCut.Early

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Padding (Gadget)

def withEarlyTwoCut (g : Gadget) (f : CNF Nat) : Option Bool :=
  (hardCoveringResult g f).orElse (fun _ => BinaryTorsoPath.TwoCut.Early.solve (directHardResidual g f))

theorem early_two_cut_eq (g : Gadget) (f : CNF Nat) : withEarlyTwoCut g f = withTwoCut g f := by
  simp only [withEarlyTwoCut,withTwoCut,BinaryTorsoPath.TwoCut.Early.solve_eq]

attribute [local irreducible] hardCoveringResult directHardResidual BinaryTorsoPath.TwoCut.Early.solve
  ComputableInPolyTime encList encPair in
theorem early_two_cut_poly (g : Gadget) :
    ComputableInPolyTime (withEarlyTwoCut g) encCNF (encOption encBool) :=
  BinaryTorsoPath.Mixed.orElse_poly (hard_covering_result_poly g)
    (ComputableInPolyTime.comp BinaryTorsoPath.TwoCut.Early.solve_poly (hard_table_poly g))

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage

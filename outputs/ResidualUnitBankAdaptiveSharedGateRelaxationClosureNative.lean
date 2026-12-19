import ResidualUnitBankAdaptiveSharedGateRelaxationClosureSweep

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryRelaxation (Record Snapshot grow)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 550000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev K := encList N
private abbrev KS := encList K
private abbrev F := encPair C C
private abbrev T := encPair F F
private abbrev P := encPair (encPair O O) (encPair O O)
private abbrev E := encPair N N
private abbrev Q := encPair C E
private abbrev Ent := encPair K (encPair C T)
private abbrev Scr := encPair Ent P
private abbrev ES := encList Scr
private abbrev R := encPair E (encPair ES P)
private abbrev RS := encList R
private abbrev S := encPair C RS
private abbrev Rep := encPair P KS
private abbrev Out := encPair Rep C

abbrev Work := CNF Nat × Snapshot
private abbrev W := encPair C S

def advance (p : Work) : Work := (p.1,expand p.1 p.2)

theorem advance_rounds (f : CNF Nat) (s : Snapshot) (k : Nat) :
    advance^[k] (f,s) = (f,(expand f)^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']; rfl

private abbrev rowBudget (f : CNF Nat) : Nat :=
  let n := (C f).length
  n + WidthThreeProjection.inventory (2*n) * (24*n+31)

private def workBudget (f : CNF Nat) : Nat :=
  2*(C f).length + 1 + (2*rowBudget f + 1 + (RS (BinaryCells.records f)).length)

private theorem work_budget_poly : PolyBounded (fun f : CNF Nat => (C f).length) workBudget := by
  have rows := SymbolicBlock.storage_poly
  have table := BinaryCells.records_poly.polyBounded_length
  exact (((PolyBounded.const 2).mul PolyBounded.self).add (PolyBounded.const 1)).add
    ((((PolyBounded.const 2).mul rows).add (PolyBounded.const 1)).add table)

private theorem work_bound (f : CNF Nat) (k : Nat) :
    (W (advance^[k] (f,BinaryCells.snapshot f))).length ≤ workBudget f := by
  rw [advance_rounds]
  let s := (expand f)^[k] (BinaryCells.snapshot f)
  have shape := rounds_shape f k
  have rows : (C s.1).length ≤ rowBudget f :=
    SymbolicBlock.storage_of_shape shape.2.2 (.inr ⟨shape.1,fun c hc => (shape.2.1 c hc).trans (Nat.le_succ 2)⟩)
  have table : s.2 = BinaryCells.records f :=
    (rounds_scope f (BinaryCells.snapshot f) (List.nodup_dedup _) k).1
  change ((encPair C (encPair C RS)) (f,s)).length ≤ _
  rw [length_encPair,length_encPair,table,workBudget]
  change 2*(C f).length + 1 + (2*(C s.1).length + 1 + (RS (BinaryCells.records f)).length) ≤
    2*(C f).length + 1 + (2*rowBudget f + 1 + (RS (BinaryCells.records f)).length)
  omega

theorem advance_poly : ComputableInPolyTime advance W W := by
  let s := snd C S
  have next := (AutarkyProfile.dedup_poly BatchBinary.encRow).comp
    (listAppend' BinaryRelaxation.additions_poly s.fst')
  exact (fst C S).prod (next.prod s.snd')

private theorem fuel_poly : ComputableInPolyTime (fun f => fuel (BinaryCells.snapshot f)) C encUnary :=
  unary_mul' (const 4) ((length_list R).comp (BinaryCells.snapshot_poly.snd'))

theorem snapshot_poly : ComputableInPolyTime snapshot C S := by
  have start : ComputableInPolyTime (fun f : CNF Nat => (f,BinaryCells.snapshot f)) C W :=
    id'.prod BinaryCells.snapshot_poly
  have run : ComputableInPolyTime (fun f : CNF Nat =>
      advance^[fuel (BinaryCells.snapshot f)] (f,BinaryCells.snapshot f)) C W :=
    iterate fuel_poly start advance_poly work_budget_poly (fun f k _ => work_bound f k)
  have projected : ComputableInPolyTime (fun f : CNF Nat =>
      (advance^[fuel (BinaryCells.snapshot f)] (f,BinaryCells.snapshot f)).2) C S := (snd C S).comp run
  have checked (f : CNF Nat) : (advance^[fuel (BinaryCells.snapshot f)] (f,BinaryCells.snapshot f)).2 = snapshot f :=
    congrArg Prod.snd (advance_rounds f (BinaryCells.snapshot f) _)
  exact projected.of_enc_eq (g := snapshot) (fun f => congrArg S (checked f).symm)

private theorem offer_poly : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Record => offer p.1.1 p.1.2 p.2)
    (encPair (encPair C C) R) (encOption Out) := by
  let source := fst (encPair C C) R
  let r := snd (encPair C C) R
  have produced := BinaryCells.select_poly.comp (source.snd'.prod r)
  exact CrossDenials.use_report_poly.comp ((source.fst'.prod r.fst').prod produced)

theorem choose_poly : ComputableInPolyTime (fun p : CNF Nat × Snapshot => choose p.1 p.2) (encPair C S) (encOption Out) := by
  let input := encPair C S
  let saved := fst input R
  let r := snd input R
  have arguments : ComputableInPolyTime (fun p : (CNF Nat × Snapshot) × Record => ((p.1.1,p.1.2.1),p.2))
      (encPair input R) (encPair (encPair C C) R) := (saved.fst'.prod saved.snd'.fst').prod r
  have queryTime : ComputableInPolyTime (fun p : (CNF Nat × Snapshot) × Record => offer p.1.1 p.1.2.1 p.2)
      (encPair input R) (encOption Out) := (offer_poly.comp arguments).of_enc_eq
        (g := fun p : (CNF Nat × Snapshot) × Record => offer p.1.1 p.1.2.1 p.2) (fun _ => rfl)
  have candidates : ComputableInPolyTime (fun p : CNF Nat × Snapshot => p.2.2) input RS := (snd C S).snd'
  have scan := findSome_poly (encA := R) (encC := input) (encO := Out)
    (offer := fun p r => offer p.1 p.2.1 r) candidates queryTime
  exact scan.of_enc_eq (g := fun p : CNF Nat × Snapshot => choose p.1 p.2) (fun _ => rfl)

theorem pick_poly : ComputableInPolyTime pick C (encOption Out) := by
  have packed : ComputableInPolyTime (fun f : CNF Nat => (f,snapshot f)) C (encPair C S) := id'.prod snapshot_poly
  exact (choose_poly.comp packed).of_enc_eq (g := pick) (fun _ => rfl)

theorem step_poly : ComputableInPolyTime step C C := by
  have reduce := optionElimWithInput (body := fun (_ : CNF Nat) (o : Offer) => o.2) pick_poly id'
    (snd C Out).snd'
  exact ScopeProjection.width_poly.ite reduce id'

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure

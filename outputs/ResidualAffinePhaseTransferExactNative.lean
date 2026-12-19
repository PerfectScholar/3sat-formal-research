import ResidualAffinePhaseTransferExactHardness

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem encEqn)
open AffineClauseLearning (pin_poly)
open BinaryTorsoPath.TwoCut.ScopedFlips (Scope Word)

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev Q := encQuery
private abbrev P := encPair N B
private abbrev W := encPair B (encPair B B)
private abbrev H := encPair (encPair B B) (encPair B B)
private abbrev T := encPair H H
private abbrev U := encPair T (encPair W B)
private abbrev Sc := encPair N (encPair N N)
private abbrev D := encPair Sc T
private abbrev Cat := encList D
private abbrev J := encPair D P
private abbrev M := encPair Cat (encPair G P)

def encProbe : Probe ↪ List Bool := encPair encQuery (encPair encNat encBool)

set_option maxHeartbeats 850000

theorem freeRow_poly : ComputableInPolyTime (fun p : (Scope × Word) × Word => freeRow p.1.1 p.1.2 p.2)
    (encPair (encPair Sc W) W) R := by
  let p := fst (encPair Sc W) W
  let s := p.fst'
  let marked := p.snd'
  let w := snd (encPair Sc W) W
  let empty := const ([] : Row) (encIn := encPair (encPair Sc W) W) (encOut := R)
  let x := cons' (s.fst'.prod (bool_not.comp w.fst')) empty
  let y := cons' (s.snd'.fst'.prod (bool_not.comp w.snd'.fst')) empty
  let z := cons' (s.snd'.snd'.prod (bool_not.comp w.snd'.snd')) empty
  exact listAppend' (listAppend' (marked.fst'.ite empty x) (marked.snd'.fst'.ite empty y)) (marked.snd'.snd'.ite empty z)

theorem localSystem_poly : ComputableInPolyTime (fun p : ScopeTable × (Nat × Bool) => localSystem p.1 p.2) J Q := by
  let p := fst D P
  let c := snd D P
  have m := slots_poly.comp (p.fst'.prod c.fst')
  have t : ComputableInPolyTime (fun p : ScopeTable × (Nat × Bool) =>
      (p.1.2,slots p.1.1 p.2.1,p.2.2)) J U := p.snd'.prod (m.prod c.snd')
  have words : ComputableInPolyTime rejected U (encList W) := of_finite _
  let rowArg := fst J W
  have maskRow := freeRow_poly.comp (((p.fst'.prod m).comp rowArg).prod (snd J W))
  have ordinary := mapWithInput (encIn := J) (encA := W)
    (f := fun p w => freeRow p.1.1 (slots p.1.1 p.2.1) w) (words.comp t) maskRow
  have forms := BinaryTorsoPath.TwoCut.ScopedFlips.normals_poly.comp p.snd'
  have row := affineRow_poly.comp ((p.fst'.comp rowArg).prod ((snd J W).prod (const false)))
  have parityRows := mapWithInput (encIn := J) (encA := W)
    (f := fun p w => BinaryTorsoPath.TwoCut.ScopedFlips.equation p.1.1 w) forms row
  have test : ComputableInPolyTime marked W B := of_finite _
  exact (test.comp m).ite ((const ([] : AffineRows.Equations)).prod ordinary)
    (parityRows.prod (const ([] : CNF Nat)))

theorem maskQuery_poly : ComputableInPolyTime
    (fun p : Catalog × (AffineRows.Equations × (Nat × Bool)) => maskQuery p.1 p.2.1 p.2.2) M Q := by
  let left := fst M D
  let item := snd M D
  have each := localSystem_poly.comp (item.prod left.snd'.snd')
  have equations := flatMapWithInput (encIn := M) (encA := D) (encB := E)
    (f := fun p t => (localSystem t p.2.2).1) (fst Cat (encPair G P)) each.fst'
  have clauses := flatMapWithInput (encIn := M) (encA := D) (encB := R)
    (f := fun p t => (localSystem t p.2.2).2) (fst Cat (encPair G P)) each.snd'
  let p := snd Cat (encPair G P)
  have pivot := pin_poly.comp (p.snd'.fst'.prod (const true))
  have kernel := Orbit.kernel_poly.comp p.fst'
  exact (cons' pivot (listAppend' kernel equations)).prod clauses

theorem compileMixed_poly : ComputableInPolyTime compileMixed encProbe Q := by
  let inCode := encPair encProbe C
  let query := (fst encProbe C).fst'
  let choice := (fst encProbe C).snd'
  let f := snd encProbe C
  have prepared : ComputableInPolyTime (fun p : Probe × CNF Nat =>
      (catalog p.2,p.1.1.1,p.1.2)) inCode M := (catalog_poly.comp f).prod (query.fst'.prod choice)
  have valid := BinaryTorsoPath.TwoCut.ScopedFlips.width_poly.comp f
  have result := valid.ite (maskQuery_poly.comp prepared) (const (([],[[]]) : Query))
  let q := fst Q P
  exact result.comp (id'.prod (Orbit.pad_poly.comp q.snd'))

theorem tryMask_poly : ComputableInPolyTime tryMask encProbe (encOption B) :=
  AffineClauseVolume.BoundedOverlap.solve_poly.comp compileMixed_poly

theorem prune_poly : ComputableInPolyTime prune encProbe Q := by
  let c := snd Q P
  let q := fst Q P
  have accept := beq tryMask_poly (const (some true))
  have unit := pin_poly.comp (c.fst'.prod (bool_not.comp c.snd'))
  exact accept.ite ((cons' unit q.fst').prod q.snd') q

namespace Hardness

private theorem left_poly : ComputableInPolyTime leftLit R L := headD (encA := L) (encL := R) (0,false)

private theorem right_poly : ComputableInPolyTime rightLit R L :=
  listGetDWithInput (id' (encIn := R)) (const 1) (0,false)

theorem port_poly : ComputableInPolyTime port R Sc :=
  (const 0).prod (left_poly.fst'.prod right_poly.fst')

private theorem row_poly (w : Word) :
    ComputableInPolyTime (fun s : Scope => BinaryTorsoPath.TwoCut.ScopedFlips.row s w) Sc R := by
  let d := id' (encIn := Sc)
  have one := d.fst'.prod (const (encOut := B) (!w.1))
  have two := d.snd'.fst'.prod (const (encOut := B) (!w.2.1))
  have three := d.snd'.snd'.prod (const (encOut := B) (!w.2.2))
  exact cons' one (cons' two (cons' three (const ([] : Row))))

theorem targetRow_poly : ComputableInPolyTime targetRow R R := by
  have made := cons' (const (0,true)) (cons' left_poly (cons' right_poly (const ([] : Row))))
  exact made.of_enc_eq fun c => by simp [targetRow,port,BinaryTorsoPath.TwoCut.ScopedFlips.row]

theorem packet_poly : ComputableInPolyTime packet R C := by
  let first := (row_poly (true,false,false)).comp port_poly
  let second := (row_poly (true,false,true)).comp port_poly
  let third := (row_poly (true,true,false)).comp port_poly
  exact cons' first (cons' second (cons' third (cons' targetRow_poly (const ([] : CNF Nat)))))

theorem body_poly : ComputableInPolyTime body C C :=
  flatMapWithInput (encIn := C) (encA := R) (encB := R) (f := fun _ c => packet c)
    id' (packet_poly.comp (snd C R))

theorem lift_poly : ComputableInPolyTime lift Q Q := (fst G C).prod (body_poly.comp (snd G C))

theorem reduce_poly : ComputableInPolyTime reduce C encProbe :=
  (lift_poly.comp AffinePropagationBarrier.prepare_poly).prod (const (0,true))

def MaskLanguage : Set Probe := {p | HasMask p}

theorem scope_mask_reduction : PolyTimeReducible C encProbe ThreeSAT MaskLanguage :=
  ⟨reduce,reduce_poly,fun f => (reduce_exact f).symm⟩

theorem scope_mask_hard : NPHard encProbe MaskLanguage := ThreeSAT_npHard.trans scope_mask_reduction

theorem P_eq_NP_of_satisfiable_mask_solver (solve : Probe → Bool)
    (native : ComputableInPolyTime solve encProbe B)
    (correct : ∀ p, AffineClauseVolume.Satisfiable p.1 → (solve p = true ↔ HasMask p))
    {Input : Type} (enc : Input ↪ List Bool) : Cslib.Complexity.P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solve ∘ reduce) (native.comp reduce_poly)
    (fun f => (correct _ (outputs_satisfiable f)).trans (reduce_exact f)) enc

end Hardness
end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact

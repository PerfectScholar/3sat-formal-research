import ResidualJointParityTripleProfile

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleProfile

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open AffineScopedShortening (labels)
open TernaryMixedRelation (Point Table points encPoint encTable encLocalCNF mode_poly output_poly relabelRows_poly)

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev G := XORSAT.encoding
private abbrev E := encAffineEquation encNat
private abbrev N := encNat
private abbrev B := encBool
private abbrev M := encPair G C
private abbrev V := encList N
private abbrev S := encPair N (encPair N N)
private abbrev X := encPair M S
private abbrev O := encOption B
private abbrev J := encOption M
private abbrev Z := encPair encPoint O
private abbrev Zs := encList Z
private abbrev T := encPair S encTable

set_option maxHeartbeats 1600000

theorem pinned_poly :
    ComputableInPolyTime (fun q : (State × Ports) × Point => pinned q.1.1 q.1.2 q.2)
      (encPair X encPoint) M := by
  let q := fst X encPoint
  let bits := snd X encPoint
  let p := q.snd'
  let s := q.fst'
  let empty := const (encIn := encPair X encPoint) (encOut := R) []
  let first := p.fst'.prod bits.fst'
  let middle := p.snd'.fst'.prod bits.snd'.fst'
  let last := p.snd'.snd'.prod bits.snd'.snd'
  exact Grounding.rewrite_poly.comp (s.prod (cons' first (cons' middle (cons' last empty))))

theorem solve_block_poly (k : Nat) : ComputableInPolyTime (solveBlock k) M O := by
  have direct : ComputableInPolyTime (BinaryPackets.solvePreparedPackets k) M O :=
    BinaryTorsoPath.Mixed.orElse_poly (BinaryPackets.solve_small_poly 6) (AffineRelativeBasis.solveBudget_poly k)
  exact BinaryTorsoPath.Mixed.orElse_poly direct (BinaryPackets.solve_compressed_poly k)

theorem observe_poly (k : Nat) :
    ComputableInPolyTime (fun q : State × Ports => observe k q.1 q.2) X Zs :=
  mapWithInput (f := fun (q : State × Ports) b => (b,solveBlock k (pinned q.1 q.2 b)))
    (const (encOut := encTable) points) ((snd X encPoint).prod ((solve_block_poly k).comp pinned_poly))

theorem complete_poly : ComputableInPolyTime complete Zs B := by
  have test : ComputableInPolyTime (fun q : Reports × (Point × Option Bool) => q.2.2.isSome)
      (encPair Zs Z) B := optionIsSome (snd Zs Z).snd'
  exact allWithInput (test := fun (_ : Reports) (r : Point × Option Bool) => r.2.isSome) (id' (encIn := Zs)) test

theorem admitted_poly : ComputableInPolyTime admitted Zs encTable := by
  let answer := (snd Zs Z).snd'
  let allowed := filterWithInput (test := fun (_ : Reports) r => r.2 == some true)
    id' (beq answer (const (encOut := O) (some true)))
  exact (map (fst encPoint O)).comp allowed

private theorem equation_poly :
    ComputableInPolyTime (fun q : Ports × Bool => (⟨labels q.1,q.2⟩ : AffineEquation Nat))
      (encPair S B) E := by
  let s := fst S B
  let ns := cons' s.fst' (cons' s.snd'.fst' (cons' s.snd'.snd' (const (encOut := V) [])))
  exact encAffineEquation_mk_polyTime N ns (snd S B)

theorem encode_poly :
    ComputableInPolyTime (fun q : (Ports × Table) × Option Bool => encode q.1.1 q.1.2 q.2)
      (encPair T O) M := by
  let u := fst T O
  let c := snd T O
  let ordinary := relabelRows_poly.comp (u.fst'.prod (output_poly.comp (u.snd'.prod c)))
  let chosen := (AffineScopedShortening.options_poly B).comp c
  let context := fst (encPair T O) B
  let equations := mapWithInput (f := fun (q : (Ports × Table) × Option Bool) b =>
    (⟨labels q.1.1,b⟩ : AffineEquation Nat)) chosen
    (equation_poly.comp (context.fst'.fst'.prod (snd (encPair T O) B)))
  exact equations.prod ordinary

theorem compile_poly : ComputableInPolyTime (fun q : Ports × Table => compile q.1 q.2) T J :=
  optionMapWithInput (f := fun (q : Ports × Table) c => encode q.1 q.2 c)
    (mode_poly.comp (snd S encTable)) encode_poly

attribute [local irreducible] observe compile complete admitted in
theorem summarize_poly (k : Nat) :
    ComputableInPolyTime (fun q : State × Ports => summarize k q.1 q.2) X J := by
  let mid := (snd M S).prod (observe_poly k)
  let rows := snd S Zs
  let accepted := compile_poly.comp ((fst S Zs).prod (admitted_poly.comp rows))
  exact (((complete_poly.comp rows).ite accepted (const (encOut := J) none)).comp mid).of_enc_eq
    (fun _ => rfl)

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleProfile


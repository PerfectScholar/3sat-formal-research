import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathAudit

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color)
open ColourApexFold (adjacent_poly)

set_option maxHeartbeats 1400000
set_option maxRecDepth 4450

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encFinEnum Color
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := encPair V Es
private abbrev P := encPair N C
private abbrev Ps := encList P
private abbrev M := encPair B (encPair B B)
private abbrev Ms := encList M
private abbrev Q := encPair G (encPair Ps V)

theorem advance_poly : ComputableInPolyTime (fun p : Mask × Mask => advance p.1 p.2) (encPair M M) M := by
  let l := fst M M
  let r := snd M M
  let a := l.fst'
  let b := l.snd'.fst'
  let c := l.snd'.snd'
  exact (bool_and' r.fst' (bool_or' b c)).prod
    ((bool_and' r.snd'.fst' (bool_or' a c)).prod (bool_and' r.snd'.snd' (bool_or' a b)))

private theorem mask_size (m : Mask) : (M m).length = (M allColours).length := by
  obtain ⟨a,b,c⟩ := m
  cases a <;> cases b <;> cases c <;> decide

theorem run_poly : ComputableInPolyTime (fun p : Mask × List Mask => run p.1 p.2) (encPair M Ms) M := by
  apply foldl_of_bounded_growth (snd M Ms) (fst M Ms) advance_poly (growth := 0)
  intro a b
  rw [mask_size (advance a b),mask_size a,Nat.add_zero]

theorem accepts_poly : ComputableInPolyTime accepts Ms B := by
  let m := id' (encIn := M)
  let nonempty := bool_or' (bool_or' m.fst' m.snd'.fst') m.snd'.snd'
  exact nonempty.comp (run_poly.comp ((const (encOut := M) allColours).prod id'))

theorem masks_poly : ComputableInPolyTime masksFor Q Ms := by
  let input := fst Q N
  let args := (input.fst'.prod input.snd'.fst').prod (snd Q N)
  exact mapWithInput (f := fun (q : Request) u => mask q.1 q.2.1 u) (snd G (encPair Ps V)).snd'
    (mask_poly.comp args)

private abbrev Pair := encPair G (encPair E E)

attribute [local irreducible] ComputableInPolyTime encPair in
private theorem pairOK_poly :
    ComputableInPolyTime (fun p : ColourApexFold.Graph × Node × Node => pairOK p.1 p.2.1 p.2.2) Pair B := by
  let a := (snd G (encPair E E)).fst'
  let b := (snd G (encPair E E)).snd'
  let aNext := binary_add' a.snd' (const 1)
  let bNext := binary_add' b.snd' (const 1)
  let distinct := bool_or' (beq a.snd' b.snd') (bool_not.comp (beq a.fst' b.fst'))
  let adjacentInOrder := bool_or' (beq aNext b.snd') (beq bNext a.snd')
  let linked := adjacent_poly.comp ((fst G (encPair E E)).prod (a.fst'.prod b.fst'))
  exact bool_and' distinct (beq linked adjacentInOrder)

private abbrev Context := encPair G Es

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem order_poly :
    ComputableInPolyTime (fun p : ColourApexFold.Graph × List Node =>
      p.2.all (fun a => p.2.all (pairOK p.1 a))) Context B := by
  let row := fst (encPair Context E) E
  let args := row.fst'.fst'.prod (row.snd'.prod (snd (encPair Context E) E))
  let one := allWithInput
    (test := fun (p : (ColourApexFold.Graph × List Node) × Node) b => pairOK p.1.1 p.2 b)
    (fst Context E).snd' (pairOK_poly.comp args)
  exact allWithInput (test := fun (p : ColourApexFold.Graph × List Node) a => p.2.all (pairOK p.1 a))
    (snd G Es) one

theorem topology_poly :
    ComputableInPolyTime (fun q : ColourApexFold.Graph × List Nat => topology q.1 q.2) (encPair G V) B := by
  let input := fst (encPair G V) N
  let existsName := allWithInput (test := fun (p : ColourApexFold.Graph × List Nat) u => p.1.1.contains u)
    (snd G V) (contains input.fst'.fst' (snd (encPair G V) N))
  let binaryIndex := (fst N encUnary).prod (unary_to_binary.comp (snd N encUnary))
  let entries := (map binaryIndex).comp ((zipIdx N).comp (snd G V))
  let routine := bool_and' existsName (order_poly.comp ((fst G V).prod entries))
  exact routine.of_enc_eq (fun q => by
    change B (topology q.1 q.2) = B
      (q.2.all q.1.1.contains &&
        let xs := q.2.zipIdx.map (fun a => (a.1,a.2))
        xs.all (fun a => xs.all (pairOK q.1 a)))
    have same : (q.2.zipIdx.map (fun a => (a.1,a.2))) = q.2.zipIdx := List.map_id _
    rw [same]
    rfl)

theorem external_poly :
    ComputableInPolyTime (fun q : Request => external q.1 q.2.2 q.2.1) Q B := by
  let q := fst Q P
  let v := (snd Q P).fst'
  let test := bool_and' (contains q.fst'.fst' v) (bool_not.comp (contains q.snd'.snd' v))
  exact allWithInput (test := fun (q : Request) p => q.1.1.contains p.1 && !q.2.2.contains p.1)
    (snd G (encPair Ps V)).fst' test

theorem audited_poly : ComputableInPolyTime audited Q (encOption B) := by
  let query := (fst G (encPair Ps V)).prod (snd G (encPair Ps V)).snd'
  exact (bool_and' (topology_poly.comp query) external_poly).ite
    ((optionSome B).comp (accepts_poly.comp masks_poly)) (const none)

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path

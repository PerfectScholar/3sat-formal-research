import ResidualColourPaletteBoundaryGateComponents

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Components

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.TwoTerminal (localRows_poly)

set_option maxRecDepth 6500
set_option maxHeartbeats 1450000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev P := encPair (encPair L L) R
private abbrev Ps := encList P
private abbrev J := encPair P encUnary
private abbrev Js := encList J
private abbrev I := encPair Ps C
private abbrev S := encList N
private abbrev Ss := encList S
private abbrev Reply := encOption B

@[fun_prop] private theorem left_poly : ComputableInPolyTime Native.left encUnary N := by
  have binary : ComputableInPolyTime Native.left N N := by unfold Native.left; fun_prop
  exact binary.comp unary_to_binary

@[fun_prop] private theorem right_poly : ComputableInPolyTime Native.right encUnary N := by
  have binary : ComputableInPolyTime Native.right N N := by unfold Native.right; fun_prop
  exact binary.comp unary_to_binary

@[fun_prop] private theorem carry_poly : ComputableInPolyTime Native.carry L L := by unfold Native.carry; fun_prop

@[fun_prop] private theorem source_poly : ComputableInPolyTime Native.source N N := by unfold Native.source; fun_prop

private theorem support_of_poly : ComputableInPolyTime supportOf J R := by
  let p := fst P encUnary
  let idx := snd P encUnary
  let head := (fst (encPair L L) R).comp p
  let tails := (snd (encPair L L) R).comp p
  let moved := (ComputableInPolyTime.map carry_poly).comp tails
  exact cons' ((left_poly.comp idx).prod (const true))
    (cons' ((right_poly.comp idx).prod (const true))
      (cons' (carry_poly.comp ((fst L L).comp head))
        (cons' (carry_poly.comp ((snd L L).comp head)) moved)))

private theorem support_poly : ComputableInPolyTime support I C := by
  have indexed := (zipIdx P).comp (fst Ps C)
  have rows := (ComputableInPolyTime.map support_of_poly).comp indexed
  exact listAppend' rows (snd Ps C)

theorem sites_poly : ComputableInPolyTime sites I Ss := by
  have withNames := (id' (encIn := C)).prod (CNF.computableInPolyTime_distinctVars N)
  exact TwoTerminal.SignedIncidence.Components.discover_poly.comp (withNames.comp support_poly)

private theorem keep_poly :
    ComputableInPolyTime (fun p : Names × (HeadBudget.Packet × Nat) => keep p.1 p.2)
      (encPair S J) B :=
  contains (fst S J) (left_poly.comp (snd P encUnary |>.comp (snd S J)))

private theorem trim_packet_poly :
    ComputableInPolyTime (fun p : Names × (HeadBudget.Packet × Nat) => trimPacket p.1 p.2)
      (encPair S J) P := by
  let old := (fst P encUnary).comp (snd S J)
  let head := (fst (encPair L L) R).comp old
  exact keep_poly.ite old (head.prod (const []))

private theorem positive_poly : ComputableInPolyTime positive J L := by
  let head := (fst (encPair L L) R).comp (fst P encUnary)
  let left := (fst L L).comp head
  exact (source_poly.comp ((fst N B).comp left)).prod (const true)

private theorem guards_poly :
    ComputableInPolyTime (fun p : Names × List (HeadBudget.Packet × Nat) => guards p.1 p.2)
      (encPair S Js) C := by
  let args := fst (encPair S Js) J
  let row := snd (encPair S Js) J
  let test := bool_not.comp (keep_poly.comp (((fst S Js).comp args).prod row))
  have masked := filterWithInput (test := fun (q : Names × List (HeadBudget.Packet × Nat)) k => !keep q.1 k)
    (snd S Js) test
  have unit := cons' positive_poly (const [])
  exact (ComputableInPolyTime.map unit).comp masked

theorem slice_poly :
    ComputableInPolyTime (fun p : Input × Names => slice p.1 p.2) (encPair I S) I := by
  let a := fst I S
  let b := snd I S
  let indexed := (zipIdx P).comp ((fst Ps C).comp a)
  let rows := snd (encPair I S) J
  let scope := b.comp (fst (encPair I S) J)
  have prep := trim_packet_poly.comp (scope.prod rows)
  have packets := mapWithInput (f := fun (p : Input × Names) k => trimPacket p.2 k) indexed prep
  have kept := localRows_poly.comp (((snd Ps C).comp a).prod b)
  have units := guards_poly.comp (b.prod indexed)
  exact packets.prod (listAppend' kept units)

private theorem combine_poly : ComputableInPolyTime combine (encList Reply) Reply := by
  let no := const (encIn := encList Reply) (encOut := Reply) (some false)
  let yes := const (encIn := encList Reply) (encOut := Reply) (some true)
  let bad := contains id' no
  have good := allWithInput (test := fun (_ : List (Option Bool)) b => b == some true) id'
    (beq (snd (encList Reply) Reply) (const (encOut := Reply) (some true)))
  exact bad.ite no (good.ite yes (const none))

theorem solve_by_sites_poly : ComputableInPolyTime solveBySites I Reply := by
  let bad := contains (snd Ps C) (const [])
  have atSite := solve_poly.comp slice_poly
  have replies := mapWithInput (f := fun (q : Input) b => solve (slice q b)) sites_poly atSite
  exact bad.ite (const (some false)) (combine_poly.comp replies)

private def packetPair : List HeadBudget.Packet :=
  [(((0,true),(1,true)),[]),(((2,true),(3,true)),[])]

private def separate : Input :=
  (packetPair,[[(0,false),(8,false)],[(8,true),(0,true)],
    [(12,true),(4,true)],[(4,false),(12,false)]])

private def connected : Input :=
  (separate.1,separate.2 ++ [[(Native.left 0,true),(Native.left 1,true)]])

theorem component_controls :
    solve separate = none ∧ solveBySites separate = some true ∧
      (sites connected).length = 1 ∧ solveBySites connected = none := by
  decide +kernel

private def helperPin (b : Bool) : Input :=
  (separate.1,separate.2 ++ [[(0,false)],[(Native.right 0,b)]])

theorem localized_helper_controls :
    solveBySites (helperPin false) = some true ∧ solveBySites (helperPin true) = some false := by
  decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Components

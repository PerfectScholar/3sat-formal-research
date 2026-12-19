import ResidualAffineBoundaryCover

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open AffineClauseVolume (deny deny_poly)

set_option maxHeartbeats 1250000

private abbrev C := encCNF
private abbrev F := encPair (encPair C C) (encPair C C)
private abbrev G := encSystem
private abbrev N := encNat
private abbrev V := encList N
private abbrev L := encList G
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev PV := encPair F V
private abbrev P := encList C

private abbrev Q := encPair G (encPair P R)

theorem scan_poly (n : Nat) : ComputableInPolyTime (scan n) Q B := by
  let base := fst G (encPair P R)
  let remaining := (snd G (encPair P R)).fst'
  let pre := (snd G (encPair P R)).snd'
  induction n with
  | zero => exact bool_not.comp (XORSAT.computableInPolyTime_solve.comp (listAppend' (deny_poly.comp pre) base))
  | succ n ih =>
    let state := fst Q R
    let row := snd Q R
    let advance := (base.comp state).prod
      (((tail (encA := C)).comp (remaining.comp state)).prod (listAppend' (pre.comp state) row))
    exact allWithInput (test := fun (p : Query) r => scan n (p.1,p.2.1.tail,p.2.2 ++ r))
      ((headD (encA := C) (encL := P) ([[]] : CNF Nat)).comp remaining) (ih.comp advance)

theorem four_tuple_count (p : Four) : (JointPhaseCover.disjunction 4 (phases p)).length =
    p.1.1.length * p.1.2.length * p.2.1.length * p.2.2.length := by
  rw [JointPhaseCover.disjunction_length]
  simp [phases,JointPhaseCover.tupleCount,Nat.mul_assoc]

private theorem anchor_poly : ComputableInPolyTime (fun p : CNF Nat × List Nat => anchored p.2 p.1)
    (encPair C V) C := by
  let make (b : Bool) := (id' (encIn := N)).prod (const (encOut := B) b)
  let row : ComputableInPolyTime (fun v : Nat => [(v,false),(v,true)]) N R :=
    cons' (make false) (cons' (make true) (const ([] : Clause Nat)))
  exact listAppend' (fst C V) ((map row).comp (snd C V))

theorem envelope_poly : ComputableInPolyTime (fun p : Phases × List Nat => envelope p.2 p.1)
    (encPair P V) G := by
  let input := encPair P V
  let tablePoly : ComputableInPolyTime table L encTable :=
    map ((id' (encIn := G)).prod (const (1 : Int) (encOut := encIntBin)))
  let each := AffineFrameConsequences.hull_poly.comp
    (anchor_poly.comp ((snd input C).prod ((fst input C).snd')))
  exact Envelope.join_poly.comp (tablePoly.comp (mapWithInput (fst P V) each))

theorem phases_poly : ComputableInPolyTime phases F P := by
  let left := fst (encPair C C) (encPair C C)
  let right := snd (encPair C C) (encPair C C)
  exact cons' left.fst' (cons' left.snd' (cons' right.fst' (cons' right.snd' (const ([] : Phases)))))

theorem fills_four_poly : ComputableInPolyTime (fun p : Four × Equations => fills (phases p.1) p.2)
    (encPair F G) B := by
  let fs := phases_poly.comp (fst F G)
  exact (scan_poly 4).comp ((snd F G).prod (fs.prod (const ([] : Clause Nat))))

attribute [local irreducible] envelope fills in
theorem check_poly : ComputableInPolyTime check PV (encOption G) := by
  let H := envelope_poly.comp ((phases_poly.comp (fst F V)).prod (snd F V))
  let select := fills_four_poly.ite ((optionSome G).comp (snd F G)) (const (none : Option Equations))
  exact select.comp ((fst F V).prod H)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover

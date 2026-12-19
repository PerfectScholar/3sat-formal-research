import ResidualScopeGuardStarTriangleFreePacketRecovery

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOption C
private abbrev Q := encPair C N

set_option maxHeartbeats 1550000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private theorem core_poly : ComputableInPolyTime isCore R B :=
  beq (length_list L) (const (encOut := U) 3)

private theorem width2_poly : ComputableInPolyTime (fun r : Clause Nat => r.length == 2) R B :=
  beq (length_list L) (const (encOut := U) 2)

private theorem atLit (i : Nat) : ComputableInPolyTime (fun r : Clause Nat => r.getD i (0,false)) R L :=
  EUThreeSAT.computableInPolyTime_literalAt i

private theorem source_poly : ComputableInPolyTime linkSource R L :=
  (binary_div' (atLit 1).fst' (const 2)).prod (atLit 1).snd'

private theorem readCopy_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => readCopy p.1 p.2) Q L := by
  let old := fst Q R
  let r := snd Q R
  have matchKey := beq ((atLit 0).comp r) (old.snd'.prod (const (encOut := B) false))
  have test : ComputableInPolyTime (fun p : (CNF Nat × Nat) × Clause Nat => isLink p.1.2 p.2)
      (encPair Q R) B := bool_and' (width2_poly.comp r) matchKey
  have first := findWithInput (test := fun p q => isLink p.2 q) (fst C N) test
  let read := optionElimWithInput (body := fun (_ : CNF Nat × Nat) row => linkSource row)
    first (const (0,false)) (source_poly.comp (snd Q R))
  exact read.of_enc_eq (fun p => by
    change L (readCopy p.1 p.2) =
      L ((p.1.find? (isLink p.2)).elim (0,false) linkSource)
    cases found : p.1.find? (isLink p.2) <;> simp [readCopy,found,linkSource])

theorem candidate_poly : ComputableInPolyTime candidate C C := by
  let row := encPair C R
  let lit := snd row L
  let f := fst row L
  let one := readCopy_poly.comp (f.fst'.prod lit.fst')
  have mapped : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.2.map fun l => readCopy p.1 l.1)
      row R := mapWithInput (snd C R) one
  exact mapWithInput (filter core_poly) mapped

private theorem bare_poly : ComputableInPolyTime bare C C := by
  obtain ⟨g⟩ := Padding.gadget_exists
  let packed := (Raw.extract_poly g).comp (SharedPads.compress_poly g)
  let reduced := optionElimWithInput (body := fun (_ : CNF Nat) out => out) packed
    (const (encOut := C) ([] : CNF Nat)) (snd C C)
  refine reduced.of_enc_eq (fun f => ?_)
  change C (bare f) = C ((Raw.extract g (SharedPads.compress g f)).elim [] id)
  rw [SharedPads.compress,Raw.extract_encode]
  rfl

theorem unwire_poly : ComputableInPolyTime unwire C O := by
  have ready := bool_and' (EUThreeSAT.computableInPolyTime_syntaxCheck.comp candidate_poly)
    (beq (bare_poly.comp candidate_poly) id')
  exact ready.ite ((optionSome C).comp candidate_poly) (const none)

private theorem positive_poly : ComputableInPolyTime positiveRow R B :=
  allWithInput (test := fun (_ : Clause Nat) (l : Literal Nat) => l.2)
    id' (snd R L).snd'

theorem pack_poly : ComputableInPolyTime pack C C :=
  flatMapWithInput (f := fun (_ : CNF Nat) r => EUThreeSAT.clause r) id'
    (EUThreeSAT.computableInPolyTime_clause.comp (snd C R))

theorem decode_poly : ComputableInPolyTime decode C O := by
  have scan : ComputableInPolyTime seeds C C := filter positive_poly
  have ready := bool_and' (EUThreeSAT.computableInPolyTime_syntaxCheck.comp scan)
    (beq (pack_poly.comp scan) id')
  exact ready.ite ((optionSome C).comp scan) (const none)

theorem read_poly : ComputableInPolyTime read C O := by
  have checked := optionElimWithInput (body := fun (_ : CNF Nat) f => decode f)
    unwire_poly (const none) (decode_poly.comp (snd C C))
  exact checked.of_enc_eq (fun f => by cases found : unwire f <;> simp [read,found])

def recover (g : Padding.Gadget) (f : CNF Nat) : Option (CNF Nat) :=
  (Raw.extract g (Raw.input f)).bind read

theorem recover_poly (g : Padding.Gadget) : ComputableInPolyTime (recover g) C O := by
  have checked := optionElimWithInput (body := fun (_ : CNF Nat) f => read f)
    ((Raw.extract_poly g).comp Raw.input_poly) (const none) (read_poly.comp (snd C C))
  exact checked.of_enc_eq (fun f => by cases found : Raw.extract g (Raw.input f) <;> simp [recover,found])

theorem recover_exact {g : Padding.Gadget} {f out : CNF Nat} (hit : recover g f = some out) :
    out.OneSatisfiable ↔ f.Satisfiable := by
  cases result : Raw.extract g (Raw.input f) with
  | none => simp [recover,result] at hit
  | some core =>
    have got : read core = some out := by simpa [recover,result] using hit
    exact (read_exact got).trans ((Raw.extract_exact result).trans (Raw.input_exact f))

theorem recover_on_images (g : Padding.Gadget) (f : CNF Nat) :
    recover g (CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding.pad (compactThreeSAT g f)) =
      some (toPositiveOneInExactThreeSATThree f) := by
  open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks in
  simp [recover,Raw.input,FeedbackPadding.recognizes_pad (compactThreeSAT_shape g f),
    FeedbackPadding.decode_pad,Raw.extract_compactThreeSAT,read_image]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet


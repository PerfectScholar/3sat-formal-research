import ResidualColourNeighbourhoodBoundaryNAECoupledAutarkyInference

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.CoupledAutarky

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime CappedCut
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket.Hardness (source_shape source_exact)

set_option maxRecDepth 21700
set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev V := encList N
private abbrev Q := encPair C N
private abbrev D := encPair Q N

private theorem overlap_poly :
    ComputableInPolyTime (fun p : (Formula × Nat) × Nat => overlap p.1.1 p.1.2 p.2) D C := by
  let ctx := fst D R
  let names := (map (fst N B)).comp (snd D R)
  let hit := bool_and' (contains names ctx.fst'.snd') (contains names ctx.snd')
  exact filterWithInput (test := fun (p : (Formula × Nat) × Nat) r => carries p.1.2 r && carries p.2 r)
    (fst Q N).fst' hit

private theorem rich_poly :
    ComputableInPolyTime (fun p : (Formula × Nat) × Nat => rich p.1.1 p.1.2 p.2) D B := by
  let names := (CNF.computableInPolyTime_distinctVars N).comp overlap_poly
  let count := (length_list_binary N).comp names
  exact bool_and' (binary_lt' (fst Q N).snd' (snd Q N)) (binary_lt' (const 3) count)

theorem propose_poly : ComputableInPolyTime propose C V := by
  let names := CNF.computableInPolyTime_distinctVars N
  let find := anyWithInput (test := fun (p : Formula × Nat) y => rich p.1 p.2 y)
    (names.comp (fst C N)) rich_poly
  exact filterWithInput (test := fun (f : Formula) x => f.distinctVars.any (rich f x)) names find

theorem inferred_reduce_poly : ComputableInPolyTime inferredReduce C C := by
  have input : ComputableInPolyTime (fun f : Formula => (f,propose f)) C (encPair C V) :=
    (id' (encIn := C)).prod propose_poly
  exact (GuidedAutarky.reduce_poly.comp input).of_enc_eq (fun _ => rfl)

theorem coupled_poly (pins cap : Nat) : ComputableInPolyTime (coupled pins cap) C C :=
  listAppend' (pad_poly pins cap) (const (links pins))

def IsPairFixed (f : Formula) : Prop :=
  f.IsExactThreeDistinct ∧ OneSAT.positiveCheck f = true ∧ pairReduce f = f

def pairFlags (f : Formula) : Bool :=
  EUThreeSAT.syntaxCheck f && (OneSAT.positiveCheck f && (pairReduce f == f))

theorem pair_flags_exact (f : Formula) : pairFlags f = true ↔ IsPairFixed f := by
  simp [pairFlags,IsPairFixed,EUThreeSAT.syntaxCheck_iff]

theorem pair_flags_poly : ComputableInPolyTime pairFlags C B :=
  bool_and' EUThreeSAT.computableInPolyTime_syntaxCheck
    (bool_and' OneSAT.computableInPolyTime_positiveCheck (beq pairReduce_poly id'))

def toPairFixed (f : Formula) : Formula := coupled 5 8 (Quotient.Closure.terminalImage f)

theorem to_pair_fixed_poly : ComputableInPolyTime toPairFixed C C :=
  (coupled_poly 5 8).comp Quotient.Closure.terminal_image_poly

theorem to_pair_fixed_promise (f : Formula) : IsPairFixed (toPairFixed f) := by
  have pos := Quotient.Closure.terminal_image_positive f
  exact ⟨coupled_shape (source_shape NAE.PairedPivot.fanoWire f),coupled_positive pos,pair_stuck (by decide) pos⟩

theorem to_pair_fixed_exact (f : Formula) :
    (toPairFixed f).NAESatisfiable ↔ f ∈ PositiveOneInExactThreeSAT :=
  (coupled_sat ..).trans (source_exact ..)

def PairFixedLanguage : Set Formula := {f | IsPairFixed f ∧ f.NAESatisfiable}

theorem pair_fixed_npComplete : NPComplete C PairFixedLanguage := by
  constructor
  · apply mem_NP_of_guard pair_flags_poly NAESAT.mem_NP
    intro f
    change (IsPairFixed f ∧ f.NAESatisfiable) ↔ (pairFlags f = true ∧ f.NAESatisfiable)
    rw [pair_flags_exact]
  · apply PositiveOneInExactThreeSAT_npComplete.2.trans
    refine ⟨toPairFixed,to_pair_fixed_poly,fun f => ?_⟩
    change f ∈ PositiveOneInExactThreeSAT ↔ IsPairFixed (toPairFixed f) ∧ (toPairFixed f).NAESatisfiable
    rw [and_iff_right (to_pair_fixed_promise f),to_pair_fixed_exact]

#print axioms propose_poly
#print axioms inferred_reduce_poly
#print axioms coupled_poly
#print axioms pair_fixed_npComplete

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.CoupledAutarky

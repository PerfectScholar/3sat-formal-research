import ResidualSeedAutarkyCompactScan

namespace CanonicalResidual.SeedAutarky.Compact

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := GuardImplicationTable.encOracle
private abbrev Ns := encList N

private theorem selected_poly : ComputableInPolyTime selected L L :=
  AutarkyWidth.rail_poly.prod (const true)

private theorem mutex_poly : ComputableInPolyTime mutex N R := by
  have one (b : Bool) : ComputableInPolyTime (fun v : Nat => (AutarkyWidth.rail (v,b),false)) N L :=
    (AutarkyWidth.rail_poly.comp ((id' (encIn := N)).prod (const b))).prod (const false)
  exact cons' (one true) (cons' (one false) (const []))

private theorem demand_poly : ComputableInPolyTime (fun p : Clause Nat × Lit => demand p.1 p.2)
    (encPair R L) R := by
  let input := encPair R L
  let r := fst R L
  let l := snd R L
  have keep := filterWithInput (test := fun (p : Clause Nat × Lit) q => q != p.2) r
    (bool_not.comp (beq (snd input L) (fst input L).snd'))
  have head := (AutarkyWidth.rail_poly.comp (SeedAutarky.negate_poly.comp l)).prod (const (encOut := B) false)
  exact cons' head ((map selected_poly).comp keep)

private theorem obligations_poly : ComputableInPolyTime obligations R C :=
  mapWithInput (f := demand) id' demand_poly

theorem compile_poly : ComputableInPolyTime compile C C := by
  have checks : ComputableInPolyTime (fun f : CNF Nat => f.flatMap obligations) C C :=
    flatMapWithInput (f := fun (_ : CNF Nat) r => obligations r) id'
      (obligations_poly.comp (snd C R))
  exact listAppend' ((map mutex_poly).comp (CNF.computableInPolyTime_distinctVars N)) checks

theorem frame_poly : ComputableInPolyTime frame C C :=
  ClauseMinimum.normalize_poly.comp compile_poly

theorem possible_poly : ComputableInPolyTime (fun p : Oracle × Nat => possible p.1 p.2)
    (encPair O N) B := by
  have sign (b : Bool) :
      ComputableInPolyTime (fun p : Oracle × Nat => ClauseMinimum.live p.1 (selected (p.2,b)))
        (encPair O N) B :=
    ClauseMinimum.live_poly.comp ((fst O N).prod (selected_poly.comp ((snd O N).prod (const b))))
  exact bool_or' (sign true) (sign false)

private theorem collect_poly : ComputableInPolyTime (fun p : CNF Nat × Oracle => collect p.1 p.2)
    (encPair C O) Ns := by
  let input := encPair C O
  have names := (CNF.computableInPolyTime_distinctVars N).comp (fst C O)
  exact filterWithInput (test := fun (p : CNF Nat × Oracle) v => possible p.2 v) names
    (possible_poly.comp ((fst input N).snd'.prod (snd input N)))

theorem scan_poly : ComputableInPolyTime scan C (encOption Ns) := by
  let read := snd C C
  have norm := (id' (encIn := C)).prod frame_poly
  have ask := collect_poly.comp ((fst C C).prod (GuardImplicationTable.build_poly.comp read))
  exact ((ClauseMinimum.narrow_poly.comp read).ite ((optionSome Ns).comp ask) (const none)).comp norm

theorem step_poly : ComputableInPolyTime step C C :=
  optionElimWithInput (body := fun (f : CNF Nat) names => UniformAutarky.erase names f)
    scan_poly SeedAutarky.step_poly UniformAutarky.erase_poly

#print axioms compile_poly
#print axioms frame_poly
#print axioms scan_poly
#print axioms step_poly

end CanonicalResidual.SeedAutarky.Compact

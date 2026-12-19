import ResidualSeedAutarkyCompactPaired
import ResidualSeedAutarkyCompactNative

namespace CanonicalResidual.SeedAutarky.Compact.Paired

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxRecDepth 8500
set_option maxHeartbeats 2700000
attribute [local irreducible] ComputableInPolyTime
attribute [local irreducible] pins decode firstWide candidates approved pivot slices plan

private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev S := encPair B B
private abbrev P := encPair C N
private abbrev O := encOption Cs

theorem pins_poly : ComputableInPolyTime (fun p : Nat × State => pins p.1 p.2)
    (encPair N S) R := by
  let root := fst N S
  let s := snd N S
  have side (b : Bool) := AutarkyWidth.rail_poly.comp (root.prod (const (encOut := B) b))
  have pos := (side true).prod s.fst'
  have neg := (side false).prod s.snd'
  unfold pins
  exact cons' pos (cons' neg (const []))

theorem decode_poly : ComputableInPolyTime decode N N := by
  unfold decode
  exact binary_sub' (binary_div' id' (const 2)) (const 1)

private theorem firstWide_poly : ComputableInPolyTime firstWide C (encOption R) := by
  have wide : ComputableInPolyTime (fun r : Clause Nat => decide (2 < r.length)) R B :=
    unary_lt' (const 2) (length_list L)
  unfold firstWide
  exact findWithInput (test := fun (_ : CNF Nat) r => decide (2 < r.length)) id'
    (wide.comp (snd C R))

private theorem candidates_poly : ComputableInPolyTime candidates C (encList N) := by
  have read : ComputableInPolyTime (fun g : CNF Nat => (firstWide g).getD []) C R := by
    refine (optionElimWithInput (body := fun (_ : CNF Nat) (r : Clause Nat) => r)
      firstWide_poly (const []) (snd C R)).of_enc_eq ?_
    intro g
    cases firstWide g <;> rfl
  unfold candidates
  exact (map (decode_poly.comp (fst N B))).comp read

private theorem approved_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => approved p.1 p.2) P B := by
  have marks : ComputableInPolyTime (fun p : CNF Nat × Nat => pins p.2 (false,false)) P R :=
    pins_poly.comp ((snd C N).prod (const (encOut := S) (false,false)))
  have lock : ComputableInPolyTime (fun p : CNF Nat × Nat => mutex p.2) P R :=
    marks.of_enc_eq (fun _ => by unfold mutex pins; rfl)
  have pair := (fst C N).prod marks
  unfold approved
  exact bool_and' (contains (fst C N) lock) (GuardAnchorChain.covers_poly.comp pair)

private theorem pivot_poly : ComputableInPolyTime pivot C (encOption N) := by
  unfold pivot
  exact findWithInput (test := approved) candidates_poly approved_poly

theorem slices_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => slices p.1 p.2) P Cs := by
  let input := encPair P S
  have withPins := pins_poly.comp ((fst P S).snd'.prod (snd P S))
  have each : ComputableInPolyTime (fun p : (CNF Nat × Nat) × State =>
      GuardAnchorChain.condition (p.1.1,pins p.1.2 p.2)) input C :=
    GuardAnchorChain.condition_poly.comp ((fst P S).fst'.prod withPins)
  unfold slices
  exact mapWithInput
    (f := fun (p : CNF Nat × Nat) s => GuardAnchorChain.condition (p.1,pins p.2 s))
    (const (encOut := encList S) states) each

theorem plan_poly : ComputableInPolyTime plan C O := by
  have unit : ComputableInPolyTime (fun g : CNF Nat => some [g]) C O :=
    (optionSome Cs).comp (cons' (id' (encIn := C)) (const []))
  have next : ComputableInPolyTime (fun g : CNF Nat => (pivot g).map (slices g)) C O := by
    refine (optionElimWithInput (body := fun (g : CNF Nat) (v : Nat) => some (slices g v))
      pivot_poly (const (encOut := O) none) ((optionSome Cs).comp slices_poly)).of_enc_eq ?_
    intro g
    cases pivot g <;> rfl
  unfold plan
  exact ClauseMinimum.narrow_poly.ite unit next

#print axioms slices_poly
#print axioms plan_poly

end CanonicalResidual.SeedAutarky.Compact.Paired

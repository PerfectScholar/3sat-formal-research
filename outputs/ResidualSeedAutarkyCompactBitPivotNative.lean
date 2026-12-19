import ResidualSeedAutarkyCompactBitPivot
import ResidualScopeGuardAnchorChainNative

namespace CanonicalResidual.SeedAutarky.Compact.BitPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open _root_.CanonicalResidual.SeedAutarky.Compact.Paired

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev Ns := encList N
private abbrev B := encBool

private theorem choices_poly : ComputableInPolyTime choices C Ns := by
  have wide : ComputableInPolyTime (fun r : Clause Nat => decide (2 < r.length)) R B :=
    unary_lt' (const 2) (length_list L)
  unfold choices CoverSearch.wideRows
  exact ((map (fst N B)).comp (headD (encA := R) [])).comp (filter wide)

private theorem pin_poly (s : Bool) : ComputableInPolyTime (fun v : Nat => ([(v,s)] : Clause Nat)) N R :=
  cons' ((id' (encIn := N)).prod (const (encOut := B) s)) (const [])

theorem pick_poly : ComputableInPolyTime pick C (encOption N) := by
  let test := GuardAnchorChain.covers_poly.comp ((fst C N).prod ((pin_poly false).comp (snd C N)))
  exact findWithInput (test := fun g v => GuardAnchorChain.covers (g,[(v,false)])) choices_poly test

theorem split_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => split p.1 p.2) (encPair C N) Cs := by
  have one (s : Bool) := GuardAnchorChain.condition_poly.comp ((fst C N).prod ((pin_poly s).comp (snd C N)))
  exact cons' (one false) (cons' (one true) (const []))

theorem plan_poly : ComputableInPolyTime plan C (encOption Cs) := by
  have binary : ComputableInPolyTime (fun g : CNF Nat => some [g]) C (encOption Cs) :=
    (optionSome Cs).comp (cons' (id' (encIn := C)) (const []))
  have pickOrPaired := optionElimWithInput (body := fun (g : CNF Nat) v => some (split g v))
    pick_poly (CoverSearch.plan_poly 1) ((optionSome Cs).comp split_poly)
  refine (ClauseMinimum.narrow_poly.ite binary pickOrPaired).of_enc_eq ?_
  intro g
  by_cases small : ClauseMinimum.narrow g = true
  · simp [plan,small]
  · cases pivot : pick g <;> simp [plan,small,pivot]

#print axioms pick_poly
#print axioms split_poly
#print axioms plan_poly

end CanonicalResidual.SeedAutarky.Compact.BitPivot

import ResidualSplitPathBinaryAutarky
import ResidualSplitPathComponentPeelNative

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows_poly outsideRows_poly)
open TwoTerminal.SignedIncidence.Components (discover discover_poly)

set_option maxHeartbeats 1600000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Z := encList K
private abbrev Q := encPair C K
private abbrev Item := encPair N U
private abbrev P := encList Item

private theorem degree_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => degree p.1 p.2)
    (encPair C N) U := by
  have singleton := cons' (snd C N) (const (encOut := K) [])
  exact (length_list R).comp (localRows_poly.comp ((fst C N).prod singleton))

theorem profile_poly : ComputableInPolyTime profile C P :=
  mapWithInput (CNF.computableInPolyTime_distinctVars N) ((snd C N).prod degree_poly)

private theorem levels_poly : ComputableInPolyTime levels P (encList U) :=
  (AutarkyProfile.dedup_poly U).comp (map (snd N U))

private theorem atLevel_poly : ComputableInPolyTime (fun p : Profile × Nat => atLevel p.1 p.2)
    (encPair P U) K := by
  let q := encPair P U
  let kept := filterWithInput (test := fun (p : Profile × Nat) e => decide (e.2 ≤ p.2))
    (fst P U) (unary_le' (snd q Item).snd' (fst q Item).snd')
  exact (map (fst N U)).comp kept

private theorem without_poly : ComputableInPolyTime (fun p : Names × Nat => without p.1 p.2) (encPair K N) K :=
  filterWithInput (test := fun (p : Names × Nat) v => v != p.2)
    (fst K N) (bool_not.comp (beq (snd (encPair K N) N) (fst (encPair K N) N).snd'))

theorem masks_poly : ComputableInPolyTime masks C Z := by
  have lower := (mapWithInput (f := atLevel) levels_poly atLevel_poly).comp profile_poly
  have cuts := (mapWithInput (f := without) (id' (encIn := K)) without_poly).comp
    (CNF.computableInPolyTime_distinctVars N)
  exact listAppend' lower cuts

theorem regions_poly : ComputableInPolyTime regions C Z := by
  let candidates := flatMapWithInput (f := fun (f : CNF Nat) b => discover (f,b)) masks_poly discover_poly
  exact (AutarkyProfile.dedup_poly K).comp candidates

private theorem trim_poly : ComputableInPolyTime (fun p : Names × Clause Nat => trim p.1 p.2)
    (encPair K R) R := by
  let q := encPair K R
  exact filterWithInput (test := fun (p : Names × Clause Nat) l => p.1.contains l.1) (snd K R)
    (contains (fst q L).fst' (snd q L).fst')

theorem body_poly : ComputableInPolyTime (fun p : CNF Nat × Names => body p.1 p.2) Q C :=
  mapWithInput (f := fun (p : CNF Nat × Names) r => trim p.2 r) localRows_poly
    (trim_poly.comp ((fst Q R).snd'.prod (snd Q R)))

theorem passes_poly : ComputableInPolyTime (fun p : CNF Nat × Names => passes p.1 p.2) Q B :=
  beq (TwoTerminal.finishBinary_poly.comp body_poly) (const (some true))

theorem selected_poly : ComputableInPolyTime selected C Z :=
  filterWithInput (test := passes) regions_poly passes_poly

attribute [local irreducible] selected in
theorem erase_poly : ComputableInPolyTime erase C C :=
  outsideRows_poly.comp (id'.prod ((flatten N).comp selected_poly))

theorem attempt_poly : ComputableInPolyTime attempt C (encOption B) :=
  optionElimWithInput (body := fun (_ : CNF Nat) b => some b) ComponentPeel.attempt_poly
    (ComponentPeel.attempt_poly.comp erase_poly) ((optionSome B).comp (snd C B))

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky

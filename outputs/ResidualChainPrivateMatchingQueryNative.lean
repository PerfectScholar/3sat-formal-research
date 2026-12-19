
import ResidualChainPrivateMatchingRealization

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets.MatchingCover.Realization

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

abbrev PinList := List (Nat × Nat)

def checkPins (pins : PinList) : Bool :=
  pins.all fun p => (p.2 != 0) || !(pins.contains (p.1,1) || pins.contains (p.1,2))

private def portCode (p : Port k) : Nat × Nat := (p.1.val,p.2.val)

private theorem portCode_inj : Function.Injective (portCode (k := k)) := by
  intro a b eq
  exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))

def encodePins (pins : Finset (Port k)) : PinList := (selectedPorts pins).map portCode

private theorem appeared (pins : Finset (Port k)) (p : Port k) :
    portCode p ∈ encodePins pins ↔ p ∈ pins := by
  simp [encodePins,portCode_inj.eq_iff,selected_ports_mem]

theorem checkPins_exact (pins : Finset (Port k)) :
    checkPins (encodePins pins) = true ↔ Feasible pins := by
  constructor
  · intro good i hc
    have atCenter := List.all_eq_true.mp good (portCode (center i)) ((appeared ..).mpr hc)
    change ((false : Bool) || !((encodePins pins).contains (i.val,1) ||
      (encodePins pins).contains (i.val,2))) = true at atCenter
    simp only [Bool.false_or,Bool.not_or,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
      ne_eq,List.contains_iff_mem] at atCenter
    exact ⟨fun hit => atCenter.1 ((appeared ..).mpr hit),fun hit => atCenter.2 ((appeared ..).mpr hit)⟩
  · intro fits
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    by_cases first : v.2 = 0
    · have eq : v = center v.1 := Prod.ext rfl first
      have hc : center v.1 ∈ pins := eq ▸ (selected_ports_mem ..).mp hv
      have noL : (v.1.val,1) ∉ encodePins pins := fun hit => (fits v.1 hc).1 ((appeared ..).mp hit)
      have noR : (v.1.val,2) ∉ encodePins pins := fun hit => (fits v.1 hc).2 ((appeared ..).mp hit)
      simp [portCode,first,noL,noR]
    · have h : v.2.val ≠ 0 := fun eq => first (Fin.ext eq)
      simp [portCode,h]

private abbrev N := encNat
private abbrev B := encBool
private abbrev Pair := encPair N N
private abbrev ListCode := encList Pair

theorem checkPins_poly : ComputableInPolyTime checkPins ListCode B := by
  let pins := fst ListCode Pair
  let atPin := snd ListCode Pair
  let hasLeft := contains pins (atPin.fst'.prod (const (encOut := N) 1))
  let hasRight := contains pins (atPin.fst'.prod (const (encOut := N) 2))
  let nonCenter := bne atPin.snd' (const (encOut := N) 0)
  exact allWithInput (test := fun (pins : PinList) (p : Nat × Nat) =>
    (p.2 != 0) || !(pins.contains (p.1,1) || pins.contains (p.1,2))) id'
    (bool_or' nonCenter (bool_not.comp (bool_or' hasLeft hasRight)))

theorem check_query_exact (pins : Finset (Port k)) :
    checkPins (encodePins pins) = true ↔ (query pins).Satisfiable :=
  (checkPins_exact pins).trans (query_exact pins).symm

theorem one_path_controls :
    checkPins [(0,0)] = true ∧ checkPins [(0,1),(0,2)] = true ∧
      checkPins [(0,0),(0,1)] = false ∧ checkPins [(0,0),(0,2)] = false := by
  decide +kernel

#print axioms checkPins_exact
#print axioms checkPins_poly
#print axioms check_query_exact
#print axioms one_path_controls

end CanonicalResidual.ChainMatching.Resource.PrivateTickets.MatchingCover.Realization

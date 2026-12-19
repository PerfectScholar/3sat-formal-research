import ResidualOppositeBinarySeparatedShell

namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query encQuery)
open AffineRows (encSystem)
open ConditionalPartitionParity.Transversal.Range (exterior phaseInput)

set_option maxRecDepth 8500
set_option maxHeartbeats 2400000

abbrev Probe := CNF Nat × (Nat × Nat)

def entirelyExterior (p : Probe) : Bool :=
  decide (5 ≤ p.2.1) && decide (5 ≤ p.2.2)

def probeBoth (a c : Bool) (p : Probe) : Bool × Bool :=
  if entirelyExterior p then
    let bit := phaseImpossible (exteriorOnly p.1) p.2 a c
    (bit,bit)
  else
    (phaseImpossible (phaseInput p.1 false) p.2 a c,
     phaseImpossible (phaseInput p.1 true) p.2 a c)

theorem probeBoth_exact (a c : Bool) (p : Probe) :
    probeBoth a c p =
      (phaseImpossible (phaseInput p.1 false) p.2 a c,
       phaseImpossible (phaseInput p.1 true) p.2 a c) := by
  unfold probeBoth
  split
  · rename_i exteriorPair
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp exteriorPair
    exact Prod.ext
      (exterior_probe_exact p.1 false (of_decide_eq_true hu) (of_decide_eq_true hv) a c).symm
      (exterior_probe_exact p.1 true (of_decide_eq_true hu) (of_decide_eq_true hv) a c).symm
  · rfl

attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev G := encSystem
private abbrev D := encPair N N
private abbrev O := encPair B B
private abbrev I := encPair C D

private theorem renamed_poly : ComputableInPolyTime (fun f : CNF Nat => f.relabel exterior) C C := by
  have addFive : ComputableInPolyTime exterior N N := binary_add' id' (const 5)
  exact CNF.computableInPolyTime_relabel addFive

theorem exteriorOnly_poly : ComputableInPolyTime exteriorOnly C encQuery :=
  (const (encOut := G) ([] : XORSAT.System)).prod renamed_poly

theorem shellPhase_poly (b : Bool) : ComputableInPolyTime (fun f => phaseInput f b) C encQuery := by
  have produce := (const (encOut := G) (localShell b).1).prod
    (listAppend' (const (encOut := C) (localRows b)) renamed_poly)
  exact produce.of_enc_eq (fun f => by rw [shell_phase_product,joined,exteriorOnly,List.append_nil]; rfl)

theorem exteriorTest_poly : ComputableInPolyTime entirelyExterior I B := by
  let uv := snd C D
  exact bool_and' (binary_le' (const 5) uv.fst') (binary_le' (const 5) uv.snd')

theorem probeBoth_poly (a c : Bool) : ComputableInPolyTime (probeBoth a c) I O := by
  let edges := snd C D
  let form := fst C D
  let once := (phaseImpossible_poly a c).comp ((exteriorOnly_poly.comp form).prod edges)
  have copy : ComputableInPolyTime (fun x : Bool => (x,x)) B O := id'.prod id'
  let forPhase (b : Bool) := (phaseImpossible_poly a c).comp (((shellPhase_poly b).comp form).prod edges)
  let test := exteriorTest_poly.ite (copy.comp once) ((forPhase false).prod (forPhase true))
  exact test.of_enc_eq (fun p => by unfold probeBoth; rfl)

theorem shell_probe_still_distinguishes_phases :
    probeBoth false true ([],(3,4)) = (true,false) := by
  decide +kernel

theorem exterior_probe_on_ternary_control :
    probeBoth false false ([[(0,true),(1,true),(2,true)]],(5,6)) = (false,false) := by
  decide +kernel

end CanonicalResidual.OppositeBinaryBalance.Separated

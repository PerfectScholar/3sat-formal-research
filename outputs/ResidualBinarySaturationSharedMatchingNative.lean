
import ResidualBinarySaturationSharedMatching
import ResidualBinarySaturationCutMatchingNative
import ResidualBinarySaturationRelationalPortsNative

namespace CanonicalResidual.LocalBinary.SharedAssembly

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SemanticSupport.ForcedFlood (Plan plans guards plans_poly guards_poly)
open RelationalPorts (projectContext_poly)

set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev P := encPair Ns C
private abbrev Ps := encList P
private abbrev A := encPair C Ps
private abbrev J := encPair A C
private abbrev X := encPair C (encPair Ns C)

theorem context_poly (k : Nat) : ComputableInPolyTime (context k) C X := by
  have agenda : ComputableInPolyTime (fun f : CNF Nat => (f,plans k f)) C A := id'.prod (plans_poly k)
  let shell := fst A C
  let stable := snd A C
  have inspected : ComputableInPolyTime (fun p : CNF Nat × List Plan => (p,guards p.2)) A J :=
    id'.prod (guards_poly.comp (snd C Ps))
  have groups := ((flatten N).comp (map (fst Ns C))).comp shell.snd'
  have locks := (CNF.computableInPolyTime_distinctVars N).comp stable
  have pack := shell.fst'.prod ((listAppend' groups locks).prod stable)
  have build := pack.comp (inspected.comp agenda)
  exact build.of_enc_eq (fun f => by simp [context,List.flatMap_def])

theorem prepare_poly (k : Nat) : ComputableInPolyTime (prepare k) C C :=
  ((projectContext_poly).comp (context_poly k)).of_enc_eq (fun _ => rfl)

private theorem rejects_poly (k : Nat) : ComputableInPolyTime (rejects k) C encBool := by
  have view := ChainMatching.Layout.layout_poly.comp (ChainMatching.Layout.clean_poly.comp
    (CompanionCollapse.collapse_poly.comp (CompanionSquare.contract_poly.comp (prepare_poly k))))
  exact (ChainMatching.reject_poly.comp view).of_enc_eq (fun _ => rfl)

private theorem rejectsThrough_poly (k : Nat) : ComputableInPolyTime (rejectsThrough k) C encBool := by
  induction k with
  | zero => exact (rejects_poly 0).of_enc_eq (fun _ => rfl)
  | succ k ih => exact (bool_or' (rejects_poly (k+1)) ih).of_enc_eq (fun _ => rfl)

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) C (encOption encBool) :=
  ((rejectsThrough_poly k).ite (const (some false)) (CutScopes.run_poly k)).of_enc_eq (fun _ => rfl)

#print axioms context_poly
#print axioms run_poly

end CanonicalResidual.LocalBinary.SharedAssembly

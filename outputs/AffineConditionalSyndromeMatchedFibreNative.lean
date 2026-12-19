import AffineConditionalSyndromeMatchedFibre
import ResidualSemanticSupportChoiceMatchingNative
import AffineConditionalSyndromeForestDenseNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SemanticSupport
open CanonicalResidual.PhaseJoin.AffinePropagationBarrier (admissible admissible_iff admissible_poly)
open Turing.MultiTapeTM ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev W := encBits
private abbrev T := encBool
private abbrev C := encCNF
private abbrev L := encPair N T
private abbrev R := encList L
private abbrev V := encPair U L
private abbrev Vs := encList V
private abbrev Rows := encList Vs
private abbrev O := encOption T

theorem menus_poly : ComputableInPolyTime menus C Rows := by
  let value : ComputableInPolyTime (fun l : Literal Nat => label l.1) L V :=
    (const (encOut := U) 0).prod ((fst N T).prod (const (encOut := T) false))
  exact map ((map value) : ComputableInPolyTime (fun c : Clause Nat => c.map (fun l => label l.1)) R Vs)

theorem matched_poly : ComputableInPolyTime matched C T :=
  ChoiceMatching.decideMatch_poly.comp menus_poly

attribute [local irreducible] matched admissible

def recognizes (f : CNF Nat) : Bool := admissible f && matched f

theorem recognizes_poly : ComputableInPolyTime recognizes C T :=
  bool_and' admissible_poly matched_poly

theorem recognizes_full {f : CNF Nat} (hit : recognizes f = true) (z : Word (Occurrence.marks f).length) :
    z ∈ choices (Occurrence.marks f).length (Occurrence.variableBlocks f ++ Occurrence.clauseBlocks f) := by
  obtain ⟨shape,good⟩ := Bool.and_eq_true_iff.mp hit
  exact representatives_realize_all (fun c hc => ((admissible_iff f).mp shape c hc).2)
    ((matched_exact f).mp good) z

theorem recognizes_sat {f : CNF Nat} (hit : recognizes f = true) : f ∈ ThreeSAT := by
  let m := (Occurrence.marks f).length
  let z := Occurrence.target f
  have len : z.length = m := List.length_replicate
  have zero : ofList m z = 0 := by
    funext i
    simp [z,m,Occurrence.target,ofList,Bool.zero_eq_false]
  have width : ∀ c ∈ f, c.length ≤ 3 := fun c hc => ((admissible_iff f).mp
    (Bool.and_eq_true_iff.mp hit).1 c hc).2
  refine ⟨width,(Occurrence.encode_exact f width).mp ?_⟩
  change ofList z.length z ∈ choices z.length
    (DensePair.unpack ((Occurrence.variableBlocks f ++ Occurrence.clauseBlocks f).map (fun b => (b,[z]))) ++ [])
  rw [len,List.append_nil,Occurrence.neutral_pairs _ _ zero]
  exact recognizes_full hit _

abbrev Query := CNF Nat × Bits
abbrev encQuery := encPair C W

def probeSyndrome (q : Query) : Option Bool :=
  if decide (q.2.length = (Occurrence.marks q.1).length) && recognizes q.1 then some true else none

theorem probeSyndrome_exact {q : Query} {b : Bool} (out : probeSyndrome q = some b) :
    b = true ↔ ofList q.2.length q.2 ∈ choices q.2.length
      (Occurrence.variableBlocks q.1 ++ Occurrence.clauseBlocks q.1) := by
  unfold probeSyndrome at out
  split at out
  · rename_i found
    cases out
    obtain ⟨len,complete⟩ := Bool.and_eq_true_iff.mp found
    rw [of_decide_eq_true len]
    exact ⟨fun _ => recognizes_full complete _,fun _ => rfl⟩
  · contradiction

attribute [local irreducible] recognizes Occurrence.marks

theorem probeSyndrome_poly : ComputableInPolyTime probeSyndrome encQuery O := by
  let E := encPair U (encPair U L)
  let formula := fst C W
  let bits := snd C W
  let n := (length_list E).comp (Occurrence.marks_poly.comp formula)
  let rightWidth := decide_eq' (length_bits.comp bits) n
  have body := (bool_and' rightWidth (recognizes_poly.comp formula)).ite
    (const (encOut := O) (some true)) (const none)
  exact body

def probeMatchedCap (cap : Nat) (f : CNF Nat) : Option Bool :=
  if recognizes f then some true else FiberMass.probeForestCap cap f

def probeMatched (f : CNF Nat) : Option Bool :=
  if recognizes f then some true else FiberMass.probeForest f

theorem probeMatchedCap_exact {cap : Nat} {f : CNF Nat} {b : Bool} (out : probeMatchedCap cap f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold probeMatchedCap at out
  split at out
  · rename_i good
    cases out
    exact ⟨fun _ => recognizes_sat good,fun _ => rfl⟩
  · exact FiberMass.probeForestCap_exact out

theorem probeMatched_exact {f : CNF Nat} {b : Bool} (out : probeMatched f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold probeMatched at out
  split at out
  · rename_i good
    cases out
    exact ⟨fun _ => recognizes_sat good,fun _ => rfl⟩
  · exact FiberMass.probeForest_exact out

theorem probeMatchedCap_poly : ComputableInPolyTime (fun q : Nat × CNF Nat => probeMatchedCap q.1 q.2)
    (encPair U C) O :=
  (recognizes_poly.comp (snd U C)).ite (const (some true)) FiberMass.probeForestCap_poly

theorem probeMatched_poly : ComputableInPolyTime probeMatched C O :=
  recognizes_poly.ite (const (some true)) FiberMass.probeForest_poly

theorem P_eq_NP_if_matched_probe_total (total : ∀ f, ∃ b, probeMatched f = some b)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => (probeMatched f).getD false)
    (optionGetDWithInput probeMatched_poly (const false)) _ enc
  intro f
  obtain ⟨b,out⟩ := total f
  simpa only [out,Option.getD_some] using (probeMatched_exact out)

end BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre

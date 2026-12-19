import ResidualCyclicWindowDegreeGuidance
import ResidualCyclicWindowSupportGroupNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CommonNeighbors (adjacent adjacent_poly)

set_option maxRecDepth 22500
set_option maxHeartbeats 6500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev K := encPair N (encPair N N)
private abbrev Ks := encList K
private abbrev E := encPair N Ns
private abbrev Es := encList E
private abbrev O := encOption B

theorem neighbor_names_poly : ComputableInPolyTime (fun p : Formula × Nat => neighborNames p.1 p.2)
    (encPair C N) Ns := by
  let A := encPair C N
  let ctx := fst A N
  let test := adjacent_poly.comp (ctx.fst'.prod (ctx.snd'.prod (snd A N)))
  exact filterWithInput (test := fun (p : Formula × Nat) v => adjacent p.1 p.2 v)
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C N)) test

theorem highDegrees_poly : ComputableInPolyTime highDegrees C Es := by
  let names := CNF.computableInPolyTime_distinctVars N
  let entries := mapWithInput (f := fun (f : Formula) u => (u,neighborNames f u)) names
    ((snd C N).prod neighbor_names_poly)
  let len := (length_list N).comp (snd C E).snd'
  exact filterWithInput (test := fun (_ : Formula) (e : DegreeEntry) => decide (6 < e.2.length))
    entries (unary_lt' (const 6) len)

private theorem too_many_poly : ComputableInPolyTime tooMany Es B := by
  let len := (length_list N).comp (snd Es E).snd'
  exact anyWithInput (test := fun (_ : List DegreeEntry) (e : DegreeEntry) => decide (8 < e.2.length))
    id' (unary_lt' (const 8) len)

private theorem outside_scope_poly : ComputableInPolyTime (fun p : Scope × List Nat => outsideScope p.1 p.2)
    (encPair K Ns) Ns := by
  let A := encPair K Ns
  let scope := scope_names_poly.comp (fst A N).fst'
  exact filterWithInput (test := fun (p : Scope × List Nat) v => !(scopeNames p.1).contains v)
    (snd K Ns) (bool_not.comp (contains scope (snd A N)))

theorem fitsDegree_poly : ComputableInPolyTime (fun p : List DegreeEntry × Scope => fitsDegree p.1 p.2)
    (encPair Es K) B := by
  let A := encPair Es K
  let remaining := outside_scope_poly.comp ((fst A E).snd'.prod (snd A E).snd')
  let bound := unary_le' ((length_list N).comp remaining) (const 6)
  exact allWithInput
    (test := fun (p : List DegreeEntry × Scope) (e : DegreeEntry) => decide ((outsideScope p.2 e.2).length ≤ 6))
    (fst Es K) bound

theorem completeScopes_poly : ComputableInPolyTime (fun p : List Nat × List Nat => completeScopes p.1 p.2)
    (encPair Ns Ns) Ks := by
  let A := encPair Ns Ns
  let D := encPair A N
  let source := fst Ns Ns
  let required := snd Ns Ns
  let len := (length_list N).comp required
  let u := listGetDWithInput required (const 0) 0
  let v := listGetDWithInput required (const 1) 0
  let w := listGetDWithInput required (const 2) 0
  let case0 := scopeKeys_poly.comp source
  let case1each := mapWithInput
    (f := fun (p : (List Nat × List Nat) × Nat) w => (p.1.2.getD 0 0,p.2,w)) (fst A N).fst'
    ((u.comp (fst D N).fst').prod ((fst D N).snd'.prod (snd D N)))
  let case1 := flatMapWithInput
    (f := fun (p : List Nat × List Nat) v => p.1.map (fun w => (p.2.getD 0 0,v,w))) source case1each
  let case2 := mapWithInput (f := fun (p : List Nat × List Nat) w => (p.2.getD 0 0,p.2.getD 1 0,w))
    source ((u.comp (fst A N)).prod ((v.comp (fst A N)).prod (snd A N)))
  let case3 := cons' (u.prod (v.prod w)) (const (encOut := Ks) [])
  let fixed (k : Nat) := decide_eq' len (const k)
  let compute := (fixed 0).ite case0 ((fixed 1).ite case1 ((fixed 2).ite case2 ((fixed 3).ite case3 (const []))))
  exact compute.of_enc_eq (fun ⟨xs,ys⟩ => by
    rcases ys with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | ⟨t,tail⟩⟩⟩⟩ <;> rfl)

private theorem select_keys_poly : ComputableInPolyTime
    (fun p : List Nat × List DegreeEntry => if tooMany p.2 then [] else
      (completeScopes p.1 (p.2.map Prod.fst)).filter (fitsDegree p.2)) (encPair Ns Es) Ks := by
  let A := encPair Ns Es
  let profile := snd Ns Es
  let mandatory := (map (fst N Ns)).comp profile
  let candidates := completeScopes_poly.comp ((fst Ns Es).prod mandatory)
  let fits := fitsDegree_poly.comp ((fst A K).snd'.prod (snd A K))
  let passed := filterWithInput (test := fun (p : List Nat × List DegreeEntry) key => fitsDegree p.2 key)
    candidates fits
  exact (too_many_poly.comp profile).ite (const []) passed

theorem degreeKeys_poly : ComputableInPolyTime degreeKeys C Ks :=
  select_keys_poly.comp ((CNF.computableInPolyTime_distinctVars N).prod highDegrees_poly)

theorem degreeProbe_poly : ComputableInPolyTime degreeProbe C O :=
  findSome_poly degreeKeys_poly (recoverGroup_poly.comp groupSplit_poly)

def degreeSolve (tailCap : Nat) (f : Formula) : Option Bool :=
  (extraSolve tailCap f).orElse (fun _ => degreeProbe f)

theorem degreeSolve_agrees (tailCap : Nat) (f : Formula) : degreeSolve tailCap f = groupSolve tailCap f := by
  simp [degreeSolve,groupSolve,degreeProbe_agrees]

theorem degreeSolve_exact {tailCap : Nat} {f : Formula} {b : Bool} (result : degreeSolve tailCap f = some b) :
    b = true ↔ f.Satisfiable :=
  groupSolve_exact ((degreeSolve_agrees tailCap f).symm.trans result)

theorem degreeSolve_poly (tailCap : Nat) : ComputableInPolyTime (degreeSolve tailCap) C O :=
  FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly (extraSolve_poly tailCap) degreeProbe_poly

theorem degree_P_eq_NP_of_total_ternary {tailCap : Nat}
    (total : ∀ f : Formula, (∀ row ∈ f,row.length ≤ 3) → ∃ answer,degreeSolve tailCap f = some answer)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc :=
  group_P_eq_NP_of_total_ternary (fun f rows => by simpa only [degreeSolve_agrees] using total f rows) enc

#print axioms highDegrees_poly
#print axioms fitsDegree_poly
#print axioms completeScopes_poly
#print axioms degreeKeys_poly
#print axioms degreeProbe_poly
#print axioms degreeSolve_agrees
#print axioms degreeSolve_exact
#print axioms degreeSolve_poly
#print axioms degree_P_eq_NP_of_total_ternary

end CanonicalResidual.SettledCutBarriers.CyclicWindow

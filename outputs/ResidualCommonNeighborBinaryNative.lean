import ResidualCommonNeighborBinary

namespace CanonicalResidual.SettledCutBarriers.CommonNeighbors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide

set_option maxRecDepth 22500
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev D := encPair E U
private abbrev S := encList D
private abbrev LP := encPair L L
private abbrev J := encPair LP U
private abbrev Js := encList J

private theorem has_name_poly : ComputableInPolyTime (fun q : Clause Nat × Nat => hasName q.1 q.2)
    (encPair R N) B :=
  contains ((map (fst N B)).comp (fst R N)) (snd R N)

theorem adjacent_poly : ComputableInPolyTime (fun q : Formula × Edge => adjacent q.1 q.2.1 q.2.2)
    (encPair C E) B := by
  let Q := encPair C E
  let ends := snd C E
  let entry := fst Q R
  let row := snd Q R
  let u := entry.snd'.fst'
  let v := entry.snd'.snd'
  let seen := anyWithInput (test := fun (q : Formula × Edge) r => hasName r q.2.1 && hasName r q.2.2)
    (fst C E) (bool_and' (has_name_poly.comp (row.prod u)) (has_name_poly.comp (row.prod v)))
  exact bool_and' (bne ends.fst' ends.snd') seen

theorem score_poly : ComputableInPolyTime (fun q : Formula × Edge => score q.1 q.2.1 q.2.2)
    (encPair C E) U := by
  let Q := encPair C E
  let entry := fst Q N
  let w := snd Q N
  let first := adjacent_poly.comp (entry.fst'.prod (entry.snd'.fst'.prod w))
  let second := adjacent_poly.comp (entry.fst'.prod (entry.snd'.snd'.prod w))
  let members := filterWithInput
    (test := fun (q : Formula × Edge) w => adjacent q.1 q.2.1 w && adjacent q.1 q.2.2 w)
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C E)) (bool_and' first second)
  exact (length_list N).comp members

private theorem index_edges_poly : ComputableInPolyTime indexEdges V (encList E) := by
  let Q := encPair V N
  let inner := mapWithInput (f := fun (q : List Nat × Nat) v => (q.2,v))
    (fst V N) ((fst Q N).snd'.prod (snd Q N))
  let outer := mapWithInput (f := fun (xs : List Nat) u => xs.map (u,·)) id' inner
  exact ((flatten E).comp outer).of_enc_eq (fun xs => by simp [indexEdges,List.flatMap_def])

theorem scores_poly : ComputableInPolyTime scores C S := by
  have value : ComputableInPolyTime (fun q : Formula × Edge => (q.2,score q.1 q.2.1 q.2.2)) (encPair C E) D :=
    (snd C E).prod score_poly
  exact mapWithInput (f := fun (f : Formula) (e : Edge) => (e,score f e.1 e.2))
    (index_edges_poly.comp (CNF.computableInPolyTime_distinctVars N)) value

private theorem lookup_poly : ComputableInPolyTime (fun q : Scores × Edge => lookup q.1 q.2)
    (encPair S E) U := by
  let Q := encPair S E
  let found := findWithInput (test := fun (q : Scores × Edge) entry => entry.1 == q.2)
    (fst S E) (beq (snd Q D).fst' (fst Q D).snd')
  exact optionGetDWithInput (optionMapWithInput (f := fun (_ : Scores × Edge) entry => entry.2)
    found (snd Q D).snd') (const 0)

private theorem candidates_poly : ComputableInPolyTime candidates R (encList LP) := by
  let Q := encPair R L
  let first := (fst Q L).snd'
  let second := snd Q L
  let available := filterWithInput (test := fun (q : Clause Nat × Literal Nat) b => q.2.1 != b.1)
    (fst R L) (bne first.fst' second.fst')
  let inner := mapWithInput (f := fun (q : Clause Nat × Literal Nat) b => (q.2,b))
    available (first.prod second)
  let outer := mapWithInput (f := fun (r : Clause Nat) (a : Literal Nat) => (r.filter fun b => a.1 != b.1).map (a,·)) id' inner
  exact ((flatten LP).comp outer).of_enc_eq (fun r => by simp [candidates,List.flatMap_def])

private theorem score_pairs_poly : ComputableInPolyTime (fun q : Scores × Clause Nat => scorePairs q.1 q.2)
    (encPair S R) Js := by
  let Q := encPair S R
  let p := snd Q LP
  have reading : ComputableInPolyTime (fun q : (Scores × Clause Nat) × LiteralPair =>
      lookup q.1.1 (q.2.1.1,q.2.2.1)) (encPair Q LP) U :=
    lookup_poly.comp ((fst Q LP).fst'.prod (p.fst'.fst'.prod p.snd'.fst'))
  exact mapWithInput (f := fun (q : Scores × Clause Nat) (p : LiteralPair) => (p,lookup q.1 (p.1.1,p.2.1)))
    (candidates_poly.comp (snd S R)) (p.prod reading)

private theorem winners_poly : ComputableInPolyTime winners Js Js := by
  let Q := encPair Js J
  let every := allWithInput (test := fun (q : List (LiteralPair × Nat) × (LiteralPair × Nat)) x => decide (x.2 ≤ q.2.2))
    (fst Js J) (unary_le' (snd Q J).snd' (fst Q J).snd'.snd')
  exact filterWithInput (test := fun (xs : List (LiteralPair × Nat)) p => xs.all (fun q => decide (q.2 ≤ p.2))) id' every

private theorem pair_clause_poly : ComputableInPolyTime pairClause LP R :=
  cons' (fst L L) (cons' (snd L L) (const []))

theorem binary_row_poly : ComputableInPolyTime (fun q : Scores × Clause Nat => binaryRow q.1 q.2)
    (encPair S R) C := by
  let row := snd S R
  let short := unary_le' ((length_list L).comp row) (const 2)
  let emit := map (pair_clause_poly.comp (fst LP U))
  let finish := (listIsEmpty' J).ite (const [[]]) emit
  let best := finish.comp (winners_poly.comp score_pairs_poly)
  exact (short.ite (cons' row (const [])) best).of_enc_eq (fun q => by
    by_cases h : q.2.length ≤ 2
    · simp [binaryRow,h,encCNF,encList_cons]
    · simp [binaryRow,h,encCNF,Function.comp_def])

theorem binary_poly : ComputableInPolyTime binary C C := by
  let shared := mapWithInput (f := fun (q : Scores × Formula) r => binaryRow q.1 r)
    (snd S C) (binary_row_poly.comp ((fst (encPair S C) R).fst'.prod (snd (encPair S C) R)))
  exact (((flatten R).comp shared).comp (scores_poly.prod id')).of_enc_eq
    (fun f => by simp only [binary,List.flatMap_def]; rfl)

theorem probe_poly : ComputableInPolyTime probe C (encOption B) :=
  (TwoSAT.computableInPolyTime_solve.comp binary_poly).ite (const (some true)) (const none)

def solve (tailCap : Nat) (f : Formula) : Option Bool :=
  (probe f).orElse (fun _ => OrdinarySettledBackdoor.solve tailCap f)

theorem solve_exact {tailCap : Nat} {f : Formula} {b : Bool} (answer : solve tailCap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases present : probe f with
  | none => exact OrdinarySettledBackdoor.solve_exact (by simpa [solve,present] using answer)
  | some r =>
    have recovered := probe_sound (present.trans (by simpa [solve,present] using answer))
    exact ⟨fun _ => recovered.2,fun _ => recovered.1⟩

theorem solve_poly (tailCap : Nat) : ComputableInPolyTime (solve tailCap) C (encOption B) :=
  FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly probe_poly (OrdinarySettledBackdoor.solve_poly tailCap)

theorem solve_preserves_settled {tailCap : Nat} {f : Formula} {b : Bool}
    (old : OrdinarySettledBackdoor.solve tailCap f = some b) : solve tailCap f = some b := by
  cases hit : probe f with
  | none => simpa [solve,hit] using old
  | some a =>
    obtain ⟨truth,sat⟩ := probe_sound hit
    have equal := (OrdinarySettledBackdoor.solve_exact old).mpr sat
    simp [solve,hit,truth,equal]

def decision (tailCap : Nat) (f : Formula) : Bool :=
  FiveBoundary.widthCheck f && (solve tailCap f).getD false

theorem P_eq_NP_of_total_ternary {tailCap : Nat}
    (total : ∀ f : Formula, (∀ row ∈ f,row.length ≤ 3) → ∃ answer,solve tailCap f = some answer)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have time : ComputableInPolyTime (decision tailCap) C B :=
    bool_and' FiveBoundary.widthCheck_poly (optionGetDWithInput (solve_poly tailCap) (const false))
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨decision tailCap,time,fun f => ?_⟩
  change ((∀ row ∈ f,row.length ≤ 3) ∧ f.Satisfiable) ↔ decision tailCap f = true
  by_cases valid : ∀ row ∈ f,row.length ≤ 3
  · obtain ⟨b,found⟩ := total f valid
    rw [and_iff_right valid]
    simpa [decision,(FiveBoundary.widthCheck_exact f).mpr valid,found] using (solve_exact found).symm
  · have bad : FiveBoundary.widthCheck f = false :=
      Bool.eq_false_of_not_eq_true (fun yes => valid ((FiveBoundary.widthCheck_exact f).mp yes))
    simp [decision,valid,bad]

#print axioms scores_poly
#print axioms binary_poly
#print axioms probe_poly
#print axioms solve_exact
#print axioms solve_poly
#print axioms solve_preserves_settled
#print axioms P_eq_NP_of_total_ternary

end CanonicalResidual.SettledCutBarriers.CommonNeighbors

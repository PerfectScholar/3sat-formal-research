import ResidualProbeSharedSeedPairCoverRookRecover
import ResidualProbeSharedSeedPairBipartiteNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookRecovery

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open TwinQuotient (WeightedQuery weightedWithin)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ss := encList Ns
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev C := encPair N E
private abbrev L := encList C
private abbrev W := encPair (encPair Es Es) N

set_option maxHeartbeats 1700000

private theorem closed_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) => closed p.1 p.2.1 p.2.2)
    (encPair Es E) B :=
  bool_or' (beq (snd Es E).fst' (snd Es E).snd') CliqueRungs.edgeIn_poly

private theorem star_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) => star p.1 p.2)
    (encPair Es E) Ns := by
  let context := fst (encPair Es E) N
  let v := snd (encPair Es E) N
  let first := closed_poly.comp (context.fst'.prod (context.snd'.fst'.prod v))
  let second := closed_poly.comp (context.fst'.prod (context.snd'.snd'.prod v))
  exact filterWithInput (test := fun (p : Edges × (Nat × Nat)) v => closed p.1 p.2.1 v && closed p.1 p.2.2 v)
    (vertices_poly.comp (fst Es E)) (bool_and' first second)

theorem stars_poly : ComputableInPolyTime stars Es Ss := by
  exact (AutarkyProfile.dedup_poly Ns).comp (mapWithInput (f := star) id' star_poly)

private theorem incident_poly : ComputableInPolyTime (fun p : List (List Nat) × Nat => incident p.1 p.2)
    (encPair Ss N) Ns := by
  let context := fst (encPair Ss N) U
  let index := snd (encPair Ss N) U
  have member := contains (listGetDWithInput context.fst' index ([] : List Nat)) context.snd'
  have filtered := filterWithInput (test := fun (p : List (List Nat) × Nat) i => (p.1.getD i []).contains p.2)
    (unary_range' ((length_list Ns).comp (fst Ss N))) member
  exact ((map unary_to_binary).comp filtered).of_enc_eq (fun p => by simp [incident])

private theorem pairPorts_poly : ComputableInPolyTime (fun p : List Nat × Nat => pairPorts p.1 p.2)
    (encPair Ns N) E := by
  let ids := fst Ns N
  let v := snd Ns N
  let first := binary_mul' (const 2) (listGetDWithInput ids (const (encOut := U) 0) 0)
  let second := binary_mul' (const 2) (listGetDWithInput ids (const (encOut := U) 1) 0)
  let privatePort := binary_add' (binary_mul' (const 2) v) (const 1)
  have both := first.prod ((unary_lt' (const 1) ((length_list N).comp ids)).ite second privatePort)
  exact both.of_enc_eq (fun p => by simp [pairPorts])

theorem root_poly : ComputableInPolyTime root Es L := by
  let state := encPair Ss Ns
  let v := snd state N
  let member := incident_poly.comp ((fst state N).fst'.prod v)
  let endpoints := pairPorts_poly.comp (member.prod v)
  exact (mapWithInput (f := fun (p : List (List Nat) × List Nat) v => (v,pairPorts (incident p.1 v) v)) (snd Ss Ns)
    (v.prod endpoints)).comp (stars_poly.prod vertices_poly)

private theorem orient_poly : ComputableInPolyTime (fun p : List Nat × RookLayout.Cell => orient p.1 p.2)
    (encPair Ns C) C := by
  let cell := snd Ns C
  exact (contains (fst Ns C) cell.snd'.fst').ite (cell.fst'.prod (cell.snd'.snd'.prod cell.snd'.fst')) cell

private theorem paintOf_poly : ComputableInPolyTime paintOf Es Ns :=
  BinaryFrameMonomials.center_poly.comp coloring_poly

theorem recover_poly : ComputableInPolyTime recover Es (encOption L) := by
  let endpoints := (map (snd N E)).comp (id' (encIn := L))
  let isBipartite := TwoSAT.computableInPolyTime_solve.comp (coloring_poly.comp endpoints)
  let state := encPair Ns L
  let input := fst state C
  let rotate := orient_poly.comp (input.fst'.prod (snd state C))
  have oriented := (mapWithInput (f := fun (p : List Nat × RookLayout.Layout) a => orient p.1 a) (snd Ns L) rotate).comp
    ((paintOf_poly.comp endpoints).prod (id' (encIn := L)))
  exact (isBipartite.ite ((optionSome L).comp oriented) (const none)).comp root_poly

theorem solve_poly : ComputableInPolyTime solve W (encOption B) := by
  have layoutPlan := recover_poly.comp (fst (encPair Es Es) N).fst'
  change ComputableInPolyTime (fun q : WeightedQuery => (recover q.1.1).bind (RookLayout.solve q)) W (encOption B)
  have run := optionElimWithInput (body := RookLayout.solve) layoutPlan (const none) RookLayout.solve_poly
  exact run.of_enc_eq (fun q => by cases h : recover q.1.1 <;> simp [h])

def portfolio (k cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve q).orElse (fun _ => CliqueRungs.portfolio k cap width q)

theorem portfolio_exact {k cap width : Nat} {q : WeightedQuery} {b : Bool}
    (answer : portfolio k cap width q = some b) : b = true ↔ weightedWithin q := by
  cases h : solve q with
  | none => exact CliqueRungs.portfolio_exact (by simpa [portfolio,h] using answer)
  | some a =>
    have equal : a = b := by simpa [portfolio,h] using answer
    exact solve_exact (equal ▸ h)

theorem portfolio_preserves {k cap width : Nat} {q : WeightedQuery} {b : Bool}
    (old : CliqueRungs.portfolio k cap width q = some b) : portfolio k cap width q = some b := by
  cases new : solve q with
  | none => simpa [portfolio,new] using old
  | some a =>
    have equal := Bool.eq_iff_iff.mpr ((solve_exact new).trans (CliqueRungs.portfolio_exact old).symm)
    simp [portfolio,new,equal]

attribute [local irreducible] solve CliqueRungs.portfolio

theorem portfolio_poly (k cap width : Nat) : ComputableInPolyTime (portfolio k cap width) W (encOption B) := by
  have branch := optionElimWithInput (body := fun (_ : WeightedQuery) b => some b) solve_poly
    (CliqueRungs.portfolio_poly k cap width) ((optionSome B).comp (snd W B))
  exact branch.of_enc_eq (fun q => by cases h : solve q <;> simp [portfolio,h])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookRecovery

import ResidualUnitBankAdaptiveSharedGateMajorityPocketRepairConflict

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open MajorityPocket (Query Trial)
open GuardedLayerCut.Bank.Horn.Branch.Board (core core_poly)

set_option maxHeartbeats 550000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev KS := encList K
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev V := encPair K K
private abbrev P := encPair C K
private abbrev S := encPair C V
private abbrev Q := encPair C N
private abbrev J := encPair Q N

private theorem fixed_literal_poly : ComputableInPolyTime (fun p : Plan × Literal Nat =>
    fixedTrue p.1.2.1 p.1.2.2 p.2) (encPair S L) B := by
  let info := (fst S L).snd'
  let lit := snd S L
  have frozen := bool_not.comp (contains info.snd' lit.fst')
  exact bool_and' frozen (beq (contains info.fst' lit.fst') lit.snd')

private theorem fixed_row_poly : ComputableInPolyTime (fun p : Plan × Clause Nat =>
    p.2.any (fixedTrue p.1.2.1 p.1.2.2)) (encPair S R) B := by
  let ctx := encPair S R
  have lit := fixed_literal_poly.comp ((fst ctx L).fst'.prod (snd ctx L))
  exact anyWithInput (snd S R) lit

private theorem matches_poly : ComputableInPolyTime (fun p : (Plan × Clause Nat) × Clause Nat =>
    matchesOrigin p.1.1 p.1.2 p.2) (encPair (encPair S R) R) B := by
  let ctx := encPair S R
  let q := fst ctx R
  let r := snd ctx R
  have live := bool_not.comp (fixed_row_poly.comp (q.fst'.prod r))
  have projected := Repair.project_poly.comp (q.fst'.snd'.snd'.prod r)
  exact bool_and' live (beq projected q.snd')

theorem origin_poly : ComputableInPolyTime (fun p : Plan × Clause Nat => origin p.1 p.2)
    (encPair S R) (encOption R) := by
  let ask := (fst S R).fst'
  have found : ComputableInPolyTime (fun p : Plan × Clause Nat => p.1.1.filter (matchesOrigin p.1 p.2))
      (encPair S R) C :=
    filterWithInput (test := fun (p : Plan × Clause Nat) (r : Clause Nat) => matchesOrigin p.1 p.2 r) ask matches_poly
  exact listHead?WithInput found

private theorem flat_origins (s : Plan) (rows : CNF Nat) :
    (rows.flatMap fun r => (origin s r).toList) = origins s rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih => cases key : origin s r <;> simp [origins,List.flatMap_cons,key,ih]

theorem origins_poly : ComputableInPolyTime (fun p : Plan × CNF Nat => origins p.1 p.2)
    (encPair S C) C := by
  let ctx := encPair S R
  have emit : ComputableInPolyTime (fun p : Plan × Clause Nat => (origin p.1 p.2).toList) ctx C :=
    (optionElimWithInput (body := fun (_ : Plan × Clause Nat) r => [r]) origin_poly (const [])
      (cons' (snd ctx R) (const []))).of_enc_eq (fun p => by cases origin p.1 p.2 <;> rfl)
  have outgoing := flatMapWithInput (f := fun (s : Plan × CNF Nat) (r : Clause Nat) => (origin s.1 r).toList)
    (snd S C) (emit.comp ((fst (encPair S C) R).fst'.prod (snd (encPair S C) R)))
  exact outgoing.of_enc_eq (g := fun p : Plan × CNF Nat => origins p.1 p.2)
    (fun p => congrArg C (flat_origins p.1 p.2).symm)

theorem frontier_poly : ComputableInPolyTime (fun p : Plan × CNF Nat => frontier p.1 p.2) (encPair S C) R := by
  let ctx := encPair S C
  let vars := (fst ctx L).fst'.snd'.snd'
  let lit := (snd ctx L).fst'
  have flat := (flatten L).comp origins_poly
  have kept : ComputableInPolyTime (fun p : Plan × CNF Nat =>
      (origins p.1 p.2).flatten.filter (fun l => !p.1.2.2.contains l.1)) ctx R :=
    filterWithInput (test := fun (p : Plan × CNF Nat) (l : Literal Nat) => !p.1.2.2.contains l.1)
      flat (bool_not.comp (contains vars lit))
  exact (AutarkyProfile.dedup_poly L).comp kept

theorem conflict_poly : ComputableInPolyTime conflict S R :=
  frontier_poly.comp (id'.prod (core_poly.comp Repair.trim_poly))

theorem released_poly : ComputableInPolyTime released S K :=
  (AutarkyProfile.dedup_poly N).comp ((map (fst N B)).comp conflict_poly)

theorem widen_poly : ComputableInPolyTime widen S S := by
  let data := snd C V
  have larger := listAppend' data.snd' released_poly
  exact (fst C V).prod (data.fst'.prod larger)

theorem advance_poly : ComputableInPolyTime advance S S := by
  have binary := BinaryCells.binary_poly.comp Repair.trim_poly
  have tested := TwoSAT.computableInPolyTime_solve.comp Repair.trim_poly
  exact binary.ite (tested.ite id' widen_poly) id'

private theorem budget_poly : ComputableInPolyTime budget S encUnary := by
  have names := (CNF.computableInPolyTime_distinctVars N).comp (fst C V)
  exact unary_sub' ((length_list N).comp names) ((length_list N).comp (snd C V).snd')

private def sizeBudget (p : Repair.Problem) : Nat :=
  let s := prepare p.1 p.2
  let m := (K s.1.distinctVars).length
  2*(C s.1).length + 1 + (2*(K s.2.1).length + 1 + m*(2*m+1))

private theorem size_budget_poly : PolyBounded (fun p : Repair.Problem => (P p).length) sizeBudget := by
  let start := Repair.prepare_poly
  let body := start.fst'
  let frame := start.snd'.fst'
  let names := (CNF.computableInPolyTime_distinctVars N).comp body
  let m := names.polyBounded_length
  have tail := m.mul (((PolyBounded.const 2).mul m).add (.const 1))
  exact (((PolyBounded.const 2).mul body.polyBounded_length).add (.const 1)).add
    ((((PolyBounded.const 2).mul frame.polyBounded_length).add (.const 1)).add tail)

private theorem state_size (p : Repair.Problem) (n : Nat) :
    (S (advance^[n] (prepare p.1 p.2))).length ≤ sizeBudget p := by
  let s := prepare p.1 p.2
  let t := advance^[n] s
  let m := (K s.1.distinctVars).length
  obtain ⟨body,votes,unique,sub⟩ := rounds_shape (prepared_shape p.1 p.2) n
  change t.1 = s.1 at body
  change t.2.1 = s.2.1 at votes
  have covered : t.2.2 ⊆ s.1.distinctVars := body ▸ sub
  have count : t.2.2.length ≤ m := (unique.length_le_of_subset covered).trans
    (length_le_length_encList N _)
  have each (x : Nat) (used : x ∈ t.2.2) : (N x).length ≤ m :=
    length_le_encList_of_mem N (covered used)
  have bits : (K t.2.2).length ≤ m*(2*m+1) :=
    (length_encList_le N _ each).trans (Nat.mul_le_mul_right _ count)
  change ((encPair C (encPair K K)) t).length ≤ _
  rw [length_encPair,length_encPair,body,votes]
  change 2*(C s.1).length + 1 + (2*(K s.2.1).length + 1 + (K t.2.2).length) ≤
    2*(C s.1).length + 1 + (2*(K s.2.1).length + 1 + m*(2*m+1))
  omega

theorem close_prepared_poly : ComputableInPolyTime (fun p : Repair.Problem => close (prepare p.1 p.2)) P S := by
  have fuel := budget_poly.comp Repair.prepare_poly
  exact iterate fuel Repair.prepare_poly advance_poly size_budget_poly (fun p n _ => state_size p n)

private theorem feasible_poly : ComputableInPolyTime feasible S B := by
  have binary := BinaryCells.binary_poly.comp Repair.trim_poly
  have reply := TwoSAT.computableInPolyTime_solve.comp Repair.trim_poly
  exact binary.ite reply (const false)

theorem check_poly : ComputableInPolyTime (fun p : Repair.Problem => check p.1 p.2) P B :=
  feasible_poly.comp close_prepared_poly

private theorem compose_poly : ComputableInPolyTime
    (fun p : (Names × Names × Names) × Nat => compose p.1.1 p.1.2.1 p.1.2.2.contains p.2)
    (encPair (encPair K V) N) B := by
  let p := fst (encPair K V) N
  let v := snd (encPair K V) N
  exact (contains p.snd'.fst' v).ite (contains p.snd'.snd' v) (contains p.fst' v)

theorem witness_poly : ComputableInPolyTime (fun p : Repair.Problem => witness p.1 p.2) P K := by
  let ctx := encPair K (encPair K V)
  have start : ComputableInPolyTime (fun p : Repair.Problem => (p.2,close (prepare p.1 p.2))) P (encPair K S) :=
    (snd C K).prod close_prepared_poly
  have plan := snd K S
  have found := BinaryFrameMonomials.center_poly.comp (Repair.trim_poly.comp plan)
  have package : ComputableInPolyTime (fun p : Names × Plan =>
      (p.1,p.2.2.1,p.2.2.2,BinaryFrameMonomials.center (trim p.2))) (encPair K S) ctx :=
    (fst K S).prod (plan.snd'.fst'.prod (plan.snd'.snd'.prod found))
  have decideName : ComputableInPolyTime (fun p : (Names × (Names × Names × Names)) × Nat =>
      compose p.1.2.1 p.1.2.2.1 p.1.2.2.2.contains p.2) (encPair ctx N) B :=
    compose_poly.comp ((fst ctx N).snd'.prod (snd ctx N))
  have write : ComputableInPolyTime (fun p : Names × (Names × Names × Names) =>
      p.1.filter (compose p.2.1 p.2.2.1 p.2.2.2.contains)) ctx K :=
    filterWithInput (test := fun (p : Names × (Names × Names × Names)) v =>
      compose p.2.1 p.2.2.1 p.2.2.2.contains v) (fst K (encPair K V)) decideName
  exact (write.comp (package.comp start)).of_enc_eq (g := fun p : Repair.Problem => witness p.1 p.2) (fun _ => rfl)

theorem offer_poly : ComputableInPolyTime (fun p : Trial => offer p.1 p.2) J KS := by
  have yes := check_poly.comp ((fst Q N).fst'.prod MajorityPocket.pocket_poly)
  exact yes.ite (cons' MajorityPocket.pocket_poly (const ([] : List Names))) (const [])

theorem atPort_poly : ComputableInPolyTime atPort Q KS :=
  flatMapWithInput (f := offer) ((CNF.computableInPolyTime_distinctVars N).comp (fst C N)) offer_poly

theorem areas_poly : ComputableInPolyTime areas C KS :=
  flatMapWithInput (f := fun f r => atPort (f,r)) (CNF.computableInPolyTime_distinctVars N) atPort_poly

theorem contract_poly : ComputableInPolyTime contract C C :=
  TwoTerminal.outsideRows_poly.comp (id'.prod ((flatten N).comp areas_poly))

theorem run_poly : ComputableInPolyTime run C (encOption B) :=
  BinaryTorsoPath.Mixed.orElse_poly (RelaxationClosure.run_poly.comp contract_poly) Repair.run_poly

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict

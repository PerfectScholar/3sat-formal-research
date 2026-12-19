import ResidualUnitBankAdaptiveSharedGateMajorityPocketWidthGuardSchedule

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open MajorityPocket (Trial)
open Conflict (budget prepared_shape feasible)

set_option maxHeartbeats 600000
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
private abbrev W := encPair S K

theorem openAll_poly : ComputableInPolyTime (fun p : Query => openAll p.1 p.2) W S := by
  let s := fst S K
  have openNames := listAppend' s.snd'.snd' (snd S K)
  exact s.fst'.prod (s.snd'.fst'.prod openNames)

theorem frame_poly : ComputableInPolyTime frame W C := Repair.trim_poly.comp openAll_poly

private theorem stay_poly : ComputableInPolyTime (fun p : Plan × Clause Nat => stay p.1 p.2) (encPair S R) R := by
  let ctx := encPair S R
  let saved := fst ctx L
  let lit := snd ctx L
  have frozen := bool_not.comp (contains saved.fst'.snd'.snd' lit.fst')
  have guardNames : ComputableInPolyTime (fun p : Plan × Clause Nat =>
      p.2.filter (fun l => !p.1.2.2.contains l.1)) ctx R :=
    filterWithInput (test := fun (p : Plan × Clause Nat) (l : Literal Nat) => !p.1.2.2.contains l.1)
      (snd S R) frozen
  have literal : ComputableInPolyTime (fun p : (Names × Clause Nat) × Literal Nat =>
      (p.2.1,p.1.1.contains p.2.1)) (encPair (encPair K R) L) L :=
    (snd (encPair K R) L).fst'.prod
      (contains (fst (encPair K R) L).fst' (snd (encPair K R) L).fst')
  have create := mapWithInput (f := fun (p : Names × Clause Nat) (l : Literal Nat) => (l.1,p.1.contains l.1))
    (snd K R) literal
  exact ((AutarkyProfile.dedup_poly L).comp create).comp ((fst S R).snd'.fst'.prod guardNames)

theorem guards_poly : ComputableInPolyTime guards W C := by
  have long := (filter (unary_lt' (const 2) (length_list L))).comp frame_poly
  have guard : ComputableInPolyTime (fun p : Query × Clause Nat => stay p.1.1 p.2) (encPair W R) R :=
    stay_poly.comp ((fst W R).fst'.prod (snd W R))
  exact mapWithInput (f := fun (p : Query) (r : Clause Nat) => stay p.1 r) long guard

theorem joint_poly : ComputableInPolyTime joint W C := by
  have short := (filter (unary_le' (length_list L) (const 2))).comp frame_poly
  exact listAppend' short guards_poly

private theorem model_poly : ComputableInPolyTime model W K := BinaryFrameMonomials.center_poly.comp joint_poly

private theorem realize_poly : ComputableInPolyTime (fun p : Query × Names => realize p.1.1 p.1.2 p.2.contains)
    (encPair W K) S := by
  let ctx := encPair W K
  let plan := (fst W K).fst'
  let offered := (fst W K).snd'
  let saved := fst ctx N
  let v := snd ctx N
  have moved := bool_not.comp (beq (contains saved.snd' v) (contains saved.fst'.fst'.snd'.fst' v))
  have changes : ComputableInPolyTime (fun p : Query × Names => changed p.1.1.2.1 p.1.2 p.2.contains)
      ctx K := filterWithInput (test := fun (p : Query × Names) x => p.2.contains x != p.1.1.2.1.contains x)
        offered moved
  exact plan.fst'.prod (plan.snd'.fst'.prod (listAppend' plan.snd'.snd' changes))

private theorem model_test_poly : ComputableInPolyTime (fun p : Query × Names =>
    (joint p.1).eval p.2.contains && (frame p.1).eval p.2.contains) (encPair W K) B := by
  let ctx := encPair W K
  have bit := contains (fst ctx N).snd' (snd ctx N)
  have guards := CNF.computableInPolyTime_eval (σ := fun (p : Query × Names) x => p.2.contains x)
    (joint_poly.comp (fst W K)) bit
  have all := CNF.computableInPolyTime_eval (σ := fun (p : Query × Names) x => p.2.contains x)
    (frame_poly.comp (fst W K)) bit
  exact bool_and' guards all

theorem pick_poly : ComputableInPolyTime pick W (encOption S) := by
  have allowed := bool_and' (ScopeProjection.width_poly.comp frame_poly) (BinaryCells.binary_poly.comp joint_poly)
  have tryModel : ComputableInPolyTime (fun p : Query × Names =>
      if (joint p.1).eval p.2.contains && (frame p.1).eval p.2.contains
      then some (realize p.1.1 p.1.2 p.2.contains) else none) (encPair W K) (encOption S) :=
    model_test_poly.ite ((optionSome S).comp realize_poly) (const none)
  exact (allowed.ite (tryModel.comp (id'.prod model_poly)) (const none)).of_enc_eq (g := pick) (fun _ => rfl)

namespace Schedule

private theorem decideAdvance_poly : ComputableInPolyTime
    (fun p : Plan × Plan => if wantsGuard p.1 p.2 then (pick (p.1,Conflict.released p.1)).getD p.2 else p.2)
    (encPair S S) S := by
  let old := fst S S
  let next := snd S S
  have ok := BinaryCells.binary_poly.comp Repair.trim_poly
  have trigger := bool_and' (ok.comp old) (bool_not.comp (ok.comp next))
  have seek := pick_poly.comp (old.prod (Conflict.released_poly.comp old))
  exact trigger.ite (optionGetDWithInput seek next) next

theorem advance_poly : ComputableInPolyTime advance S S := by
  exact (decideAdvance_poly.comp (id'.prod Conflict.advance_poly)).of_enc_eq (g := advance) (fun _ => rfl)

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
  BinaryTorsoPath.Mixed.orElse_poly (RelaxationClosure.run_poly.comp contract_poly) Conflict.run_poly

end Schedule
end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard

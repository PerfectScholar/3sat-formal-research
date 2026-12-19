import ResidualSemanticSupportPrivateWitnessConnector

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open Factored (Reply Plan BlockCache)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff width_poly)

set_option maxHeartbeats 1950000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev Lit := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Job := encPair C C
private abbrev Fs := encList C
private abbrev Plans := encList (encPair C Fs)
private abbrev Model := encOption Ns
private abbrev Replies := encOption Model
private abbrev Record := encPair C Model
private abbrev Memo := encList Record

theorem cut_poly : ComputableInPolyTime (fun p : CNF Nat × Names => cut p.1 p.2)
    (encPair C Ns) Job := by
  let row := encPair R N
  let rows := encList row
  let prep := (map ((fst R U).prod (unary_to_binary.comp (snd R U)))).comp (zipIdx R)
  let base := encPair Ns rows
  let ctx := fst base row
  let line := snd base row
  let selected := contains ctx.fst' line.snd'
  let through := filterWithInput (test := fun (p : Names × List (Clause Nat × Nat)) item => p.1.contains item.2)
    (snd Ns rows) selected
  let outside := filterWithInput (test := fun (p : Names × List (Clause Nat × Nat)) item => !p.1.contains item.2)
    (snd Ns rows) (bool_not.comp selected)
  let read := map (fst R N)
  let machine := ((read.comp outside).prod (read.comp through)).comp
    ((snd C Ns).prod (prep.comp (fst C Ns)))
  apply machine.of_enc_eq
  intro p
  simp [cut,Function.comp_apply]
  rfl

private theorem extend_poly : ComputableInPolyTime
    (fun p : Clause Nat × List (Clause Nat) => p.1.flatMap (fun l => p.2.map (l :: ·))) (encPair R C) C := by
  let arg := encPair R C
  let lit := snd arg Lit
  let add := cons' (fst (encPair arg Lit) R).snd' (snd (encPair arg Lit) R)
  have prepend := mapWithInput (f := fun (p : (Clause Nat × List (Clause Nat)) × Literal Nat) w => p.2 :: w)
    (fst arg Lit).snd' add
  exact flatMapWithInput (fst R C) prepend

theorem choose_poly (s : Nat) : ComputableInPolyTime (choose s) C C := by
  let empty := listIsEmpty' R
  induction s with
  | zero =>
    have zero : ComputableInPolyTime (fun g : CNF Nat => if g.isEmpty then [[]] else []) C C :=
      empty.ite (const [[]]) (const [])
    exact zero.of_enc_eq (fun g => by cases g <;> rfl)
  | succ s ih =>
    let tail := ih.comp (listTail R)
    let all := extend_poly.comp ((headD (encA := R) (encL := encList R) []).prod tail)
    have machine := empty.ite (const ([[]] : CNF Nat)) all
    apply machine.of_enc_eq
    intro g
    cases g <;> rfl

theorem pin_rows_poly : ComputableInPolyTime pinRows R C := by
  unfold pinRows
  exact map (cons' (id' (encIn := Lit)) (const []))

attribute [local irreducible] choose pinRows in
theorem branches_poly (s : Nat) : ComputableInPolyTime (branches s) Job Fs := by
  let ws := (choose_poly s).comp (snd C C)
  let form := listAppend' (pin_rows_poly.comp (snd Job R)) (fst Job R).fst'
  unfold branches
  exact (AutarkyProfile.dedup_poly C).comp
    (mapWithInput (f := fun q w => pinRows w ++ q.1) ws form)

theorem run_plan_poly (k : Nat) : ComputableInPolyTime (runPlan k) Plans Memo := by
  unfold runPlan
  exact Factored.responses_poly.comp ((Factored.solve_pool_poly k).prod (id' (encIn := Plans)))

theorem decide_records_poly : ComputableInPolyTime (fun p : Nat × Cache => decideRecords p.1 p.2)
    (encPair U Memo) Replies := by
  let input := encPair U Memo
  let has := findSome_poly (offer := fun (_ : Nat × Cache) (r : CNF Nat × Option Names) => r.2)
    (snd U Memo) (snd input Record).snd'
  let equal := beq ((length_list Record).comp (snd U Memo)) (fst U Memo)
  have zero : ComputableInPolyTime (fun p : Nat × Cache =>
      if p.2.length == p.1 then some none else none) input Replies :=
    equal.ite (const (some none)) (const none)
  let win := (optionSome Model).comp ((optionSome Ns).comp (snd input Ns))
  have machine := optionElimWithInput (body := fun (_ : Nat × Cache) w => some (some w)) has zero win
  apply machine.of_enc_eq
  intro p
  change Replies (decideRecords p.1 p.2) = Replies ((p.2.findSome? Prod.snd).elim
    (if p.2.length == p.1 then some none else none) (fun w => some (some w)))
  cases h : p.2.findSome? Prod.snd <;> simp [decideRecords,h]

attribute [local irreducible] decideRecords Factored.plan runPlan in
theorem consult_poly (k : Nat) : ComputableInPolyTime (consult k) Fs Replies := by
  let count := length_list (encPair C Fs)
  unfold consult
  exact (decide_records_poly.comp (count.prod (run_plan_poly k))).comp Factored.plan_poly

attribute [local irreducible] consult branches in
theorem query_poly (s k : Nat) : ComputableInPolyTime (query s k) Job Replies := by
  let cap := unary_le' ((length_list R).comp (snd C C)) (const s)
  apply (cap.ite ((consult_poly k).comp (branches_poly s)) (const none)).of_enc_eq
  intro q
  by_cases h : q.2.length ≤ s <;> simp [query,h,Function.comp_apply]

attribute [local irreducible] cut in
theorem cuts_poly (s : Nat) : ComputableInPolyTime (cuts s) C (encList Job) := by
  have inds : ComputableInPolyTime (fun f : CNF Nat => List.range f.length) C Ns :=
    ((map unary_to_binary).comp (range.comp (length_list R))).of_enc_eq (fun p => by simp)
  let choices := (PairProjectionSupport.lists_poly N s).comp inds
  unfold cuts
  exact (AutarkyProfile.dedup_poly Job).comp (mapWithInput (f := cut) choices cut_poly)

theorem search_poly (s k : Nat) : ComputableInPolyTime (search s k) C Replies :=
  findSome_poly (cuts_poly s) ((query_poly s k).comp (snd C Job))

theorem falsifier_poly (k : Nat) : ComputableInPolyTime
    (fun p : CNF Nat × Clause Nat => falsifier k p.1 p.2) (encPair C R) Replies := by
  let neg := (fst N encBool).prod (bool_not.comp (snd N encBool))
  have flip : ComputableInPolyTime (Std.Sat.Literal.negate (α := Nat)) Lit Lit := neg
  let units := pin_rows_poly.comp ((map flip).comp (snd C R))
  let probe := listAppend' units (fst C R)
  unfold falsifier
  exact (consult_poly k).comp (cons' probe (const []))

def connectorAttempt (s k : Nat) (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then (search s k f).map Option.isSome else some false

theorem connector_attempt_exact {s k : Nat} {f : CNF Nat} {b : Bool}
    (hit : connectorAttempt s k f = some b) : b = true ↔ f ∈ ThreeSAT := by
  by_cases wide : NAE.SharedSelectors.widthCheck f = true
  · rw [connectorAttempt,ite_eq_left wide] at hit
    obtain ⟨o,done,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact (Large.correct_iff_sat (search_correct done)).trans (and_iff_right ((width_iff _).mp wide)).symm
  · rw [connectorAttempt,ite_eq_right wide] at hit
    cases Option.some.inj hit
    exact ⟨fun no => Bool.noConfusion no,fun yes => (wide ((width_iff _).mpr yes.1)).elim⟩

attribute [local irreducible] search in
theorem connector_attempt_poly (s k : Nat) : ComputableInPolyTime (connectorAttempt s k) C (encOption encBool) := by
  let output := optionMapWithInput (f := fun (_ : CNF Nat) (w : Option Names) => w.isSome)
    (search_poly s k) (optionIsSome (snd C Model))
  unfold connectorAttempt
  exact width_poly.ite output (const (some false))

def attempt (s k : Nat) (f : CNF Nat) : Option Bool :=
  (Factored.attempt k f).orElse (fun _ => connectorAttempt s k f)

theorem attempt_exact {s k : Nat} {f : CNF Nat} {b : Bool} (hit : attempt s k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases prior : Factored.attempt k f with
  | none => exact connector_attempt_exact (by simpa [attempt,prior] using hit)
  | some r => exact Factored.attempt_exact (prior.trans (by simpa [attempt,prior] using hit))

theorem attempt_preserves {s k : Nat} {f : CNF Nat} {b : Bool} (old : Factored.attempt k f = some b) :
    attempt s k f = some b := by simp [attempt,old]

attribute [local irreducible] Factored.attempt connectorAttempt in
theorem attempt_poly (s k : Nat) : ComputableInPolyTime (attempt s k) C (encOption encBool) := by
  have run := optionElimWithInput (body := fun (_ : CNF Nat) v => some v)
    (Factored.attempt_poly k) (connector_attempt_poly s k) ((optionSome encBool).comp (snd C encBool))
  apply run.of_enc_eq
  intro f
  cases h : Factored.attempt k f <;> simp [attempt,h]

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector

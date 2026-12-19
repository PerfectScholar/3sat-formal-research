import ResidualColourPaletteBoundaryGateWitnessDominanceBlockers
import ResidualColourPaletteBoundaryGateWitnessDominanceClosureNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle encRows)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit)
open Support (Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev OC := encPair O C
private abbrev A := encPair L L
private abbrev AS := encList A
private abbrev E := encPair A R
private abbrev K := encList E
private abbrev Z := encPair R N
private abbrev Zs := encList Z
private abbrev St := encPair C B
private abbrev Iter := encPair St K
private abbrev TickInput := encPair B Iter
private abbrev D := encRows
private abbrev Frames := encPair C Zs
private abbrev Frame := encPair Frames O
private abbrev ScopeCode := encPair D C
private abbrev Raw := encPair B (encPair ScopeCode R)
private abbrev Result := encOption B

private theorem lit_contains_poly :
    ComputableInPolyTime (fun p : Clause Nat × Lit => p.1.contains p.2) (encPair R L) B := by
  let q := encPair R L
  have test := beq (fst q L).snd' (snd q L)
  exact (anyWithInput (test := fun (p : Clause Nat × Lit) r => p.2 == r)
    (fst R L) test).of_enc_eq (fun _ => by rw [List.any_beq])

private theorem arrow_contains_poly :
    ComputableInPolyTime (fun p : List Arrow × Arrow => p.1.contains p.2) (encPair AS A) B := by
  let q := encPair AS A
  have test := beq (fst q A).snd' (snd q A)
  exact (anyWithInput (test := fun (p : List Arrow × Arrow) r => p.2 == r)
    (fst AS A) test).of_enc_eq (fun _ => by rw [List.any_beq])

theorem alphabet_poly : ComputableInPolyTime alphabet C R :=
  (CanonicalResidual.AutarkyProfile.dedup_poly L).comp (flatten L)

theorem cooccur_poly : ComputableInPolyTime cooccur R AS := by
  let item := encPair R L
  let keepX := (fst item L).snd'
  have inner := mapWithInput (f := fun (xs : Clause Nat × Lit) y => (y,xs.2))
    (fst R L) ((snd item L).prod keepX)
  exact flatMapWithInput (f := fun (r : Clause Nat) x => r.map (fun y => (y,x))) id' inner

theorem hits_poly : ComputableInPolyTime (fun p : CNF Nat × Arrow => hits p.1 p.2) (encPair C A) B := by
  let arg := fst (encPair C A) R
  let row := snd (encPair C A) R
  let old := lit_contains_poly.comp (row.prod arg.snd'.snd')
  let new := lit_contains_poly.comp (row.prod arg.snd'.fst')
  have test : ComputableInPolyTime (fun p : (CNF Nat × Arrow) × Clause Nat =>
      !p.2.contains p.1.2.2 || p.2.contains p.1.2.1) (encPair (encPair C A) R) B :=
    (bool_or' (bool_not.comp old) new).of_enc_eq (fun _ => rfl)
  exact allWithInput (test := fun (p : CNF Nat × Arrow) r => !r.contains p.2.2 || r.contains p.2.1)
    (fst C A) test

theorem candidates_poly : ComputableInPolyTime candidates C AS := by
  let pairs := flatMapWithInput (f := fun (_ : CNF Nat) r => cooccur r) id' (cooccur_poly.comp (snd C R))
  let distinct := (CanonicalResidual.AutarkyProfile.dedup_poly A).comp pairs
  let e := snd C A
  let apart := bool_not.comp (beq e.fst' e.snd')
  have test : ComputableInPolyTime (fun p : CNF Nat × Arrow => p.2.1 != p.2.2 && hits p.1 p.2)
      (encPair C A) B := (bool_and' apart hits_poly).of_enc_eq (fun _ => rfl)
  exact filterWithInput (test := fun (rs : CNF Nat) p => p.1 != p.2 && hits rs p) distinct test

theorem blocked_poly :
    ComputableInPolyTime (fun p : (Oracle × Arrow) × Lit => blocked p.1.1 p.1.2 p.2)
      (encPair (encPair O A) L) B := by
  let where_ := fst (encPair O A) L
  let t := snd (encPair O A) L
  let old := Generated.conflict_poly.comp (where_.fst'.prod (where_.snd'.snd'.prod t))
  let new := Generated.conflict_poly.comp (where_.fst'.prod (where_.snd'.fst'.prod t))
  exact bool_and' (bool_not.comp old) new

theorem record_poly :
    ComputableInPolyTime (fun p : (Oracle × Clause Nat) × Arrow => record p.1.1 p.1.2 p.2)
      (encPair (encPair O R) A) E := by
  let base := encPair O R
  let env := encPair base A
  let args := fst env L
  let configure := args.fst'.fst'.prod args.snd'
  let blocks := filterWithInput (test := fun (p : (Oracle × Clause Nat) × Arrow) t => blocked p.1.1 p.2 t)
    (fst base A).snd' (blocked_poly.comp (configure.prod (snd env L)))
  exact (snd base A).prod blocks

theorem prepare_poly : ComputableInPolyTime prepare OC K := by
  let both := (id' (encIn := OC)).prod (alphabet_poly.comp (snd O C))
  let ctx := encPair OC R
  let arg := fst ctx A
  let entry := record_poly.comp ((arg.fst'.fst'.prod arg.snd').prod (snd ctx A))
  exact (mapWithInput (f := fun (p : (Oracle × CNF Nat) × Clause Nat) a => record p.1.1 p.2 a)
    (candidates_poly.comp (fst OC R).snd') entry).comp both

theorem restrictRecord_poly :
    ComputableInPolyTime (fun p : Clause Nat × Record => restrictRecord p.1 p.2) (encPair R E) E := by
  let env := encPair R E
  let live := (fst env L).fst'
  let member := lit_contains_poly.comp (live.prod (snd env L))
  let bs := filterWithInput (test := fun (p : Clause Nat × Record) l => p.1.contains l) (snd R E).snd' member
  exact (snd R E).fst'.prod bs

theorem restrict_poly :
    ComputableInPolyTime (fun p : Clause Nat × Book => restrict p.1 p.2) (encPair R K) K := by
  let env := encPair R K
  let live := (fst env E).fst'
  let edge := (snd env E).fst'
  let left := lit_contains_poly.comp (live.prod edge.fst')
  let right := lit_contains_poly.comp (live.prod edge.snd')
  have test : ComputableInPolyTime (fun p : (Clause Nat × Book) × Record =>
      p.1.1.contains p.2.1.1 && p.1.1.contains p.2.1.2) (encPair env E) B :=
    (bool_and' left right).of_enc_eq (fun _ => rfl)
  let sub := filterWithInput (test := fun (p : Clause Nat × Book) e =>
    p.1.contains e.1.1 && p.1.contains e.1.2) (snd R K) test
  exact mapWithInput (f := fun (p : Clause Nat × Book) e => restrictRecord p.1 e) sub
    (restrictRecord_poly.comp (live.prod (snd env E)))

theorem ready_poly : ComputableInPolyTime ready K AS := by
  let bs := (snd K E).snd'
  let empty := beq bs (const ([] : Clause Nat))
  have bit : ComputableInPolyTime (fun p : Book × Record => p.2.2.isEmpty) (encPair K E) B :=
    empty.of_enc_eq (fun p => by cases p.2.2 <;> rfl)
  let sub := filterWithInput (test := fun (_ : Book) e => e.2.isEmpty) id' bit
  exact (map (fst A R)).comp sub

theorem ranked_poly : ComputableInPolyTime ranked C Zs := by
  let slot := (zipIdx L).comp alphabet_poly
  let name := cons' (fst L U) (const ([] : Clause Nat))
  let item := name.prod (unary_to_binary.comp (snd L U))
  exact (map item).comp slot

theorem label_poly : ComputableInPolyTime label Z L :=
  (listGetD_binary (encA := L) (0,false) (fst R N) (const 0)).of_enc_eq (by
    rintro ⟨xs,_⟩
    cases xs <;> rfl)

theorem relation_poly :
    ComputableInPolyTime (fun p : List Arrow × Row × Row => relation p.1 p.2.1 p.2.2)
      (encPair AS (encPair Z Z)) B := by
  let rs := snd AS (encPair Z Z)
  let x := label_poly.comp rs.fst'
  let y := label_poly.comp rs.snd'
  let edge := arrow_contains_poly.comp ((fst AS (encPair Z Z)).prod (x.prod y))
  exact bool_or' (beq x y) edge

private theorem strict_poly :
    ComputableInPolyTime (fun p : List Arrow × Row × Row => Roots.strict (relation p.1) p.2.1 p.2.2)
      (encPair AS (encPair Z Z)) B := by
  let rs := snd AS (encPair Z Z)
  let back := relation_poly.comp ((fst AS (encPair Z Z)).prod (rs.snd'.prod rs.fst'))
  let early := binary_lt' rs.fst'.snd' rs.snd'.snd'
  exact bool_and' relation_poly (bool_or' (bool_not.comp back) early)

theorem selected_poly :
    ComputableInPolyTime (fun p : List Arrow × CNF Nat => selected p.1 p.2) (encPair AS C) R := by
  let input := (fst AS C).prod (ranked_poly.comp (snd AS C))
  let env := encPair AS Zs
  let cur := encPair env Z
  let comparison := strict_poly.comp (((fst cur Z).fst'.fst').prod
    ((snd cur Z).prod (fst cur Z).snd'))
  let better := anyWithInput (test := fun (p : (List Arrow × List Row) × Row) u => Roots.strict (relation p.1.1) u p.2)
    (fst env Z).snd' comparison
  let roots := filterWithInput (test := fun (p : List Arrow × List Row) v =>
    !(p.2.any fun u => Roots.strict (relation p.1) u v)) (snd AS Zs) (bool_not.comp better)
  exact (map label_poly).comp (roots.comp input)

theorem project_poly :
    ComputableInPolyTime (fun p : Book × CNF Nat => project p.1 p.2) (encPair K C) C := by
  let rows := snd K C
  let keep := selected_poly.comp ((ready_poly.comp (fst K C)).prod rows)
  let row := snd (encPair R C) R
  let cut := Dominance.narrowRow_poly.comp ((fst (encPair R C) R).fst'.prod row)
  let body := mapWithInput (f := fun (p : Clause Nat × CNF Nat) r => narrowRow (p.1,r)) (snd R C) cut
  exact body.comp (keep.prod rows)

theorem start_poly (mode : Bool) : ComputableInPolyTime (start mode) OC Iter :=
  ((Closure.initial_poly mode).comp (snd O C)).prod prepare_poly

theorem tick_poly : ComputableInPolyTime (fun p : Bool × Iteration => tick p.1 p.2) TickInput Iter := by
  let state := snd B Iter
  let next := project_poly.comp (state.snd'.prod state.fst'.fst')
  let saved := fst TickInput C
  let updated := snd TickInput C
  let same := beq updated saved.snd'.fst'.fst'
  have short : ComputableInPolyTime (fun p : (Bool × Iteration) × CNF Nat =>
      p.1.1 && Closure.shortTest p.2) (encPair TickInput C) B := by
    apply (saved.fst'.ite (Closure.shortTest_poly.comp updated) (const false)).of_enc_eq
    intro p
    cases p.1.1 <;> rfl
  let trimmed := restrict_poly.comp ((alphabet_poly.comp updated).prod saved.snd'.snd')
  let output := (updated.prod (bool_or' same short)).prod trimmed
  exact state.fst'.snd'.ite state (output.comp (id'.prod next))

private theorem record_bits (live : Clause Nat) (e : Record) :
    (E (restrictRecord live e)).length ≤ (E e).length := by
  have small := length_encList_sublist L (List.filter_sublist (p := live.contains) (l := e.2))
  change (R _).length ≤ (R _).length at small
  change ((encPair A R) (e.1,e.2.filter live.contains)).length ≤ ((encPair A R) e).length
  simp only [length_encPair]
  exact Nat.add_le_add_left small _

private theorem records_bits (live : Clause Nat) (cs : Book) :
    (K (cs.map (restrictRecord live))).length ≤ (K cs).length := by
  induction cs with
  | nil => exact le_rfl
  | cons e rest ih =>
    have sizes := record_bits live e
    change (encList E (List.map (restrictRecord live) (e::rest))).length ≤ (encList E (e::rest)).length
    simp only [List.map_cons,length_encList,List.sum_cons]
    simp only [← length_encList]
    change 2*(E (restrictRecord live e)).length+1+(K (rest.map (restrictRecord live))).length ≤
      2*(E e).length+1+(K rest).length
    omega

theorem restrict_bits (live : Clause Nat) (cs : Book) :
    (K (restrict live cs)).length ≤ (K cs).length :=
  (records_bits live _).trans (length_encList_sublist E List.filter_sublist)

private theorem tick_book_bits (mode : Bool) (s : Iteration) :
    (K (tick mode s).2).length ≤ (K s.2).length := by
  unfold tick
  split
  · exact le_rfl
  · exact restrict_bits _ _

theorem iteration_book_bits (mode : Bool) (q : Oracle × CNF Nat) (i : Nat) :
    (K ((tick mode)^[i] (start mode q)).2).length ≤ (K (prepare q)).length := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (tick_book_bits _ _).trans ih

private theorem iteration_bits (mode : Bool) (q : Oracle × CNF Nat) (i : Nat) :
    (Iter ((tick mode)^[i] (start mode q))).length ≤
      4*(C q.2).length+5+(K (prepare q)).length := by
  let s := (tick mode)^[i] (start mode q)
  have saved := iteration_book_bits mode q i
  have rows : (C s.1.1).length ≤ (C q.2).length := by
    have match_ := (iteration_correct mode q i).2
    change s.1 = _ at match_
    rw [match_]
    exact Closure.refines_bits (Closure.tick_rounds_refine (q.1,mode) q.2 i)
  have flag : (B s.1.2).length = 1 := by cases s.1.2 <;> rfl
  change ((encPair (encPair C B) K) s).length ≤ _
  rw [length_encPair,length_encPair,flag]
  change (K s.2).length ≤ _ at saved
  omega

attribute [local irreducible] tick

theorem execute_poly (mode : Bool) : ComputableInPolyTime (execute mode) OC C := by
  let rows := snd O C
  let fuel := unary_add' (Closure.alphabetCount_poly.comp rows) (const 1)
  let par := const (encIn := OC) (encOut := B) mode
  let rowBound := ((PolyBounded.const 4).mul rows.polyBounded_length).add (PolyBounded.const 5)
  let bound := rowBound.add prepare_poly.polyBounded_length
  have loop := iterateWith (step := tick) par fuel (start_poly mode)
    tick_poly bound (fun q i _ => iteration_bits mode q i)
  let code := ((fst St K).fst').comp loop
  let check := ((Closure.initial_poly mode).comp rows).snd'
  exact check.ite rows code

def tryClosure (p : Latent.Frame) : Option Bool :=
  Exchange.binaryAnswer (p.1.1,execute true (p.2,p.1.2.map demand))

def solve (s : Scope) : Option Bool :=
  let p := Exchange.attach (Latent.openFrame s)
  (tryClosure p).orElse (fun _ => Exchange.finish p)

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else solve (Roots.preparedScope q)

def run (f : CNF Nat) : Option Bool :=
  (attempt (WitnessSplit.prepare f)).orElse (fun _ => Generated.run f)

theorem tryClosure_eq (p : Latent.Frame) : tryClosure p = Closure.tryClosure p := by
  simp only [tryClosure,Closure.tryClosure,Closure.reduce,execute_eq]

theorem run_eq (f : CNF Nat) : run f = Closure.run f := by
  simp only [run,Closure.run,attempt,Closure.attempt,solve,Closure.solve,tryClosure_eq]

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  Closure.run_exact ((run_eq f).symm.trans hit)

theorem tryClosure_poly : ComputableInPolyTime tryClosure Frame Result := by
  let raw := fst Frames O
  let o := snd Frames O
  let input := (map Semantic.demand_poly).comp raw.snd'
  let reduced := (execute_poly true).comp (o.prod input)
  exact Exchange.binaryAnswer_poly.comp (raw.fst'.prod reduced)

theorem solve_poly : ComputableInPolyTime solve ScopeCode Result :=
  (CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly tryClosure_poly Exchange.finish_poly).comp
    (Exchange.attach_poly.comp Latent.openFrame_poly)

private theorem scope_poly : ComputableInPolyTime Roots.preparedScope Raw ScopeCode := by
  let s := (snd B (encPair ScopeCode R)).fst'
  exact s.fst'.prod (WitnessSplit.trim_poly.comp s)

theorem attempt_poly : ComputableInPolyTime attempt Raw Result :=
  (fst B (encPair ScopeCode R)).ite (const (some false)) (solve_poly.comp scope_poly)

theorem run_poly : ComputableInPolyTime run C Result := by
  unfold run
  exact CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    (attempt_poly.comp WitnessSplit.prepare_poly) Generated.run_poly

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers

import ResidualAffinePhaseMaskSignedParallelSolve
import ResidualAffinePhaseMaskSignedCoverNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Parallel

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)

set_option maxHeartbeats 1800000

private abbrev T := encTable
private abbrev E := encEntry
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev U := encUnary
private abbrev G := encSystem
private abbrev J := encPair E U
private abbrev P := encPair J J
private abbrev O := encOption T
private abbrev S := encOption (encPair T B)
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Q := encQuery
private abbrev A := encPair U T
private abbrev H := encPair U Q
private abbrev Route := encOption B

open CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine
  (parallel_poly join_poly)

theorem compatible_poly : ComputableInPolyTime compatible (encPair E E) B := by
  let x := fst E E
  let y := snd E E
  have eq := decide_eq' x.snd' y.snd'
  have slopes := parallel_poly.comp (x.fst'.prod y.fst')
  have nonempty := XORSAT.computableInPolyTime_solve.comp y.fst'
  have apart := bool_not.comp (XORSAT.computableInPolyTime_solve.comp (listAppend' x.fst' y.fst'))
  exact bool_and' eq (bool_and' slopes (bool_and' nonempty apart))

theorem joined_poly : ComputableInPolyTime joined (encPair E E) E :=
  (join_poly.comp ((fst E E).fst'.prod (snd E E).fst')).prod (fst E E).snd'

theorem choices_poly : ComputableInPolyTime choices T (encList P) := by
  have inner := mapWithInput (f := fun (p : List Indexed × Indexed) y => (p.2,y))
    (fst (encList J) J) ((fst (encPair (encList J) J) J).snd'.prod (snd (encPair (encList J) J) J))
  have outer := flatMapWithInput (f := fun (ts : List Indexed) x => ts.map (x, ·))
    (id' (encIn := encList J)) inner
  exact outer.comp (zipIdx E)

theorem eligible_poly : ComputableInPolyTime eligible P B :=
  bool_and' (unary_lt' (fst J J).snd' (snd J J).snd')
    (compatible_poly.comp ((fst J J).fst'.prod (snd J J).fst'))

theorem pick_poly : ComputableInPolyTime pick T (encOption P) :=
  findWithInput (test := fun (_ : Table) p => eligible p) choices_poly (eligible_poly.comp (snd T P))

private theorem erase_poly : ComputableInPolyTime (fun p : Table × Nat => p.1.eraseIdx p.2) (encPair T U) T := by
  let ts := fst T U
  let i := snd T U
  exact (listAppend' (listTakeWithInput ts i) (listDropWithInput ts (unary_add' i (const 1)))).of_enc_eq
    (fun p => congrArg T (List.eraseIdx_eq_take_drop_succ ..))

attribute [local irreducible] joined in
theorem replace_poly : ComputableInPolyTime replace (encPair T P) T := by
  let p := snd T P
  have head := joined_poly.comp (p.fst'.fst'.prod p.snd'.fst')
  have eraseRight := erase_poly.comp ((fst T P).prod p.snd'.snd')
  have eraseBoth := erase_poly.comp (eraseRight.prod p.fst'.snd')
  exact listAppend' eraseBoth (cons' head (const ([] : Table)))

theorem fuseOnce_poly : ComputableInPolyTime fuseOnce T O := by
  have body := (optionSome T).comp replace_poly
  have prog := optionElimWithInput (body := fun (t : Table) p => some (replace (t,p))) pick_poly (const none) body
  exact prog.of_enc_eq (fun t => by unfold fuseOnce; cases pick t <;> rfl)

theorem checked_poly (active : Bool) :
    ComputableInPolyTime (fun p : Nat × Table => checked p.1 p.2 active) A S := by
  have body := (optionSome (encPair T B)).comp ((snd A T).prod (const active))
  have prog := optionElimWithInput (body := fun (_ : Nat × Table) t => some (t,active))
    SignedCoverStream.clip_poly (const none) body
  exact prog.of_enc_eq (fun p => by unfold checked; cases clip p.1 p.2 <;> rfl)

attribute [local irreducible] checked fuseOnce normalize in
theorem tick_poly : ComputableInPolyTime (fun p : Nat × State => tick p.1 p.2) (encPair U S) S := by
  let arg := encPair (encPair U S) (encPair T B)
  let cap := (fst (encPair U S) (encPair T B)).fst'
  let tagged := snd (encPair U S) (encPair T B)
  have next := fuseOnce_poly.comp tagged.fst'
  have done := (checked_poly false).comp (cap.prod tagged.fst')
  let ctx := fst arg T
  have updated := (checked_poly true).comp (ctx.fst'.fst'.prod (normalize_poly.comp (snd arg T)))
  have tryOnce := optionElimWithInput (body := fun (p : (Nat × State) × (Table × Bool)) out =>
    checked p.1.1 (normalize out) true) next done updated
  have idle := (optionSome (encPair T B)).comp (tagged.fst'.prod (const false))
  have body : ComputableInPolyTime (fun p : (Nat × State) × (Table × Bool) =>
      if p.2.2 then match fuseOnce p.2.1 with
        | none => checked p.1.1 p.2.1 false
        | some out => checked p.1.1 (normalize out) true
      else some (p.2.1,false)) arg S := by
    refine (tagged.snd'.ite tryOnce idle).of_enc_eq ?_
    rintro ⟨_,t,b⟩
    cases b <;> cases h : fuseOnce t <;>
      simp only [Function.comp_apply,h,Bool.false_eq_true,ite_false,ite_true,Option.elim]
  have prog := optionElimWithInput (body := fun (p : Nat × State) (t,b) =>
    if b then match fuseOnce t with | none => checked p.1 t false | some out => checked p.1 (normalize out) true
    else some (t,false)) (snd U S) (const none) body
  exact prog.of_enc_eq (fun p => by cases p.2 <;> rfl)

private theorem checked_size (cap : Nat) (ts : Table) (active : Bool) :
    (S (checked cap ts active)).length ≤ 2*cap+3 := by
  by_cases h : (T ts).length ≤ cap
  · simp only [checked,clip,h,ite_true,Option.map_some,S,encOption_some,List.length_cons,length_encPair]
    cases active <;> simp only [B,encBool_apply,List.length_cons,List.length_nil] <;> omega
  · simp [checked,clip,h,S]

private theorem tick_growth (cap : Nat) (s : State) :
    (S (tick cap s)).length ≤ (S s).length + (2*cap+3) := by
  rcases s with _ | ⟨ts,b⟩
  · simp [tick]
  cases b
  · simp [tick]
  · cases hit : fuseOnce ts with
    | none => simpa [tick,hit] using (checked_size cap ts false).trans (Nat.le_add_left _ (S (some (ts,true))).length)
    | some r => simpa [tick,hit] using (checked_size cap (normalize r) true).trans (Nat.le_add_left _ (S (some (ts,true))).length)

theorem passes_poly : ComputableInPolyTime passes T (encList B) :=
  (map (const true (encIn := U) (encOut := B))).comp (unary_range' (unary_add' (length_list E) (const 1)))

theorem polish_poly : ComputableInPolyTime (fun p : Nat × Table => polish p.1 p.2) A O := by
  let ctx := fst (encPair A S) B
  let ts := snd U T
  have init := (optionSome (encPair T B)).comp (ts.prod (const true))
  have update := tick_poly.comp (ctx.fst'.fst'.prod ctx.snd')
  have fold : ComputableInPolyTime (fun p : Nat × Table =>
      (passes p.2).foldl (fun s _ => tick p.1 s) (some (p.2,true))) A S := by
    refine foldlWithInput_of_bounded_growth (encA := B) (encL := encList B) (encB := S)
      (list := fun p : Nat × Table => passes p.2) (step := fun p s _ => tick p.1 s)
      (growth := fun p => 2*p.1+3) init ⟨passes_poly.comp ts,update,inferInstance,inferInstance⟩ ⟨?_,?_⟩
    · have h : PolyBounded (fun p : Nat × Table => (A p).length) Prod.fst := by
        simpa only [U,encUnary_apply,List.length_replicate] using (fst U T).polyBounded_length
      exact ((PolyBounded.const 2).mul h).add (.const 3)
    · exact fun p st _ _ => tick_growth p.1 st
  have body : ComputableInPolyTime (fun p : (Nat × Table) × (Table × Bool) => some p.2.1)
      (encPair A (encPair T B)) O := (optionSome T).comp (snd A (encPair T B)).fst'
  have prog := optionElimWithInput (body := fun (_ : Nat × Table) out => some out.1) fold (const none) body
  exact prog.of_enc_eq (fun p => by unfold polish; cases (passes p.2).foldl (fun st _ => tick p.1 st) (some (p.2,true)) <;> rfl)

attribute [local irreducible] polish step in
theorem advance_poly : ComputableInPolyTime (fun p : (Nat × Option Table) × Row => advance p.1.1 p.1.2 p.2)
    (encPair (encPair U O) R) O := by
  let ctx := fst (encPair (encPair U O) R) T
  let arg := snd (encPair (encPair U O) R) T
  have next := step_poly.comp (arg.prod ctx.snd')
  have body := polish_poly.comp (ctx.fst'.fst'.prod next)
  have prog := optionElimWithInput (body := fun (p : (Nat × Option Table) × Row) t => polish p.1.1 (step t p.2))
    (fst (encPair U O) R).snd' (const none) body
  exact prog.of_enc_eq (fun p => by cases p.1.2 <;> rfl)

private theorem advance_growth (cap : Nat) (s : Option Table) (c : Row) :
    (O (advance cap s c)).length ≤ (O s).length + (cap+1) := by
  cases s with
  | none => simp [advance]
  | some ts =>
    cases hit : polish cap (step ts c) with
    | none => simp [advance,hit,O]
    | some out =>
      have h := polish_fits hit
      change (T out).length ≤ cap at h
      simp only [advance,Option.bind_some,hit,O,encOption_some,List.length_cons]
      omega

theorem bounded_poly : ComputableInPolyTime (fun p : Nat × Query => bounded p.1 p.2) H O := by
  let ctx := fst (encPair H O) R
  let q := snd U Q
  have init := cons' (q.fst'.prod (const (1 : Int) (encOut := I))) (const ([] : Table))
  have seed := SignedCoverStream.clip_poly.comp ((fst U Q).prod init)
  have update := advance_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod (snd (encPair H O) R))
  refine foldlWithInput_of_bounded_growth (encA := R) (encL := encList R) (encB := O)
    (list := fun p : Nat × Query => p.2.2) (step := fun p : Nat × Query => advance p.1)
    (growth := fun p => p.1 + 1) seed ⟨q.snd',update,inferInstance,inferInstance⟩ ⟨?_,?_⟩
  · have h : PolyBounded (fun p : Nat × Query => (H p).length) Prod.fst := by
      simpa only [U,encUnary_apply,List.length_replicate] using (fst U Q).polyBounded_length
    exact h.add (.const 1)
  · exact fun p s c _ => advance_growth p.1 s c

theorem decideBounded_poly : ComputableInPolyTime (fun p : Nat × Query => decideBounded p.1 p.2) H Route := by
  let weight := total_poly.comp (snd H T)
  have body : ComputableInPolyTime (fun p : (Nat × Query) × Table => some (decide (total p.2 ≠ 0)))
      (encPair H T) Route := by
    apply ((optionSome B).comp (bool_not.comp (intBin_isZero.comp weight))).of_enc_eq
    intro p
    simp
  have prog := optionElimWithInput (body := fun (_ : Nat × Query) ts => some (decide (total ts ≠ 0)))
    bounded_poly (const none) body
  exact prog.of_enc_eq (fun p => by unfold decideBounded; cases bounded p.1 p.2 <;> rfl)

def decideQuery (q : Query) : Option Bool := decideBounded (queryCap q) q

attribute [local irreducible] decideBounded queryCap in
theorem decideQuery_poly : ComputableInPolyTime decideQuery Q Route :=
  decideBounded_poly.comp (queryCap_poly.prod id')

def solve (q : Query) : Option Bool := (decideQuery q).orElse (fun _ => SignedCoverStream.solve q)

theorem solve_exact {q : Query} {b : Bool} (h : solve q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  cases found : decideQuery q with
  | none => exact SignedCoverStream.solve_exact (by simpa [solve,found] using h)
  | some b' =>
    have h' : b' = b := by simpa [solve,found] using h
    exact h' ▸ decideBounded_exact found

attribute [local irreducible] decideQuery SignedCoverStream.solve in
theorem solve_poly : ComputableInPolyTime solve Q Route := by
  have prog := optionElimWithInput (body := fun (_ : Query) b => some b) decideQuery_poly
    SignedCoverStream.solve_poly ((optionSome B).comp (snd Q B))
  exact prog.of_enc_eq (fun q => by unfold solve; cases decideQuery q <;> rfl)

def solveCNF (f : CNF Nat) : Option Bool := solve (MinimumClause.ofCNF f)

theorem solveCNF_exact {f : CNF Nat} {b : Bool} (h : solveCNF f = some b) : b = true ↔ f.Satisfiable :=
  (solve_exact h).trans (exists_congr (MinimumClause.ofCNF_exact f))

theorem solveCNF_poly : ComputableInPolyTime solveCNF C Route :=
  solve_poly.comp MinimumClause.ofCNF_poly

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Parallel

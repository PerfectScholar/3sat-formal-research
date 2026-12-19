import ResidualCNFPinHallCofactorSearchNative
import ResidualScopeGuardFactorNative

/-! Try the local exterior projection before forming any global cofactor key. -/
namespace CanonicalResidual.CNFPinHall.CofactorKeys

open Cslib.Logic.PL
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BoundaryStates (Fits)
open CanonicalResidual.PinSummary.ExteriorScope

def pinValue (pins : Clause Nat) (v : Nat) : Bool := pins.contains (v,true)

theorem pinValue_fits {pins : Clause Nat} (unique : (pins.map Prod.fst).Nodup) :
    Fits (pinValue pins) pins := by
  intro l used
  obtain ⟨v,b⟩ := l
  cases b with
  | true => exact List.contains_iff_mem.mpr used
  | false =>
    apply Bool.eq_false_iff.mpr
    intro there
    have bothTrue := CNF.applyAssignList_eq_of_nodup unique (fun _ => false)
      (List.contains_iff_mem.mp there)
    have bothFalse := CNF.applyAssignList_eq_of_nodup unique (fun _ => false) used
    have impossible : true = false := bothTrue.symm.trans bothFalse
    contradiction

theorem compiled_pin_exact {p : Problem} {pins : Clause Nat} {g : CNF Nat}
    (made : GuardFactor.compile (trim p,p.2) = some g) (allowed : permits (p.2,pins) = true) :
    g.eval (pinValue pins) = true ↔ ∃ a, p.1.eval a = true ∧ Fits a pins := by
  obtain ⟨withinScope,complete,unique⟩ := (permits_exact _).mp allowed
  have fv := pinValue_fits unique
  rw [GuardFactor.compile_exact made (pinValue pins)]
  constructor
  · rintro ⟨a,yes⟩
    apply (prepared_exact p pins withinScope).mp
    refine ⟨blend p.2 (pinValue pins) a,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    refine ⟨yes,(pinRows_exact _ _).mpr ?_⟩
    intro l used
    have inside := within_iff.mp withinScope l used
    have bound : p.2.contains l.1 = true := List.contains_iff_mem.mpr inside
    simpa only [blend,ite_eq_left bound] using fv l used
  · intro yes
    obtain ⟨a,worked⟩ := (prepared_exact p pins withinScope).mpr yes
    rw [CNF.eval_append,Bool.and_eq_true] at worked
    have agree := (pinRows_exact _ _).mp worked.2
    have same : blend p.2 (pinValue pins) a = a := by
      funext v
      by_cases hv : p.2.contains v = true
      · obtain ⟨b,used⟩ := complete v (List.contains_iff_mem.mp hv)
        simpa only [blend,ite_eq_left hv] using (fv (v,b) used).trans (agree (v,b) used).symm
      · simp only [blend,ite_eq_right hv]
    exact ⟨a,by rw [same]; exact worked.1⟩

def summaryReply (p : (Ready × CNF Nat) × Clause Nat) : Option Bool :=
  if permits (p.1.1.1,p.2) then some (p.1.2.eval (pinValue p.2))
  else solveCriticalOn (p.1.1,p.2)

def dispatchFactored (q : Ready × List (Clause Nat)) : List (Option Bool) :=
  match GuardFactor.compile (q.1.2,q.1.1) with
  | none => useTable (classify q)
  | some g => q.2.map fun pins => summaryReply ((q.1,g),pins)

def batchFactored (b : CriticalBatch) : List (Option Bool) := dispatchFactored (prepareCritical b)

theorem batchFactored_reply {b : CriticalBatch} {n : Nat} {ans : Bool}
    (hit : (batchFactored b)[n]? = some (some ans)) :
    ∃ pins, b.2[n]? = some pins ∧ within (b.1.1.2 ++ b.1.2,pins) = true ∧
      (ans = true ↔ ∃ a, b.1.1.1.eval a = true ∧ Fits a pins) := by
  let p : Problem := (b.1.1.1,b.1.1.2 ++ b.1.2)
  let r : Ready := (p.2,trim p)
  cases made : GuardFactor.compile (trim p,p.2) with
  | none =>
    have same : batchFactored b = batchShared b := by
      unfold batchFactored batchShared
      rw [prepareCritical_exact]
      change (match GuardFactor.compile (trim p,p.2) with
        | none => useTable (classify (r,b.2))
        | some g => b.2.map fun pins => summaryReply ((r,g),pins)) = _
      rw [made]
      rfl
    exact batchShared_reply (same ▸ hit)
  | some g =>
    unfold batchFactored at hit
    rw [prepareCritical_exact] at hit
    change (match GuardFactor.compile (trim p,p.2) with
      | none => useTable (classify (r,b.2))
      | some k => b.2.map fun pins => summaryReply ((r,k),pins))[n]? = _ at hit
    rw [made,List.getElem?_map] at hit
    cases read : b.2[n]? with
    | none => simp [read] at hit
    | some pins =>
      have direct : summaryReply ((r,g),pins) = some ans := by
        simpa only [read,Option.map_some,Option.some.injEq] using hit
      refine ⟨pins,rfl,?_⟩
      by_cases allow : permits (p.2,pins) = true
      · have eq : g.eval (pinValue pins) = ans := by
          simpa only [summaryReply,r,ite_eq_left allow,Option.some.injEq] using direct
        have exact_ := compiled_pin_exact (p := p) made allow
        rw [eq] at exact_
        exact ⟨((permits_exact _).mp allow).1,exact_⟩
      · have old : solveCriticalOn ((p.2,trim p),pins) = some ans := by
          simpa only [summaryReply,r,ite_eq_right allow] using direct
        exact solveCriticalOn_exact (p := p) old

def runFactored (p : Problem) : Option Bool :=
  match GuardFactor.compile (trim p,p.2) with
  | none => none
  | some g => GuardFactor.finishSeparable g

theorem runFactored_exact {p : Problem} {ans : Bool} (hit : runFactored p = some ans) :
    ans = true ↔ p.1.Satisfiable := by
  cases h : GuardFactor.compile (trim p,p.2) with
  | none => simp [runFactored,h] at hit
  | some g =>
    have answer : GuardFactor.finishSeparable g = some ans := by simpa [runFactored,h] using hit
    exact (GuardFactor.finishSeparable_exact answer).trans
      ((GuardFactor.compile_sat h).trans (trim_sat p))

private abbrev C := encCNF
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev R := BatchBinary.encRow
private abbrev B := encBool
private abbrev O := encOption B
private abbrev E := encPair Ns C
private abbrev A := encPair C Ns
private abbrev QueryEncoding := encPair E C

private theorem summaryEval_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.1.eval (pinValue p.2))
      (encPair C R) B := by
  let A := encPair C R
  let query := (fst A N).snd'
  let name := snd A N
  exact CNF.computableInPolyTime_eval (fst C R) (contains query (name.prod (const true)))

private theorem summaryReply_poly : ComputableInPolyTime summaryReply (encPair (encPair E C) R) O := by
  let ready := (fst (encPair E C) R).fst'
  let compiled := (fst (encPair E C) R).snd'
  let pins := snd (encPair E C) R
  let accepted := permits_poly.comp (ready.fst'.prod pins)
  let ans := (optionSome B).comp (summaryEval_poly.comp (compiled.prod pins))
  exact accepted.ite ans (solveCriticalOn_poly.comp (ready.prod pins))

theorem dispatchFactored_poly :
    ComputableInPolyTime dispatchFactored QueryEncoding (encList O) := by
  let q := fst E C
  let compile := GuardFactor.compile_poly.comp (q.snd'.prod q.fst')
  let canvas := fst QueryEncoding C
  let A := encPair QueryEncoding C
  let state := fst A R
  let args := (state.fst'.fst'.prod state.snd').prod (snd A R)
  let group := mapWithInput (f := fun (p : (Ready × List (Clause Nat)) × CNF Nat) pins =>
    summaryReply ((p.1.1,p.2),pins)) canvas.snd' (summaryReply_poly.comp args)
  have prog := optionElimWithInput (body := fun (p : Ready × List (Clause Nat)) g =>
    p.2.map fun pins => summaryReply ((p.1,g),pins)) compile (useTable_poly.comp classify_poly) group
  exact prog.of_enc_eq (fun q => by cases h : GuardFactor.compile (q.1.2,q.1.1) <;>
    simp [dispatchFactored,h])

theorem batchFactored_poly :
    ComputableInPolyTime batchFactored (encPair (encPair A Ns) C) (encList O) :=
  dispatchFactored_poly.comp prepareCritical_poly

theorem runFactored_poly : ComputableInPolyTime runFactored A O := by
  let x := GuardFactor.compile_poly.comp (trim_poly.prod (snd C Ns))
  let prog := optionElimWithInput (body := fun (_ : Problem) g => GuardFactor.finishSeparable g)
    x (const none) (GuardFactor.finishSeparable_poly.comp (snd A C))
  exact prog.of_enc_eq (fun p => by cases h : GuardFactor.compile (trim p,p.2) <;>
    simp [runFactored,h])

#print axioms compiled_pin_exact
#print axioms batchFactored_reply
#print axioms runFactored_exact
#print axioms batchFactored_poly
#print axioms runFactored_poly

end CanonicalResidual.CNFPinHall.CofactorKeys

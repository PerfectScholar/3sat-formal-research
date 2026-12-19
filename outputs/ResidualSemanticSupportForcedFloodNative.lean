import ResidualSemanticSupportForcedFlood
import ResidualSemanticSupportNeutralFloodNative

/-! The machine computes the offers before the single protected batch filter. -/
namespace CanonicalResidual.SemanticSupport.ForcedFlood

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names Ends outsideRows)

set_option maxHeartbeats 400000

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev R := BatchBinary.encRow
private abbrev B := encPair encBool encBool
private abbrev H := encPair N Ns
private abbrev Q := encPair encCNF H
private abbrev P := encPair Ns encCNF
private abbrev Ps := encList P

theorem summarize_poly : ComputableInPolyTime (fun p : Nat × (Bool × Bool) => summarize p.1 p.2)
    (encPair N B) encCNF := by
  let both := snd N B
  have unit (b : Bool) : ComputableInPolyTime (fun p : Nat × (Bool × Bool) => [[(p.1,b)]])
      (encPair N B) encCNF :=
    cons' (cons' ((fst N B).prod (const b)) (const [])) (const [])
  exact both.fst'.ite (both.snd'.ite (const [[]]) (unit true))
    (both.snd'.ite (unit false) (const []))

theorem profile_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × (Nat × Names) => profile k p.1 p.2.1 p.2.2) Q P :=
  (NeutralFlood.layout_poly k).ite
    ((snd encCNF H).snd'.prod (summarize_poly.comp ((snd encCNF H).fst'.prod
      ((NeutralFlood.pinnedRejects_poly k false).prod (NeutralFlood.pinnedRejects_poly k true)))))
    (const ([],[]))

theorem offer_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Ends => offer k p.1 p.2) (encPair encCNF E) P := by
  let formula := fst encCNF E
  let pair := snd encCNF E
  let port := pair.fst'
  have inside := (TwoTerminal.flood_poly k).comp (formula.prod ((port.prod port).prod pair.snd'))
  have packed : ComputableInPolyTime (fun p : CNF Nat × Ends =>
      (p.1,(p.2.1,TwoTerminal.flood k p.1 (p.2.1,p.2.1) p.2.2))) (encPair encCNF E) Q :=
    formula.prod (port.prod inside)
  exact ((profile_poly k).comp packed).of_enc_eq (fun _ => rfl)

theorem plans_poly (k : Nat) : ComputableInPolyTime (plans k) encCNF Ps :=
  mapWithInput (TwoTerminal.endpointPairs_poly.comp (CNF.computableInPolyTime_distinctVars N))
    (offer_poly k)

theorem guards_poly : ComputableInPolyTime guards Ps encCNF := by
  have flattenRows := flatMapWithInput (f := fun (_ : List Plan) (q : Plan) => q.2) id'
    (snd Ps P).snd'
  exact (AutarkyProfile.uniqueRows_poly.comp flattenRows).of_enc_eq (fun _ => rfl)

private theorem compatible_poly : ComputableInPolyTime (fun p : Names × Plan => compatible p.1 p.2)
    (encPair Ns P) encBool := by
  let input := encPair Ns P
  exact allWithInput (snd Ns P).fst'
    (bool_not.comp (contains (fst input N).fst' (snd input N)))

theorem removed_poly :
    ComputableInPolyTime (fun p : Names × List Plan => (regions p.1 p.2).flatten)
      (encPair Ns Ps) Ns := by
  let input := encPair Ns Ps
  have chosen := filterWithInput (test := fun (p : Names × List Plan) q => compatible p.1 q)
    (snd Ns Ps) (compatible_poly.comp ((fst input P).fst'.prod (snd input P)))
  exact ((flatten N).comp (map (fst Ns encCNF))).comp chosen

theorem finish_poly : ComputableInPolyTime (fun p : CNF Nat × List Plan => finish p.1 p.2)
    (encPair encCNF Ps) encCNF := by
  let input := encPair encCNF Ps
  let initial := fst input encCNF
  let stable := snd input encCNF
  let scope := (CNF.computableInPolyTime_distinctVars N).comp stable
  have gone := removed_poly.comp (scope.prod initial.snd')
  have run := listAppend' (TwoTerminal.outsideRows_poly.comp (initial.fst'.prod gone)) stable
  have packed : ComputableInPolyTime (fun p : CNF Nat × List Plan => (p,guards p.2))
      input (encPair input encCNF) := id'.prod (guards_poly.comp (snd encCNF Ps))
  exact (run.comp packed).of_enc_eq (fun _ => rfl)

theorem prepare_poly (k : Nat) : ComputableInPolyTime (prepare k) encCNF encCNF := by
  have pack : ComputableInPolyTime (fun f : CNF Nat => (f,plans k f)) encCNF (encPair encCNF Ps) :=
    id'.prod (plans_poly k)
  exact (finish_poly.comp pack).of_enc_eq (fun _ => rfl)

def reducedAttempt (k : Nat) (f : CNF Nat) : Option Bool :=
  NeutralFlood.solve k (prepare k f).unitPropagate

theorem reducedAttempt_sound {k : Nat} {f : CNF Nat} {b : Bool} (h : reducedAttempt k f = some b) :
    b = true ↔ f.Satisfiable :=
  (NeutralFlood.solve_sound h).trans ((CNF.satisfiable_unitPropagate_iff _).trans (prepare_sat k f))

theorem reducedAttempt_poly (k : Nat) : ComputableInPolyTime (reducedAttempt k) encCNF (encOption encBool) :=
  (NeutralFlood.solve_poly k).comp (Probe.unit_poly.comp (prepare_poly k))

def solve (k : Nat) (f : CNF Nat) : Option Bool :=
  (NeutralFlood.solve k f).orElse (fun _ => reducedAttempt k f)

theorem solve_sound {k : Nat} {f : CNF Nat} {b : Bool} (h : solve k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : NeutralFlood.solve k f with
  | none => exact reducedAttempt_sound (by simpa [solve,old] using h)
  | some found => exact NeutralFlood.solve_sound (old.trans (by simpa [solve,old] using h))

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) encCNF (encOption encBool) := by
  have run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) (NeutralFlood.solve_poly k)
    (reducedAttempt_poly k) ((optionSome encBool).comp (snd encCNF encBool))
  exact run.of_enc_eq fun f => by cases old : NeutralFlood.solve k f <;> simp [solve,old]

theorem solve_preserves {k : Nat} {f : CNF Nat} {b : Bool} (old : NeutralFlood.solve k f = some b) :
    solve k f = some b := by simp [solve,old]

end CanonicalResidual.SemanticSupport.ForcedFlood

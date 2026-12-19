import ResidualScopeQuadraticTableHull
import ResidualScopeQuadraticPinCheckNative

/-! Enumerate pair columns once per table and reuse the binary projection loop. -/
namespace CanonicalResidual.NAE.QuadraticMoments.TableHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SameScopeTrim (Table value)
open ScopeConsistency (Names Word Tables)

private abbrev B := encBool
private abbrev N := encNat
private abbrev NS := encList N
private abbrev W := encList B
private abbrev WS := encList W
private abbrev T := encPair NS WS
private abbrev TS := encList T
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev P := encPair N N
private abbrev CS := encList P

private theorem fromName_poly : ComputableInPolyTime
    (fun p : Names × Nat => (p.1.filter fun y => p.2 ≤ y).map (fun y => (p.2,y))) (encPair NS N) CS := by
  let A := encPair NS N
  let x := (fst A N).snd'
  let y := snd A N
  have keep : ComputableInPolyTime (fun p : (Names × Nat) × Nat => decide (p.1.2 ≤ p.2))
      (encPair A N) B :=
    (bool_not.comp (binary_lt' y x)).of_enc_eq (fun p => by
      by_cases le : p.1.2 ≤ p.2
      · simp [le,Nat.not_lt_of_ge le]
      · simp [le,Nat.lt_of_not_ge le])
  let selected := filterWithInput (test := fun (p : Names × Nat) y => decide (p.2 ≤ y)) (fst NS N) keep
  exact mapWithInput (f := fun (p : Names × Nat) y => (p.2,y)) selected (x.prod y)

theorem coordinates_poly : ComputableInPolyTime coordinates NS CS := by
  have run := flatMapWithInput
    (f := fun (ns : Names) x => (ns.filter fun y => x ≤ y).map (fun y => (x,y)))
    id' fromName_poly
  exact run

private theorem liftWord_poly :
    ComputableInPolyTime (fun p : (Names × Columns) × Word => liftWord p.1.1 p.1.2 p.2)
      (encPair (encPair NS CS) W) W := by
  let X := encPair (encPair NS CS) W
  let input := fst X P
  let ns := input.fst'.fst'
  let word := input.snd'
  let left := (snd X P).fst'
  let right := (snd X P).snd'
  let l := SameScopeTrim.value_poly.comp ((ns.prod word).prod left)
  let r := SameScopeTrim.value_poly.comp ((ns.prod word).prod right)
  have both : ComputableInPolyTime
      (fun p : ((Names × Columns) × Word) × (Nat × Nat) =>
        value p.1.1.1 p.1.2 p.2.1 && value p.1.1.1 p.1.2 p.2.2) (encPair X P) B :=
    bool_and' l r
  exact mapWithInput (f := fun (p : (Names × Columns) × Word) (i : Nat × Nat) =>
    value p.1.1 p.2 i.1 && value p.1.1 p.2 i.2) (fst (encPair NS CS) W).snd' both

set_option maxHeartbeats 900000 in
theorem expand_poly : ComputableInPolyTime expand T T := by
  let base := fst T CS
  let cs := snd T CS
  let source : ComputableInPolyTime (fun t : Table => (t,coordinates t.1)) T (encPair T CS) :=
    id'.prod (coordinates_poly.comp (fst NS WS))
  let names := (map pair_poly).comp cs
  let env := fst (encPair T CS) W
  let build := liftWord_poly.comp ((env.fst'.fst'.prod env.snd').prod (snd (encPair T CS) W))
  let words := mapWithInput (f := fun (p : Table × Columns) w => liftWord p.1.1 p.2 w) base.snd' build
  exact (names.prod words).comp source

theorem lifted_poly : ComputableInPolyTime lifted TS TS := (map expand_poly).comp ScopePairLift.lift_poly

theorem rejects_poly : ComputableInPolyTime rejects TS B := by
  let empty := anyWithInput (test := fun (_ : Tables) (t : Table) => t.2.isEmpty) id'
    ((listIsEmpty' W).comp (snd TS T).snd')
  exact empty.comp (ScopeAffineFeedback.closeEarly_poly.comp lifted_poly)

def attempt (f : CNF Nat) : Option Bool :=
  if SharedSelectors.widthCheck f && rejects (ScopeConsistency.tables f) then some false else none

theorem attempt_exact {f : CNF Nat} {b : Bool} (got : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold attempt at got
  split at got
  · rename_i yes
    have ⟨width,dead⟩ := Bool.and_eq_true_iff.mp yes
    have shape : ∀ r ∈ f, r.length ≤ 3 := by simpa [SharedSelectors.widthCheck,List.all_eq_true] using width
    have none : ¬ f.Satisfiable := by
      rintro ⟨a,ha⟩
      exact rejects_sound dead a ((ScopeConsistency.tables_exact shape a).mpr ha)
    obtain rfl := Option.some.inj got
    simp [none]
  · contradiction

theorem attempt_poly : ComputableInPolyTime attempt C O := by
  have width : ComputableInPolyTime SharedSelectors.widthCheck C B :=
    allWithInput id' (unary_le' ((length_list BatchBinary.encLit).comp (snd C BatchBinary.encRow)) (const 3))
  exact (bool_and' width (rejects_poly.comp ScopeConsistency.tables_poly)).ite (const (some false)) (const none)

def afterPin (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => ScopeAffineFeedback.run f)

def run (f : CNF Nat) : Option Bool := (PinCheck.attempt f).orElse (fun _ => afterPin f)

theorem run_exact {f : CNF Nat} {b : Bool} (got : run f = some b) : b = true ↔ f.Satisfiable := by
  cases pin : PinCheck.attempt f with
  | some u => exact PinCheck.attempt_exact (pin.trans (by simpa [run,pin] using got))
  | none =>
    cases mid : attempt f with
    | some u => exact attempt_exact (mid.trans (by simpa [run,pin,afterPin,mid] using got))
    | none => exact ScopeAffineFeedback.run_exact (by simpa [run,pin,afterPin,mid] using got)

theorem run_poly : ComputableInPolyTime run C O := by
  have fallback : ComputableInPolyTime afterPin C O :=
    (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly ScopeAffineFeedback.run_poly
      ((optionSome B).comp (snd C B))).of_enc_eq
      (fun f => by cases h : attempt f <;> simp [afterPin,h])
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) PinCheck.attempt_poly fallback
    ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : PinCheck.attempt f <;> simp [run,h])

theorem retains_preceding {f : CNF Nat} {b : Bool} (prior : PinCheck.run f = some b) : run f = some b := by
  cases pin : PinCheck.attempt f with
  | some u => simpa [run,PinCheck.run,pin] using prior
  | none =>
    cases mid : attempt f with
    | none => simpa [run,pin,afterPin,mid,PinCheck.run] using prior
    | some u =>
      have same := Bool.eq_iff_iff.mpr ((attempt_exact mid).trans (PinCheck.run_exact prior).symm)
      simp [run,pin,afterPin,mid,same]

end CanonicalResidual.NAE.QuadraticMoments.TableHull

import ResidualScopeQuadraticMoments
import ResidualNAESharedSelectorsNative
import ResidualScopeAffineFeedbackNative

/-! Compile the pair coordinates directly and invoke the existing dense XOR solver. -/
namespace CanonicalResidual.NAE.QuadraticMoments

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (encEqn encSystem)
open SharedSelectors (Lit)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev NS := encList N

theorem atom_poly : ComputableInPolyTime atom N N := binary_mul' (const 2) id'

theorem pair_poly : ComputableInPolyTime (fun p : Nat × Nat => pair p.1 p.2) (encPair N N) N := by
  let l := fst N N
  let r := snd N N
  let lighter := binary_lt' l r
  let sorted := lighter.ite (binary_pair' l r) (binary_pair' r l)
  let encoded := binary_add' (binary_mul' (const 2) sorted) (const 1)
  exact ((decide_eq' l r).ite (atom_poly.comp l) encoded).of_enc_eq (fun p => by
    rcases lt_trichotomy p.1 p.2 with lt | eq | gt
    · simp [pair,ne_of_lt lt,lt,min_eq_left lt.le,max_eq_right lt.le]
    · simp [pair,eq]
    · simp [pair,ne_of_gt gt,not_lt_of_gt gt,min_eq_right gt.le,max_eq_left gt.le])

theorem accessor_poly (i : Nat) :
    ComputableInPolyTime (fun r : Clause Nat => r.getD i SharedSelectors.placeholder) R L := by
  simpa only [SharedSelectors.placeholder,List.getD_eq_getElem?_getD] using
    EUThreeSAT.computableInPolyTime_literalAt i

private theorem row_poly : ComputableInPolyTime row R encEqn := by
  let x := accessor_poly 0
  let y := accessor_poly 1
  let z := accessor_poly 2
  let xy := pair_poly.comp (x.fst'.prod y.fst')
  let xz := pair_poly.comp (x.fst'.prod z.fst')
  let yz := pair_poly.comp (y.fst'.prod z.fst')
  let sameXY := decide_eq' x.snd' y.snd'
  let sameXZ := decide_eq' x.snd' z.snd'
  let sameYZ := decide_eq' y.snd' z.snd'
  let addX := sameYZ.ite (cons' (atom_poly.comp x.fst') (const [])) (const [])
  let addY := sameXZ.ite (cons' (atom_poly.comp y.fst') (const [])) (const [])
  let addZ := sameXY.ite (cons' (atom_poly.comp z.fst') (const [])) (const [])
  let labels := cons' xy (cons' xz (cons' yz (listAppend' addX (listAppend' addY addZ))))
  have mk : ComputableInPolyTime (fun p : List Nat × Bool => AffineEquation.mk p.1 p.2)
      (encPair NS B) encEqn := by fun_prop
  have signEq (a b : Bool) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
  exact (mk.comp (labels.prod (bool_and' sameXY sameYZ))).of_enc_eq
    (fun r => by simp [row,triangle,addAtom,List.append_assoc,signEq])

theorem equations_poly : ComputableInPolyTime equations C encSystem := map row_poly

theorem refutes_poly : ComputableInPolyTime refutes C B :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp equations_poly)

def attempt (f : CNF Nat) : Option Bool :=
  if SharedSelectors.widthCheck f && refutes (SharedSelectors.compile f) then some false else none

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold attempt at hit
  split at hit
  · rename_i success
    obtain ⟨width,dead⟩ := Bool.and_eq_true_iff.mp success
    obtain rfl := Option.some.inj hit
    have shape : ∀ r ∈ f, r.length ≤ 3 := by simpa [SharedSelectors.widthCheck,List.all_eq_true] using width
    have no : ¬ f.Satisfiable := fun model => refutes_sound (SharedSelectors.compile_width f) dead
      ((SharedSelectors.compile_exact f).mpr ⟨shape,model⟩)
    simp [no]
  · contradiction

theorem attempt_poly : ComputableInPolyTime attempt C O := by
  have width : ComputableInPolyTime SharedSelectors.widthCheck C B :=
    allWithInput id' (unary_le' ((length_list L).comp (snd C R)) (const 3))
  exact (bool_and' width (refutes_poly.comp SharedSelectors.compile_poly)).ite (const (some false)) (const none)

def run (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => ScopeAffineFeedback.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  cases early : attempt f with
  | none => exact ScopeAffineFeedback.run_exact (by simpa [run,early] using hit)
  | some _ => exact attempt_exact (early.trans (by simpa [run,early] using hit))

theorem run_poly : ComputableInPolyTime run C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly ScopeAffineFeedback.run_poly
    ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : attempt f <;> simp [run,h])

theorem retains_preceding {f : CNF Nat} {b : Bool} (prior : ScopeAffineFeedback.run f = some b) :
    run f = some b := by
  cases h : attempt f with
  | none => simpa [run,h] using prior
  | some c =>
    have same : c = b := Bool.eq_iff_iff.mpr ((attempt_exact h).trans (ScopeAffineFeedback.run_exact prior).symm)
    simp [run,h,same]

theorem compiled_equation_count {f : CNF Nat} (width : SharedSelectors.widthCheck f = true) :
    (equations (SharedSelectors.compile f)).length ≤ 2*f.length := by
  have k := (SharedSelectors.selector_count f).trans (List.length_filter_le ..)
  simp only [equations,List.length_map,SharedSelectors.compile,width,ite_true,SharedSelectors.row_count]
  omega

theorem equation_width {f : CNF Nat} {e : AffineEquation Nat} (used : e ∈ equations f) :
    e.vars.length ≤ 6 := by
  have extra (l m n : Lit) : (addAtom l m n).length ≤ 1 := by
    unfold addAtom
    split <;> simp
  have bound (l m n : Lit) : (triangle l m n).vars.length ≤ 6 := by
    have x := extra l m n
    have y := extra m l n
    have z := extra n l m
    simp only [triangle,List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp used
  exact bound _ _ _

end CanonicalResidual.NAE.QuadraticMoments

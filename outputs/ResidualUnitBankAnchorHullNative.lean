import ResidualUnitBankAnchorHull

namespace CanonicalResidual.BinaryBankHull.UnitAnchor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Barrier (encBanks UnitShape)
open SignedPropagationSubstitution (tautology)

set_option maxHeartbeats 820000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool
private abbrev U := encUnary
private abbrev A := encPair R L
private abbrev E := encPair C encBanks
private abbrev H := encPair encBanks R

theorem hits_poly : ComputableInPolyTime (fun q : CNF Nat × Clause Nat => hits q.1 q.2)
    (encPair C R) B := by
  let enc := encPair C R
  exact anyWithInput (test := fun (q : CNF Nat × Clause Nat) l => q.2.contains l)
    ((ComputableInPolyTime.flatten L).comp (fst C R)) (contains (fst enc L).snd' (snd enc L))

theorem good_poly : ComputableInPolyTime (fun q : Banks × Clause Nat => good q.1 q.2) H B := by
  have walls := allWithInput (test := fun (q : Banks × Clause Nat) g => hits g q.2)
    (fst encBanks R) (hits_poly.comp ((snd H C).prod (fst H C).snd'))
  exact bool_and' (bool_not.comp (HornPair.tautology_poly.comp (snd encBanks R))) walls

theorem around_poly :
    ComputableInPolyTime (fun q : Clause Nat × Literal Nat => around q.1 q.2) A C := by
  let src := (fst A L).snd'
  let other := snd A L
  let first := cons' src (cons' other (const (encOut := R) []))
  let second := cons' other (cons' src (const (encOut := R) []))
  let pair := cons' first (cons' second (const (encOut := C) []))
  have both := flatMapWithInput (f := fun (q : Clause Nat × Literal Nat) m => [[q.2,m],[m,q.2]])
    (fst R L) pair
  have single := cons' (snd R L) (const (encOut := R) [])
  exact cons' single both

attribute [local irreducible] around names in
theorem candidates_poly :
    ComputableInPolyTime (fun q : CNF Nat × Banks => candidates q.1 q.2) E C := by
  let pool := encPair R R
  have letters := (ComputableInPolyTime.flatten L).comp (fst C encBanks)
  have symbols := PairProjectionSupport.alphabet_poly.comp (names_poly.comp (snd C encBanks))
  have extend : ComputableInPolyTime (fun q : (Clause Nat × Clause Nat) × Literal Nat =>
      around q.1.2 q.2) (encPair pool L) C :=
    around_poly.comp ((fst pool L).snd'.prod (snd pool L))
  have run : ComputableInPolyTime (fun q : Clause Nat × Clause Nat =>
      q.1.flatMap (around q.2)) pool C :=
    flatMapWithInput (f := fun (q : Clause Nat × Clause Nat) (l : Literal Nat) => around q.2 l)
      (fst R R) extend
  exact run.comp (letters.prod symbols)

theorem fastHull_poly : ComputableInPolyTime fastHull encBanks C := by
  have first := headD (encA := C) (encL := encBanks) []
  have candidatesWithHead := candidates_poly.comp (first.prod id')
  have prune := filterWithInput (test := good) candidatesWithHead good_poly
  apply (((listIsEmpty' C).comp id').ite (const (encOut := C) [[]]) prune).of_enc_eq
  intro fs
  cases fs <;> rfl

theorem pins_consistent {g : CNF Nat} (units : ∀ c ∈ g,c.length = 1) :
    tautology g.flatten = false ↔ g.Satisfiable := by
  classical
  constructor
  · intro off
    have no : ¬ ∀ a : Nat → Bool,Clause.eval a g.flatten = true := fun all =>
      Bool.false_ne_true (off.symm.trans ((SilentPivot.tautology_iff_eval _).mpr all))
    obtain ⟨a,miss⟩ := not_forall.mp no
    have values := (Clause.eval_eq_false_iff ..).mp (Bool.eq_false_iff.mpr miss)
    refine ⟨fun v => !a v,(units_eval units _).mpr fun l used => ?_⟩
    rw [values l used,Bool.not_not]
  · rintro ⟨a,model⟩
    have values := (units_eval units a).mp model
    apply Bool.eq_false_iff.mpr
    intro taut
    have no : Clause.eval (fun v => !a v) g.flatten = false :=
      (Clause.eval_eq_false_iff ..).mpr (fun l used => by rw [values l used])
    exact Bool.false_ne_true (no.symm.trans ((SilentPivot.tautology_iff_eval _).mp taut _))

def fitsBank (g : CNF Nat) : Bool :=
  decide (g.length ≤ 3) && (g.all (fun r => decide (r.length = 1)) && !tautology g.flatten)

theorem fitsBank_iff (g : CNF Nat) :
    fitsBank g = true ↔ g.length ≤ 3 ∧ (∀ r ∈ g,r.length = 1) ∧ g.Satisfiable := by
  simp only [fitsBank,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true']
  exact and_congr_right fun _ => and_congr_right fun units => pins_consistent units

def fits (fs : Banks) : Bool := fs.all fitsBank

theorem fits_iff (fs : Banks) : fits fs = true ↔ UnitShape fs := by
  simp [fits,List.all_eq_true,fitsBank_iff,UnitShape]

private theorem fitsBank_poly : ComputableInPolyTime fitsBank C B := by
  have count := unary_le' (length_list R) (const (encOut := U) 3)
  have one := decide_eq' (length_list L) (const (encOut := U) 1)
  have every := allWithInput (test := fun (_ : CNF Nat) r => decide (r.length = 1))
    id' (one.comp (snd C R))
  have consistent := bool_not.comp (HornPair.tautology_poly.comp (ComputableInPolyTime.flatten L))
  exact bool_and' count (bool_and' every consistent)

theorem fits_poly : ComputableInPolyTime fits encBanks B :=
  allWithInput (test := fun (_ : Banks) g => fitsBank g) id' (fitsBank_poly.comp (snd encBanks C))

def fastObstruction (fs : Banks) : CNF Nat := compact (fastHull fs) ++ Barrier.avoidAll fs

theorem fastObstruction_eval {fs : Banks} (shape : UnitShape fs) (a : Nat → Bool) :
    (fastObstruction fs).eval a = (Barrier.obstruction fs).eval a := by
  rw [fastObstruction,Barrier.obstruction,CNF.eval_append,CNF.eval_append,compact_eval,compact_eval,
    fastHull_eval shape]

theorem fastObstruction_poly : ComputableInPolyTime fastObstruction encBanks C :=
  listAppend' (compact_poly.comp fastHull_poly) (map Barrier.avoidBank_poly)

end CanonicalResidual.BinaryBankHull.UnitAnchor

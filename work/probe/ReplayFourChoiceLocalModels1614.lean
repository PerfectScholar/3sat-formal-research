import ResidualFourChoiceFeedbackAffineTransfer

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.Tests

open Cslib.Logic.PL Cslib.Complexity
open ProjectionWidth.K33Parity (vertices cnf)

set_option maxHeartbeats 1000000

def evenVertices : List ProjectionWidth.K33Parity.Vertex :=
  vertices.map fun v => (v.1,v.2.1,v.2.2.1,false)

def even : CNF Nat := evenVertices.flatMap ProjectionWidth.K33Parity.rows

abbrev CycleCoordinates := Bool × Bool × Bool × Bool

def evenAssignment (q : CycleCoordinates) (n : Nat) : Bool :=
  let a := q.1
  let b := q.2.1
  let c := q.2.2.1
  let d := q.2.2.2
  let seq := [a,b,a ^^ b,c,d,c ^^ d,a ^^ c,b ^^ d,(a ^^ b) ^^ (c ^^ d)]
  (seq[n]?).getD false

theorem same_clause_scopes : even.map (List.map Prod.fst) = cnf.map (List.map Prod.fst) := by
  decide +kernel

theorem even_models : ∀ q : CycleCoordinates, even.eval (evenAssignment q) = true := by
  decide +kernel

theorem even_satisfiable : even.Satisfiable := ⟨_,even_models (false,false,false,false)⟩

private theorem even_shape : even.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

private theorem even_name_lt {l : Literal Nat} (used : l ∈ even.flatten) : l.1 < 9 := by
  have bounds : even.flatten.all (fun k => k.1 < 9) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp bounds l used)

theorem even_extend_pair : ∀ (i j : Fin 9) (a b : Bool),
    (i = j → a = b) → ∃ q : CycleCoordinates,
      evenAssignment q i.val = a ∧ evenAssignment q j.val = b := by
  decide +kernel

private theorem even_unhit : ∀ i j : Fin 9, even.any
    (fun r => r.all (fun l => (l.1 != i.val) && (l.1 != j.val))) = true := by
  decide +kernel

private theorem even_local (p : Key) (used : p ∈ keys even) : LocalModel even [] p := by
  obtain ⟨first,second,_⟩ := (keys_member even p).mp used
  let i : Fin 9 := ⟨p.1.1,even_name_lt first⟩
  let j : Fin 9 := ⟨p.2.1,even_name_lt second⟩
  have agrees (same : i = j) : p.1.2 = p.2.2 :=
    (literalCompatible_exact ..).mp (key_compatible used) (congrArg Fin.val same)
  obtain ⟨q,left,right⟩ := even_extend_pair i j _ _ agrees
  apply (localModel_exact ..).mpr
  exact ⟨evenAssignment q,⟨left,right⟩,rfl,fun r hr _ => (CNF.eval_eq_true_iff ..).mp (even_models q) r hr⟩

theorem even_empty_close : close (prepare even) = [] :=
  (close_empty_iff (fun r hr => (even_shape r hr).1.le)).mpr even_local

theorem even_fast_declines : Feedback.fast even = none := by
  apply fast_stalls_of_uncovered even_shape (by decide +kernel) even_local
  intro p used
  obtain ⟨first,second,_⟩ := (keys_member even p).mp used
  let i : Fin 9 := ⟨p.1.1,even_name_lt first⟩
  let j : Fin 9 := ⟨p.2.1,even_name_lt second⟩
  obtain ⟨r,hr,away⟩ := List.any_eq_true.mp (even_unhit i j)
  refine ⟨r,hr,?_⟩
  rintro ⟨l,hl,left | right⟩
  · have screened := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp away l hl)).1
    simp [i,left] at screened
  · have screened := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp away l hl)).2
    simp [j,right] at screened

theorem even_affine_cannot_reject : fastWithAffine even ≠ some false := by
  intro wrong
  exact Bool.false_ne_true ((fastWithAffine_exact even false wrong).mpr
    ⟨fun r hr => (even_shape r hr).1.le,even_satisfiable⟩)

#eval do
  let oddReply := affine cnf
  let evenConsistent := XORSAT.solve (AffineCertificate.extract even)
  IO.println s!"odd affine reply and even extracted-system consistency: {repr (oddReply,evenConsistent)}"
  if oddReply != some false || !evenConsistent then
    throw (IO.userError "Unexpected matched parity results.")

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.Tests

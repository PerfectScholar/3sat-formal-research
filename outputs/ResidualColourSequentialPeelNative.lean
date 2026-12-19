import ResidualColourSequentialPeel
import ResidualColourOnePortPeelNative
import ResidualColourTwoPortDiscoveryNative
import ResidualColourOrientationFeedbackNative

namespace CanonicalResidual.ColourApexFold.SequentialPeel

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev H := encPair V (encList E)
private abbrev S := encOption H
private abbrev B := encBool
private abbrev O := encOption B

set_option maxHeartbeats 480000

private theorem looped_poly : ComputableInPolyTime DiamondReduction.looped H B := by
  let g := fst H N
  let x := snd H N
  exact anyWithInput (test := fun (g : Graph) x => adjacent g x x) (fst V (encList E))
    (adjacent_poly.comp (g.prod (x.prod x)))

private theorem small_poly : ComputableInPolyTime smallGraph H B :=
  binary_le' (length_list_binary' ((AutarkyProfile.dedup_poly N).comp (fst V (encList E)))) (const (encOut := N) 2)

theorem finish_poly : ComputableInPolyTime finish H S :=
  small_poly.ite (looped_poly.ite (const (encOut := S) none) (const (encOut := S) (some emptyGraph))) (optionSome H)

attribute [local irreducible] finish OnePortPeel.run TwoPortProjection.Discovery.run in
theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) H S := by
  have peel : ComputableInPolyTime (fun (g : Graph) => TwoPortProjection.Discovery.run cap (OnePortPeel.run g)) H S :=
    (TwoPortProjection.Discovery.run_poly cap).comp OnePortPeel.run_poly
  exact (optionElimWithInput (body := fun (_ : Graph) h => finish h) peel (const (encOut := S) none)
    (finish_poly.comp (snd H H))).of_enc_eq (fun g => by
      cases h : TwoPortProjection.Discovery.run cap (OnePortPeel.run g) <;> simp [run,h])

def reduceCNF (cap : Nat) (f : CNF Nat) : Option Graph := run cap (OrientationFeedback.compile f)

theorem reduce_cnf_exact (cap : Nat) (f : CNF Nat) :
    PairQuotient.Feasible (reduceCNF cap f) ↔ f.Satisfiable :=
  (run_exact cap _).trans (OrientationFeedback.compile_exact f)

theorem reduce_cnf_poly (cap : Nat) : ComputableInPolyTime (reduceCNF cap) encCNF S :=
  (run_poly cap).comp OrientationFeedback.compile_poly

def classify (state : Option Graph) : Option Bool :=
  state.elim (some false) (fun g => if g.1.isEmpty then some true else none)

theorem classify_exact {state : Option Graph} {b : Bool} (found : classify state = some b) :
    b = true ↔ PairQuotient.Feasible state := by
  cases state with
  | none =>
    have no : false = b := by simpa [classify] using found
    subst b
    simp [PairQuotient.Feasible]
  | some g =>
    change (if g.1.isEmpty then some true else none) = some b at found
    cases empty : g.1.isEmpty with
    | false =>
      rw [empty] at found
      contradiction
    | true =>
      rw [empty] at found
      have yes : true = b := Option.some.inj found
      subst b
      have names := List.isEmpty_iff.mp empty
      have proper : Colourable g 3 := ⟨fun _ => 0,fun _ hx _ _ _ => (List.not_mem_nil (names ▸ hx)).elim⟩
      exact ⟨fun _ => proper,fun _ => rfl⟩

theorem classify_poly : ComputableInPolyTime classify S O := by
  let h := snd S H
  let small := (listIsEmpty' N).comp h.fst'
  let result := small.ite (const (encOut := O) (some true)) (const (encOut := O) none)
  exact (optionElimWithInput (body := fun (_ : Option Graph) g => if g.1.isEmpty then some true else none)
    (id' (encIn := S)) (const (encOut := O) (some false)) result).of_enc_eq
    (fun input => by cases input <;> rfl)

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool := classify (reduceCNF cap f)

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (found : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := (classify_exact found).trans (reduce_cnf_exact cap f)

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) encCNF O :=
  classify_poly.comp (reduce_cnf_poly cap)

end CanonicalResidual.ColourApexFold.SequentialPeel

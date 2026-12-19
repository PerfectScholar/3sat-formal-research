import ResidualSharedXORBinaryFeedbackNative
import ResidualAffineScopedImage

/-! A factor can entail a binary clause while all three of its alternatives matter. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback.Examples

open Cslib.Logic.PL Cslib.Complexity ProjectionWidth
open BoundaryStates (Fits)
open PrivateXORProjection (Loads)
open ConsequenceClosure (mem_shortWords)
open BinaryCover (Wide)

set_option maxHeartbeats 900000

private def choice (x y : Bool) : Loads :=
  ([(0,x),(2,true)],[(0,x),(2,false)],[(1,y)])

private def fixture (repeated : Bool) : State :=
  (([],[]),[choice true true,choice false true,choice true false,choice repeated false])

private def assignment (x y tag : Bool) : Nat → Bool
  | 0 => x
  | 1 => y
  | 2 => tag
  | _ => false

private theorem firstFit (x y tag p q : Bool) :
    Fits (assignment x y tag) (choice p q).1 ↔ x = p ∧ tag = true := by
  simp [choice,Fits,assignment]

private theorem secondFit (x y tag p q : Bool) :
    Fits (assignment x y tag) (choice p q).2.1 ↔ x = p ∧ tag = false := by
  simp [choice,Fits,assignment]

private theorem thirdFit (x y tag p q : Bool) :
    Fits (assignment x y tag) (choice p q).2.2 ↔ y = q := by
  simp [choice,Fits,assignment]

private theorem choice_clause (x y : Bool) (a : Nat → Bool) :
    PrivateXORProjection.factor (choice x y) a = true ↔ Clause.eval a [(0,x),(1,y)] = true := by
  cases third : a 2 <;>
    simp [choice,PrivateXORProjection.factor,Clause.eval_cons,Literal.eval,third]

private theorem noDrop {s : State} {x y : Bool} (plain : s.1.2 = [])
    (used : choice x y ∈ s.2) : BinaryCover.trimLoad (BinaryCover.relation s,choice x y) = choice x y := by
  let f := choice x y
  let n := BinaryCover.alphabet s
  let table := BinaryAffine.summary [] n
  have scope {t : Clause Nat} (ht : t ∈ terms f) : BinaryCover.signedScope n t :=
    BinaryCover.alphabet_scope used ht
  have st := scope (t := f.1) (by simp [terms])
  have su := scope (t := f.2.1) (by simp [terms])
  have sv := scope (t := f.2.2) (by simp [terms])
  have wb : Wide ([] : CNF Nat) := fun _ h => (List.not_mem_nil h).elim
  have first : BinaryCover.covered (table,(f.1,f.2.1,f.2.2)) = false := by
    apply (BinaryCover.uncovered_exact wb st su sv).mpr
    refine ⟨assignment x (!y) true,rfl,(firstFit ..).mpr ⟨rfl,rfl⟩,?_,?_⟩
    · intro model
      exact Bool.false_ne_true ((secondFit x (!y) true x y).mp model).2.symm
    · intro model
      have wrong := (thirdFit x (!y) true x y).mp model
      cases y <;> contradiction
  have second : BinaryCover.covered (table,(f.2.1,f.1,f.2.2)) = false := by
    apply (BinaryCover.uncovered_exact wb su st sv).mpr
    refine ⟨assignment x (!y) false,rfl,(secondFit ..).mpr ⟨rfl,rfl⟩,?_,?_⟩
    · intro model
      exact Bool.false_ne_true ((firstFit x (!y) false x y).mp model).2
    · intro model
      have wrong := (thirdFit x (!y) false x y).mp model
      cases y <;> contradiction
  have third : BinaryCover.covered (table,(f.2.2,f.1,f.2.1)) = false := by
    apply (BinaryCover.uncovered_exact wb sv st su).mpr
    refine ⟨assignment (!x) y false,rfl,(thirdFit ..).mpr rfl,?_,?_⟩
    · intro model
      exact Bool.false_ne_true ((firstFit (!x) y false x y).mp model).2
    · intro model
      have wrong := ((secondFit (!x) y false x y).mp model).1
      cases x <;> contradiction
  have tbl : BinaryCover.relation s = table := by simp only [BinaryCover.relation,plain,n,table]
  rw [tbl]
  change BinaryCover.trimLoad (table,f) = f
  simp only [BinaryCover.trimLoad,first,second,third,Bool.false_eq_true,ite_false]

theorem all_alternatives_matter (repeated : Bool) :
    BinaryCover.compact (fixture repeated) = fixture repeated := by
  have equal : (fixture repeated).2.map (fun f => BinaryCover.trimLoad (BinaryCover.relation (fixture repeated),f)) =
      (fixture repeated).2 := by
    conv_rhs => rw [← List.map_id (fixture repeated).2]
    apply List.map_congr_left
    intro f h
    have member := h
    simp only [fixture,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact noDrop rfl member
  unfold BinaryCover.compact BinaryCover.applyTable
  rw [equal]

private theorem fixture_narrow (repeated : Bool) : Wide (fixture repeated).1.2 :=
  fun _ used => (List.not_mem_nil used).elim

private theorem binary_learned {repeated x y : Bool} (used : choice x y ∈ (fixture repeated).2) :
    [(0,x),(1,y)] ∈ learned (fixture repeated) := by
  apply learned_closed (fixture_narrow repeated)
  · apply mem_shortWords.mpr
    refine ⟨le_rfl,?_⟩
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact (BinaryCover.alphabet_scope used
        (show (choice x y).1 ∈ terms (choice x y) by simp [terms]) _ (by simp [choice])).1
    · exact (BinaryCover.alphabet_scope used
        (show (choice x y).2.2 ∈ terms (choice x y) by simp [terms]) _ (by simp [choice])).1
  · exact ⟨choice x y,used,fun a _ => (choice_clause x y a).mp⟩

theorem feedback_refutes : [] ∈ learned (fixture false) := by
  have good := learned_valid (fixture_narrow false)
  have has (x y : Bool) : [(0,x),(1,y)] ∈ learned (fixture false) := by
    apply binary_learned
    cases x <;> cases y <;> simp [fixture]
  rw [good.exactTable]
  apply (summary_mem (frame_width (fixture_narrow false) good.cap)).mpr
  refine ⟨mem_shortWords.mpr (by simp),?_⟩
  intro a h
  have bad := (CNF.eval_eq_true_iff ..).mp (frame_eval.mp h).2 _ (has (!a 0) (!a 1))
  cases x : a 0 <;> cases y : a 1 <;> simp [Clause.eval_cons,Literal.eval,x,y] at bad

theorem new_entry_rejects : solve (fixture false) = some false := by
  have hit : (learned (fixture false)).contains [] = true := List.contains_iff_mem.mpr feedback_refutes
  have narrow : BinaryCover.wideCheck (fixture false).1.2 = true :=
    (BinaryCover.wideCheck_exact _).mpr (fixture_narrow false)
  simp only [solve,ite_eq_left narrow,decideAt,ite_eq_left hit]

theorem matched_control_sat : Satisfiable (fixture true) := by
  refine ⟨assignment true true false,⟨by simp [fixture,AffineSystem.Holds],rfl⟩,?_⟩
  intro f hf
  simp only [fixture,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> rfl

private def gates : List AffineCertificate.Gate :=
  [(10,11,12,true),(20,21,22,true),(30,31,32,true),(40,41,42,true)]

private def linkRows (g : AffineCertificate.Gate) (f : Loads) : CNF Nat :=
  (f.1.map fun l => [(g.1,false),l]) ++ (f.2.1.map fun l => [(g.2.1,false),l]) ++
    (f.2.2.map fun l => [(g.2.2.1,false),l])

private def links (sign : Bool) : CNF Nat :=
  (gates.zip (fixture sign).2.reverse).flatMap fun p => linkRows p.1 p.2

private def raw (sign : Bool) : CNF Nat := AffineScopedImage.reify gates (links sign)

private theorem raw_matches (sign : Bool) :
    normalize (BinaryCover.uniqueRows (AffineScopedShortening.prepare (raw sign)).2) = fixture sign := by
  have short : ∀ r ∈ links sign, r.length ≤ 2 := by cases sign <;> decide +kernel
  have clean : ∀ r ∈ links sign, SignedPropagationSubstitution.tautology r = false := by
    cases sign <;> decide +kernel
  have compiled : (AffineScopedShortening.prepare (raw sign)).2 =
      (AffineScopedImage.repeated gates,links sign) :=
    Prod.ext (AffineScopedImage.extract_reify gates (links sign) short)
      (AffineScopedImage.body_reify gates (links sign) short clean)
  rw [compiled]
  cases sign <;> rfl

theorem raw_entry_rejects : run (raw false) = some false := by
  simpa only [run,solveQuery,raw_matches] using new_entry_rejects

end CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback.Examples

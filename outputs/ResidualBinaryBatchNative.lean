import ResidualBinaryBatch
import ResidualBinaryBatchPoolNative

/-! Uniform sound batch summarization with a polynomial allocation limit. -/
namespace CanonicalResidual.BatchBinary

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open ComputableInPolyTime

abbrev encBatch : Batch ↪ List Bool := encPair encCNF encCNF

private abbrev BasePool := CNF Nat × Pool
private abbrev encBasePool := encPair encCNF encPool
private abbrev PairInput := BasePool × (Literal Nat × Literal Nat)
private abbrev encPairInput := encPair encBasePool (encPair encLit encLit)

@[fun_prop] private theorem flip_poly :
    ComputableInPolyTime (Std.Sat.Literal.negate : Literal Nat → Literal Nat) encLit encLit := by
  change ComputableInPolyTime (fun l : Literal Nat => (l.1,!l.2)) encLit encLit
  fun_prop

@[fun_prop] private theorem pair_poly :
    ComputableInPolyTime (fun p : PairInput => pairPossible p.1.1 p.1.2 p.2.1 p.2.2)
      encPairInput encBool := by
  have query : ComputableInPolyTime (fun p : PairInput × CNF Nat =>
      p.1.1.1 ++ ([Std.Sat.Literal.negate p.1.2.1] :: [Std.Sat.Literal.negate p.1.2.2] :: p.2))
      (encPair encPairInput encCNF) (encList encRow) := by
    fun_prop
  exact anyWithInput ((fst encBasePool _).snd')
    (TwoSAT.computableInPolyTime_solve.comp query)

private abbrev TripleInput := BasePool × (Literal Nat × Literal Nat × Literal Nat)
private abbrev encTripleInput := encPair encBasePool (encPair encLit (encPair encLit encLit))

private theorem select_poly :
    ComputableInPolyTime (fun p : BasePool × Clause Nat => select p.1.1 p.1.2 p.2)
      (encPair encBasePool encRow) (encOption encRow) := by
  have test (f : TripleInput → PairInput) (h : ComputableInPolyTime f encTripleInput encPairInput) :=
    pair_poly.comp h
  have ab := test (fun p => (p.1,p.2.1,p.2.2.1)) (by fun_prop)
  have ac := test (fun p => (p.1,p.2.1,p.2.2.2)) (by fun_prop)
  have bc := test (fun p => (p.1,p.2.2.1,p.2.2.2)) (by fun_prop)
  have installAB : ComputableInPolyTime (fun p : TripleInput => [p.2.1,p.2.2.1]) encTripleInput encRow := by fun_prop
  have installAC : ComputableInPolyTime (fun p : TripleInput => [p.2.1,p.2.2.2]) encTripleInput encRow := by fun_prop
  have installBC : ComputableInPolyTime (fun p : TripleInput => [p.2.2.1,p.2.2.2]) encTripleInput encRow := by fun_prop
  have choice := ab.ite
    (ac.ite (bc.ite (const none) ((optionSome encRow).comp installBC)) ((optionSome encRow).comp installAC))
    ((optionSome encRow).comp installAB)
  have flag : ComputableInPolyTime (fun r : Clause Nat => decide (r.length = 3)) encRow encBool := by fun_prop
  have read (i : Nat) : ComputableInPolyTime (fun r : Clause Nat => r.getD i (0,false)) encRow encLit := by
    simpa only [List.getD_eq_getElem?_getD] using (listGetDWithInput id' (const i) (0,false))
  let words := snd encBasePool encRow
  have unpack : ComputableInPolyTime (fun p : BasePool × Clause Nat =>
      (p.1,p.2.getD 0 (0,false),p.2.getD 1 (0,false),p.2.getD 2 (0,false)))
      (encPair encBasePool encRow) encTripleInput :=
    (fst encBasePool encRow).prod
      (((read 0).comp words).prod (((read 1).comp words).prod ((read 2).comp words)))
  apply ((flag.comp words).ite (choice.comp unpack) (const none)).of_enc_eq
  rintro ⟨base,_ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩⟩ <;> rfl

theorem collect_poly :
    ComputableInPolyTime (fun p : Batch × Pool => collect p.1 p.2)
      (encPair encBatch encPool) (encOption encCNF) := by
  let input := encPair encBatch encPool
  let optRow := encOption encRow
  have split : ComputableInPolyTime (fun p : (Batch × Pool) × Clause Nat =>
      ((p.1.1.1,p.1.2),p.2)) (encPair input encRow) (encPair encBasePool encRow) := by
    fun_prop
  have opts : ComputableInPolyTime (fun p : Batch × Pool => p.1.2.map (select p.1.1 p.2))
      input (encList optRow) :=
    mapWithInput ((fst encBatch encPool).snd') (select_poly.comp split)
  have good : ComputableInPolyTime (fun l : List (Option (Clause Nat)) => l.all Option.isSome)
      (encList optRow) encBool :=
    allWithInput id' (optionIsSome (snd (encList optRow) optRow))
  have get : ComputableInPolyTime (fun a : Option (Clause Nat) => a.getD []) optRow encRow :=
    optionGetDWithInput id' (const [])
  have rows := (ComputableInPolyTime.map get).comp opts
  have result := listAppend' ((fst encBatch encPool).fst') rows
  exact (good.comp opts).ite ((optionSome encCNF).comp result) (const none)

set_option maxHeartbeats 400000 in
theorem summarize_poly :
    ComputableInPolyTime (fun p : Nat × Batch => summarize p.1 p.2)
      (encPair encUnary encBatch) (encOption encCNF) := by
  let input := encPair encUnary encBatch
  have address : ComputableInPolyTime (fun p : Nat × Batch => (p.1,p.2.2)) input encBudget :=
    (fst encUnary encBatch).prod ((snd encUnary encBatch).snd')
  have pool : ComputableInPolyTime (fun p : Nat × Batch => enumerate p.1 p.2.2)
      input (encOption encPool) := enumerate_poly.comp address
  have flag : ComputableInPolyTime (fun p : Nat × Batch => (enumerate p.1 p.2.2).isSome)
      input encBool := optionIsSome pool
  have branches : ComputableInPolyTime (fun p : Nat × Batch => (enumerate p.1 p.2.2).getD [])
      input encPool := optionGetDWithInput pool (const [])
  have work : ComputableInPolyTime (fun p : Nat × Batch => (p.2,(enumerate p.1 p.2.2).getD []))
      input (encPair encBatch encPool) := (snd encUnary encBatch).prod branches
  have direct : ComputableInPolyTime (fun p : Nat × Batch =>
      if (enumerate p.1 p.2.2).isSome then collect p.2 ((enumerate p.1 p.2.2).getD []) else none)
      input (encOption encCNF) := flag.ite (collect_poly.comp work) (const none)
  apply direct.of_enc_eq
  intro p
  unfold summarize
  cases enumerate p.1 p.2.2 <;> rfl

def shape (q : Batch) : Bool :=
  q.1.all (fun row => decide (row.length ≤ 2)) &&
    q.2.all (fun row => decide (row.length = 3))

theorem shape_iff (q : Batch) :
    shape q = true ↔ LocalBinary.Binary q.1 ∧ ∀ r ∈ q.2, r.length = 3 := by
  simp [shape,LocalBinary.Binary,List.all_eq_true]

def capacity (q : Batch) : Nat := (q.1.length + q.2.length + 1)^2

def run (q : Batch) : Option (CNF Nat) :=
  if shape q then summarize (capacity q) q else none

theorem run_sound {q : Batch} {g : CNF Nat} (good : run q = some g) :
    LocalBinary.Binary g ∧ ∀ a : Nat → Bool, g.eval a = CNF.eval a (q.1 ++ q.2) := by
  cases h : shape q
  · simp [run,h] at good
  · exact summarize_sound ((shape_iff q).mp h).1 (by simpa [run,h] using good)

theorem run_complete {q : Batch} (valid : shape q = true) (fits : 3^q.2.length ≤ capacity q)
    (semantic : ∃ g : CNF Nat, LocalBinary.Binary g ∧
      ∀ a, GuardedCoreProjection.Projects g (q.1 ++ q.2 : CNF Nat).vars a ↔
        CNF.eval a (q.1 ++ q.2) = true) : ∃ g, run q = some g := by
  obtain ⟨narrow,wide⟩ := (shape_iff q).mp valid
  obtain ⟨g,found⟩ := (summarize_iff narrow wide fits).mpr semantic
  exact ⟨g,by simp [run,valid,found]⟩

theorem run_poly : ComputableInPolyTime run encBatch (encOption encCNF) := by
  have test : ComputableInPolyTime shape encBatch encBool := by
    unfold shape
    fun_prop
  have cap : ComputableInPolyTime capacity encBatch encUnary := by
    unfold capacity
    rw [show (fun q : Batch => (q.1.length+q.2.length+1)^2) =
        (fun q => (q.1.length+q.2.length+1)*(q.1.length+q.2.length+1)) by
      funext q
      rw [pow_two]]
    fun_prop
  exact test.ite (summarize_poly.comp (cap.prod id')) (const none)

end CanonicalResidual.BatchBinary

#print axioms CanonicalResidual.BatchBinary.summarize_poly
#print axioms CanonicalResidual.BatchBinary.run_poly
#print axioms CanonicalResidual.BatchBinary.run_complete

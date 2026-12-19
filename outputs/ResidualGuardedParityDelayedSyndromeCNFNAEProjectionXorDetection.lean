import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionXorSubstitution

/-! Detect the crossed matching from an unannotated CNF and eliminate it before branching. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)

def xorRow (n i : Nat) (bit : Bool) : Clause Nat := [(i,bit),(n+i,bit)]

def hasXorHeader (n : Nat) (f : CNF Nat) : Bool :=
  decide (n ≤ f.length) && (List.range f.length).all fun i =>
    if i < n then f.contains (xorRow n i false) && f.contains (xorRow n i true) else true

theorem hasXorHeader_exact (n : Nat) (f : CNF Nat) :
    hasXorHeader n f = true ↔ n ≤ f.length ∧ disjointXorCNF n ⊆ f := by
  simp only [hasXorHeader,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨fits,read⟩
    refine ⟨fits,?_⟩
    intro r rIn
    obtain ⟨⟨i,b⟩,_,rfl⟩ := List.mem_map.mp rIn
    have checks := read i.val (i.isLt.trans_le fits)
    rw [ite_eq_left i.isLt,Bool.and_eq_true] at checks
    cases b
    · exact List.contains_iff_mem.mp checks.1
    · exact List.contains_iff_mem.mp checks.2
  · rintro ⟨fits,sub⟩
    refine ⟨fits,?_⟩
    intro i _
    by_cases low : i < n
    · rw [ite_eq_left low,Bool.and_eq_true]
      have offered (b : Bool) : xorRow n i b ∈ disjointXorCNF n :=
        List.mem_map.mpr ⟨(⟨i,low⟩,b),(disjointXorProblem n).allClauses _,rfl⟩
      exact ⟨List.contains_iff_mem.mpr (sub (offered false)),List.contains_iff_mem.mpr (sub (offered true))⟩
    · simp [low]

theorem xorProject_of_detected_exact (n : Nat) (f : CNF Nat) (detected : hasXorHeader n f = true)
    (outside : Assignment) :
    (xorProject n f).eval outside = true ↔
      ∃ a : Assignment, (∀ v, n ≤ v → a v = outside v) ∧ f.eval a = true := by
  obtain ⟨_,sub⟩ := (hasXorHeader_exact n f).mp detected
  have header (a : Assignment) (model : f.eval a = true) : (disjointXorCNF n).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (sub hr))
  rw [xorProject_exact]
  simp only [CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨a,agrees,_,good⟩
    exact ⟨a,agrees,good⟩
  · rintro ⟨a,agrees,good⟩
    exact ⟨a,agrees,header a good,good⟩

def findXorHeader (f : CNF Nat) : Option Nat :=
  (List.range (f.length+1)).reverse.find? fun n => decide (0 < n) && hasXorHeader n f

def reduceXorHeader (f : CNF Nat) : CNF Nat :=
  (findXorHeader f).elim f (fun n => xorProject n f)

theorem reduceXorHeader_sat (f : CNF Nat) :
    (reduceXorHeader f).Satisfiable ↔ f.Satisfiable := by
  unfold reduceXorHeader
  cases result : findXorHeader f with
  | none => rfl
  | some n =>
    change (xorProject n f).Satisfiable ↔ f.Satisfiable
    have hit := (List.find?_some result)
    have actual := (Bool.and_eq_true_iff.mp hit).2
    constructor
    · rintro ⟨a,good⟩
      obtain ⟨full,_,model⟩ := (xorProject_of_detected_exact n f actual a).mp good
      exact ⟨full,model⟩
    · rintro ⟨a,good⟩
      exact ⟨a,(xorProject_of_detected_exact n f actual a).mpr ⟨a,fun _ _ => rfl,good⟩⟩

theorem disjointXorCNF_length (n : Nat) : (disjointXorCNF n).length = 2*n := by
  have steps (ws : List (Fin n)) :
      (ws.flatMap fun i => [(i,false),(i,true)]).length = 2*ws.length := by
    induction ws with
    | nil => rfl
    | cons i rest ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]; omega
  simpa only [disjointXorCNF,disjointXorProblem,List.length_map,List.length_finRange] using steps (List.finRange n)

private theorem unique_positive_header {m n : Nat} (positive : 0 < m)
    (found : hasXorHeader m (disjointXorCNF n) = true) : m = n := by
  obtain ⟨_,sub⟩ := (hasXorHeader_exact m _).mp found
  have first : xorRow m 0 true ∈ disjointXorCNF m :=
    List.mem_map.mpr ⟨(⟨0,positive⟩,true),(disjointXorProblem m).allClauses _,rfl⟩
  obtain ⟨⟨j,b⟩,_,eq⟩ := List.mem_map.mp (sub first)
  change [(j.val,b),(n+j.val,b)] = [(0,true),(m+0,true)] at eq
  simp only [List.cons.injEq,Prod.mk.injEq] at eq
  omega

theorem reduceXorHeader_fixture (n : Nat) : reduceXorHeader (disjointXorCNF n) = [] := by
  by_cases positive : 0 < n
  · have detected : hasXorHeader n (disjointXorCNF n) = true := by
      apply (hasXorHeader_exact n _).mpr
      rw [disjointXorCNF_length]
      exact ⟨by omega,fun _ h => h⟩
    have member : n ∈ (List.range ((disjointXorCNF n).length+1)).reverse := by
      rw [List.mem_reverse,List.mem_range,disjointXorCNF_length]
      omega
    cases result : findXorHeader (disjointXorCNF n) with
    | none =>
      have passes : (decide (0 < n) && hasXorHeader n (disjointXorCNF n)) = true := by simp [positive,detected]
      have refused := List.find?_eq_none.mp result n member
      simp [passes] at refused
    | some m =>
      have tested : (decide (0 < m) && hasXorHeader m (disjointXorCNF n)) = true :=
        List.find?_some (p := fun k => decide (0 < k) && hasXorHeader k (disjointXorCNF n)) result
      have hit := Bool.and_eq_true_iff.mp tested
      have equal := unique_positive_header (of_decide_eq_true hit.1) hit.2
      subst m
      simpa only [reduceXorHeader,result,Option.elim_some] using xorProject_own_constraints n
  · have zero : n = 0 := by omega
    subst n
    rfl

private abbrev encCheck := encPair encNat encCNF
private abbrev encRow := BatchBinary.encRow

private theorem xorRow_poly : ComputableInPolyTime (fun q : Nat × Nat × Bool => xorRow q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encBool)) encRow := by
  let n := fst encNat (encPair encNat encBool)
  let pair := snd encNat (encPair encNat encBool)
  exact cons' (pair.fst'.prod pair.snd') (cons' ((binary_add' n pair.fst').prod pair.snd') (const []))

private theorem containsClause_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.1.contains p.2)
    (encPair (encList encRow) encRow) encBool :=
  contains (fst (encList encRow) encRow) (snd (encList encRow) encRow)

set_option maxHeartbeats 650000 in
theorem hasXorHeader_poly : ComputableInPolyTime (fun p : Nat × CNF Nat => hasXorHeader p.1 p.2) encCheck encBool := by
  let p := id' (encIn := encCheck)
  let test := encPair encCheck encUnary
  let ctx := fst encCheck encUnary
  let i := unary_to_binary.comp (snd encCheck encUnary)
  have size := (length_list encRow).comp p.snd'
  have inBounds := binary_le' p.fst' (unary_to_binary.comp size)
  have formula : ComputableInPolyTime (fun q : (Nat × CNF Nat) × Nat => q.1.2)
      test (encList encRow) := ctx.snd'
  have containsRow (b : Bool) : ComputableInPolyTime (fun q : (Nat × CNF Nat) × Nat =>
      q.1.2.contains (xorRow q.1.1 q.2 b)) test encBool := by
    have key : ComputableInPolyTime (fun q : (Nat × CNF Nat) × Nat => (q.1.1,q.2,b))
        test (encPair encNat (encPair encNat encBool)) := ctx.fst'.prod (i.prod (const b))
    have row := xorRow_poly.comp key
    exact (containsClause_poly.comp (formula.prod row)).of_enc_eq (fun _ => rfl)
  have inspect : ComputableInPolyTime (fun q : (Nat × CNF Nat) × Nat =>
      if q.2 < q.1.1 then q.1.2.contains (xorRow q.1.1 q.2 false) &&
        q.1.2.contains (xorRow q.1.1 q.2 true) else true) test encBool := by
    exact ((binary_lt' i ctx.fst').ite (bool_and' (containsRow false) (containsRow true)) (const true)).of_enc_eq
      (fun _ => by simp)
  have all := allWithInput (encA := encUnary)
    (test := fun (q : Nat × CNF Nat) (index : Nat) => if index < q.1 then
      q.2.contains (xorRow q.1 index false) && q.2.contains (xorRow q.1 index true) else true)
    (unary_range' size) inspect
  exact bool_and' inBounds all

theorem findXorHeader_poly : ComputableInPolyTime findXorHeader encCNF (encOption encUnary) := by
  let f := fst encCNF encUnary
  let n := snd encCNF encUnary
  have count := unary_add' (length_list encRow) (const 1)
  have reverse : ComputableInPolyTime List.reverse (encList encUnary) (encList encUnary) := by fun_prop
  have choices := reverse.comp (unary_range' count)
  have binary := unary_to_binary.comp n
  exact findWithInput (test := fun (formula : CNF Nat) (k : Nat) => decide (0 < k) && hasXorHeader k formula)
    choices (bool_and' (binary_lt' (const 0) binary) (hasXorHeader_poly.comp (binary.prod f)))

theorem reduceXorHeader_poly : ComputableInPolyTime reduceXorHeader encCNF encCNF := by
  let f := fst encCNF encUnary
  let n := unary_to_binary.comp (snd encCNF encUnary)
  exact optionElimWithInput (body := fun (formula : CNF Nat) (k : Nat) => xorProject k formula)
    findXorHeader_poly id' (xorProject_poly.comp (n.prod f))

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.reduceXorHeader_fixture
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.reduceXorHeader_sat
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.reduceXorHeader_poly

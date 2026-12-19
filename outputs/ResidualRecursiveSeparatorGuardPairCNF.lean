import ResidualRecursiveSeparatorGuardPairClique
import ResidualPhaseChoicePathNative

namespace CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth
open Guarded (Query)

def rawQuery (f : CNF Nat) : Query := (BinaryAffine.binaryCore f,ChoicePath.remaining f,([],[],[],[]))

theorem rawQuery_exact (f : CNF Nat) (a : Nat → Bool) :
    Guarded.Holds (rawQuery f) a ↔ f.eval a = true := by
  constructor
  · rintro ⟨base,guards,_⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    by_cases short : r.length ≤ 2
    · exact (CNF.eval_eq_true_iff ..).mp base r (List.mem_filter.mpr ⟨hr,decide_eq_true short⟩)
    · exact (CNF.eval_eq_true_iff ..).mp guards r
        (List.mem_filter.mpr ⟨hr,decide_eq_true (Nat.lt_of_not_ge short)⟩)
  · intro live
    exact ⟨(CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp live r (List.mem_filter.mp hr).1),
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp live r (List.mem_filter.mp hr).1),
      ⟨[],List.mem_cons_self,by simp [BoundaryStates.Fits]⟩⟩

theorem rawQuery_of_parts {b g : CNF Nat} (thin : Context.Binary b) (wide : ∀ r ∈ g,2 < r.length) :
    rawQuery (b ++ g) = (b,g,([],[],[],[])) := by
  have shortB : b.filter (fun r => Decidable.decide (r.length ≤ 2)) = b :=
    List.filter_eq_self.mpr (fun r hr => decide_eq_true (thin r hr))
  have shortG : g.filter (fun r => Decidable.decide (r.length ≤ 2)) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by simp [Nat.not_le.mpr (wide r hr)])
  have wideG : g.filter (fun r => Decidable.decide (2 < r.length)) = g :=
    List.filter_eq_self.mpr (fun r hr => decide_eq_true (wide r hr))
  have wideB : b.filter (fun r => Decidable.decide (2 < r.length)) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by simp [Nat.not_lt.mpr (thin r hr)])
  simp only [rawQuery,BinaryAffine.binaryCore,ChoicePath.remaining,List.filter_append,
    shortB,shortG,wideB,wideG,List.append_nil,List.nil_append]

def decideCNF (k : Nat) (f : CNF Nat) : Option Bool := decide k (rawQuery f)

theorem decideCNF_exact {f : CNF Nat} {k : Nat} {b : Bool} (out : decideCNF k f = some b) :
    b = true ↔ f.Satisfiable :=
  (decide_exact out).trans (exists_congr (rawQuery_exact f))

theorem rawQuery_poly : ComputableInPolyTime rawQuery encCNF Guarded.encQuery :=
  BinaryAffine.binaryCore_poly.prod (ChoicePath.remaining_poly.prod (const ([],[],[],[])))

theorem decideCNF_poly (k : Nat) : ComputableInPolyTime (decideCNF k) encCNF (encOption encBool) :=
  (decide_poly k).comp rawQuery_poly

theorem raw_clique {m : Nat} (many : 2 ≤ m) :
    decideCNF 0 ((Clique.query m).1 ++ (Clique.query m).2.1) = some false := by
  have wide : ∀ r ∈ (Clique.query m).2.1, 2 < r.length := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    simp [DepthExamples.triple]
  have packed := rawQuery_of_parts (b := (Clique.query m).1)
    (GuardQuotient.Examples.signed_binary m false false) wide
  unfold decideCNF
  rw [packed]
  exact Clique.resolves_clique many

theorem raw_positive_triple : decideCNF 0 [DepthExamples.triple 0] = some true := by
  let q := GuardQuotient.Examples.plainTriple
  have thin : Context.Binary q.1 := by simp [q,GuardQuotient.Examples.plainTriple,Context.Binary]
  have packed : rawQuery [DepthExamples.triple 0] = q :=
    rawQuery_of_parts (b := []) (g := [DepthExamples.triple 0]) thin (by simp [DepthExamples.triple])
  have old : GuardQuotient.decideMerged 0 q = some true := GuardQuotient.Examples.plain_decides
  have live := (GuardQuotient.decideMerged_exact old).mp rfl
  have clear : refutes (q,GuardQuotient.table q) = false :=
    Bool.eq_false_iff.mpr (fun ref => refutes_sound thin ref live)
  unfold decideCNF
  rw [packed,decide_of_clear thin clear]
  exact old

end CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs

import ResidualNonGrowingPivotWideModeProjection
import ResidualNonGrowingPivotThreeTableGlue

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.Wide

open Cslib.Logic.PL Cslib.Complexity
open ParityElimination (ParityLiteral ParityCNF parityEval)
open ParityElimination.WidthTwo.SupportForest.Cycles

set_option maxHeartbeats 1550000

def merge (first second : ParityCNF) : ParityCNF :=
  first.flatMap fun r => second.map (r ++ ·)

theorem merge_exact (first second : ParityCNF) (a : Nat → Bool) :
    parityEval (merge first second) a = true ↔
      parityEval first a = true ∨ parityEval second a = true := by
  classical
  simp only [merge,parityEval,List.all_eq_true,List.forall_mem_flatMap,List.forall_mem_map,
    List.any_append,Bool.or_eq_true]
  constructor
  · intro all
    by_cases good : ∀ c ∈ first, (c.any fun l => ParityElimination.evalSupport l.1 a == l.2) = true
    · exact .inl good
    · push Not at good
      obtain ⟨c,hc,miss⟩ := good
      exact .inr fun r hr => (all c hc r hr).resolve_left miss
  · rintro (yes | yes) r hr q hq
    · exact .inl (yes r hr)
    · exact .inr (yes q hq)

theorem merge_length (first second : ParityCNF) :
    (merge first second).length = first.length * second.length := by
  induction first with
  | nil => simp [merge]
  | cons r rs ih =>
    simp [merge,List.length_flatMap,List.map_const',List.sum_replicate,Nat.succ_mul,Nat.add_comm]

theorem merge_width {first second : ParityCNF}
    (left : ∀ r ∈ first,r.length ≤ 1) (right : ∀ r ∈ second,r.length ≤ 1)
    {r : List ParityLiteral} (used : r ∈ merge first second) : r.length ≤ 2 := by
  obtain ⟨l,hl,inside⟩ := List.mem_flatMap.mp used
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inside
  rw [List.length_append]
  exact Nat.add_le_add (left l hl) (right q hq)

def summary (g : Bank) (ports : List Nat) : ParityCNF :=
  merge (output (fiber true g) ports) (output (fiber false g) ports)

theorem summary_exact (g : Bank) (ports : List Nat) (a : Nat → Bool) :
    parityEval (summary g ports) a = true ↔ ∃ w : Nat → Bool, Phase g w ∧
      ∀ v ∈ ports,w v = a v := by
  rw [summary,merge_exact,output_exact (fiber_pair_rows true g),output_exact (fiber_pair_rows false g)]
  constructor
  · rintro (⟨w,h,agree⟩ | ⟨w,h,agree⟩)
    · obtain ⟨sat,mode⟩ := (fiber_exact ..).mp h
      exact ⟨w,⟨sat,true,mode⟩,agree⟩
    · obtain ⟨sat,mode⟩ := (fiber_exact ..).mp h
      exact ⟨w,⟨sat,false,mode⟩,agree⟩
  · rintro ⟨w,⟨sat,b,modes⟩,agree⟩
    cases b
    · exact .inr ⟨w,(fiber_exact ..).mpr ⟨sat,modes⟩,agree⟩
    · exact .inl ⟨w,(fiber_exact ..).mpr ⟨sat,modes⟩,agree⟩

theorem summary_size (g : Bank) (ports : List Nat) :
    (summary g ports).length ≤ max 1 ports.length * max 1 ports.length := by
  rw [summary,merge_length]
  exact Nat.mul_le_mul (output_length ports) (output_length ports)

theorem summary_width (g : Bank) (ports : List Nat) :
    ∀ r ∈ summary g ports,r.length ≤ 2 :=
  fun _ h => merge_width (fun _ hr => output_width hr) (fun _ hr => output_width hr) h

def localSummary (p : Ported) : ParityCNF :=
  if p.2.length ≤ 3 then ThreeTable.localSummary p else summary p.1 p.2

theorem localSummary_exact (p : Ported) (a : Nat → Bool) :
    parityEval (localSummary p) a = true ↔ ∃ w : Nat → Bool,Phase p.1 w ∧
      ∀ v ∈ p.2,w v = a v := by
  by_cases short : p.2.length ≤ 3
  · simpa [localSummary,short] using ThreeTable.localSummary_exact p short a
  · simpa [localSummary,short] using summary_exact p.1 p.2 a

def joined (pieces : List Ported) : ParityCNF := pieces.flatMap localSummary

theorem joined_exact (b : Bank) :
    (∃ a : Nat → Bool, parityEval (joined (interfaces b)) a = true) ↔ (encode b).Satisfiable := by
  have split (a : Nat → Bool) : parityEval (joined (interfaces b)) a = true ↔
      ∀ g ∈ regions b, parityEval (localSummary (g,exported (regions b) g)) a = true := by
    simp only [parityEval,joined,interfaces,List.all_eq_true,List.forall_mem_flatMap,List.forall_mem_map]
  constructor
  · rintro ⟨a,yes⟩
    have one (g : Bank) (hg : g ∈ regions b) :
        ∃ w : Nat → Bool,Phase g w ∧ ∀ v ∈ exported (regions b) g,w v = a v :=
      (localSummary_exact _ a).mp ((split a).mp yes g hg)
    obtain ⟨c,hc⟩ := assemble one
    refine ⟨c,(encode_exact ..).mpr ?_⟩
    intro e he
    obtain ⟨g,hg,placed⟩ := region_covers he
    exact (encode_exact ..).mp (hc g hg) e placed
  · rintro ⟨a,yes⟩
    refine ⟨a,(split a).mpr ?_⟩
    intro g hg
    exact (localSummary_exact _ a).mpr ⟨a,region_phase hg yes,fun _ _ => rfl⟩

def solve (b : Bank) : Option Bool :=
  (Contraction.run 1 (joined (interfaces b))).orElse fun _ => Interfaces.solve b

attribute [local irreducible] Contraction.run Interfaces.solve in
theorem solve_exact {b : Bank} {v : Bool} (h : solve b = some v) :
    v = true ↔ (encode b).Satisfiable := by
  cases found : Contraction.run 1 (joined (interfaces b)) with
  | none => exact Interfaces.solve_exact (by simpa [solve,found] using h)
  | some ans =>
    have eq : ans = v := by simpa [solve,found] using h
    subst ans
    exact (Contraction.run_exact found).trans (joined_exact b)

def finish (f : CNF Nat) (b : Bank) : Option Bool :=
  (solve b).elim none fun v =>
    if v then if covered (encode b) f then some true else none else some false

def attemptCNF (f : CNF Nat) : Option Bool := finish f (extract f)

attribute [local irreducible] solve extract encode in
theorem attemptCNF_exact {f : CNF Nat} {v : Bool} (h : attemptCNF f = some v) :
    v = true ↔ f.Satisfiable := by
  unfold attemptCNF finish at h
  cases found : solve (extract f) with
  | none => rw [found,Option.elim_none] at h; cases h
  | some ans =>
    rw [found,Option.elim_some] at h
    cases ans with
    | false =>
      have verdictEq : v = false := (Option.some.inj (show some false = some v from h)).symm
      rw [verdictEq]
      constructor
      · intro absent
        exact Bool.noConfusion absent
      · rintro ⟨a,mod⟩
        exact (solve_exact found).mpr ⟨a,extract_sound f mod⟩
    | true =>
      by_cases cover : covered (encode (extract f)) f = true
      · have returned : some true = some v := by simpa only [cover,ite_true] using h
        rw [← Option.some.inj returned]
        constructor
        · intro _
          obtain ⟨a,mod⟩ := (solve_exact found).mp rfl
          exact ⟨a,covered_exact cover mod⟩
        · intro _
          rfl
      · have impossible : (none : Option Bool) = some v := by
          simpa only [cover,Bool.false_eq_true,ite_true,ite_false] using h
        cases impossible

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.Wide

import ResidualFourChoicePairHardness

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.PairHardness

open Cslib.Logic.PL Cslib.Complexity
open ConflictTransversal (actual)

def leftIndex (f : CNF Nat) : Fin (compile (raw f)).length :=
  ⟨0,by simp [raw,selectors]⟩

def rightIndex (f : CNF Nat) : Fin (compile (raw f)).length :=
  ⟨1,by simp [raw,selectors]⟩

theorem left_reads (f : CNF Nat) :
    actual (raw f) (position (leftIndex f) (false,false)) = some (1,true) := rfl

theorem right_reads (f : CNF Nat) :
    actual (raw f) (position (rightIndex f) (false,false)) = some (2,true) := rfl

theorem table_extension (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3)
    (a : Nat → Bool) (u v : Bool) (accepted : (u && v) = true → f.eval a = true) :
    ∃ w, original (read (compile (raw f))) w ∧
      (u = true → w (leftIndex f) = (false,false)) ∧
      (v = true → w (rightIndex f) = (false,false)) := by
  let fix (i : Fin (compile (raw f)).length) : Option Choice :=
    if i.val = 0 ∧ u = true then some (false,false)
    else if i.val = 1 ∧ v = true then some (false,false) else none
  let b := extension f a u v
  have ready := guarded_extension f a u v accepted
  have agrees (i : Fin (compile (raw f)).length) (x : Choice) (hit : fix i = some x) :
      ∃ l, actual (raw f) (position i x) = some l ∧ b l.1 = l.2 := by
    by_cases left : i.val = 0 ∧ u = true
    · have iEq : i = leftIndex f := Fin.ext left.1
      have xEq : (false,false) = x := by simpa [fix,left] using hit
      subst x
      exact ⟨(1,true),by simpa only [iEq] using left_reads f,by simpa [b,extension] using left.2⟩
    · by_cases right : i.val = 1 ∧ v = true
      · have iEq : i = rightIndex f := Fin.ext right.1
        have xEq : (false,false) = x := by simpa [fix,left,right] using hit
        subst x
        exact ⟨(2,true),by simpa only [iEq] using right_reads f,by simpa [b,extension] using right.2⟩
      · simp [fix,left,right] at hit
  obtain ⟨w,model,pins⟩ := assignment_with_pins (raw_width f width) ready fix agrees
  refine ⟨w,model,fun hu => pins _ _ ?_,fun hv => pins _ _ ?_⟩
  · simp [fix,leftIndex,hu]
  · simp [fix,rightIndex,hv]

theorem both_iff (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) :
    (∃ w, original (read (compile (raw f))) w ∧
      w (leftIndex f) = (false,false) ∧ w (rightIndex f) = (false,false)) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨w,model,left,right⟩
    obtain ⟨a,holds,chosen⟩ := model_assignment model
    have hl : actual (raw f) (position (leftIndex f) (w (leftIndex f))) = some (1,true) := by
      rw [left,left_reads]
    have hr : actual (raw f) (position (rightIndex f) (w (rightIndex f))) = some (2,true) := by
      rw [right,right_reads]
    exact ⟨_,guarded_activate holds (chosen _ _ hl) (chosen _ _ hr)⟩
  · rintro ⟨a,model⟩
    obtain ⟨w,holds,one,two⟩ := table_extension f width a true true (fun _ => model)
    exact ⟨w,holds,one rfl,two rfl⟩

def query (f : CNF Nat) : Table := compile (raw (checked f))

def PairDecision : Set Table := {t | ∃ w, original (read t) w ∧
    (∀ i : Fin t.length, i.val = 0 → w i = (false,false)) ∧
    (∀ i : Fin t.length, i.val = 1 → w i = (false,false))}

theorem query_exact (f : CNF Nat) : f ∈ ThreeSAT ↔ query f ∈ PairDecision := by
  rw [checked_exact,← both_iff _ (checked_width f)]
  constructor
  · rintro ⟨w,model,left,right⟩
    refine ⟨w,model,fun i same => ?_,fun i same => ?_⟩
    · have eq : i = leftIndex (checked f) := Fin.ext same
      simpa only [eq] using left
    · have eq : i = rightIndex (checked f) := Fin.ext same
      simpa only [eq] using right
  · rintro ⟨w,model,left,right⟩
    exact ⟨w,model,left (leftIndex _) rfl,right (rightIndex _) rfl⟩

theorem query_individual (f : CNF Nat) :
    (∃ w, original (read (query f)) w ∧ w (leftIndex (checked f)) = (false,false)) ∧
    (∃ w, original (read (query f)) w ∧ w (rightIndex (checked f)) = (false,false)) := by
  let g := checked f
  obtain ⟨a,model,left,_⟩ := table_extension g (checked_width f) (fun _ => false) true false (by simp)
  obtain ⟨b,also,_,right⟩ := table_extension g (checked_width f) (fun _ => false) false true (by simp)
  exact ⟨⟨a,model,left rfl⟩,⟨b,also,right rfl⟩⟩

theorem query_pair_allowed (f : CNF Nat) :
    read (query f) (leftIndex (checked f)) (rightIndex (checked f)) (false,false) (false,false) = true := by
  unfold query
  rw [compile_cell,left_reads,right_reads]
  rfl

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.PairHardness

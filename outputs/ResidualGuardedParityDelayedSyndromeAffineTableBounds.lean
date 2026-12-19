import ResidualGuardedParityDelayedSyndromeAffineTable

/-! Bounds on the number of affine operations and the systems retained by the bounded table. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic

open AffineRows (Equations Eqn)
open Cslib.Logic.PL Cslib.Complexity

def pairWork (G : Equations) (budget : Nat) : Body → Nat
  | [] => 0
  | f::fs => pairWork G budget fs +
    match build G budget fs with
    | none => 0
    | some prior => if f.2.length*prior.length ≤ budget then f.2.length*prior.length else 0

theorem pairWork_bound (G : Equations) (budget : Nat) (fs : Body) : pairWork G budget fs ≤ fs.length*budget := by
  induction fs with
  | nil => simp [pairWork]
  | cons f fs ih =>
    simp only [pairWork,List.length_cons,Nat.succ_mul]
    apply Nat.add_le_add ih
    split
    · exact Nat.zero_le _
    · split <;> omega

def inputRows (fs : Body) : Nat := (fs.map (fun f => (f.2.map List.length).sum)).sum

private theorem option_rows {F : Equations} {C : Cover} (used : F ∈ C) : F.length ≤ (C.map List.length).sum := by
  induction C with
  | nil => exact (List.not_mem_nil used).elim
  | cons H C ih =>
    rcases List.mem_cons.mp used with rfl | seen
    · exact Nat.le_add_right _ _
    · exact (ih seen).trans (Nat.le_add_left _ _)

theorem build_rows (G : Equations) (budget : Nat) (fs : Body) {C : Cover}
    (found : build G budget fs = some C) :
    ∀ F ∈ C, F.length ≤ inputRows fs + (2*fs.length+1)*G.length := by
  induction fs generalizing C with
  | nil =>
    by_cases dead : budget=0
    · simp [build,dead] at found
    · have shape : [Quotient.fiber (zeros G)] = C := Option.some.inj (by simpa only [build,ite_eq_right dead] using found)
      rw [← shape]
      intro F inList
      obtain rfl := List.mem_singleton.mp inList
      simp [inputRows,Quotient.fiber,zeros]
  | cons f fs ih =>
    cases get : build G budget fs with
    | none => simp [build,get] at found
    | some tail =>
      by_cases afford : f.2.length*tail.length ≤ budget
      · have shape : merge G.length (localCover G f) tail = C := Option.some.inj
          (by simpa only [build,get,Option.bind_some,ite_eq_left afford] using found)
        rw [← shape]
        intro F inList
        obtain ⟨A,inLocal,here⟩ := List.mem_flatMap.mp inList
        obtain ⟨B,inTail,rfl⟩ := List.mem_map.mp here
        obtain ⟨source,seen,rfl⟩ := List.mem_map.mp inLocal
        have localBound := (project_length G f.1 source).trans (Nat.add_le_add_right (option_rows seen) _)
        have tailBound := ih get B inTail
        apply (sum_length G.length _ B).trans
        have distribute : (2*(fs.length+1)+1)*G.length = (2*fs.length+1)*G.length + (G.length+G.length) := by
          have h : 2*(fs.length+1)+1 = 2*fs.length+1+2 := by omega
          rw [h,Nat.add_mul]
          omega
        simp only [inputRows,List.map_cons,List.sum_cons,List.length_cons,distribute]
        unfold inputRows at tailBound
        omega
      · simp [build,get,afford] at found

private theorem choice_origin (G : Equations) (budget : Nat) (fs : Body) {C : Cover}
    (found : build G budget fs = some C) {F : Equations} (used : F ∈ C) :
    F = Quotient.fiber (zeros G) ∨ ∃ A B, F = sum G.length A B := by
  cases fs with
  | nil =>
    by_cases dead : budget=0
    · simp [build,dead] at found
    · have shape : [Quotient.fiber (zeros G)] = C := Option.some.inj (by simpa only [build,ite_eq_right dead] using found)
      rw [← shape] at used
      exact .inl (List.mem_singleton.mp used)
  | cons f fs =>
    cases get : build G budget fs with
    | none => simp [build,get] at found
    | some tail =>
      by_cases afford : f.2.length*tail.length ≤ budget
      · have shape : merge G.length (localCover G f) tail = C := Option.some.inj
          (by simpa only [build,get,Option.bind_some,ite_eq_left afford] using found)
        rw [← shape] at used
        obtain ⟨A,_,here⟩ := List.mem_flatMap.mp used
        obtain ⟨B,_,eq⟩ := List.mem_map.mp here
        exact .inr ⟨A,B,eq.symm⟩
      · simp [build,get,afford] at found

theorem build_scoped (G : Equations) (budget : Nat) (fs : Body) {C : Cover} (found : build G budget fs = some C) :
    ∀ F ∈ C, Affine.scope (List.range G.length) F := by
  intro F used
  rcases choice_origin G budget fs found used with rfl | ⟨A,B,rfl⟩
  · intro e he v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    obtain rfl := List.mem_singleton.mp hv
    simpa only [zeros,List.length_map] using hj
  · exact sum_scoped G.length A B

private theorem project_distinct (G : Equations) (ns : List Nat) (F : Equations) {e : Eqn}
    (found : e ∈ project G ns F) : e.vars.Nodup := by
  obtain ⟨row,seen,rfl⟩ := List.mem_map.mp found
  have fromImage : row ∈ SignatureImage.image G 0 (ns,[F]) F := seen
  have before : row.vars.Nodup := (XORSAT.nodup_labels _).sublist (AffineRows.project_board _ _ row seen)
  apply before.map_on
  intro x hx y hy same
  have known (k : Nat) (hk : k ∈ row.vars) : k ∈ SignatureImage.names G 0 :=
    SignatureImage.factor_scoped G 0 (ns,[F]) _ (List.mem_map_of_mem List.mem_cons_self) row fromImage k hk
  obtain ⟨i,_,rfl⟩ := SignatureImage.names_exact.mp (known x hx)
  obtain ⟨j,_,rfl⟩ := SignatureImage.names_exact.mp (known y hy)
  simpa only [index_coordinate] using congrArg (SignatureImage.coordinate 0) same

theorem build_row_width (G : Equations) (budget : Nat) (fs : Body) {C : Cover} (found : build G budget fs = some C)
    {F : Equations} (used : F ∈ C) {e : Eqn} (row : e ∈ F) : e.vars.length ≤ G.length := by
  have names := build_scoped G budget fs found _ used e row
  have distinct : e.vars.Nodup := by
    rcases choice_origin G budget fs found used with rfl | ⟨A,B,rfl⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp row
      exact List.nodup_singleton _
    · exact project_distinct (interface G.length) (lanes G.length) (mapVars left A ++ mapVars right B) row
  simpa only [List.length_range] using distinct.length_le_of_subset names

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic.pairWork_bound
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic.build_rows
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic.build_scoped
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic.build_row_width

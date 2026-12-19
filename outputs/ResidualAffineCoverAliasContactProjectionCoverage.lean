import ResidualAffineCoverAliasContactProjection

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Projection

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase
open CanonicalResidual.ConsequenceClosure (signedNames signedNames_mem)

set_option maxRecDepth 8500
set_option maxHeartbeats 950000

private theorem signed_count (names : List Nat) : (signedNames names).length = 2 * names.length := by
  induction names with
  | nil => rfl
  | cons v rest ih =>
    simp only [signedNames,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

theorem binary_output_bound (f : CNF Nat) :
    (project f).length ≤ (2 * f.distinctVars.length)^2 := by
  let alphabet := signedNames f.distinctVars
  let pool := alphabet.flatMap fun u => alphabet.map fun v => denial (u,v)
  have eligible : project f ⊆ pool := by
    intro r hr
    obtain ⟨p,rfl⟩ := project_rows hr
    obtain ⟨_,source,_,_⟩ := (project_exact f p).mp hr
    refine List.mem_flatMap.mpr ⟨p.1,?_,List.mem_map_of_mem (f := fun v => denial (p.1,v)) ?_⟩
    · exact signedNames_mem.mpr source.1
    · exact signedNames_mem.mpr source.2.1
  have unique : (project f).Nodup := List.nodup_dedup _
  have total : pool.length ≤ alphabet.length * alphabet.length := by
    exact List.length_flatMap_le (fun _ _ => by simp)
  have card := (unique.length_le_of_subset eligible).trans total
  simpa only [alphabet,signed_count,pow_two] using card

private theorem empty_quotient {f : CNF Nat} (seen : [] ∈ f) : [] ∈ quotient f := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_filterMap.mpr ⟨[],seen,rfl⟩,rfl⟩

theorem trial_of_empty {q : Query} (seen : [] ∈ q.1.restrictList q.2) : trial q = true := by
  have retains (n : Nat) : [] ∈ quotient^[n] (q.1.restrictList q.2) := by
    induction n with
    | zero => exact seen
    | succ n ih => rw [Function.iterate_succ_apply']; exact empty_quotient ih
  have kept : [] ∈ LinearFuel.close (q.1.restrictList q.2) := by
    rw [LinearFuel.close,(rounds (q.1.restrictList q.2) _).2]
    exact retains _
  have no : TwoSAT.solve (SourceTorso.binaryRows (LinearFuel.close (q.1.restrictList q.2))) ≠ true := by
    intro yes
    obtain ⟨_,a,model⟩ := (TwoSAT.solve_eq_true_iff _).mp yes
    have falseRow := (CNF.eval_eq_true_iff ..).mp model [] (SourceTorso.mem_binary.mpr ⟨kept,by decide⟩)
    simp at falseRow
  change (!TwoSAT.solve (SourceTorso.binaryRows (LinearFuel.close (q.1.restrictList q.2)))) = true
  rw [Bool.eq_false_iff.mpr no]
  rfl

theorem empty_of_denied_row {pins : Clause Nat} {f : CNF Nat} {r : Clause Nat}
    (row : r ∈ f) (distinct : (pins.map Prod.fst).Nodup)
    (denied : ∀ l ∈ r,(Std.Sat.Literal.negate l) ∈ pins) : [] ∈ f.restrictList pins := by
  induction pins generalizing f r with
  | nil =>
    have empty : r = [] := List.eq_nil_iff_forall_not_mem.mpr fun l hl => List.not_mem_nil (denied l hl)
    simpa [empty] using row
  | cons p rest ih =>
    have misses : p ∉ r := by
      intro hit
      have equal : p.negate = p :=
        List.inj_on_of_nodup_map distinct (denied p hit) List.mem_cons_self rfl
      rcases p with ⟨v,b⟩
      cases b <;> simp [Std.Sat.Literal.negate] at equal
    let tail := r.filter (· ≠ p.negate)
    have remains : tail ∈ f.restrict p.1 p.2 := CNF.mem_restrict.mpr ⟨r,row,misses,rfl⟩
    apply ih remains (List.nodup_cons.mp distinct).2
    intro l hl
    obtain ⟨old,survives⟩ := List.mem_filter.mp hl
    rcases List.mem_cons.mp (denied l old) with head | later
    · have equal : l = p.negate := by
        simpa [Std.Sat.Literal.negate] using congrArg Std.Sat.Literal.negate head
      simp [equal] at survives
    · exact later

def CompleteScope (f : CNF Nat) (u v w : Nat) : Prop :=
  ∀ a b c : Bool, ∃ r ∈ f,r.Perm [(u,a),(v,b),(w,c)]

private theorem refuted_of_scope {f : CNF Nat} {u v w : Nat}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (scope : CompleteScope f u v w) (a b c : Bool) :
    trial (f,[(u,a),(v,b),(w,c)]) = true := by
  obtain ⟨r,source,contents⟩ := scope (!a) (!b) (!c)
  apply trial_of_empty (empty_of_denied_row source (by simp [uv,uw,vw]) ?_)
  intro l seen
  have listed := contents.mem_iff.mp seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate]

theorem complete_scope_reject {f : CNF Nat} {u v w : Nat}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (scope : CompleteScope f u v w) : reject f = true := by
  have distinct : distinctTags (u,v,w) = true := by simp [distinctTags,uv,uw,vw]
  obtain ⟨r,onSource,lits⟩ := scope false false false
  have occurs {x : Nat} (here : (x,false) ∈ ([(u,false),(v,false),(w,false)] : Clause Nat)) :
      x ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,onSource,false,lits.mem_iff.mpr here⟩)
  have names : Uses f (u,v,w) :=
    ⟨occurs (by simp),occurs (by simp),occurs (by simp)⟩
  have learn (a b : Bool) : denial ((u,a),(v,b)) ∈ project f := by
    refine (project_exact f ((u,a),(v,b))).mpr ⟨w,names,distinct,?_⟩
    exact ⟨refuted_of_scope uv uw vw scope a b false,refuted_of_scope uv uw vw scope a b true⟩
  apply (reject_exact f).mpr
  rintro ⟨a,ha⟩
  have row : denial ((u,a u),(v,a v)) ∈ binary f :=
    List.mem_append_right _ (learn (a u) (a v))
  have imposs := (CNF.eval_eq_true_iff ..).mp ha _ row
  cases hu : a u <;> cases hv : a v <;>
    simp [denial,Std.Sat.Literal.negate,Literal.eval,Clause.eval_cons,hu,hv] at imposs

theorem close_keeps_rows (f : CNF Nat) : f ⊆ Closure.close f := by
  rw [Closure.close_iterate]
  generalize Closure.quota f = n
  induction n with
  | zero => exact fun _ hr => hr
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro r hr
    exact List.mem_append_left _ (ih hr)

theorem complete_scope_rejectAfterClose {f : CNF Nat} {u v w : Nat}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (scope : CompleteScope f u v w) : rejectAfterClose f = true := by
  apply complete_scope_reject uv uw vw
  intro a b c
  obtain ⟨r,seen,lits⟩ := scope a b c
  exact ⟨r,close_keeps_rows f seen,lits⟩

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Projection

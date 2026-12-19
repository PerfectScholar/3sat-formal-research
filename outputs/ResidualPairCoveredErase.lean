import ResidualPairUniversalErase
import ResidualCoveredPivotNative

/-! Stream the two-pivot disjunction and test subsumption by clauses outside the pivots. -/
namespace CanonicalResidual.PairCoveredErase

open Cslib.Logic.PL Finset
open PairProjection (Input phase outsideRows)
open CoveredPivot (coveredPair pair_exact)

set_option maxHeartbeats 770000

abbrev Query := CNF Nat × (List (CNF Nat) × Clause Nat)

def scan : Nat → Query → Bool
  | 0, (f,_,acc) => coveredPair f acc
  | n+1, (f,fs,acc) => (fs.headD [[]]).all fun r => scan n (f,fs.tail,acc ++ r)

def safe (p : Input) : Bool := scan 4 (outsideRows p,JointPivot.pool p,[])

theorem scan_eq (n : Nat) (f : CNF Nat) (fs : List (CNF Nat)) (acc : Clause Nat) :
    scan n (f,fs,acc) = (JointPhaseCover.disjunction n fs).all (fun r => coveredPair f (acc ++ r)) := by
  induction n generalizing fs acc with
  | zero => simp [scan,JointPhaseCover.disjunction]
  | succ n ih =>
    rw [scan,JointPhaseCover.disjunction]
    simp only [CrossingProjection.resolve,List.all_flatMap,List.all_map,Function.comp_def,ih,List.append_assoc]

theorem tuple_bound (p : Input) : JointPhaseCover.tupleCount 4 (JointPivot.pool p) ≤ (max 1 p.1.length)^4 := by
  apply JointPhaseCover.tupleCount_bound _ _ _ (le_max_left _ _)
  intro bank used
  have bounded (x y : Bool) : (phase p x y).length ≤ p.1.length :=
    (CNF.length_restrict_le _ _ _).trans ((CNF.length_restrict_le _ _ _).trans (List.length_filter_le ..))
  simp only [JointPivot.pool,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> exact (bounded _ _).trans (le_max_right _ _)

theorem safe_iff_four (p : Input) : safe p = true ↔
    ∀ r₀ ∈ phase p false false, ∀ r₁ ∈ phase p false true, ∀ r₂ ∈ phase p true false, ∀ r₃ ∈ phase p true true,
      coveredPair (outsideRows p) (r₀ ++ r₁ ++ r₂ ++ r₃) = true := by
  simp only [safe,JointPivot.pool,scan,List.headD_cons,List.tail_cons,List.nil_append,List.all_eq_true]

theorem covered_by_sound {f : CNF Nat} {r : Clause Nat} {a : Nat → Bool}
    (covered : coveredPair f r = true) (valid : f.eval a = true) : r.eval a = true := by
  rcases pair_exact.mp covered with taut | ⟨c,hc,sub⟩
  · exact SignedPropagationSubstitution.tautology_true r a ((SilentPivot.taut_iff r).mpr taut)
  · obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp valid c hc)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,sub hl,good⟩

theorem outside_exact {p : Input} (ready : safe p = true) (a : Nat → Bool) :
    (outsideRows p).eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  rw [← PairProjection.project_exact p a,PairProjection.project,CNF.eval_append,Bool.and_eq_true]
  refine ⟨fun outside => ⟨outside,?_⟩,And.left⟩
  rw [← JointPivot.pool_eval p a,← JointPhaseCover.disjunction_eval 4 (JointPivot.pool p) (by rfl) a]
  change scan 4 (outsideRows p,JointPivot.pool p,[]) = true at ready
  rw [scan_eq] at ready
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  exact covered_by_sound (by simpa only [List.nil_append] using List.all_eq_true.mp ready r hr) outside

theorem unconditional_safe {p : Input} (prior : PairUniversalErase.safe p = true) : safe p = true := by
  have model := ((PairUniversalErase.safe_iff p).mp prior).2
  unfold safe
  rw [scan_eq,List.all_eq_true]
  intro r hr
  simp only [List.nil_append]
  apply pair_exact.mpr
  apply Or.inl
  apply (SilentPivot.taut_iff r).mp
  apply (SilentPivot.tautology_iff_eval r).mpr
  intro a
  have hit : (PairProjection.localProjection p).eval a = true := by
    obtain ⟨x,y,yes⟩ := model a
    apply (PairProjection.localProjection_eval p a).mpr
    exact ⟨x,y,by simpa only [PairProjection.phase,CNF.eval_restrict,PairUniversalErase.assign] using yes⟩
  have distributed : (JointPhaseCover.disjunction 4 (JointPivot.pool p)).eval a = true :=
    (JointPhaseCover.disjunction_eval 4 (JointPivot.pool p) (by rfl) a).mpr ((JointPivot.pool_eval p a).mpr hit)
  exact (CNF.eval_eq_true_iff ..).mp distributed r hr

private theorem restrict_parent {f : CNF Nat} {v : Nat} {b : Bool} {r : Clause Nat} (hr : r ∈ f.restrict v b) :
    ∃ old ∈ f,(v,b) ∉ old ∧ old.filter (fun l => decide (l ≠ (v,!b))) = r := by
  exact CNF.mem_restrict.mp hr

theorem phase_parent {p : Input} {x y : Bool} {r : Clause Nat} (hr : r ∈ phase p x y) :
    ∃ c ∈ PairProjection.localRows p, r ⊆ c := by
  obtain ⟨mid,hm,_,rfl⟩ := restrict_parent hr
  obtain ⟨old,ho,_,rfl⟩ := restrict_parent hm
  exact ⟨old,ho,fun _ use => (List.mem_filter.mp (List.mem_filter.mp use).1).1⟩

theorem phase_mono {f g : CNF Nat} {p : Nat × Nat} (sub : f ⊆ g) (x y : Bool) : phase (f,p) x y ⊆ phase (g,p) x y := by
  intro r hr
  obtain ⟨mid,hm,hn,e⟩ := restrict_parent hr
  obtain ⟨old,ho,kn,k⟩ := restrict_parent hm
  have hp := PairUniversalErase.local_mem.mp ho
  exact CNF.mem_restrict.mpr ⟨mid,CNF.mem_restrict.mpr
    ⟨old,PairUniversalErase.local_mem.mpr ⟨sub hp.1,hp.2⟩,kn,k⟩,hn,e⟩

private theorem phase_clean {f : CNF Nat} {p : Nat × Nat} {ds : List Nat} {x y : Bool} {r : Clause Nat}
    (hr : r ∈ phase (UniformAutarky.erase ds f,p) x y) : ∀ l ∈ r,l.1 ∉ ds.toFinset := by
  obtain ⟨old,used,sub⟩ := phase_parent hr
  exact fun l hl => (UniformAutarky.mem_erase.mp (PairUniversalErase.local_mem.mp used).1).2 l (sub hl)

theorem safe_after_erasing {f : CNF Nat} {p : Nat × Nat} (ds : List Nat) (prior : safe (f,p) = true) :
    safe (UniformAutarky.erase ds f,p) = true := by
  have sub := (UniformAutarky.erase_sublist ds f).subset
  apply (safe_iff_four _).mpr
  intro a ha b hb c hc d hd
  have old := (safe_iff_four _).mp prior a (phase_mono sub false false ha) b (phase_mono sub false true hb)
    c (phase_mono sub true false hc) d (phase_mono sub true true hd)
  apply pair_exact.mpr
  rcases pair_exact.mp old with taut | ⟨old,ho,inJoined⟩
  · exact .inl taut
  · obtain ⟨oldUsed,avoids⟩ := List.mem_filter.mp ho
    refine .inr ⟨old,List.mem_filter.mpr ⟨UniformAutarky.mem_erase.mpr ⟨oldUsed,?_⟩,avoids⟩,inJoined⟩
    intro l hl
    rcases List.mem_append.mp (inJoined hl) with first | last
    · rcases List.mem_append.mp first with firstTwo | third
      · rcases List.mem_append.mp firstTwo with first | second
        · exact phase_clean ha l first
        · exact phase_clean hb l second
      · exact phase_clean hc l third
    · exact phase_clean hd l last

end CanonicalResidual.PairCoveredErase

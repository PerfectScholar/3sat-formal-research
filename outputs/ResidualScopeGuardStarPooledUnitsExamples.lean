import ResidualScopeGuardStarPooledUnits

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.Examples

open Cslib.Logic.PL Cslib.Complexity
open ParityReach (Edge)

private def ring (even odd : Literal Nat) (v : Nat) : CNF Nat :=
  (List.range 6).map fun i => [if i % 2 = 0 then even else odd,(v+i,false),(v+(i+1)%6,true)]

private def group (even odd : Literal Nat) (v : Nat) : CNF Nat :=
  ring even odd v ++ [[(v,true),(v+2,true),(v+4,true)]]

private def block (even odd : Literal Nat) (v : Nat) (changed : Bool) : CNF Nat :=
  group even odd v ++ group even odd (v+6) ++ group even odd (v+12) ++
    [[(v,changed),(v+6,false),(v+12,false)]]

def source (changed : Bool) : CNF Nat :=
  block (0,true) (1,false) 2 changed ++ block (0,false) (1,true) 20 false

def ends : Edge := (0,1,false)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem both_linear : HornPair.LinearThree (source false) ∧ HornPair.LinearThree (source true) := by
  unfold HornPair.LinearThree
  decide +kernel

theorem old_stalls : StarConsequences.solve (source false) = none ∧ StarConsequences.solve (source true) = none :=
  ⟨LinearBarrier.solve_declines both_linear.1 (by decide +kernel),
    LinearBarrier.solve_declines both_linear.2 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem one_split_misses :
    Probe.scan 1 (HornPair.badPhase (source false) ends false) = false ∧
      Probe.scan 1 (HornPair.badPhase (source false) ends true) = false := by
  decide +kernel

private def phase (b : Bool) : CNF Nat := HornPair.badPhase (source false) ends b

private def start (b : Bool) : Nat := if b then 20 else 2

private def blocker (v : Nat) : Clause Nat := [(v,false),(v+6,false),(v+12,false)]

private def firstModel (b : Bool) (w : Nat) : Bool := w != (if b then 2 else 20)

private def other (v : Nat) (l : Literal Nat) : Literal Nat :=
  (if l.1 = v then v+6 else v,false)

private def rejectGroup (v w : Nat) : Bool := !(decide (v ≤ w) && decide (w < v+6))

private theorem retained_model {f : CNF Nat} {c : Clause Nat} {a : Nat → Bool}
    (others : CNF.eval a (f.filter (fun r => r != c)) = true)
    (wide : 2 < c.length) (no : targets (GuardImplicationTable.build (base f)) c = []) :
    (compress f).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨q,hq,used⟩ := List.mem_flatMap.mp hr
  by_cases eq : q = c
  · subst q
    have small : ¬ c.length ≤ 2 := Nat.not_le_of_gt wide
    simp [compressRow,LocalBinary.isBinary,small,no] at used
  · have active : q ∈ f.filter (fun r => r != c) := List.mem_filter.mpr ⟨hq,bne_iff_ne.mpr eq⟩
    have good := (CNF.eval_eq_true_iff ..).mp others q active
    by_cases small : q.length ≤ 2
    · have same : r = q := by simpa [compressRow,LocalBinary.isBinary,small] using used
      simpa [same] using good
    · have entries : r ∈ (targets (GuardImplicationTable.build (base f)) q).map
          (fun l => [l]) := by simpa [compressRow,LocalBinary.isBinary,small] using used
      obtain ⟨l,chosen,rfl⟩ := List.mem_map.mp entries
      obtain ⟨k,hk,yes⟩ := (Clause.eval_eq_true_iff ..).mp good
      have frame : (base f).eval a = true := by
        apply (CNF.eval_eq_true_iff ..).mpr
        intro d hd
        have diff : d ≠ c := by
          intro same
          subst d
          exact (Nat.not_le_of_gt wide) (base_binary _ _ hd)
        have active : d ∈ f.filter (fun r => r != c) :=
          List.mem_filter.mpr ⟨base_subset _ hd,bne_iff_ne.mpr diff⟩
        exact (CNF.eval_eq_true_iff ..).mp others d active
      simpa [Clause.eval_cons] using (targets_iff.mp chosen).2 k hk a frame (beq_iff_eq.mpr yes)

theorem first_pass_remains_live (b : Bool) :
    TwoSAT.solve (compress (phase b)) = true := by
  let v := start b
  have others : CNF.eval (firstModel b) ((phase b).filter (fun r => r != blocker v)) = true := by
    cases b <;> decide +kernel
  have separates : ∀ l ∈ blocker v,
      let k := other v l
      let a := rejectGroup k.1
      k ∈ blocker v ∧ (base (phase b)).eval a = true ∧ k.eval a = true ∧ l.eval a = false := by
    cases b <;> decide +kernel
  have no : targets (GuardImplicationTable.build (base (phase b))) (blocker v) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l seen
    obtain ⟨inside,dom⟩ := targets_iff.mp seen
    obtain ⟨hk,model,yes,missing⟩ := separates l inside
    exact Bool.false_ne_true (missing.symm.trans (dom _ hk _ model yes))
  exact (TwoSAT.solve_eq_true_iff _).mpr
    ⟨compress_binary _,firstModel b,retained_model others (Nat.lt_succ_self 2) no⟩

private def activeRing (v : Nat) : CNF Nat :=
  (List.range 6).map fun i => [(v+i,false),(v+(i+1)%6,true)]

private def seedRow (v : Nat) : Clause Nat := [(v,true),(v+2,true),(v+4,true)]

private theorem ring_unit {f : CNF Nat} (v : Nat) (ring : activeRing v ⊆ f)
    (listed : seedRow v ∈ f) : [(v,true)] ∈ compress f := by
  apply List.mem_flatMap.mpr
  refine ⟨seedRow v,listed,?_⟩
  show [(v,true)] ∈ (targets (GuardImplicationTable.build (base f)) (seedRow v)).map (fun l => [l])
  apply List.mem_map_of_mem
  apply targets_iff.mpr
  refine ⟨List.mem_cons_self,?_⟩
  intro k hk a model kTrue
  have next (i : Nat) (hi : i < 6) (value : a (v+i) = true) : a (v+(i+1)%6) = true := by
    have row := ring (List.mem_map_of_mem (List.mem_range.mpr hi))
    have short : [(v+i,false),(v+(i+1)%6,true)] ∈ base f :=
      List.mem_filter.mpr ⟨row,rfl⟩
    have step := (CNF.eval_eq_true_iff ..).mp model _ short
    simpa [Clause.eval_cons,Literal.eval,value] using step
  have tail (p : a (v+4) = true) : a v = true := by
    have turn := next 5 (by decide) (next 4 (by decide) p)
    simpa using turn
  have early (p : a (v+2) = true) : a v = true :=
    tail (next 3 (by decide) (next 2 (by decide) p))
  simp only [seedRow,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact kTrue
  · exact beq_iff_eq.mpr (early (beq_iff_eq.mp kTrue))
  · exact beq_iff_eq.mpr (tail (beq_iff_eq.mp kTrue))

private theorem pooled_rejects_row {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (inside : l ∈ r)
    (listed : r ∈ f) (wide : 2 < r.length) (negated : ∀ k ∈ r, [k.negate] ∈ compress f) :
    refute f = true := by
  let g : CNF Nat := f ++ compress f
  have negBase (k) (hk : k ∈ r) : [k.negate] ∈ base g :=
    List.mem_filter.mpr ⟨List.mem_append_right _ (negated k hk),rfl⟩
  have makes_false (a : Nat → Bool) (model : (base g).eval a = true) (k : Literal Nat) (hk : k ∈ r) :
      k.eval a = false := by
    have yes := (CNF.eval_eq_true_iff ..).mp model [k.negate] (negBase k hk)
    simpa [Clause.eval_cons,ProjectionWidth.Unate.eval_flip] using yes
  have hit : l ∈ targets (GuardImplicationTable.build (base g)) r :=
    targets_iff.mpr ⟨inside,fun k hk a model yes => (Bool.false_ne_true
      ((makes_false a model k hk).symm.trans yes)).elim⟩
  have short : ¬r.length ≤ 2 := Nat.not_le_of_gt wide
  have learned : [l] ∈ pooled f := List.mem_flatMap.mpr
    ⟨r,List.mem_append_left _ listed,by
      simpa [compressRow,LocalBinary.isBinary,short] using (List.mem_map_of_mem (f := fun k => [k]) hit)⟩
  have binary : base g ⊆ pooled f := by
    intro q hq
    obtain ⟨present,small⟩ := List.mem_filter.mp hq
    exact List.mem_flatMap.mpr ⟨q,present,by simp [compressRow,small]⟩
  apply (refute_iff f).mpr
  rintro ⟨a,model⟩
  have bModel : (base g).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun q hq =>
    (CNF.eval_eq_true_iff ..).mp model q (binary hq)
  have neg := makes_false a bModel l inside
  have good := (CNF.eval_eq_true_iff ..).mp model [l] learned
  simp [Clause.eval_cons,neg] at good

private theorem phase_rejected (b : Bool) : refute (phase b) = true := by
  let v := start b
  have listed : blocker v ∈ phase b := by cases b <;> decide +kernel
  have e₀ : activeRing v ⊆ phase b ∧ seedRow v ∈ phase b := by cases b <;> decide +kernel
  have e₁ : activeRing (v+6) ⊆ phase b ∧ seedRow (v+6) ∈ phase b := by cases b <;> decide +kernel
  have e₂ : activeRing (v+12) ⊆ phase b ∧ seedRow (v+12) ∈ phase b := by cases b <;> decide +kernel
  apply pooled_rejects_row (l := (v,false)) (r := blocker v) List.mem_cons_self listed (Nat.lt_succ_self 2)
  intro k hk
  simp only [blocker,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact ring_unit v e₀.1 e₀.2
  · exact ring_unit (v+6) e₁.1 e₁.2
  · exact ring_unit (v+12) e₂.1 e₂.2

theorem pooled_finds_equality : detects (source false) ends = true := by
  exact Bool.and_eq_true_iff.mpr ⟨phase_rejected false,phase_rejected true⟩

theorem grouped_refutes_cofactor (b : Bool) : PooledUnits.solve (phase b) = some false := by
  simp [PooledUnits.solve,phase_rejected b]

theorem rejects_bad_phase (b : Bool) :
    ¬ (HornPair.badPhase (source false) ends b).Satisfiable := by
  apply refute_sound
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pooled_finds_equality
  cases b
  · exact left
  · exact right

theorem original_has_model : (source false).Satisfiable :=
  ⟨fun v => !([0,1,2,20,25] : List Nat).contains v,by decide +kernel⟩

theorem flipped_has_disagreeing_model : ∃ a : Nat → Bool,
    (source true).eval a = true ∧ a 0 = false ∧ a 1 = true :=
  ⟨fun v => !([0,20] : List Nat).contains v,by decide +kernel⟩

theorem flipped_retains_bad_phase : refute (HornPair.badPhase (source true) ends false) = false := by
  obtain ⟨a,model,left,right⟩ := flipped_has_disagreeing_model
  have agree : (HornPair.badPhase (source true) ends false).eval a = true := by
    change (((source true).restrict 0 false).restrict 1 true).eval a = true
    rw [CNF.eval_restrict_of_eq right,CNF.eval_restrict_of_eq left]
    exact model
  cases hit : refute (HornPair.badPhase (source true) ends false)
  · rfl
  · exact (refute_sound hit ⟨a,agree⟩).elim

theorem first_quotient_merges :
    HornPair.representative (source false) (edges (source false)) 0 =
      HornPair.representative (source false) (edges (source false)) 1 := by
  have entry : ends ∈ edges (source false) := List.mem_filter.mpr
    ⟨(HornPair.pair_iff ..).mpr ⟨by decide +kernel,by decide +kernel,by decide⟩,pooled_finds_equality⟩
  exact HornPair.same_representative entry (edges_live _ _ entry).1

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.Examples

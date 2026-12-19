import ResidualSignedChoiceHallCoverageAnchorDoubleLinearBarrier

/-! Learn additional forbidden two-pivot contexts from a projected binary contradiction. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BinaryConflict

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PropagationRepair (opposite)

set_option maxHeartbeats 1700000

def strip (p : Clause Nat × Clause Nat) : Clause Nat :=
  p.2.filter (fun l => !p.1.contains (opposite l))

def project (p : Frame) : CNF Nat :=
  (p.1.map (fun r => strip (p.2,r))).filter (fun r => decide (r.length ≤ 2))

def rejects (p : Frame) : Bool := !TwoSAT.solve (project p)

theorem project_width (p : Frame) : ∀ r ∈ project p,r.length ≤ 2 := by
  intro r used
  exact of_decide_eq_true (List.mem_filter.mp used).2

theorem project_of_model {p : Frame} {a : Nat → Bool} (model : p.1.eval a = true)
    (known : ∀ l ∈ p.2,a l.1 = l.2) : (project p).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨s,source,same⟩ := List.mem_map.mp (List.mem_filter.mp used).1
  obtain ⟨l,hit,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model s source)
  have clear : p.2.contains (opposite l) = false := by
    apply Bool.eq_false_iff.mpr
    intro opposed
    have certainly := known _ (List.contains_iff_mem.mp opposed)
    change a l.1 = !l.2 at certainly
    rw [yes] at certainly
    cases bit : l.2 <;> simp [bit] at certainly
  have kept : l ∈ strip (p.2,s) := by
    apply List.mem_filter.mpr
    refine ⟨hit,?_⟩
    change (!p.2.contains (opposite l)) = true
    rw [clear]
    rfl
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,same ▸ kept,yes⟩

theorem rejects_refutes {p : Frame} (failed : rejects (p.1,collect p) = true) : ¬ p.1.Satisfiable := by
  rintro ⟨a,model⟩
  have view := project_of_model (p := (p.1,collect p)) model (collect_sound (p := p) model)
  have solution := (TwoSAT.solve_eq_true_iff _).mpr ⟨project_width _,⟨a,view⟩⟩
  rw [rejects,solution] at failed
  contradiction

private theorem strip_mono {small big : Clause Nat} (more : small ⊆ big) (r : Clause Nat) :
    (strip (big,r)).Sublist (strip (small,r)) := by
  have agree : (strip (small,r)).filter (fun l => !big.contains (opposite l)) = strip (big,r) := by
    simp only [strip,List.filter_filter]
    apply List.filter_congr
    intro l _
    by_cases hit : opposite l ∈ big
    · have yes : big.contains (opposite l) = true := List.contains_iff_mem.mpr hit
      simp only [yes,Bool.not_true,Bool.false_and]
    · have noBig : big.contains (opposite l) = false :=
        Bool.eq_false_iff.mpr (fun seen => hit (List.contains_iff_mem.mp seen))
      have noSmall : small.contains (opposite l) = false :=
        Bool.eq_false_iff.mpr (fun seen => hit (more (List.contains_iff_mem.mp seen)))
      simp only [noBig,noSmall,Bool.not_false,Bool.and_self]
  rw [← agree]
  exact List.filter_sublist

theorem rejects_mono {f g : CNF Nat} {small big : Clause Nat}
    (moreRows : f ⊆ g) (more : small ⊆ big) (failed : rejects (f,small) = true) :
    rejects (g,big) = true := by
  cases answer : TwoSAT.solve (project (g,big)) with
  | false => simp [rejects,answer]
  | true =>
    obtain ⟨_,a,model⟩ := (TwoSAT.solve_eq_true_iff _).mp answer
    have original : (project (f,small)).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r found
      obtain ⟨stored,short⟩ := List.mem_filter.mp found
      obtain ⟨s,inF,rfl⟩ := List.mem_map.mp stored
      have sub := strip_mono more s
      have fits : (strip (big,s)).length ≤ 2 := sub.length_le.trans (of_decide_eq_true short)
      have present : strip (big,s) ∈ project (g,big) :=
        List.mem_filter.mpr ⟨List.mem_map_of_mem (moreRows inF),decide_eq_true fits⟩
      obtain ⟨l,available,yes⟩ := (Clause.eval_eq_true_iff ..).mp
        ((CNF.eval_eq_true_iff ..).mp model _ present)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,sub.subset available,yes⟩
    have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨project_width _,⟨a,original⟩⟩
    rw [rejects,yes] at failed
    contradiction

theorem unit_collected {p : Frame} {l : Literal Nat} (listed : l ∈ p.2) (unit : [l] ∈ p.1) :
    l ∈ collect p := by
  have pos : 0 < p.2.length := List.length_pos_of_mem listed
  obtain ⟨rounds,number⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p.2.length ≠ 0)
  rw [collect,number,Function.iterate_succ_apply']
  apply List.mem_filter.mpr
  refine ⟨listed,?_⟩
  unfold learns
  rw [Bool.or_eq_true]
  exact Or.inr (List.any_eq_true.mpr ⟨[l],unit,by simp [enables]⟩)

def report (p : Frame × SeedPair) : Report :=
  let residual := cofactor (p.1.1,p.2)
  let data := (residual,collect (residual,p.1.2))
  (p.2,data.2,conflict data || rejects data)

theorem report_refutes {p : Frame × SeedPair} (failed : (report p).2.2 = true) :
    ¬ (cofactor (p.1.1,p.2)).Satisfiable := by
  change (conflict (cofactor (p.1.1,p.2),collect (cofactor (p.1.1,p.2),p.1.2)) ||
    rejects (cofactor (p.1.1,p.2),collect (cofactor (p.1.1,p.2),p.1.2))) = true at failed
  rw [Bool.or_eq_true] at failed
  exact failed.elim (conflict_refutes (p := (cofactor (p.1.1,p.2),p.1.2)))
    (rejects_refutes (p := (cofactor (p.1.1,p.2),p.1.2)))

theorem report_retains (p : Frame × SeedPair) (prior : (inspect p).2.2 = true) :
    (report p).2.2 = true := by
  unfold report
  change (conflict _ || rejects _) = true
  rw [Bool.or_eq_true]
  exact Or.inl prior

private theorem eq_opposite {x y : Bool} (different : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

theorem certificate_sound {p : Frame × SeedPair} (proof : (report p).2.2 = true)
    {a : Nat → Bool} (model : p.1.1.eval a = true) : (pairClause p.2).eval a = true := by
  by_contra missed
  have left : a p.2.1.1 ≠ p.2.1.2 := fun equal =>
    missed ((Clause.eval_eq_true_iff ..).mpr ⟨p.2.1,List.mem_cons_self,equal⟩)
  have right : a p.2.2.1 ≠ p.2.2.2 := fun equal =>
    missed ((Clause.eval_eq_true_iff ..).mpr ⟨p.2.2,List.mem_cons_of_mem _ List.mem_cons_self,equal⟩)
  have left' := eq_opposite left
  have right' := eq_opposite right
  have pinned : (cofactor (p.1.1,p.2)).eval a = true := by
    rwa [cofactor,CNF.eval_restrict_of_eq right',CNF.eval_restrict_of_eq left']
  exact report_refutes proof ⟨a,pinned⟩

def upgradedReports (f : CNF Nat) : List Report :=
  let frame := (f,vocabulary f)
  (seeds f).map (fun seed => report (frame,seed))

def upgradedLearned (f : CNF Nat) : CNF Nat :=
  ((upgradedReports f).filter (fun entry => entry.2.2)).map (fun entry => pairClause entry.1)

theorem learned_has_certificate {f : CNF Nat} {r : Clause Nat} :
    r ∈ upgradedLearned f ↔ ∃ s ∈ seeds f, (report ((f,vocabulary f),s)).2.2 = true ∧ r = pairClause s := by
  constructor
  · intro found
    obtain ⟨entry,accepted,rfl⟩ := List.mem_map.mp found
    obtain ⟨eligible,yes⟩ := List.mem_filter.mp accepted
    obtain ⟨s,scheduled,rfl⟩ := List.mem_map.mp eligible
    exact ⟨s,scheduled,yes,rfl⟩
  · rintro ⟨s,scheduled,yes,rfl⟩
    exact List.mem_map.mpr ⟨report ((f,vocabulary f),s),
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨s,scheduled,rfl⟩,yes⟩,rfl⟩

theorem upgraded_retains (f : CNF Nat) : learned f ⊆ upgradedLearned f := by
  intro r used
  obtain ⟨s,scheduled,yes,rfl⟩ := learned_spec.mp used
  exact learned_has_certificate.mpr ⟨s,scheduled,report_retains _ yes,rfl⟩

def reduce (f : CNF Nat) : CNF Nat := merge (f,upgradedLearned f)

theorem reduce_eval (f : CNF Nat) (a : Nat → Bool) : (reduce f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro after r prior
    cases hit : covered (upgradedLearned f) r with
    | false => exact after r (List.mem_append_right _ (List.mem_filter.mpr ⟨prior,by simp [hit]⟩))
    | true =>
      obtain ⟨s,used,sub⟩ := covered_iff.mp hit
      obtain ⟨l,listed,yes⟩ := (Clause.eval_eq_true_iff ..).mp (after s (List.mem_append_left _ used))
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,sub listed,yes⟩
  · intro before r found
    rcases List.mem_append.mp found with learnedNow | retained
    · obtain ⟨s,_,known,rfl⟩ := learned_has_certificate.mp learnedNow
      exact certificate_sound known ((CNF.eval_eq_true_iff ..).mpr before)
    · exact before r (List.mem_filter.mp retained).1

theorem upgraded_reports_count (f : CNF Nat) : (upgradedReports f).length ≤ 3 * f.length := by
  rw [upgradedReports,List.length_map]
  exact seeds_count_le f

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev F := encPair C R
private abbrev S := encPair L L
private abbrev J := encPair S (encPair R B)
private abbrev JS := encList J

private theorem opposite_poly : ComputableInPolyTime (opposite (V := Nat)) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem strip_poly : ComputableInPolyTime strip (encPair R R) R :=
  filterWithInput (test := fun (p : Clause Nat × Clause Nat) l => !p.1.contains (opposite l))
    (snd R R) (bool_not.comp (contains (fst (encPair R R) L).fst'
      (opposite_poly.comp (snd (encPair R R) L))))

theorem project_poly : ComputableInPolyTime project F C :=
  (filter (unary_le' (length_list L) (const 2))).comp
    (mapWithInput (f := fun (p : Frame) r => strip (p.2,r)) (fst C R)
      (strip_poly.comp ((fst F R).snd'.prod (snd F R))))

theorem rejects_poly : ComputableInPolyTime rejects F B :=
  bool_not.comp (TwoSAT.computableInPolyTime_solve.comp project_poly)

theorem report_poly : ComputableInPolyTime report (encPair F S) J := by
  let source := fst F S
  let seed := snd F S
  let K := encPair S F
  have limit := cofactor_poly.comp (source.fst'.prod seed)
  have focus := limit.prod source.snd'
  have stored := (fst C R).prod collect_poly
  have plan := seed.prod (stored.comp focus)
  let data := snd S F
  have test := conflict_poly.ite (const true) rejects_poly
  have output := (fst S F).prod (data.snd'.prod (test.comp data))
  exact (output.comp plan).of_enc_eq (fun x => by
    unfold report
    dsimp only [Function.comp_apply]
    cases conflict (cofactor (x.1.1,x.2),collect (cofactor (x.1.1,x.2),x.1.2)) <;> rfl)

theorem upgradedReports_poly : ComputableInPolyTime upgradedReports C JS := by
  let K := encPair F (encList S)
  have init := board_poly.fst'.prod seeds_poly
  have execute := mapWithInput (f := fun (p : Frame × List SeedPair) s => report (p.1,s))
    (snd F (encList S)) (report_poly.comp ((fst K S).fst'.prod (snd K S)))
  exact (execute.comp init).of_enc_eq (fun _ => rfl)

theorem upgradedLearned_poly : ComputableInPolyTime upgradedLearned C C :=
  (map ((cons' (fst L L) (cons' (snd L L) (const []))).comp (fst S (encPair R B)))).comp
    ((filter (snd S (encPair R B)).snd').comp upgradedReports_poly)

theorem reduce_poly : ComputableInPolyTime reduce C C :=
  merge_poly.comp (id'.prod upgradedLearned_poly)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BinaryConflict

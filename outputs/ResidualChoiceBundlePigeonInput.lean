import ResidualChoiceHallInducedNative
import ResidualChoiceSupportCoverageExamples

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Pigeon

open ConflictTransversal ConflictTransversal.ClassRelaxation Cslib.Logic.PL

def formula : CNF Nat :=
  [[(1,true),(2,true),(3,true)],
   [(4,true),(5,true),(6,true)],
   [(7,true),(8,true),(9,true)],
   [(10,true),(11,true),(12,true)],
   [(1,false),(25,true)],
   [(25,false),(4,false)],
   [(2,false),(26,true)],
   [(26,false),(5,false)],
   [(3,false),(27,true)],
   [(27,false),(6,false)],
   [(7,false),(28,true)],
   [(28,false),(13,false)],
   [(8,false),(29,true)],
   [(29,false),(14,false)],
   [(9,false),(30,true)],
   [(30,false),(15,false)],
   [(10,false),(31,true)],
   [(31,false),(13,false)],
   [(11,false),(32,true)],
   [(32,false),(14,false)],
   [(12,false),(33,true)],
   [(33,false),(15,false)],
   [(16,false),(34,true)],
   [(34,false),(19,false)],
   [(17,false),(35,true)],
   [(35,false),(20,false)],
   [(18,false),(36,true)],
   [(36,false),(21,false)],
   [(16,false),(37,true)],
   [(37,false),(22,false)],
   [(17,false),(38,true)],
   [(38,false),(23,false)],
   [(18,false),(39,true)],
   [(39,false),(24,false)],
   [(19,false),(40,true)],
   [(40,false),(22,false)],
   [(20,false),(41,true)],
   [(41,false),(23,false)],
   [(21,false),(42,true)],
   [(42,false),(24,false)],
   [(1,false),(13,true)],
   [(2,false),(14,true)],
   [(3,false),(15,true)],
   [(4,false),(16,true)],
   [(5,false),(17,true)],
   [(6,false),(18,true)],
   [(7,false),(19,true)],
   [(8,false),(20,true)],
   [(9,false),(21,true)],
   [(10,false),(22,true)],
   [(11,false),(23,true)],
   [(12,false),(24,true)]]

def input : Input := labeled formula

theorem shape : Shape input := by
  apply labeled_shape
  · have verified : formula.all (fun row => decide (row.length ≤ 3)) = true := by decide +kernel
    intro row hr
    exact of_decide_eq_true (List.all_eq_true.mp verified row hr)
  · have verified : formula.vars.all (fun v => decide (formula.vars.count v ≤ 3)) = true := by decide +kernel
    intro v
    by_cases seen : v ∈ formula.vars
    · exact of_decide_eq_true (List.all_eq_true.mp verified v seen)
    · simp [List.count_eq_zero.mpr seen]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 15000 in
theorem separated : SeparateRows.Separated input := by
  have all : ((Coverage.endpoints input).map Prod.fst).Nodup := by decide +kernel
  intro v w row hv hw
  exact List.inj_on_of_nodup_map all ((Coverage.endpoints_exact v).mpr hv)
    ((Coverage.endpoints_exact w).mpr hw) row

private def key (p h : Nat) : Nat := 3*p+h+1

private def pigeonRow (p : Nat) : Clause Nat := (List.range 3).map (fun h => (key p h,true))

private abbrev Witness := (Nat × Nat) × ((Nat × Nat) × Nat)

private def conflicts : List Witness :=
  [((1,4),((1,4),25)),
   ((2,5),((2,5),26)),
   ((3,6),((3,6),27)),
   ((1,7),((13,7),28)),
   ((2,8),((14,8),29)),
   ((3,9),((15,9),30)),
   ((1,10),((13,10),31)),
   ((2,11),((14,11),32)),
   ((3,12),((15,12),33)),
   ((4,7),((16,19),34)),
   ((5,8),((17,20),35)),
   ((6,9),((18,21),36)),
   ((4,10),((16,22),37)),
   ((5,11),((17,23),38)),
   ((6,12),((18,24),39)),
   ((7,10),((19,22),40)),
   ((8,11),((20,23),41)),
   ((9,12),((21,24),42))]

private def routes (x y : Nat) : Bool := (x == y) || formula.contains [(x,false),(y,true)]

private def forbids (x wire y : Nat) : Bool :=
  formula.contains [(x,false),(wire,true)] && formula.contains [(wire,false),(y,false)]

private def check (w : Witness) : Bool :=
  routes w.1.1 w.2.1.1 && routes w.1.2 w.2.1.2 &&
    (forbids w.2.1.1 w.2.2 w.2.1.2 || forbids w.2.1.2 w.2.2 w.2.1.1)

private theorem implies {assignment : Nat → Bool} (sat : formula.eval assignment = true)
    {x y : Nat} (clause : [(x,false),(y,true)] ∈ formula) (yes : assignment x = true) :
    assignment y = true := by
  obtain ⟨lit,h,value⟩ := (Clause.eval_eq_true_iff _ _).mp ((CNF.eval_eq_true_iff _ _).mp sat _ clause)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · simp [yes] at value
  · simpa using value

private theorem routed {assignment : Nat → Bool} (sat : formula.eval assignment = true)
    {x y : Nat} (link : routes x y = true) (yes : assignment x = true) :
    assignment y = true := by
  rcases (Bool.or_eq_true _ _).mp link with key | wire
  · exact (beq_iff_eq.mp key) ▸ yes
  · exact implies sat (List.contains_iff_mem.mp wire) yes

private theorem forbidden {assignment : Nat → Bool} (sat : formula.eval assignment = true)
    {x y wire : Nat} (verified : forbids x wire y = true) (yes : assignment x = true)
    (also : assignment y = true) : False := by
  have clauses : [(x,false),(wire,true)] ∈ formula ∧ [(wire,false),(y,false)] ∈ formula := by
    simpa only [forbids,Bool.and_eq_true,List.contains_iff_mem] using verified
  have flag := implies sat clauses.1 yes
  obtain ⟨lit,h,value⟩ := (Clause.eval_eq_true_iff _ _).mp ((CNF.eval_eq_true_iff _ _).mp sat _ clauses.2)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · simp [flag] at value
  · simp [also] at value

private theorem conflicts_sound {assignment : Nat → Bool} (sat : formula.eval assignment = true)
    {w : Witness} (verified : check w = true) (yes : assignment w.1.1 = true)
    (also : assignment w.1.2 = true) : False := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true] at verified
  have left := routed sat verified.1.1 yes
  have right := routed sat verified.1.2 also
  exact verified.2.elim (fun h => forbidden sat h left right) (fun h => forbidden sat h right left)

theorem unsatisfiable : ¬ formula.Satisfiable := by
  classical
  rintro ⟨assignment,sat⟩
  have rows : (List.range 4).all (fun p => formula.contains (pigeonRow p)) = true := by decide +kernel
  have chooseHole (p : Fin 4) : ∃ h : Fin 3, assignment (key p.val h.val) = true := by
    have clause := List.contains_iff_mem.mp (List.all_eq_true.mp rows p.val (List.mem_range.mpr p.isLt))
    obtain ⟨lit,offered,value⟩ := (Clause.eval_eq_true_iff _ _).mp ((CNF.eval_eq_true_iff _ _).mp sat _ clause)
    obtain ⟨h,bound,rfl⟩ := List.mem_map.mp offered
    exact ⟨⟨h,List.mem_range.mp bound⟩,by simpa using value⟩
  let select (p : Fin 4) : Fin 3 := Classical.choose (chooseHole p)
  have selected (p : Fin 4) : assignment (key p.val (select p).val) = true :=
    Classical.choose_spec (chooseHole p)
  have all : conflicts.all check = true := by decide +kernel
  have covers : (List.range 4).all (fun p => (List.range 4).all (fun q =>
      if p < q then (List.range 3).all (fun h => (conflicts.map Prod.fst).contains (key p h,key q h))
      else true)) = true := by decide +kernel
  have clash (p q : Fin 4) (order : p.val < q.val) (eq : select p = select q) : False := by
    let h := select p
    have here := List.all_eq_true.mp covers p.val (List.mem_range.mpr p.isLt)
    have there := List.all_eq_true.mp here q.val (List.mem_range.mpr q.isLt)
    rw [ite_eq_left order] at there
    have found := List.contains_iff_mem.mp (List.all_eq_true.mp there h.val (List.mem_range.mpr h.isLt))
    obtain ⟨w,listed,keys⟩ := List.mem_map.mp found
    have left : assignment w.1.1 = true := by simpa only [congrArg Prod.fst keys] using selected p
    have right : assignment w.1.2 = true := by
      rw [congrArg Prod.snd keys]
      simpa only [h,← eq] using selected q
    exact conflicts_sound sat (List.all_eq_true.mp all w listed) left right
  have inj : Function.Injective select := by
    intro p q eq
    by_contra ne
    have vals : p.val ≠ q.val := fun same => ne (Fin.ext same)
    rcases lt_or_gt_of_ne vals with smaller | larger
    · exact clash p q smaller eq
    · exact clash q p larger eq.symm
  have tooFew := Fintype.card_le_of_injective select inj
  simp only [Fintype.card_fin] at tooFew
  omega

theorem no_transversal : ¬ HasTransversal input.1 :=
  fun yes => unsatisfiable ((encode_exact formula).mp yes)

theorem label_count_le (f : CNF Nat) (v : Nat) :
    ((labeled f).2.map Prod.snd).count (Sum.inl v) ≤ f.vars.count v := by
  have underlying : (sites f).map (Prod.fst ∘ Prod.snd) = f.vars := by
    rw [← List.map_map,sites_values]
    rfl
  rw [← underlying]
  simp only [labeled,List.map_map,List.count_eq_countP,List.countP_map]
  apply List.countP_mono_left
  intro s _ yes
  change (color (sites f) s == Sum.inl v) = true at yes
  change (s.2.1 == v) = true
  have same := beq_iff_eq.mp yes
  unfold color at same
  split at same
  · exact beq_iff_eq.mpr (Sum.inl.inj same)
  · cases same

theorem generated_odd_label_count (f : CNF Nat) {v : Nat} (odd : v % 2 ≠ 0) :
    ((HallProbe.Induced.fromThreeSAT f).2.map Prod.snd).count (Sum.inl v) ≤ 2 := by
  let source := checkedSource (Cslib.Complexity.toThreeSATThree f)
  let base := labeled (SeparateRows.spread source)
  change ((HallProbe.Induced.project base (HallProbe.fullCore base)).2.map Prod.snd).count (Sum.inl v) ≤ 2
  have sub : ((HallProbe.Induced.project base (HallProbe.fullCore base)).2).Sublist base.2 :=
    List.filter_sublist
  have bounded := label_count_le (SeparateRows.spread source) v
  have width : ∀ r ∈ source, r.length ≤ 3 :=
    fun r hr => ((checkedSource_limits _).1 r hr).2
  exact ((sub.map Prod.snd).count_le _).trans (bounded.trans (SeparateRows.spread_wire_occurrences source width v odd))

theorem outside_literal_image : ¬ ∃ f : CNF Nat, HallProbe.Induced.fromThreeSAT f = input := by
  rintro ⟨f,same⟩
  have few := generated_odd_label_count f (v := 1) (by decide)
  have three : (input.2.map Prod.snd).count (Sum.inl 1) = 3 := by decide +kernel
  rw [same,three] at few
  omega

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Pigeon

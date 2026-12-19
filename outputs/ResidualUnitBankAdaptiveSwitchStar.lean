import ResidualUnitBankAdaptiveSwitchBarrier
import ResidualUnitBankAnchorHornControls
import ResidualTrailRestriction
import ResidualPureSweepNative

/-! A family connected through one hub refutes the uniform local-depth hypothesis
of #1275. Each surviving switch excludes all three leaf classes. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SwitchBarrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.HullSplit (meet)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components (pieces pieces_exact)
open TwoTerminal (localRows mem_local)
open Barrier (build UnitShape)

set_option maxHeartbeats 1500000

private theorem spare (s : Nat → Switch) (active : Finset Nat)
    (apart : ∀ i j v,v ∈ names (s i) → v ∈ names (s j) → i = j) (v : Nat) :
    ∃ left ⊆ active,active.card ≤ left.card+1 ∧ ∀ i ∈ left,v ∉ names (s i) := by
  classical
  by_cases touches : ∃ i ∈ active,v ∈ names (s i)
  · obtain ⟨i,hi,there⟩ := touches
    refine ⟨active.erase i,Finset.erase_subset ..,?_,?_⟩
    · exact (Finset.card_erase_add_one hi).symm.le
    · intro j hj both
      exact (Finset.mem_erase.mp hj).1 (apart j i v both there)
  · exact ⟨active,le_rfl,Nat.le_succ _,fun i hi hit => touches ⟨i,hi,hit⟩⟩

theorem not_covered_of_many_switches (s : Nat → Switch)
    (distinct : ∀ i,(names (s i)).Nodup)
    (apart : ∀ i j v,v ∈ names (s i) → v ∈ names (s j) → i = j)
    (a : Nat → Bool) (d : Nat) {f : CNF Nat} {active : Finset Nat} (many : d < active.card)
    (model : f.eval a = true) (blocks : ∀ i ∈ active,Protected a f (s i)) : ¬ Covered d f := by
  induction d generalizing f active with
  | zero =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp many
    exact ((blocks i hi).propagate model).not_leaf (distinct i)
  | succ d ih =>
    let g := f.unitPropagate
    have survives (i : Nat) (hi : i ∈ active) : Protected a g (s i) := (blocks i hi).propagate model
    intro covered
    rcases covered with terminal | ⟨v,_,l,r⟩
    · obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < active.card)
      exact (survives i hi).not_leaf (distinct i) terminal
    · obtain ⟨left,sub,count,avoid⟩ := spare s active apart v
      have modelG : g.eval a = true := ((CNF.eval_unitPropagate_iff f a).mpr model).2
      have modelR : (g.restrict v (a v)).eval a = true :=
        (CNF.eval_restrict_of_eq rfl).trans modelG
      have descend : Covered d (g.restrict v (a v)) := by
        cases h : a v
        · simpa only [h,g] using l
        · simpa only [h,g] using r
      exact ih (active := left) (by omega) modelR
        (fun i hi => (survives i (sub hi)).restrict (avoid i hi)) descend

def site (o i : Nat) : Switch := (o+3*i+1,o+3*i+2,o+3*i+3)

def link (o i : Nat) : Clause Nat := [(o,true),((site o i).1,true),((site o i).2.2,true)]

def star (o n : Nat) : CNF Nat := (List.range n).flatMap fun i => link o i :: rows (site o i)

theorem site_distinct (o i : Nat) : (names (site o i)).Nodup := by
  simp [site,names]

theorem site_disjoint {o i j v : Nat} (onI : v ∈ names (site o i)) (onJ : v ∈ names (site o j)) : i = j := by
  simp only [site,names,List.mem_cons,List.not_mem_nil,or_false] at onI onJ
  omega

private theorem member_star {o n : Nat} {r : Clause Nat} :
    r ∈ star o n ↔ ∃ i < n,r = link o i ∨ r ∈ rows (site o i) := by
  simp [star]

theorem star_exact_three (o n : Nat) : (star o n).IsExactThreeDistinct := by
  intro r hr
  obtain ⟨i,_,rfl | h⟩ := member_star.mp hr
  · refine ⟨rfl,?_⟩
    simp [link,site]
    omega
  · refine ⟨row_length h,?_⟩
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact site_distinct o i

def above (o v : Nat) : Bool := decide (o ≤ v)

private theorem names_above {o i v : Nat} (hit : v ∈ names (site o i)) : o ≤ v := by
  simp only [site,names,List.mem_cons,List.not_mem_nil,or_false] at hit
  omega

private theorem link_true (o i : Nat) {l : Literal Nat} (hl : l ∈ link o i) :
    above o l.1 = l.2 := by
  simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl <;> simp [above,site] <;> exact decide_eq_true (by omega)

theorem star_model (o n : Nat) : (star o n).eval (above o) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,_,rfl | inside⟩ := member_star.mp hr
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨(o,true),by simp [link],by simp [above]⟩
  · have last : ((site o i).2.2,true) ∈ r := by
      simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl | rfl | rfl | rfl <;> simp
    exact (Clause.eval_eq_true_iff ..).mpr ⟨_,last,link_true o i (by simp [link])⟩

theorem star_protected {o n i : Nat} (hi : i < n) : Protected (above o) (star o n) (site o i) := by
  constructor
  · intro r used
    exact member_star.mpr ⟨i,hi,Or.inr used⟩
  · intro r hr ⟨l,hl,inside⟩
    obtain ⟨j,_,rfl | localRow⟩ := member_star.mp hr
    · exact ⟨rfl,Or.inr (fun _ => link_true o j)⟩
    · have eq := site_disjoint (row_names localRow hl) inside
      have here : r ∈ rows (site o i) := eq ▸ localRow
      exact ⟨row_length here,Or.inl (fun _ h => row_names here h)⟩

theorem star_check_open {o n d : Nat} (few : d < n) : check d (star o n) = none := by
  have no := not_covered_of_many_switches (site o) (site_distinct o)
    (fun _ _ _ => site_disjoint) (above o) d (f := star o n) (active := Finset.range n)
    (by simpa using few) (star_model o n)
    (fun _ hi => star_protected (Finset.mem_range.mp hi))
  cases found : check d (star o n) with
  | none => rfl
  | some b => exact (no ((check_covered ..).mp (by simp [found]))).elim

private theorem star_name_lower {o n v : Nat} (used : v ∈ (star o n).vars) : o ≤ v := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  obtain ⟨j,_,rfl | localRow⟩ := member_star.mp hr
  · simp only [link,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hl
    rcases hl with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [site] <;> omega
  · exact names_above (row_names localRow hl)

theorem star_is_one_piece {o n : Nat} (positive : 0 < n) :
    ∃ p ∈ pieces (star o n),p.2 = star o n := by
  let f := star o n
  have hub : o ∈ f.distinctVars := CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨link o 0,member_star.mpr ⟨0,positive,Or.inl rfl⟩,true,by simp [link]⟩)
  obtain ⟨group,listed,inGroup,_,_⟩ := ClosedComponentSqueeze.component_within hub hub
    (fun r hr l hl => CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨r,(mem_local.mp hr).1,l.2,hl⟩))
  refine ⟨(group,localRows f group),List.mem_map_of_mem listed,?_⟩
  apply List.filter_eq_self.mpr
  intro r hr
  have linked (i : Nat) (hi : i < n) : (site o i).1 ∈ group := by
    have hit : link o i ∈ localRows f group :=
      mem_local.mpr ⟨member_star.mpr ⟨i,hi,Or.inl rfl⟩,(o,true),by simp [link],inGroup⟩
    exact ClosedComponentSqueeze.components_closed listed hit (by simp [link] : ((site o i).1,true) ∈ link o i)
  have joined : r ∈ localRows f group := by
    obtain ⟨i,hi,rfl | localRow⟩ := member_star.mp hr
    · exact mem_local.mpr ⟨hr,(o,true),by simp [link],inGroup⟩
    · have first : ∃ b : Bool,((site o i).1,b) ∈ r := by
        simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at localRow
        rcases localRow with rfl | rfl | rfl | rfl <;> simp
      obtain ⟨b,hb⟩ := first
      exact mem_local.mpr ⟨hr,((site o i).1,b),hb,linked i hi⟩
  exact (List.mem_filter.mp joined).2


private theorem pure_last {o n i : Nat} :
    ¬ PureSweep.occurs (star o n) ((site o i).2.2,false) = true := by
  intro hit
  obtain ⟨r,hr,hl⟩ := (PureSweep.occurs_iff ..).mp hit
  obtain ⟨j,_,rfl | inside⟩ := member_star.mp hr
  · simp [link] at hl
  · have notFirst : (site o i).2.2 ≠ (site o j).1 := by dsimp [site]; omega
    have notSecond : (site o i).2.2 ≠ (site o j).2.1 := by dsimp [site]; omega
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl <;>
      simp [notFirst,notSecond] at hl

/-- One scan for pure literals removes the entire family. -/
theorem star_pure_sweep (o n : Nat) : PureSweep.sweep (star o n) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r survives
  obtain ⟨hr,kept⟩ := List.mem_filter.mp survives
  obtain ⟨i,_,src⟩ := member_star.mp hr
  have hit : ((site o i).2.2,true) ∈ r := by
    rcases src with rfl | inside
    · simp [link]
    · simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl | rfl | rfl | rfl <;> simp
  exact pure_last (List.all_eq_true.mp kept _ hit)

def guards : CNF Nat := [[(0,false)],[(1,false)],[(2,false)]]

private theorem shifted_star (n : Nat) :
    (star 0 n).map (fun r => r.map (fun l => (Barrier.shift l.1,l.2))) = star 3 n := by
  simp only [star,List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  simp [link,rows,site,Barrier.shift,Nat.add_comm,Nat.add_left_comm]

private theorem raw_star (n : Nat) :
    fastObstruction (build (star 0 n)) = guards ++ star 3 n := by
  rw [UnitAnchor.Controls.obstruction_on_build (Barrier.build_unit_shape (star_exact_three 0 n))]
  change guards ++ (star 0 n).map (fun r => r.map (fun l => (Barrier.shift l.1,l.2))) = _
  rw [shifted_star]

theorem propagate_guards {f : CNF Nat} (above : ∀ v ∈ f.vars,3 ≤ v) (noUnit : f.findUnit? = none) :
    (guards ++ f).unitPropagate = f := by
  let tail : CNF Nat := [[(1,false)],[(2,false)]]
  let last : CNF Nat := [[(2,false)]]
  have h0 : (guards ++ f).findUnit? = some (0,false) := rfl
  have h1 : (tail ++ f).findUnit? = some (1,false) := rfl
  have h2 : (last ++ f).findUnit? = some (2,false) := rfl
  have away (v : Nat) (small : v < 3) : f.restrict v false = f :=
    CNF.restrict_eq_self_of_notMem_vars (fun hv => (Nat.not_le_of_lt small) (above v hv))
  have r0 : (guards ++ f).restrict 0 false = tail ++ f := by
    rw [TrailRestriction.restrict_append,away 0 (by decide)]
    rfl
  have r1 : (tail ++ f).restrict 1 false = last ++ f := by
    rw [TrailRestriction.restrict_append,away 1 (by decide)]
    rfl
  have r2 : (last ++ f).restrict 2 false = f := by
    rw [TrailRestriction.restrict_append,away 2 (by decide)]
    rfl
  have stable : (CNF.unitPropagateWithTrailAux f.length f).2 = f := by
    cases fuel : f.length <;> simp [CNF.unitPropagateWithTrailAux,noUnit]
  have fuel : (guards ++ f).length = f.length+1+1+1 := by
    rw [List.length_append]
    change 3+f.length = _
    omega
  change (CNF.unitPropagateWithTrailAux (guards ++ f).length (guards ++ f)).2 = f
  rw [fuel]
  simpa only [CNF.unitPropagateWithTrailAux,h0,r0,h1,r1,h2,r2] using stable

private theorem guard_propagate (n : Nat) : (guards ++ star 3 n).unitPropagate = star 3 n :=
  propagate_guards (fun _ => star_name_lower)
    (CNF.findUnit?_eq_none_iff.mpr (fun r hr => by rw [(star_exact_three 3 n r hr).1]; decide))

private theorem guarded_raw_not_leaf {n : Nat} (positive : 0 < n) :
    ¬ Leaf (guards ++ star 3 n) := by
  apply Protected.not_leaf (a := above 3) (s := site 3 0) _ (site_distinct 3 0)
  have one := star_protected (o := 3) positive
  constructor
  · exact fun r hr => List.mem_append_right _ (one.retained hr)
  · intro r hr ⟨l,inside,used⟩
    rcases List.mem_append.mp hr with gate | core
    · simp only [guards,List.mem_cons,List.not_mem_nil,or_false] at gate
      rcases gate with rfl | rfl | rfl <;>
        have same := List.mem_singleton.mp inside <;> rw [same] at used <;>
        have lower := names_above used <;> omega
    · exact one.incident r core ⟨l,inside,used⟩

theorem bank_has_open_component {d n : Nat} (few : d < n) :
    ∃ p ∈ pieces (fastObstruction (build (star 0 n))).unitPropagate,¬ Covered d p.2 := by
  rw [raw_star,guard_propagate]
  obtain ⟨p,used,eq⟩ := star_is_one_piece (o := 3) (by omega : 0 < n)
  refine ⟨p,used,?_⟩
  rw [eq]
  intro yes
  have hit := (check_covered d _).mpr yes
  simp [star_check_open (o := 3) few] at hit

theorem components_open_of_full_piece {d : Nat} {f : CNF Nat} (sat : f.Satisfiable)
    (full : ∃ p ∈ pieces f,p.2 = f) (openCheck : check d f = none) : components d f = none := by
  obtain ⟨p,used,eq⟩ := full
  have missed : check d p.2 = none := eq ▸ openCheck
  have noEmpty : [] ∉ f := by
    intro hit
    obtain ⟨a,model⟩ := sat
    have impossible := (CNF.eval_eq_true_iff ..).mp model [] hit
    simp at impossible
  have empty : Probe.emptyRow f = false := Bool.eq_false_iff.mpr fun h => noEmpty ((Probe.emptyRow_iff f).mp h)
  have denies : ¬ (localAnswers d f).contains (some false) = true := by
    intro h
    obtain ⟨q,hq,no⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
    exact Bool.false_ne_true ((check_exact no).mpr ((pieces_exact noEmpty).mp sat q hq))
  have unfinished : ¬ (localAnswers d f).all (· == some true) = true := by
    intro h
    have impossible := List.all_eq_true.mp h _ (List.mem_map_of_mem used)
    simp [missed] at impossible
  simp only [components,meet,empty,Bool.false_eq_true,ite_false,denies,unfinished]

private theorem star_components_open {d n : Nat} (few : d < n) : components d (star 3 n) = none :=
  components_open_of_full_piece ⟨above 3,star_model 3 n⟩
    (star_is_one_piece (Nat.zero_lt_of_lt few)) (star_check_open few)

theorem bank_solver_open {d n : Nat} (few : d < n) : solve d (build (star 0 n)) = none := by
  have shape := Barrier.build_unit_shape (star_exact_three 0 n)
  have raw : leaf (guards ++ star 3 n) = none := by
    cases hit : leaf (guards ++ star 3 n) with
    | none => rfl
    | some b =>
      exact (guarded_raw_not_leaf (Nat.zero_lt_of_lt few) ((leaf_covered _).mp (by simp [hit]))).elim
  simp [solve,(fits_iff _).mpr shape,raw_star,whole,raw,guard_propagate,star_components_open few]

theorem no_universal_fixed_local_depth :
    ¬ ∃ d,∀ fs,UnitShape fs → ∀ p ∈ pieces (fastObstruction fs).unitPropagate,Covered d p.2 := by
  rintro ⟨d,all⟩
  have shape := Barrier.build_unit_shape (star_exact_three 0 (d+1))
  obtain ⟨p,hp,miss⟩ := bank_has_open_component (Nat.lt_succ_self d)
  exact miss (all _ shape p hp)


/-- The inexpensive test is placed before the adaptive search. -/
def sweepAnswer (fs : Banks) : Bool := (PureSweep.sweep (fastObstruction fs).unitPropagate).isEmpty

def solveWithSweep (d : Nat) (fs : Banks) : Option Bool :=
  if fits fs && sweepAnswer fs then some false else solve d fs

private theorem sweep_answer_sound {fs : Banks} (shape : UnitShape fs) (empty : sweepAnswer fs = true) :
    ¬ Barrier.Representable fs := by
  have nil : PureSweep.sweep (fastObstruction fs).unitPropagate = [] := List.isEmpty_iff.mp empty
  have sat : (fastObstruction fs).Satisfiable := (CNF.satisfiable_unitPropagate_iff _).mp
    ((PureSweep.sweep_sat _).mp (by rw [nil]; exact ⟨fun _ => false,rfl⟩))
  have standard : (Barrier.obstruction fs).Satisfiable := by
    obtain ⟨a,yes⟩ := sat
    exact ⟨a,by rwa [← fastObstruction_eval shape]⟩
  have noReverse := (Barrier.obstruction_exact shape).mp standard
  have wide : ∀ g ∈ fs,∀ r ∈ g,r.length ≤ 2 := fun g hg r hr => by rw [(shape g hg).2.1 r hr]; decide
  exact fun represents => noReverse ((Barrier.reverse_iff_representable wide).mpr represents)

theorem solve_with_sweep_exact {d : Nat} {fs : Banks} {b : Bool} (found : solveWithSweep d fs = some b) :
    UnitShape fs ∧ (b = true ↔ Barrier.Representable fs) := by
  cases h : (fits fs && sweepAnswer fs)
  · exact solve_exact (by simpa [solveWithSweep,h] using found)
  · have both := Bool.and_eq_true_iff.mp h
    have shape := (fits_iff fs).mp both.1
    have eq : false = b := by simpa [solveWithSweep,h] using found
    subst b
    simp [shape,sweep_answer_sound shape both.2]

theorem solve_with_sweep_retains {d : Nat} {fs : Banks} {b : Bool}
    (old : solve d fs = some b) : solveWithSweep d fs = some b := by
  cases h : (fits fs && sweepAnswer fs)
  · simpa [solveWithSweep,h] using old
  · have both := Bool.and_eq_true_iff.mp h
    have shape := (fits_iff fs).mp both.1
    have no := sweep_answer_sound shape both.2
    have eq : b = false := by
      cases b
      · rfl
      · exact (no ((solve_exact old).2.mp rfl)).elim
    simp [solveWithSweep,h,eq]

theorem solve_with_sweep_poly (d : Nat) :
    ComputableInPolyTime (solveWithSweep d) Barrier.encBanks (encOption encBool) := by
  have finish := (listIsEmpty' BatchBinary.encRow).comp
    (PureSweep.sweep_poly.comp (Probe.unit_poly.comp fastObstruction_poly))
  exact (bool_and' fits_poly finish).ite (const (some false)) (solve_poly d)

theorem bank_solved_before_search (d n : Nat) : solveWithSweep d (build (star 0 n)) = some false := by
  have shape := Barrier.build_unit_shape (star_exact_three 0 n)
  simp [solveWithSweep,(fits_iff _).mpr shape,sweepAnswer,raw_star,guard_propagate,star_pure_sweep]

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SwitchBarrier

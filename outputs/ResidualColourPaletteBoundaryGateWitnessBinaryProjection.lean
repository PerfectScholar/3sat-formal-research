import ResidualColourPaletteBoundaryGateWitnessBlockerBranches
import ResidualBinaryTorsoImpliedRows

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessProjection

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay
open GuardImplicationTable (Oracle)
open Support (Table Scope)
open WitnessSplit (Covered)
open WitnessDefault (ChoiceRow thin wide offRow)

set_option maxRecDepth 6500
set_option maxHeartbeats 1700000

abbrev Batch := (Table × Oracle) × Table
abbrev PairJob := Batch × (Literal Nat × Literal Nat)

def ban (p : Literal Nat) : Literal Nat := (WitnessBinary.name p,false)
def units (q : Scope × Literal Nat) : ChoiceRow := (WitnessBranch.blockers q).map ban
def base (s : Scope) : CNF Nat := WitnessBinary.formula (s.1,thin s.2)

def catalog (s : Scope) : Table :=
  GuardImplicationTable.recordRows (WitnessBranch.letters s) fun p => units (s,p)

def stage (s : Scope) : Batch :=
  ((s.1,GuardImplicationTable.build (base s)),catalog s)

def viable (q : Batch × Literal Nat) : Bool :=
  Support.allowedPair q.1.1.1 q.2 q.2 &&
    !UnitConsequences.rejects (q.1.1.2,GuardImplicationTable.read q.1.2 q.2)

def live (q : Batch) : ChoiceRow :=
  (q.2.map Prod.fst).filter fun p => viable (q,p)

def crosses (q : Oracle × ChoiceRow × ChoiceRow) : Bool :=
  q.2.1.all fun p => q.2.2.all fun l => Support.compatible (q.1,(p,l))

def compatible (q : PairJob) : Bool :=
  WitnessSeparator.compatibleWith ((q.1.1.1,q.2.1),q.2.2) &&
    crosses (q.1.1.2,GuardImplicationTable.read q.1.2 q.2.1,GuardImplicationTable.read q.1.2 q.2.2)

def matrix (q : Batch) : Table :=
  let ls := live q
  GuardImplicationTable.recordRows ls fun p => ls.filter fun l => compatible (q,(p,l))

def decideProjection (q : Batch × CNF Nat) : Option Bool :=
  if q.1.1.2.1 then some false else WitnessTriple.solve (matrix q.1,q.2)

def solve (s : Scope) : Option Bool := decideProjection (stage s,wide s.2)

private theorem restriction_mem {p : Literal Nat} {b r : ChoiceRow} :
    p ∈ offRow (b,r) ↔ p ∈ r ∧ p ∉ b :=
  WitnessDefault.off_row_mem

private theorem forbidden_pair {s : Scope} {p q : Literal Nat}
    (hp : p ∈ WitnessBinary.alphabet s.2) (hq : q ∈ WitnessBinary.alphabet s.2)
    (denied : Support.allowedPair s.1 p q = false) :
    WitnessBinary.forbid (p,q) ∈ WitnessBinary.formula s := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨p,hp,?_⟩
  apply List.mem_map_of_mem
  exact List.mem_filter.mpr ⟨hq,by simp [denied]⟩

theorem selector_exclusions_exact (s : Scope) (b : ChoiceRow) :
    UnitConsequences.Feasible (WitnessBinary.formula s) (b.map ban) ↔
      Covered s.1 (s.2.map fun r => offRow (b,r)) := by
  constructor
  · rintro ⟨a,model,avoid⟩
    let rs := s.2.map fun r => offRow (b,r)
    let used := (WitnessBinary.alphabet rs).filter fun p => a (WitnessBinary.name p)
    have chosen {p : Literal Nat} : p ∈ used ↔ p ∈ rs.flatten ∧ a (WitnessBinary.name p) = true := by
      simp only [used,List.mem_filter,WitnessBinary.alphabet_mem]
    have inOld {p : Literal Nat} (hp : p ∈ rs.flatten) : p ∈ s.2.flatten := by
      obtain ⟨r,hr,atR⟩ := List.mem_flatten.mp hp
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      exact List.mem_flatten.mpr ⟨u,hu,(restriction_mem.mp atR).1⟩
    refine ⟨used,fun _ hp => (chosen.mp hp).1,(Witness.clique_exact _).mpr ?_,?_⟩
    · intro p hp q hq
      by_contra denied
      have bad := forbidden_pair (WitnessBinary.alphabet_mem.mpr (inOld (chosen.mp hp).1))
        (WitnessBinary.alphabet_mem.mpr (inOld (chosen.mp hq).1)) (Bool.eq_false_iff.mpr denied)
      have check := (CNF.eval_eq_true_iff ..).mp model _ bad
      simp [WitnessBinary.forbid,Clause.eval_cons,Clause.eval_nil,Literal.eval,(chosen.mp hp).2,(chosen.mp hq).2] at check
    · intro r hr
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      have positive := List.mem_append_left (WitnessBinary.constraints (s.1,WitnessBinary.alphabet s.2))
        (List.mem_map_of_mem (f := List.map WitnessBinary.offer) hu)
      have check := (CNF.eval_eq_true_iff ..).mp model _ positive
      obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp check
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
      have pt : a (WitnessBinary.name p) = true := value
      have off : p ∉ b := fun inB => Bool.noConfusion ((avoid (ban p) (List.mem_map_of_mem inB)).symm.trans pt)
      have here : p ∈ offRow (b,u) := restriction_mem.mpr ⟨hp,off⟩
      exact ⟨p,here,chosen.mpr ⟨List.mem_flatten.mpr ⟨offRow (b,u),List.mem_map_of_mem hu,here⟩,pt⟩⟩
  · rintro ⟨ps,source,clique,cover⟩
    let a (n : Nat) := ps.any fun p => WitnessBinary.name p == n
    have use (p : Literal Nat) : a (WitnessBinary.name p) = true ↔ p ∈ ps := by
      simp only [a,List.any_eq_true,beq_iff_eq]
      exact ⟨fun ⟨v,hv,eq⟩ => WitnessBinary.name_injective eq ▸ hv,fun hp => ⟨p,hp,rfl⟩⟩
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with positive | negative
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp positive
        obtain ⟨p,hp,chosen⟩ := cover _ (List.mem_map_of_mem hu)
        exact (Clause.eval_eq_true_iff ..).mpr
          ⟨WitnessBinary.offer p,List.mem_map_of_mem (restriction_mem.mp hp).1,(use p).mpr chosen⟩
      · obtain ⟨p,_,inBlock⟩ := List.mem_flatMap.mp negative
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inBlock
        have bad : Support.allowedPair s.1 p q = false := by
          simpa only [Bool.not_eq_true'] using (List.mem_filter.mp hq).2
        have deny : ¬ (p ∈ ps ∧ q ∈ ps) := fun choice =>
          Bool.noConfusion (bad.symm.trans ((Witness.clique_exact _).mp clique p choice.1 q choice.2))
        simp only [WitnessBinary.forbid,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_true,
          Literal.eval,beq_iff_eq]
        by_cases hp : p ∈ ps
        · exact Or.inr (Bool.eq_false_iff.mpr (fun h => deny ⟨hp,(use q).mp h⟩))
        · exact Or.inl (Bool.eq_false_iff.mpr (fun h => hp ((use p).mp h)))
    · intro p hp
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨r,hr,inR⟩ := List.mem_flatten.mp (source ((use l).mp hit))
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
      exact (restriction_mem.mp inR).2 hl

theorem base_width (s : Scope) : ∀ r ∈ base s,r.length ≤ 2 := by
  apply WitnessBinary.formula_width
  exact List.all_eq_true.mpr fun _ hr => decide_eq_true (WitnessDefault.thin_mem.mp hr).2

theorem base_live {s : Scope} :
    (GuardImplicationTable.build (base s)).1 = false ↔ (base s).Satisfiable := by
  classical
  rw [Bool.eq_false_iff]
  exact (not_congr (GuardImplicationTable.conflict_exact (base_width s))).trans not_not

private theorem restrict_feasible {f : CNF Nat} {a b : ChoiceRow} (le : a ⊆ b)
    (model : UnitConsequences.Feasible f b) : UnitConsequences.Feasible f a := by
  obtain ⟨w,hw,kept⟩ := model
  exact ⟨w,hw,fun l hl => kept l (le hl)⟩

theorem group_extension {α : Type} {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    (baseSat : f.Satisfiable) (xs : List α) (demand : α → ChoiceRow)
    (joint : ∀ x ∈ xs,∀ y ∈ xs,UnitConsequences.Feasible f (demand x ++ demand y)) :
    UnitConsequences.Feasible f (xs.flatMap demand) := by
  apply (UnitConsequences.local_extension_iff width _).mpr
  intro k small sub
  rcases k with _ | ⟨p,_ | ⟨q,tail⟩⟩
  · obtain ⟨w,hw⟩ := baseSat
    exact ⟨w,hw,fun _ h => (List.not_mem_nil h).elim⟩
  · obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp (sub List.mem_cons_self)
    exact restrict_feasible (by simp [hp]) (joint x hx x hx)
  · have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at small; omega)
    subst tail
    obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp (sub List.mem_cons_self)
    obtain ⟨y,hy,hq⟩ := List.mem_flatMap.mp (sub (List.mem_cons_of_mem _ List.mem_cons_self))
    exact restrict_feasible (by simp [List.cons_subset,hp,hq]) (joint x hx y hy)

private theorem lookup {s : Scope} {p : Literal Nat} (hp : p ∈ WitnessBranch.letters s) :
    GuardImplicationTable.read (catalog s) p = units (s,p) := by
  rw [catalog,GuardImplicationTable.read_records,ite_eq_left hp]

theorem live_exact {s : Scope} {p : Literal Nat} : p ∈ live (stage s) ↔
    p ∈ WitnessBranch.letters s ∧ Support.allowedPair s.1 p p = true ∧
      UnitConsequences.Feasible (base s) (units (s,p)) := by
  classical
  have names : ((catalog s).map Prod.fst) = WitnessBranch.letters s := by
    simp [catalog,GuardImplicationTable.recordRows,List.map_map,Function.comp_def]
  change p ∈ ((catalog s).map Prod.fst).filter (fun l => viable (stage s,l)) ↔ _
  rw [names,List.mem_filter]
  apply and_congr_right
  intro hp
  simp only [viable,stage,lookup hp,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  exact and_congr_right fun _ =>
    (not_congr (UnitConsequences.rejects_exact (base_width s) (units (s,p)))).trans not_not

theorem matrix_exact {s : Scope} {p q : Literal Nat} :
    Support.allowedPair (matrix (stage s)) p q = true ↔
      p ∈ live (stage s) ∧ q ∈ live (stage s) ∧
      WitnessSeparator.compatibleWith ((s.1,p),q) = true ∧
      UnitConsequences.Feasible (base s) (units (s,p) ++ units (s,q)) := by
  change (GuardImplicationTable.read (matrix (stage s)) p).contains q = true ↔ _
  rw [matrix,GuardImplicationTable.read_records]
  by_cases hp : p ∈ live (stage s)
  · rw [ite_eq_left hp,List.contains_iff_mem,List.mem_filter]
    simp only [hp,true_and]
    apply and_congr_right
    intro hq
    have pInfo := live_exact.mp hp
    have qInfo := live_exact.mp hq
    simp only [compatible,stage,lookup pInfo.1,lookup qInfo.1,Bool.and_eq_true]
    apply and_congr_right
    intro _
    constructor
    · intro check
      apply ImpliedRows.join_feasible (base_width s) pInfo.2.2 qInfo.2.2
      intro a ha b hb
      have y := List.all_eq_true.mp (List.all_eq_true.mp check a ha) b hb
      classical
      simpa [Support.compatible,Bool.not_eq_true',Bool.eq_false_iff,UnitConsequences.rejects_exact (base_width s)] using y
    · intro merged
      apply List.all_eq_true.mpr
      intro a ha
      apply List.all_eq_true.mpr
      intro b hb
      have pair : UnitConsequences.Feasible (base s) [a,b] :=
        restrict_feasible (by simp [List.cons_subset,ha,hb]) merged
      classical
      simpa [Support.compatible,Bool.not_eq_true',Bool.eq_false_iff,UnitConsequences.rejects_exact (base_width s)] using pair
  · simp [hp]

private theorem restrict_to_base {s : Scope} {ps : ChoiceRow} (pairs : Witness.clique (s.1,ps) = true)
    (covers : ∀ r ∈ s.2,∃ p ∈ r,p ∈ ps) {mask : ChoiceRow}
    (avoid : ∀ p ∈ ps,p ∉ mask) :
    UnitConsequences.Feasible (base s) (mask.map ban) := by
  apply (selector_exclusions_exact (s.1,thin s.2) mask).mpr
  let rs := (thin s.2).map fun r => offRow (mask,r)
  let keep := ps.filter fun p => rs.flatten.contains p
  have allowed {p : Literal Nat} : p ∈ keep ↔ p ∈ ps ∧ p ∈ rs.flatten := by simp [keep]
  refine ⟨keep,fun _ hp => (allowed.mp hp).2,(Witness.clique_exact _).mpr ?_,?_⟩
  · intro p hp q hq
    exact (Witness.clique_exact _).mp pairs p (allowed.mp hp).1 q (allowed.mp hq).1
  · intro r hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    obtain ⟨p,hp,chosen⟩ := covers u (WitnessDefault.thin_mem.mp hu).1
    have here := restriction_mem.mpr ⟨hp,avoid p chosen⟩
    exact ⟨p,here,allowed.mpr ⟨chosen,List.mem_flatten.mpr ⟨offRow (mask,u),List.mem_map_of_mem hu,here⟩⟩⟩

private theorem selected_avoid {s : Scope} {ps : ChoiceRow} (pairs : Witness.clique (s.1,ps) = true)
    {p q : Literal Nat} (hp : p ∈ ps) (hq : q ∈ ps) : q ∉ WitnessBranch.blockers (s,p) := by
  intro ban
  have allows := (Witness.clique_exact _).mp pairs
  have yes : WitnessSeparator.compatibleWith ((s.1,p),q) = true :=
    Bool.and_eq_true_iff.mpr ⟨allows p hp q hq,allows q hq p hp⟩
  exact Bool.noConfusion (yes.symm.trans (WitnessDefault.blocker_mem.mp ban).2)

theorem project_exact {s : Scope} (good : (GuardImplicationTable.build (base s)).1 = false) :
    Covered s.1 s.2 ↔ Covered (matrix (stage s)) (wide s.2) := by
  constructor
  · rintro ⟨ps,_,pairs,covers⟩
    let chosen := ps.filter fun p => (WitnessBranch.letters s).contains p
    have used {p : Literal Nat} : p ∈ chosen ↔ p ∈ ps ∧ p ∈ WitnessBranch.letters s := by
      simp [chosen]
    have viableP {p : Literal Nat} (hp : p ∈ chosen) : p ∈ live (stage s) := by
      have facts := used.mp hp
      exact live_exact.mpr ⟨facts.2,(Witness.clique_exact _).mp pairs p facts.1 p facts.1,
        restrict_to_base pairs covers (fun _ h => selected_avoid pairs facts.1 h)⟩
    refine ⟨chosen,fun _ hp => WitnessBinary.alphabet_mem.mp (used.mp hp).2,(Witness.clique_exact _).mpr ?_,?_⟩
    · intro p hp q hq
      have hP := (used.mp hp).1
      have hQ := (used.mp hq).1
      have allows := (Witness.clique_exact _).mp pairs
      refine matrix_exact.mpr ⟨viableP hp,viableP hq,Bool.and_eq_true_iff.mpr
        ⟨allows p hP q hQ,allows q hQ p hP⟩,?_⟩
      simpa only [units,List.map_append] using restrict_to_base pairs covers
        (mask := WitnessBranch.blockers (s,p) ++ WitnessBranch.blockers (s,q))
        (fun _ h inBan => (List.mem_append.mp inBan).elim (selected_avoid pairs hP h) (selected_avoid pairs hQ h))
    · intro r hr
      obtain ⟨p,hp,pick⟩ := covers r (WitnessDefault.wide_mem.mp hr).1
      exact ⟨p,hp,used.mpr ⟨pick,WitnessBranch.letter_of_wide hr hp⟩⟩
  · rintro ⟨ws,source,links,covers⟩
    have group := group_extension (base_width s) (base_live.mp good) ws (fun p => units (s,p))
      (fun p hp q hq => (matrix_exact.mp ((Witness.clique_exact _).mp links p hp q hq)).2.2.2)
    let banned := ws.flatMap fun p => WitnessBranch.blockers (s,p)
    have merged : UnitConsequences.Feasible (base s) (banned.map ban) := by
      simpa only [banned,List.map_flatMap,units,Function.comp_def] using group
    obtain ⟨ps,baseSource,basePairs,baseCovers⟩ := (selector_exclusions_exact (s.1,thin s.2) banned).mp merged
    have upstream {p q : Literal Nat} (hp : p ∈ ws) (hq : q ∈ ws) : Support.allowedPair s.1 p q = true :=
      (Bool.and_eq_true_iff.mp (matrix_exact.mp ((Witness.clique_exact _).mp links p hp q hq)).2.2.1).1
    have cross {p q : Literal Nat} (hp : p ∈ ws) (hq : q ∈ ps) :
        WitnessSeparator.compatibleWith ((s.1,p),q) = true := by
      obtain ⟨r,hr,atR⟩ := List.mem_flatten.mp (baseSource hq)
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      have ⟨listed,away⟩ := restriction_mem.mp atR
      apply Bool.eq_true_of_not_eq_false
      intro no
      have baseLetter : q ∈ WitnessBinary.alphabet (thin s.2) :=
        WitnessBinary.alphabet_mem.mpr (List.mem_flatten.mpr ⟨u,hu,listed⟩)
      exact away (List.mem_flatMap.mpr ⟨p,hp,WitnessDefault.blocker_mem.mpr ⟨baseLetter,no⟩⟩)
    refine ⟨ps ++ ws,?_,(Witness.clique_exact _).mpr ?_,?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · obtain ⟨r,hr,atR⟩ := List.mem_flatten.mp (baseSource h)
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
        exact List.mem_flatten.mpr ⟨u,(WitnessDefault.thin_mem.mp hu).1,(restriction_mem.mp atR).1⟩
      · obtain ⟨r,hr,atR⟩ := List.mem_flatten.mp (source h)
        exact List.mem_flatten.mpr ⟨r,(WitnessDefault.wide_mem.mp hr).1,atR⟩
    · intro p hp q hq
      rcases List.mem_append.mp hp with a | a <;> rcases List.mem_append.mp hq with b | b
      · exact (Witness.clique_exact _).mp basePairs p a q b
      · exact (Bool.and_eq_true_iff.mp (cross b a)).2
      · exact (Bool.and_eq_true_iff.mp (cross a b)).1
      · exact upstream a b
    · intro r hr
      by_cases small : r.length ≤ 2
      · obtain ⟨p,hp,chosen⟩ := baseCovers (offRow (banned,r))
          (List.mem_map_of_mem (WitnessDefault.thin_mem.mpr ⟨hr,small⟩))
        exact ⟨p,(restriction_mem.mp hp).1,List.mem_append_left _ chosen⟩
      · obtain ⟨p,hp,pick⟩ := covers r (WitnessDefault.wide_mem.mpr ⟨hr,small⟩)
        exact ⟨p,hp,List.mem_append_right _ pick⟩

theorem bad_base_refutes {s : Scope} (bad : (GuardImplicationTable.build (base s)).1 = true) :
    ¬ Covered s.1 s.2 := by
  rintro ⟨ps,_,pairs,covers⟩
  obtain ⟨a,ha,_⟩ := restrict_to_base pairs covers (mask := []) (by simp)
  exact (GuardImplicationTable.conflict_exact (base_width s)).mp bad ⟨a,ha⟩

theorem solve_exact {s : Scope} {b : Bool} (hit : solve s = some b) :
    b = true ↔ Covered s.1 s.2 := by
  change (if (GuardImplicationTable.build (base s)).1 then some false
    else WitnessTriple.solve (matrix (stage s),wide s.2)) = some b at hit
  split at hit
  · rename_i dead
    cases hit
    exact ⟨Bool.noConfusion,fun sat => (bad_base_refutes dead sat).elim⟩
  · rename_i notDead
    exact (WitnessTriple.solve_exact hit).trans (project_exact (Bool.eq_false_iff.mpr notDead)).symm

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessProjection

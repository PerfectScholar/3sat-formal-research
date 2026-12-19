import ResidualCNFParityEliminationMatchingBounded

/-! Components of at most two live options always admit the verified matching entry. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport
open ChoicePair
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)

set_option maxHeartbeats 4500000
set_option maxRecDepth 12500

def PairComponents (f : ParityCNF) : Prop :=
  ∀ u, LiveOption f u → ∃ names : List Nat, names.length ≤ 2 ∧
    ∀ v, Relation.EqvGen (Clash f) u v → v ∈ names

private theorem compatible_symm (table : CNF Nat) (a b : Literal Nat) :
    ChoicePath.compatible table a b = ChoicePath.compatible table b a := by
  unfold ChoicePath.compatible BinaryAffine.blocked
  congr 1
  apply List.any_congr rfl
  intro r
  apply List.all_congr rfl
  intro l
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,List.mem_pair,or_comm]

theorem conflict_symm (table : CNF Nat) (a b : Choice) :
    ChoiceMatching.conflict table a b = ChoiceMatching.conflict table b a := by
  apply Bool.eq_iff_iff.mpr
  simp only [ChoiceMatching.conflict,Bool.and_eq_true,bne_iff_ne,ne_comm,
    compatible_symm table a.2 b.2]

private def UniqueNeighbor (table : CNF Nat) (pool : List Choice) : Prop :=
  ∀ a ∈ pool, ∀ b ∈ pool, ∀ c ∈ pool, ChoiceMatching.conflict table a b = true →
    ChoiceMatching.conflict table a c = true → b = c

private def Share (table : CNF Nat) (a b : Choice) : Prop :=
  a = b ∨ ChoiceMatching.conflict table a b = true

private theorem share_symm {table : CNF Nat} {a b : Choice} (same : Share table a b) :
    Share table b a := by
  rcases same with eq | edge
  · exact Or.inl eq.symm
  · exact Or.inr ((conflict_symm _ _ _).symm.trans edge)

private theorem share_trans {table : CNF Nat} {pool : List Choice}
    (limited : UniqueNeighbor table pool) {a b c : Choice} (ha : a ∈ pool) (hb : b ∈ pool) (hc : c ∈ pool)
    (ab : Share table a b) (bc : Share table b c) : Share table a c := by
  rcases ab with rfl | ab
  · exact bc
  rcases bc with rfl | bc
  · exact Or.inr ab
  exact Or.inl (limited b hb a ha c hc ((conflict_symm _ _ _).symm.trans ab) bc)

private theorem near_share {table : CNF Nat} {pool : List Choice}
    (limited : UniqueNeighbor table pool) {a b : Choice} (ha : a ∈ pool) (hb : b ∈ pool) :
    ChoiceMatching.near table pool a b = true ↔ Share table a b := by
  simp only [ChoiceMatching.near,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true]
  refine ⟨?_,Or.inl⟩
  rintro (eq | ⟨middle,used,first,second⟩)
  · exact eq
  · exact share_trans limited ha used hb (Or.inr first) (Or.inr second)

private theorem label_shares {table : CNF Nat} {pool : List Choice}
    (limited : UniqueNeighbor table pool) {a : Choice} (ha : a ∈ pool) :
    ChoiceMatching.label table pool a ∈ pool ∧ Share table a (ChoiceMatching.label table pool a) := by
  unfold ChoiceMatching.label
  cases read : pool.find? (ChoiceMatching.near table pool a) with
  | none => exact ⟨ha,Or.inl rfl⟩
  | some b =>
    have used := List.mem_of_find?_eq_some read
    exact ⟨used,(near_share limited ha used).mp (List.find?_some read)⟩

private theorem scheme_of_unique {table : CNF Nat} {pool : List Choice}
    (limited : UniqueNeighbor table pool) :
    ChoiceMatching.Scheme table pool (ChoiceMatching.label table pool) := by
  intro a ha b hb apart
  have labelEq : ChoiceMatching.label table pool a = ChoiceMatching.label table pool b ↔ Share table a b := by
    constructor
    · intro equal
      obtain ⟨used,first⟩ := label_shares limited ha
      have second := share_symm (label_shares limited hb).2
      rw [←equal] at second
      exact share_trans limited ha used hb first second
    · intro same
      unfold ChoiceMatching.label
      have sameSearch : pool.find? (ChoiceMatching.near table pool a) =
          pool.find? (ChoiceMatching.near table pool b) := by
        apply List.find?_congr
        intro c hc
        apply Bool.eq_iff_iff.mpr
        rw [near_share limited ha hc,near_share limited hb hc]
        exact ⟨share_trans limited hb ha hc (share_symm same),share_trans limited ha hb hc same⟩
      rw [sameSearch]
      cases read : pool.find? (ChoiceMatching.near table pool b) with
      | none => exact (False.elim ((List.find?_eq_none.mp read) b hb (by simp [ChoiceMatching.near])))
      | some _ => rfl
  have equivalent : ChoiceMatching.label table pool a = ChoiceMatching.label table pool b ↔
      ChoicePath.compatible table a.2 b.2 = false := by
    rw [labelEq]
    have distinct : a ≠ b := fun eq => apart (congrArg Prod.fst eq)
    simp [Share,distinct,ChoiceMatching.conflict,apart]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,←not_iff_not]
  simpa only [Bool.not_eq_true,not_not] using equivalent.symm

private def demandedEquations (f : ParityCNF) : List Eqn :=
  ((Fundamental.prepare f).1).filter needsZero

private def menu (f : ParityCNF) (r : Eqn) : Clause Nat :=
  (demand r).filter (ChoiceLeaf.feasible (labelFrame f))

private theorem choices_map (f : ParityCNF) :
    choices (Fundamental.prepare f) = (demandedEquations f).map (menu f) := by
  simp only [choices,demands,ChoiceLeaf.trim,demandedEquations,List.map_map,Function.comp_def]
  rfl

def pool (f : ParityCNF) : List Choice :=
  options (choices (Fundamental.prepare f)).zipIdx

private theorem choice_position {f : ParityCNF} {a : Choice} (used : a ∈ pool f) :
    ∃ h : a.1 < (demandedEquations f).length,
      a.2.2 = false ∧ a.2.1 ∈ (demandedEquations f)[a.1].vars ∧ LiveOption f a.2.1 := by
  obtain ⟨d,listed,takes⟩ := List.mem_flatMap.mp used
  obtain ⟨l,inMenu,rfl⟩ := List.mem_map.mp takes
  obtain ⟨bound,read⟩ := ChoiceMatching.read_zip listed
  have index : d.2 < (demandedEquations f).length := by
    simpa [choices_map f] using bound
  have mapped := List.mem_zipIdx_iff_getElem?.mp listed
  rw [choices_map f,List.getElem?_map,List.getElem?_eq_getElem index,Option.map_some] at mapped
  have inHere : l ∈ menu f (demandedEquations f)[d.2] := by
    rw [Option.some.inj mapped]
    exact inMenu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_filter.mp inHere).1
  refine ⟨index,rfl,hv,?_⟩
  exact List.mem_flatten.mpr ⟨d.1,read ▸ List.getElem_mem bound,inMenu⟩

private theorem independent_rows {f : ParityCNF} (admit : ready (Fundamental.prepare f) = true) :
    (demandedEquations f).Pairwise (fun r s => r.vars.Disjoint s.vars) := by
  have separateH : (((Fundamental.prepare f).1).flatMap AffineEquation.vars).Nodup :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp admit).1
  exact (List.nodup_flatMap.mp separateH).2.filter _

private theorem positions_disjoint {f : ParityCNF} (admit : ready (Fundamental.prepare f) = true)
    {i j : Nat} (hi : i < (demandedEquations f).length) (hj : j < (demandedEquations f).length)
    (different : i ≠ j) : (demandedEquations f)[i].vars.Disjoint (demandedEquations f)[j].vars := by
  have records := List.pairwise_iff_getElem.mp (independent_rows admit)
  rcases lt_or_gt_of_ne different with less | greater
  · exact records i j hi hj less
  · exact (records j i hj hi greater).symm

theorem live_of_choice {f : ParityCNF} {a : Choice} (used : a ∈ pool f) : LiveOption f a.2.1 := by
  obtain ⟨_,_,_,live⟩ := choice_position used
  exact live

theorem menu_nodup {f : ParityCNF} (admit : ready (Fundamental.prepare f) = true)
    {r : Clause Nat} (used : r ∈ choices (Fundamental.prepare f)) : r.Nodup := by
  rw [choices_map f] at used
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
  have separateH : (((Fundamental.prepare f).1).flatMap AffineEquation.vars).Nodup :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp admit).1
  have nd := (List.nodup_flatMap.mp separateH).1 e (List.mem_filter.mp he).1
  exact (nd.map (fun _ _ equal => congrArg Prod.fst equal)).filter _

theorem port_injective {f : ParityCNF} (admit : ready (Fundamental.prepare f) = true)
    {a b : Choice} (ha : a ∈ pool f) (hb : b ∈ pool f) (same : a.2.1 = b.2.1) : a = b := by
  obtain ⟨i,signA,usedA,_⟩ := choice_position ha
  obtain ⟨j,signB,usedB,_⟩ := choice_position hb
  have rows : a.1 = b.1 := by
    by_contra apart
    exact positions_disjoint admit i j apart usedA (same ▸ usedB)
  exact Prod.ext rows (Prod.ext same (signA.trans signB.symm))

theorem clash_of_conflict {f : ParityCNF} (admit : ready (Fundamental.prepare f) = true)
    {a b : Choice} (ha : a ∈ pool f) (hb : b ∈ pool f)
    (edge : ChoiceMatching.conflict (labelFrame f) a b = true) : Clash f a.2.1 b.2.1 := by
  obtain ⟨i,signA,usedA,liveA⟩ := choice_position ha
  obtain ⟨j,signB,usedB,liveB⟩ := choice_position hb
  have apart : a.1 ≠ b.1 := bne_iff_ne.mp (Bool.and_eq_true_iff.mp edge).1
  have wrong := (Bool.and_eq_true_iff.mp edge).2
  rw [Bool.not_eq_true'] at wrong
  have bad : ChoicePath.compatible (labelFrame f) (a.2.1,false) (b.2.1,false) = false := by
    have left : (a.2.1,false) = a.2 := Prod.ext rfl signA.symm
    have right : (b.2.1,false) = b.2 := Prod.ext rfl signB.symm
    simpa only [left,right] using wrong
  refine ⟨liveA,liveB,bad,_,?_,_,?_,?_,usedA,usedB⟩
  · exact (List.mem_filter.mp (List.getElem_mem i)).1
  · exact (List.mem_filter.mp (List.getElem_mem j)).1
  · intro same
    exact positions_disjoint admit i j apart usedA (same ▸ usedA)

private theorem pair_unique {f : ParityCNF} (admit : ready (Fundamental.prepare f) = true)
    (components : PairComponents f) : UniqueNeighbor (labelFrame f) (pool f) := by
  intro a ha b hb c hc ab ac
  by_contra different
  have first := clash_of_conflict admit ha hb ab
  have second := clash_of_conflict admit ha hc ac
  obtain ⟨names,limit,contained⟩ := components _ first.1
  have abNe : a.2.1 ≠ b.2.1 := fun eq =>
    (bne_iff_ne.mp (Bool.and_eq_true_iff.mp ab).1) (congrArg Prod.fst (port_injective admit ha hb eq))
  have acNe : a.2.1 ≠ c.2.1 := fun eq =>
    (bne_iff_ne.mp (Bool.and_eq_true_iff.mp ac).1) (congrArg Prod.fst (port_injective admit ha hc eq))
  have bcNe : b.2.1 ≠ c.2.1 := fun eq => different (port_injective admit hb hc eq)
  have large : ({a.2.1,b.2.1,c.2.1} : Finset Nat).card = 3 := by simp [abNe,acNe,bcNe]
  have sub : ({a.2.1,b.2.1,c.2.1} : Finset Nat) ⊆ names.toFinset := by
    intro x seen
    simp only [Finset.mem_insert,Finset.mem_singleton] at seen
    rcases seen with rfl | rfl | rfl
    · exact List.mem_toFinset.mpr (contained _ (.refl _))
    · exact List.mem_toFinset.mpr (contained _ (.rel _ _ first))
    · exact List.mem_toFinset.mpr (contained _ (.rel _ _ second))
  have card := (Finset.card_le_card sub).trans (List.toFinset_card_le names)
  omega

theorem pairComponents_matching {f : ParityCNF} (shape : Shape f)
    (admit : ready (Fundamental.prepare f) = true) (components : PairComponents f) :
    ∃ b, specialize f = some b := by
  have good := ChoiceMatching.discovers_scheme (scheme_of_unique (pair_unique admit components))
  have shapeB := (shapeCheck_exact _).mpr shape
  unfold specialize solve ChoiceMatching.attempt ChoiceMatching.checked
  simp [shapeB,admit,←show (Fundamental.prepare f).2 = labelFrame f from rfl,pool] at good ⊢
  simp [good]

def decidePairs (f : ParityCNF) : Bool := (specialize f).getD false

theorem decidePairs_exact {f : ParityCNF} (shape : Shape f)
    (admit : ready (Fundamental.prepare f) = true) (components : PairComponents f) :
    decidePairs f = true ↔ ∃ a, parityEval f a = true := by
  obtain ⟨b,hit⟩ := pairComponents_matching shape admit components
  simpa [decidePairs,hit] using specialize_exact hit

theorem decidePairs_poly : ComputableInPolyTime decidePairs encParityCNF encBool := by
  exact optionGetDWithInput specialize_poly (const false)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded

import ResidualWidePairMatchingFrame

/-! Recover the binary components from the clauses themselves. A three-way
failure of conflict transitivity is the only reason for direct abstention
when wide rows meet each component at most once. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame

open Cslib.Logic.PL DistinctSupports
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (wideRows)
open TwoWideBinaryClosure.Cached (Lit letters letters_mem)
open OneRowAbsorption (seed_model_iff)
open ChoiceMatching.Relations (Edge)
open ChoiceMatching.Relations.Capacity (WedgeClosed)

set_option maxHeartbeats 2150000

theorem same_row_of_shared_name {t : CNF Nat} (shape : Shape t)
    {r s : Clause Nat} (hr : r ∈ t) (hs : s ∈ t) {v : Nat}
    (vr : v ∈ support r) (vs : v ∈ support s) : r = s := by
  by_contra apart
  exact Finset.disjoint_left.mp (shape.separate r hr s hs apart) vr vs

theorem joint_neighbor_unique {t : CNF Nat} (shape : Shape t) {a b c : Lit}
    (left : JointClause t a b) (right : JointClause t a c) : b = c := by
  obtain ⟨ab,r,hr,ar,br⟩ := left
  obtain ⟨ac,s,hs,as_,cs⟩ := right
  have eq : r = s := same_row_of_shared_name shape hr hs
    (support_mem.mpr ⟨a.negate,ar,rfl⟩) (support_mem.mpr ⟨a.negate,as_,rfl⟩)
  subst s
  obtain ⟨x,y,rfl,_⟩ := shape.endpoints r hr
  have notB : a.negate ≠ b.negate := fun eq =>
    ab (show a.negate.1 = b.negate.1 from congrArg Prod.fst eq)
  have notC : a.negate ≠ c.negate := fun eq =>
    ac (show a.negate.1 = c.negate.1 from congrArg Prod.fst eq)
  have same : b.negate = c.negate := by
    rcases List.mem_pair.mp ar with ax | ay <;>
      rcases List.mem_pair.mp br with bx | by_ <;> rcases List.mem_pair.mp cs with cx | cy
    all_goals first
      | exact bx.trans cx.symm
      | exact by_.trans cy.symm
      | exact (notB (ax.trans bx.symm)).elim
      | exact (notB (ay.trans by_.symm)).elim
      | exact (notC (ax.trans cx.symm)).elim
      | exact (notC (ay.trans cy.symm)).elim
  simpa using congrArg Std.Sat.Literal.negate same

private theorem mixed_no_triangle {t : CNF Nat} (shape : Shape t) {a b c : Lit}
    (ab : a = b.negate) (ac : JointClause t a c) : ¬ Conflict t b c := by
  have names := (opposite_exact a b).mp ab
  rintro (bc | bc)
  · exact ac.1 (names.1.trans ((opposite_exact b c).mp bc).1)
  · have flipped : JointClause t c a := by
      obtain ⟨apart,r,hr,ha,hc⟩ := ac
      exact ⟨apart.symm,r,hr,hc,ha⟩
    have flipped' : JointClause t c b := by
      obtain ⟨apart,r,hr,hb,hc⟩ := bc
      exact ⟨apart.symm,r,hr,hc,hb⟩
    exact names.2 (congrArg Prod.snd (joint_neighbor_unique shape flipped flipped'))

theorem conflict_triangle_free {t : CNF Nat} (shape : Shape t) {a b c : Lit}
    (ab : Conflict t a b) (ac : Conflict t a c) : ¬ Conflict t b c := by
  rcases ab with ab | ab <;> rcases ac with ac | ac
  · have eq : b = c := by simpa using congrArg Std.Sat.Literal.negate (ab.symm.trans ac)
    subst c
    exact conflict_irrefl t b
  · exact mixed_no_triangle shape ab ac
  · exact fun bc => mixed_no_triangle shape ac ab (conflict_symm bc)
  · obtain rfl := joint_neighbor_unique shape ab ac
    exact conflict_irrefl t b

private theorem support_test (v : Nat) (r : Clause Nat) :
    (r.map Prod.fst).contains v = true ↔ v ∈ support r := by
  simp [DistinctSupports.support]

def containing (t : CNF Nat) (v : Nat) : Option (Clause Nat) :=
  t.find? fun r => (r.map Prod.fst).contains v

def classOf (t : CNF Nat) (v : Nat) : Nat :=
  match containing t v with
  | none => v
  | some r => (r.headD (0,false)).1

private theorem containing_eq {t : CNF Nat} (shape : Shape t)
    {r : Clause Nat} (hr : r ∈ t) {v : Nat} (inside : v ∈ support r) :
    containing t v = some r := by
  cases eq : containing t v with
  | none => exact ((List.find?_eq_none.mp eq) r hr ((support_test v r).mpr inside)).elim
  | some q =>
    have listed := List.mem_of_find?_eq_some eq
    have carries := (support_test v q).mp (List.find?_some (p := fun c : Clause Nat => (c.map Prod.fst).contains v) (l := t) eq)
    rw [same_row_of_shared_name shape listed hr carries inside]

private theorem origin {t : CNF Nat} (shape : Shape t) (v : Nat) :
    (classOf t v = v ∧ ∀ r ∈ t,v ∉ support r) ∨
      ∃ r ∈ t,v ∈ support r ∧ classOf t v ∈ support r := by
  cases eq : containing t v with
  | none =>
    refine .inl ⟨by simp [classOf,eq],fun r hr inside => ?_⟩
    exact (List.find?_eq_none.mp eq) r hr ((support_test v r).mpr inside)
  | some r =>
    have hr := List.mem_of_find?_eq_some eq
    have names := (support_test v r).mp (List.find?_some (p := fun c : Clause Nat => (c.map Prod.fst).contains v) (l := t) eq)
    refine .inr ⟨r,hr,names,?_⟩
    obtain ⟨x,y,rfl,_⟩ := shape.endpoints r hr
    simp only [classOf,eq,List.headD_cons]
    exact support_mem.mpr ⟨x,by simp,rfl⟩

theorem classOf_exact {t : CNF Nat} (shape : Shape t) (u v : Nat) :
    classOf t u = classOf t v ↔ u = v ∨ ∃ r ∈ t,u ∈ support r ∧ v ∈ support r := by
  constructor
  · intro equal
    rcases origin shape u with ⟨eu,hu⟩ | ⟨r,hr,ur,keyR⟩ <;>
      rcases origin shape v with ⟨ev,hv⟩ | ⟨s,hs,vs,keyS⟩
    · exact .inl (eu.symm.trans (equal.trans ev))
    · exact (hu s hs ((eu.symm.trans equal) ▸ keyS)).elim
    · exact (hv r hr ((equal.trans ev) ▸ keyR)).elim
    · have same := same_row_of_shared_name shape hr hs keyR (equal ▸ keyS)
      exact .inr ⟨r,hr,ur,same ▸ vs⟩
  · rintro (rfl | ⟨r,hr,ur,vr⟩)
    · rfl
    · simp [classOf,containing_eq shape hr ur,containing_eq shape hr vr]

theorem seed_edge_iff {f : CNF Nat} (shape : Shape (base f)) {l r : Lit}
    (hl : l ∈ letters (wideRows f)) (hr : r ∈ letters (wideRows f)) :
    (l,r) ∈ (prepare f).2.2 ↔ ¬ Conflict (base f) l r := by
  rw [seed_model_iff]
  have equivalence : (∃ a,(base f).eval a = true ∧ a l.1 = l.2 ∧ a r.1 = r.2) ↔
      Extends (base f) [l,r] := by
    simp only [Extends,Tracks,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  simp only [hl,hr,true_and,equivalence,pair_extends_iff shape]

theorem seed_compatible_iff {f : CNF Nat} (shape : Shape (base f)) {l r : Lit}
    (hl : l ∈ letters (wideRows f)) (hr : r ∈ letters (wideRows f)) (i j : Nat) :
    compat (prepare f).2.2 (i,l) (j,r) = true ↔ ¬ Conflict (base f) l r := by
  simp only [compat,Bool.and_eq_true,List.contains_iff_mem,seed_edge_iff shape hl hr,seed_edge_iff shape hr hl]
  exact ⟨And.left,fun h => ⟨h,fun no => h (conflict_symm no)⟩⟩

def Obstruction (t : CNF Nat) (rows : CNF Nat) : Prop :=
  ∃ a ∈ ChoicePair.options rows.zipIdx, ∃ b ∈ ChoicePair.options rows.zipIdx,
    ∃ c ∈ ChoicePair.options rows.zipIdx,
      a.1 ≠ b.1 ∧ b.1 ≠ c.1 ∧ a.1 ≠ c.1 ∧ Conflict t a.2 b.2 ∧ Conflict t b.2 c.2

private theorem option_literal {rows : CNF Nat} {a : ChoicePair.Choice}
    (used : a ∈ ChoicePair.options rows.zipIdx) : a.2 ∈ letters rows := by
  obtain ⟨r,hr,placed⟩ := List.mem_flatMap.mp used
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp placed
  obtain ⟨sz,row⟩ := ChoiceMatching.read_zip hr
  exact letters_mem.mpr ⟨r.1,row ▸ List.getElem_mem sz,hl⟩

theorem allocation_edge_iff {f : CNF Nat} (shape : Shape (base f))
    {a b : ChoicePair.Choice} (ha : a ∈ ChoicePair.options (wideRows f).zipIdx)
    (hb : b ∈ ChoicePair.options (wideRows f).zipIdx) :
    Edge (compat (prepare f).2.2) a b ↔ a.1 ≠ b.1 ∧ Conflict (base f) a.2 b.2 := by
  classical
  rcases a with ⟨i,l⟩
  rcases b with ⟨j,r⟩
  change (i != j && !compat (prepare f).2.2 (i,l) (j,r)) = true ↔ _
  rw [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',Bool.eq_false_iff]
  have namedL : l ∈ letters (wideRows f) := option_literal ha
  have namedR : r ∈ letters (wideRows f) := option_literal hb
  change i ≠ j ∧ (¬ compat (prepare f).2.2 (i,l) (j,r) = true) ↔ _
  rw [not_congr (seed_compatible_iff shape namedL namedR i j),not_not]

theorem inspect_declines_iff {f : CNF Nat} (shape : Shape (base f))
    (menus : Menus (wideRows f) (classOf (base f))) :
    inspect f = none ↔ Obstruction (base f) (wideRows f) := by
  classical
  have live : (base f).Satisfiable := by
    obtain ⟨a,model,_⟩ := extends_of_row_choices (pins := [])
      shape.separate (by simp [Consistent]) (fun r hr => by
        obtain ⟨x,y,rfl,_⟩ := shape.endpoints r hr
        exact ⟨x,by simp,by simp⟩)
    exact ⟨a,model⟩
  have independent (l : Lit) (hl : l ∈ letters (wideRows f))
      (r : Lit) (hr : r ∈ letters (wideRows f))
      (apart : classOf (base f) l.1 ≠ classOf (base f) r.1) : (l,r) ∈ (prepare f).2.2 := by
    apply (seed_edge_iff shape hl hr).mpr
    rintro (op | ⟨_,row,hrow,insideL,insideR⟩)
    · exact apart (congrArg (classOf (base f)) ((opposite_exact l r).mp op).1)
    · exact apart ((classOf_exact shape l.1 r.1).mpr (.inr ⟨row,hrow,
        support_mem.mpr ⟨l.negate,insideL,rfl⟩,support_mem.mpr ⟨r.negate,insideR,rfl⟩⟩))
  have diagonal (l : Lit) (hl : l ∈ letters (wideRows f)) : (l,l) ∈ (prepare f).2.2 :=
    (seed_edge_iff shape hl hl).mpr (conflict_irrefl _ _)
  have sparse : TriangleFree (prepare f).2.2 (wideRows f) := by
    intro a ha b hb c hc ab ac
    have noAB := (not_congr (seed_compatible_iff shape ha hb 0 0)).mp (Bool.eq_false_iff.mp ab)
    have noAC := (not_congr (seed_compatible_iff shape ha hc 0 0)).mp (Bool.eq_false_iff.mp ac)
    exact (seed_compatible_iff shape hb hc 0 0).mpr (conflict_triangle_free shape (not_not.mp noAB) (not_not.mp noAC))
  rw [inspect_declines_iff_of_separation menus live independent diagonal sparse]
  constructor
  · intro bad
    unfold WedgeClosed at bad
    push Not at bad
    obtain ⟨a,b,c,ha,hb,hc,ab,bc,ac,_⟩ := bad
    have first := (allocation_edge_iff shape ha hb).mp ab
    have second := (allocation_edge_iff shape hb hc).mp bc
    exact ⟨a,ha,b,hb,c,hc,first.1,second.1,ac,first.2,second.2⟩
  · rintro ⟨a,ha,b,hb,c,hc,ab,bc,ac,left,right⟩ closed
    have clash := closed ha hb hc ((allocation_edge_iff shape ha hb).mpr ⟨ab,left⟩)
      ((allocation_edge_iff shape hb hc).mpr ⟨bc,right⟩) ac
    exact conflict_triangle_free shape (conflict_symm left) right
      ((allocation_edge_iff shape ha hc).mp clash).2

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame


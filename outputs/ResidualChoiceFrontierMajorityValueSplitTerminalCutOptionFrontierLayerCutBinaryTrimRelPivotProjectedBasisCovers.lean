import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedBoardBasis
import ResidualScopeGuardImplicationTable

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.BasisCovers

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Path)

set_option maxHeartbeats 700000

abbrev Lit := Std.Sat.Literal Nat
abbrev Row := Cslib.Logic.PL.Clause Nat

private theorem cancel_negate (l : Lit) : l.negate.negate = l := by
  rcases l with ⟨v,b⟩
  cases b <;> rfl

def Free (f : CNF Nat) : Prop :=
  ∀ l : Lit, ∃ a, f.eval a = true ∧ a l.1 = l.2

def Antisymmetric (f : CNF Nat) : Prop :=
  ∀ {l r : Lit}, GuardAnchorOrder.Precedes f l r → GuardAnchorOrder.Precedes f r l → l = r

def Cover (f : CNF Nat) (l r : Lit) : Prop :=
  l ≠ r ∧ GuardAnchorOrder.Precedes f l r ∧
    ∀ m : Lit, GuardAnchorOrder.Precedes f l m → GuardAnchorOrder.Precedes f m r → m = l ∨ m = r

private theorem path_precedes {f : CNF Nat} {l r : Lit} (p : Path f l r) :
    GuardAnchorOrder.Precedes f l r :=
  fun _ ok yes => beq_iff_eq.mpr (CNF.eval_of_reach ok p (beq_iff_eq.mp yes))

private theorem no_opposite {f : CNF Nat} (free : Free f) (l : Lit) : ¬ Path f l l.negate := by
  intro route
  obtain ⟨a,model,yes⟩ := free l
  exact (holds_negate a l).mp (CNF.eval_of_reach model route yes) yes

theorem precedes_eq_path {f : CNF Nat} (width : BinaryBasis.Binary f) (free : Free f) (l r : Lit) :
    GuardAnchorOrder.Precedes f l r ↔ Path f l r := by
  rw [← GuardImplicationTable.precedes_exact width]
  simp only [GuardImplicationTable.precedes,GuardImplicationTable.build,Bool.or_eq_true,
    GuardImplicationTable.path_exact,GuardImplicationTable.conflict_exact width]
  have live : f.Satisfiable := by
    obtain ⟨a,model,_⟩ := free l
    exact ⟨a,model⟩
  have safeR : ¬ Path f r.negate r := by simpa only [cancel_negate] using no_opposite free r.negate
  simp [live,no_opposite free l,safeR]

private theorem cover_edge {f : CNF Nat} {l r : Lit} (p : Path f l r) (c : Cover f l r) :
    f.Implies l r := by
  induction p with
  | refl => exact (c.1 rfl).elim
  | @tail m r pre arc ih =>
    rcases c.2.2 m (path_precedes pre) (path_precedes (.single arc)) with eq | eq
    · subst m
      exact arc
    · subst m
      exact ih c

private theorem retained_path {f g : CNF Nat} {l r : Lit} (p : Path f l r)
    (allowed : ∀ u v, Path f l u → Path f v r → f.Implies u v → g.Implies u v) :
    Path g l r := by
  induction p with
  | refl => exact .refl
  | tail pre arc ih =>
    exact (ih (fun u v h k a => allowed u v h (k.tail arc) a)).tail
      (allowed _ _ pre .refl arc)

private theorem row_if_edge {f : CNF Nat} {c : Row} {l r : Lit}
    (width : BinaryBasis.Binary f) (free : Free f) (lc : c ∈ f)
    (first : l.negate ∈ c) (last : r ∈ c) (within : ∀ q ∈ c,q = l.negate ∨ q = r) :
    c = [l.negate,r] ∨ c = [r,l.negate] := by
  have apart : l.negate ≠ r := by
    intro same
    subst r
    obtain ⟨a,model,yes⟩ := free l
    obtain ⟨m,listed,test⟩ := (Clause.eval_eq_true_iff a c).mp ((CNF.eval_eq_true_iff ..).mp model c lc)
    have equal := (within m listed).elim id id
    exact (holds_negate a l).mp (equal ▸ test) yes
  have small := width c lc
  rcases c with _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩
  · simp at first
  · simp only [List.mem_singleton] at first last
    exact (apart (first.trans last.symm)).elim
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at first last
    rcases first with h | h <;> rcases last with k | k
    · exact (apart (h.trans k.symm)).elim
    · exact Or.inl (by rw [h,k])
    · exact Or.inr (by rw [h,k])
    · exact (apart (h.trans k.symm)).elim
  · simp at small

private theorem edge_choices {c : Row} {l r u v : Lit}
    (shape : c = [l.negate,r] ∨ c = [r,l.negate])
    (first : u.negate ∈ c) (last : v ∈ c)
    (allowed : ∀ m ∈ c,m = u.negate ∨ m = v) (live : u.negate ≠ v) :
    (u = l ∧ v = r) ∨ (u = r.negate ∧ v = l.negate) := by
  have left : l.negate ∈ c := by rcases shape with h | h <;> simp [h]
  have right : r ∈ c := by rcases shape with h | h <;> simp [h]
  have different : l.negate ≠ r := by
    intro same
    have pair : u.negate = r ∧ v = r := by
      rcases shape with h | h <;> simpa [h,same] using And.intro first last
    exact live (pair.1.trans pair.2.symm)
  rcases allowed _ left with a | a <;> rcases allowed _ right with b | b
  · exact (different (a.trans b.symm)).elim
  · exact Or.inl ⟨by simpa only [cancel_negate] using (congrArg Std.Sat.Literal.negate a).symm,b.symm⟩
  · exact Or.inr ⟨by simpa only [cancel_negate] using (congrArg Std.Sat.Literal.negate b).symm,a.symm⟩
  · exact (different (a.trans b.symm)).elim

private theorem remove_when_between {f : CNF Nat} {c : Row} {l r m : Lit}
    (free : Free f) (anti : Antisymmetric f)
    (shape : c = [l.negate,r] ∨ c = [r,l.negate])
    (left : Path f l m) (right : Path f m r) (notLeft : m ≠ l) (notRight : m ≠ r) :
    Path (BinaryBasis.without f c) l r := by
  have pass {x y : Lit} (before : Path f l x) (after : Path f y r)
      (noDirect : ¬ (x = l ∧ y = r)) (arc : f.Implies x y) :
      (BinaryBasis.without f c).Implies x y := by
    obtain ⟨q,hq,hx,hy,both⟩ := arc
    by_cases neq : q ≠ c
    · exact ⟨q,BinaryBasis.mem_without.mpr ⟨hq,neq⟩,hx,hy,both⟩
    · have same : q = c := Decidable.byContradiction neq
      subst q
      have live : x.negate ≠ y := by
        intro eq
        exact no_opposite free x (eq ▸ Relation.ReflTransGen.single
          (show f.Implies x y from ⟨c,hq,hx,hy,both⟩))
      rcases edge_choices shape hx hy both live with direct | reverse
      · exact (noDirect direct).elim
      · obtain ⟨rfl,rfl⟩ := reverse
        exact (no_opposite free l (before.tail ⟨c,hq,hx,hy,both⟩)).elim
  apply Relation.ReflTransGen.trans (b := m)
  · apply retained_path left
    intro u v head tail edge
    refine pass head (tail.trans right) ?_ edge
    rintro ⟨_,rfl⟩
    exact notRight (anti (path_precedes right) (path_precedes tail))
  · apply retained_path right
    intro u v head tail edge
    refine pass (left.trans head) tail ?_ edge
    rintro ⟨rfl,_⟩
    exact notLeft (anti (path_precedes head) (path_precedes left))

private theorem listed_clause {a : Nat → Bool} {c : Row} {l r : Lit}
    (shape : c = [l.negate,r] ∨ c = [r,l.negate])
    (implies : Literal.eval a l = true → Literal.eval a r = true) : c.eval a = true := by
  have forward := (GuardAnchorOrder.edge_eval l r a).mpr implies
  change Cslib.Logic.PL.Clause.eval a [l.negate,r] = true at forward
  rcases shape with rfl | rfl
  · exact forward
  · simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.false_or] at forward ⊢
    rwa [Bool.or_comm]

theorem reduced_arc_iff_cover {f : CNF Nat} (width : BinaryBasis.Binary f)
    (free : Free f) (anti : Antisymmetric f) {l r : Lit} (different : l ≠ r) :
    (BinaryBasis.reduce f).Implies l r ↔ Cover f l r := by
  let g := BinaryBasis.reduce f
  have models (a : Nat → Bool) : g.eval a = f.eval a := BinaryBasis.reduce_eval f width a
  have eqOrder (x y : Lit) : GuardAnchorOrder.Precedes g x y ↔ GuardAnchorOrder.Precedes f x y := by
    simp only [GuardAnchorOrder.Precedes,models]
  have narrow : BinaryBasis.Binary g := fun c h => width c ((BinaryBasis.reduce_sublist f).subset h)
  have freeG : Free g := by simpa only [Free,models] using free
  have antiG : Antisymmetric g := fun h k => anti ((eqOrder ..).mp h) ((eqOrder ..).mp k)
  constructor
  · intro arc
    have imply := path_precedes (Relation.ReflTransGen.single arc)
    refine ⟨different,(eqOrder ..).mp imply,?_⟩
    intro m left right
    by_contra obstr
    have remLeft : m ≠ l := fun h => obstr (.inl h)
    have remRight : m ≠ r := fun h => obstr (.inr h)
    obtain ⟨c,present,head,last,within⟩ := arc
    have shape := row_if_edge narrow freeG present head last within
    have p := remove_when_between freeG antiG shape
      ((precedes_eq_path narrow freeG l m).mp ((eqOrder ..).mpr left))
      ((precedes_eq_path narrow freeG m r).mp ((eqOrder ..).mpr right)) remLeft remRight
    obtain ⟨a,model,miss⟩ := BinaryBasis.reduce_witness f width present
    have yes := listed_clause shape (path_precedes p a model)
    rw [miss] at yes
    contradiction
  · intro cover
    have newCover : Cover g l r := ⟨cover.1,(eqOrder ..).mpr cover.2.1,
      fun m h k => cover.2.2 m ((eqOrder ..).mp h) ((eqOrder ..).mp k)⟩
    exact cover_edge ((precedes_eq_path narrow freeG l r).mp newCover.2.1) newCover

theorem equivalent_bases_same_arcs {f g : CNF Nat} (widthF : BinaryBasis.Binary f)
    (widthG : BinaryBasis.Binary g) (free : Free f) (anti : Antisymmetric f)
    (models : ∀ a, f.eval a = true ↔ g.eval a = true) {l r : Lit} (ne : l ≠ r) :
    (BinaryBasis.reduce f).Implies l r ↔ (BinaryBasis.reduce g).Implies l r := by
  have same (x y : Lit) : GuardAnchorOrder.Precedes f x y ↔ GuardAnchorOrder.Precedes g x y :=
    ⟨fun h a ok => h a ((models a).mpr ok),fun h a ok => h a ((models a).mp ok)⟩
  have freeG : Free g := by
    intro x
    obtain ⟨a,h,on⟩ := free x
    exact ⟨a,(models a).mp h,on⟩
  have antiG : Antisymmetric g := fun h k => anti ((same ..).mpr h) ((same ..).mpr k)
  rw [reduced_arc_iff_cover widthF free anti ne,reduced_arc_iff_cover widthG freeG antiG ne]
  simp only [Cover,same]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.BasisCovers

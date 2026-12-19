import ResidualWidePairCapacitySeparation

/-! For a CNF of distinct-name triples, unconditioned capacity abstention
can be detected by the polarities of a single name in three clauses. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.Bare

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (wideRows denial)
open TwoWideBinaryClosure.Cached (Lit letters letters_mem Support)
open OneRowAbsorption (seed_model_iff ready)
open ChoiceMatching.Relations (Edge)
open ChoiceMatching.Relations.Capacity (WedgeClosed)

set_option maxHeartbeats 2000000

abbrev Pure (f : CNF Nat) : Prop := Menus f id

theorem base_empty {f : CNF Nat} (pure : Pure f) : base f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r seen
  have ⟨here,short⟩ := List.mem_filter.mp seen
  have sz := pure.width r here
  have small : r.length ≤ 2 := of_decide_eq_true short
  omega

theorem wide_eq_self {f : CNF Nat} (pure : Pure f) : wideRows f = f := by
  apply List.filter_eq_self.mpr
  intro r seen
  exact decide_eq_true (by rw [pure.width r seen]; decide)

theorem same_name_test {f : CNF Nat} (pure : Pure f) {a b : Lit}
    (ha : a ∈ letters f) (hb : b ∈ letters f) :
    (a,b) ∈ (prepare f).2.2 ↔ (a.1 = b.1 → a.2 = b.2) := by
  rw [seed_model_iff,wide_eq_self pure,base_empty pure]
  constructor
  · rintro ⟨_,_,g,_,left,right⟩ same
    exact left.symm.trans ((congrArg g same).trans right)
  · intro consistent
    refine ⟨ha,hb,Function.update (fun _ => b.2) a.1 a.2,by simp,by simp,?_⟩
    by_cases eq : b.1 = a.1
    · simp [eq,consistent eq.symm]
    · simp [Function.update_of_ne eq]

theorem same_name_compat {f : CNF Nat} (pure : Pure f) {a b : Lit}
    (ha : a ∈ letters f) (hb : b ∈ letters f) (i j : Nat) :
    compat (prepare f).2.2 (i,a) (j,b) = true ↔ (a.1 = b.1 → a.2 = b.2) := by
  simp only [compat,Bool.and_eq_true,List.contains_iff_mem,same_name_test pure ha hb,same_name_test pure hb ha]
  exact ⟨And.left,fun h => ⟨h,fun eq => (h eq.symm).symm⟩⟩

theorem absent_iff_opposite {f : CNF Nat} (pure : Pure f) {a b : Lit}
    (ha : a ∈ letters f) (hb : b ∈ letters f) :
    (a,b) ∉ (prepare f).2.2 ↔ a = b.negate := by
  rw [same_name_test pure ha hb,not_imp]
  rcases a with ⟨x,s⟩
  rcases b with ⟨y,t⟩
  cases s <;> cases t <;> simp [Std.Sat.Literal.negate]

private theorem independent {f : CNF Nat} (pure : Pure f) :
    ∀ l ∈ letters (wideRows f),∀ r ∈ letters (wideRows f), l.1 ≠ r.1 → (l,r) ∈ (prepare f).2.2 := by
  rw [wide_eq_self pure]
  intro l hl r hr apart
  exact (same_name_test pure hl hr).mpr fun same => (apart same).elim

theorem seed_fixed {f : CNF Nat} (pure : Pure f) : ready f = (prepare f).2.2 := by
  have menus : Menus (wideRows f) id := by simpa only [wide_eq_self pure] using pure
  exact seed_fixed_of_separation menus (independent pure)

private theorem triangle_free {f : CNF Nat} (pure : Pure f) :
    TriangleFree (prepare f).2.2 (wideRows f) := by
  rw [wide_eq_self pure]
  intro a ha b hb c hc ab ac
  have noLink {x y : Lit} (hx : x ∈ letters f) (hy : y ∈ letters f)
      (no : compat (prepare f).2.2 (0,x) (0,y) = false) : x = y.negate := by
    apply (absent_iff_opposite pure hx hy).mp
    intro used
    have yes := (same_name_compat pure hx hy 0 0).mpr ((same_name_test pure hx hy).mp used)
    exact Bool.false_ne_true (no.symm.trans yes)
  have eq : b = c := by
    have h := (noLink ha hb ab).symm.trans (noLink ha hc ac)
    simpa using congrArg Std.Sat.Literal.negate h
  exact (same_name_compat pure hb hc 0 0).mpr fun _ => congrArg Prod.snd eq

def OppositeWedge (f : CNF Nat) : Prop :=
  ∃ a ∈ ChoicePair.options f.zipIdx, ∃ b ∈ ChoicePair.options f.zipIdx,
    ∃ c ∈ ChoicePair.options f.zipIdx,
      a.1 ≠ b.1 ∧ b.1 ≠ c.1 ∧ a.1 ≠ c.1 ∧ a.2 = b.2.negate ∧ a.2 = c.2

private theorem option_literal {f : CNF Nat} {a : ChoicePair.Choice} (used : a ∈ ChoicePair.options f.zipIdx) :
    a.2 ∈ letters f := by
  obtain ⟨d,seen,more⟩ := List.mem_flatMap.mp used
  obtain ⟨l,inside,rfl⟩ := List.mem_map.mp more
  obtain ⟨size,row⟩ := ChoiceMatching.read_zip seen
  exact letters_mem.mpr ⟨_,row ▸ List.getElem_mem size,inside⟩

theorem allocation_edge {f : CNF Nat} (pure : Pure f) {a b : ChoicePair.Choice}
    (ha : a ∈ ChoicePair.options f.zipIdx) (hb : b ∈ ChoicePair.options f.zipIdx) :
    Edge (compat (prepare f).2.2) a b ↔ a.1 ≠ b.1 ∧ a.2 = b.2.negate := by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  change (i != j && !compat (prepare f).2.2 (i,a) (j,b)) = true ↔ _
  rw [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',Bool.eq_false_iff]
  have first : a ∈ letters f := option_literal ha
  have second : b ∈ letters f := option_literal hb
  change i ≠ j ∧ (¬ compat (prepare f).2.2 (i,a) (j,b) = true) ↔ i ≠ j ∧ a = b.negate
  rw [not_congr (same_name_compat pure first second i j),← same_name_test pure first second,
    absent_iff_opposite pure first second]

theorem inspect_declines_iff_opposite_wedge {f : CNF Nat} (pure : Pure f) :
    inspect f = none ↔ OppositeWedge f := by
  have menus : Menus (wideRows f) id := by simpa only [wide_eq_self pure] using pure
  have live : (base f).Satisfiable := ⟨fun _ => false,by simp [base_empty pure]⟩
  have self : ∀ l ∈ letters (wideRows f),(l,l) ∈ (prepare f).2.2 := by
    rw [wide_eq_self pure]
    exact fun l hl => (same_name_test pure hl hl).mpr fun _ => rfl
  rw [inspect_declines_iff_of_separation menus live (independent pure) self (triangle_free pure),
    wide_eq_self pure]
  constructor
  · intro fail
    classical
    unfold WedgeClosed at fail
    push Not at fail
    obtain ⟨a,b,c,ha,hb,hc,ab,bc,different,_⟩ := fail
    have left := (allocation_edge pure ha hb).mp ab
    have right := (allocation_edge pure hb hc).mp bc
    have eq : a.2 = c.2 := by
      rw [left.2,right.2]
      simp
    exact ⟨a,ha,b,hb,c,hc,left.1,right.1,different,left.2,eq⟩
  · rintro ⟨a,ha,b,hb,c,hc,ab,bc,ac,opposite,same⟩ closed
    have first := (allocation_edge pure ha hb).mpr ⟨ab,opposite⟩
    have flips : b.2 = c.2.negate := by
      rw [← same,opposite]
      simp
    have second := (allocation_edge pure hb hc).mpr ⟨bc,flips⟩
    have third := ((allocation_edge pure ha hc).mp (closed ha hb hc first second ac)).2
    rw [same] at third
    have impossible (l : Lit) : l ≠ l.negate := by
      rintro sameLit
      rcases l with ⟨v,s⟩
      cases s <;> simp [Std.Sat.Literal.negate] at sameLit
    exact impossible c.2 third

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.Bare


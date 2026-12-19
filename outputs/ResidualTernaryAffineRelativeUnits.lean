import ResidualTernaryAffinePatternInvariance

/-! On an affine slice a conflicting pair is either a dead row or two complementary relative units. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits

open Cslib.Logic.PL Cslib.Complexity Cslib.BitString
open PhaseJoin.AffineWidthTwo (mix3)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (choices choices_exact)

def LitLive (g : Equations) (l : Literal Nat) : Prop :=
  ∃ a : Assignment, g.Holds a ∧ l.eval a = true

def Dead (g : Equations) (r : Clause Nat) : Prop :=
  ∀ a : Assignment, g.Holds a → r.eval a = false

def UnitOn (g : Equations) (r : Clause Nat) (l : Literal Nat) : Prop :=
  LitLive g l ∧ ∀ a : Assignment, g.Holds a → r.eval a = l.eval a

def Opposite (g : Equations) (l m : Literal Nat) : Prop :=
  ∀ a : Assignment, g.Holds a → l.eval a = !(m.eval a)

private theorem eval_mix (l : Literal Nat) (a b c : Assignment) :
    l.eval (fun v => a v + b v + c v) = l.eval a + l.eval b + l.eval c := by
  obtain ⟨v,pol⟩ := l
  cases pol <;> cases ha : a v <;> cases hb : b v <;> cases hc : c v <;>
    simp [Cslib.Logic.PL.Literal.eval,ha,hb,hc] <;> decide

theorem live_pair_opposite {g : Equations} {l m : Literal Nat}
    (left : LitLive g l) (right : LitLive g m)
    (apart : ¬ ∃ a : Assignment, g.Holds a ∧ l.eval a = true ∧ m.eval a = true) :
    Opposite g l m := by
  obtain ⟨x,xModel,xL⟩ := left
  obtain ⟨y,yModel,yM⟩ := right
  have xM : m.eval x = false := Bool.eq_false_iff.mpr (fun yes => apart ⟨x,xModel,xL,yes⟩)
  have yL : l.eval y = false := Bool.eq_false_iff.mpr (fun yes => apart ⟨y,yModel,yes,yM⟩)
  intro z zModel
  cases hzL : l.eval z <;> cases hzM : m.eval z
  · exfalso
    apply apart
    refine ⟨fun v => x v + y v + z v,mix3 xModel yModel zModel,?_,?_⟩
    · rw [eval_mix,xL,yL,hzL]; decide
    · rw [eval_mix,xM,yM,hzM]; decide
  · rfl
  · rfl
  · exact (apart ⟨z,zModel,hzL,hzM⟩).elim

private theorem lit_to_row {r : Clause Nat} {l : Literal Nat} (used : l ∈ r)
    {a : Assignment} (yes : l.eval a = true) : r.eval a = true :=
  (Clause.eval_eq_true_iff ..).mpr ⟨l,used,(Literal.eval_eq_true_iff ..).mp yes⟩

private theorem live_lit_of_not_dead {g : Equations} {r : Clause Nat} (alive : ¬ Dead g r) :
    ∃ l ∈ r, LitLive g l := by
  unfold Dead at alive
  push Not at alive
  obtain ⟨a,model,yes⟩ := alive
  obtain ⟨l,used,lit⟩ := (Clause.eval_eq_true_iff ..).mp (Bool.eq_true_of_not_eq_false yes)
  exact ⟨l,used,a,model,(Literal.eval_eq_true_iff ..).mpr lit⟩

private theorem row_unit_of_opposing {g : Equations} {r s : Clause Nat} {l m : Literal Nat}
    (used : l ∈ r) (other : m ∈ s) (left : LitLive g l)
    (opposes : Opposite g l m)
    (apart : ¬ ∃ a : Assignment, g.Holds a ∧ r.eval a = true ∧ s.eval a = true) :
    UnitOn g r l := by
  refine ⟨left,?_⟩
  intro a model
  cases lit : l.eval a
  · have positive : m.eval a = true := by
      have relation := opposes a model
      cases next : m.eval a <;> simp_all
    exact Bool.eq_false_iff.mpr (fun yes => apart ⟨a,model,yes,lit_to_row other positive⟩)
  · exact lit_to_row used lit

theorem pair_characterization (g : Equations) (r s : Clause Nat) :
    pairTest g r s = true ↔ Dead g r ∨ Dead g s ∨
      ∃ l ∈ r, ∃ m ∈ s, UnitOn g r l ∧ UnitOn g s m ∧ Opposite g l m := by
  rw [pairTest_exact]
  constructor
  · intro apart
    by_cases first : Dead g r
    · exact .inl first
    by_cases second : Dead g s
    · exact .inr (.inl second)
    obtain ⟨l,used,left⟩ := live_lit_of_not_dead first
    obtain ⟨m,other,right⟩ := live_lit_of_not_dead second
    have opposites : Opposite g l m := live_pair_opposite left right (by
      rintro ⟨a,model,yes,also⟩
      exact apart ⟨a,model,lit_to_row used yes,lit_to_row other also⟩)
    have swapped : Opposite g m l := by
      intro a model
      have marks := opposites a model
      rw [marks,Bool.not_not]
    exact .inr (.inr ⟨l,used,m,other,row_unit_of_opposing used other left opposites apart,
      row_unit_of_opposing other used right swapped (fun ⟨a,model,yes,also⟩ => apart ⟨a,model,also,yes⟩),
      opposites⟩)
  · rintro (dead | dead | ⟨l,_,m,_,left,right,opp⟩) ⟨a,model,yes,also⟩
    · exact Bool.noConfusion ((dead a model).symm.trans yes)
    · exact Bool.noConfusion ((dead a model).symm.trans also)
    · have lpos := (left.2 a model).symm.trans yes
      have mpos := (right.2 a model).symm.trans also
      have clash := opp a model
      rw [lpos,mpos] at clash
      contradiction

theorem covered_characterization (f : Form) (g : Equations) :
    covered f g = true ↔ (¬ ∃ a : Assignment, g.Holds a) ∨ (∃ r ∈ f, Dead g r) ∨
      ∃ r ∈ f, ∃ s ∈ f, ∃ l ∈ r, ∃ m ∈ s, UnitOn g r l ∧ UnitOn g s m ∧ Opposite g l m := by
  rw [covered_exact]
  constructor
  · rintro (empty | ⟨r,hr,s,hs,none⟩)
    · exact .inl empty
    · rcases (pair_characterization g r s).mp ((pairTest_exact g r s).mpr none) with dead | dead | units
      · exact .inr (.inl ⟨r,hr,dead⟩)
      · exact .inr (.inl ⟨s,hs,dead⟩)
      · exact .inr (.inr ⟨r,hr,s,hs,units⟩)
  · rintro (empty | ⟨r,hr,dead⟩ | ⟨r,hr,s,hs,units⟩)
    · exact .inl empty
    · exact .inr ⟨r,hr,r,hr,(pairTest_exact g r r).mp ((pair_characterization g r r).mpr (.inl dead))⟩
    · exact .inr ⟨r,hr,s,hs,(pairTest_exact g r s).mp ((pair_characterization g r s).mpr (.inr (.inr units)))⟩

/- One representative per row is enough. Test the chosen representative against each literal once. -/

local notation "litPin" => PhaseJoin.AffineClauseLearning.pin

def live (g : Equations) (l : Literal Nat) : Bool := XORSAT.solve (litPin l :: g)

def excludes (g : Equations) (l m : Literal Nat) : Bool :=
  !XORSAT.solve (litPin m :: litPin (l.1,!l.2) :: g)

def impossible : Eqn := ⟨[],true⟩

def summarize (g : Equations) (r : Clause Nat) : Equations :=
  match r.find? (live g) with
  | none => [impossible]
  | some l => if r.all (excludes g l) then [litPin l] else []

def units (g : Equations) (f : Form) : Equations := f.flatMap (summarize g)

def merged (f : Form) (g : Equations) : Bool := !XORSAT.solve (units g f ++ g)

theorem live_exact (g : Equations) (l : Literal Nat) : live g l = true ↔ LitLive g l := by
  rw [live,XORSAT.solve_eq_true_iff]
  simp only [XORSAT.Satisfiable, LitLive, AffineSystem.Holds, List.forall_mem_cons,
    PhaseJoin.AffineClauseLearning.pin_exact]
  exact exists_congr fun _ => and_comm

theorem excludes_exact (g : Equations) (l m : Literal Nat) : excludes g l m = true ↔
    ∀ a : Assignment, g.Holds a → m.eval a = true → l.eval a = true := by
  have no : excludes g l m = true ↔ ¬ XORSAT.Satisfiable (litPin m :: litPin (l.1,!l.2) :: g) := by
    simp [excludes,Bool.eq_false_iff,XORSAT.solve_eq_true_iff]
  rw [no]
  have flip (a : Assignment) : (litPin (l.1,!l.2)).Holds a ↔ l.eval a ≠ true := by
    rw [PhaseJoin.AffineClauseLearning.pin_exact]
    obtain ⟨v,b⟩ := l
    cases value : a v <;> cases b <;> simp [Literal.eval,value]
  simp only [XORSAT.Satisfiable, AffineSystem.Holds,List.forall_mem_cons,flip,
    PhaseJoin.AffineClauseLearning.pin_exact]
  constructor
  · intro h a model yes
    by_contra bad
    exact h ⟨a,yes,bad,model⟩
  · rintro h ⟨a,yes,bad,model⟩
    exact bad (h a model yes)

private theorem impossible_never (a : Assignment) : ¬ impossible.Holds a := by
  simp [impossible,AffineEquation.Holds,Bool.zero_eq_false]

private theorem find_none_dead {g : Equations} {r : Clause Nat} (no : r.find? (live g) = none) :
    Dead g r := by
  intro a model
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨l,seen,lit⟩ := (Clause.eval_eq_true_iff ..).mp yes
  exact (List.find?_eq_none.mp no l seen) ((live_exact g l).mpr
    ⟨a,model,(Literal.eval_eq_true_iff ..).mpr lit⟩)

private theorem find_some_live {g : Equations} {r : Clause Nat} {l : Literal Nat}
    (found : r.find? (live g) = some l) : LitLive g l :=
  (live_exact g l).mp (List.find?_some found)

private theorem all_excludes_of_unit {g : Equations} {r : Clause Nat} {l : Literal Nat}
    (unit : UnitOn g r l) : r.all (excludes g l) = true := by
  apply List.all_eq_true.mpr
  intro m hm
  apply (excludes_exact g l m).mpr
  intro a model yes
  exact (unit.2 a model).symm.trans (lit_to_row hm yes)

theorem summary_equiv {g : Equations} {r : Clause Nat} {a : Assignment}
    (model : g.Holds a) (kept : summarize g r ≠ []) :
    (summarize g r).Holds a ↔ r.eval a = true := by
  cases found : r.find? (live g) with
  | none =>
    simp only [summarize,found,AffineSystem.Holds,List.forall_mem_singleton,impossible_never,
      find_none_dead found a model,Bool.false_eq_true]
  | some l =>
    cases check : r.all (excludes g l)
    · exact (kept (by simp [summarize,found,check])).elim
    simp only [summarize,found,check,ite_true,AffineSystem.Holds,List.forall_mem_singleton,
      PhaseJoin.AffineClauseLearning.pin_exact]
    constructor
    · exact lit_to_row (List.mem_of_find?_eq_some found)
    · intro yes
      obtain ⟨m,used,atM⟩ := (Clause.eval_eq_true_iff ..).mp yes
      exact (excludes_exact g l m).mp (List.all_eq_true.mp check m used) a model
        ((Literal.eval_eq_true_iff ..).mpr atM)

theorem units_sound {g : Equations} {f : Form} {a : Assignment}
    (model : g.Holds a) (rows : f.eval a = true) : (units g f ++ g).Holds a := by
  apply (holds_append _ _ _).mpr
  refine ⟨fun e used => ?_,model⟩
  obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp used
  have nonempty : summarize g r ≠ [] := by intro eq; rw [eq] at he; exact List.not_mem_nil he
  exact ((summary_equiv model nonempty).mpr ((CNF.eval_eq_true_iff ..).mp rows r hr)) e he

theorem units_exact_if_all_kept {g : Equations} {f : Form}
    (kept : ∀ r ∈ f, summarize g r ≠ []) (a : Assignment) :
    (units g f ++ g).Holds a ↔ g.Holds a ∧ f.eval a = true := by
  constructor
  · intro model
    obtain ⟨learned,base⟩ := (holds_append _ _ _).mp model
    refine ⟨base,(CNF.eval_eq_true_iff ..).mpr fun r hr => (summary_equiv base (kept r hr)).mp ?_⟩
    exact fun e he => learned e (List.mem_flatMap.mpr ⟨r,hr,he⟩)
  · rintro ⟨model,rows⟩
    exact units_sound model rows

theorem merged_exact (f : Form) (g : Equations) :
    merged f g = true ↔ ¬ XORSAT.Satisfiable (units g f ++ g) := by
  simp [merged,Bool.eq_false_iff,XORSAT.solve_eq_true_iff]

theorem merged_sound {f : Form} {g : Equations} (hit : merged f g = true) :
    ¬ ∃ a : Assignment, g.Holds a ∧ f.eval a = true :=
  fun ⟨a,base,rows⟩ => (merged_exact f g).mp hit ⟨a,units_sound base rows⟩

private theorem found_rows_opposite {g : Equations} {r s : Clause Nat} {l m : Literal Nat}
    (first : r.find? (live g) = some l) (second : s.find? (live g) = some m)
    (apart : ¬ ∃ a : Assignment, g.Holds a ∧ r.eval a = true ∧ s.eval a = true) :
    summarize g r = [litPin l] ∧ summarize g s = [litPin m] ∧ Opposite g l m := by
  have used := List.mem_of_find?_eq_some first
  have other := List.mem_of_find?_eq_some second
  have left := find_some_live first
  have right := find_some_live second
  have rel := live_pair_opposite left right (by
    rintro ⟨a,model,yes,also⟩
    exact apart ⟨a,model,lit_to_row used yes,lit_to_row other also⟩)
  have swapped : Opposite g m l := by
    intro a model
    rw [rel a model,Bool.not_not]
  have unitL := row_unit_of_opposing used other left rel apart
  have unitR := row_unit_of_opposing other used right swapped
    (fun ⟨a,model,yes,also⟩ => apart ⟨a,model,also,yes⟩)
  exact ⟨by simp [summarize,first,all_excludes_of_unit unitL],
    by simp [summarize,second,all_excludes_of_unit unitR],rel⟩

theorem merged_dominates (f : Form) (g : Equations) (coveredBefore : covered f g = true) :
    merged f g = true := by
  apply (merged_exact f g).mpr
  rintro ⟨a,model⟩
  obtain ⟨learned,base⟩ := (holds_append _ _ _).mp model
  have fromRow (r : Clause Nat) (hr : r ∈ f) : (summarize g r).Holds a :=
    fun e he => learned e (List.mem_flatMap.mpr ⟨r,hr,he⟩)
  have found (r : Clause Nat) (hr : r ∈ f) : ∃ l, r.find? (live g) = some l := by
    cases h : r.find? (live g) with
    | none =>
      have : impossible.Holds a := fromRow r hr impossible (by simp [summarize,h])
      exact (impossible_never a this).elim
    | some l => exact ⟨l,rfl⟩
  rcases (covered_exact _ _).mp coveredBefore with empty | ⟨r,hr,s,hs,apart⟩
  · exact empty ⟨a,base⟩
  obtain ⟨l,left⟩ := found r hr
  obtain ⟨m,right⟩ := found s hs
  obtain ⟨unitL,unitR,opp⟩ := found_rows_opposite left right apart
  have first : l.eval a = true := (PhaseJoin.AffineClauseLearning.pin_exact ..).mp
    (fromRow r hr _ (by simp [unitL]))
  have second : m.eval a = true := (PhaseJoin.AffineClauseLearning.pin_exact ..).mp
    (fromRow s hs _ (by simp [unitR]))
  have clash := opp a base
  rw [first,second] at clash
  contradiction

theorem summary_size (g : Equations) (r : Clause Nat) : (summarize g r).length ≤ 1 := by
  unfold summarize
  split <;> (try split) <;> simp

theorem units_size (g : Equations) (f : Form) : (units g f).length ≤ f.length := by
  induction f with
  | nil => simp [units]
  | cons r rest ih =>
    have one := summary_size g r
    change (summarize g r ++ units g rest).length ≤ (r :: rest).length
    simp only [List.length_append,List.length_cons]
    omega

/-- The first matching scan examines at most every literal. The second examines at most
every literal again when a representative exists. This bounds calls of both kinds. -/
def queryBudget (f : Form) : Nat := 2 * (f.flatMap id).length + 1

theorem queryBudget_width_three {f : Form} (width : ∀ r ∈ f, r.length ≤ 3) :
    queryBudget f ≤ 6 * f.length + 1 := by
  have copies : (f.flatMap id).length ≤ 3 * f.length := by
    induction f with
    | nil => simp
    | cons r tail ih =>
      have row := width r (by simp)
      have rest := ih (fun s hs => width s (List.mem_cons_of_mem _ hs))
      simp only [List.flatMap_cons,id_eq,List.length_append,List.length_cons]
      omega
  unfold queryBudget
  omega

/-- Substitute the joint test at the observation point used by the earlier learning rule. -/
def inspectMerged (ctx : Context) (e : Eqn) : Bool :=
  (choices e.vars.length).all fun w =>
    wordParity w == e.rhs || merged ctx.2 (pins e.vars w ++ ctx.1)

theorem inspectMerged_dominates {ctx : Context} {e : Eqn} (hit : inspect ctx e = true) :
    inspectMerged ctx e = true := by
  unfold inspectMerged
  apply List.all_eq_true.mpr
  intro w hw
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hit w hw) with good | bad
  · exact Bool.or_eq_true_iff.mpr (.inl good)
  · exact Bool.or_eq_true_iff.mpr (.inr (merged_dominates _ _ bad))

theorem inspectMerged_sound {ctx : Context} {e : Eqn} (width : e.vars.length ≤ 3)
    (hit : inspectMerged ctx e = true) {a : Assignment} (base : ctx.1.Holds a)
    (rows : ctx.2.eval a = true) : e.Holds a := by
  by_contra fail
  let w := e.vars.map a
  have why : wordParity w ≠ e.rhs := by
    simpa only [w,wordParity_eq_sum,AffineEquation.Holds] using fail
  have seen : w ∈ choices e.vars.length := (choices_exact width w).mpr (List.length_map _)
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hit w seen) with yes | conflict
  · exact why (beq_iff_eq.mp yes)
  · have agrees := (pins_exact e.vars w (List.length_map _) a).mpr rfl
    exact merged_sound conflict ⟨a,(holds_append _ _ _).mpr ⟨agrees,base⟩,rows⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits

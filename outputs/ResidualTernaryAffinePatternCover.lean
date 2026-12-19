import ResidualTernaryGuardQuotientParityNative
import ResidualSharedXORPropagationNative
import ResidualPhaseRelativeBorderPortChainTablesNative

/-! Cover the excluded patterns of a short equation using a global affine frame. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.BitString
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (choices choices_exact choices_count)
open PhaseJoin.AffineWidthTwo (supports alternatives)

abbrev Word := List Bool
abbrev Context := Equations × Form

def pins (ns : Names) (w : Word) : Equations := (ns.zip w).map PhaseJoin.AffineClauseLearning.pin

theorem pins_exact (ns : Names) (w : Word) (len : w.length = ns.length) (a : Assignment) :
    (pins ns w).Holds a ↔ ns.map a = w := by
  induction ns generalizing w with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp len
    simp [pins,AffineSystem.Holds]
  | cons v ns ih =>
    cases w with
    | nil => simp at len
    | cons bit w =>
      have tail : w.length = ns.length := Nat.succ.inj len
      simp only [pins,List.zip_cons_cons,List.map_cons,AffineSystem.Holds,List.forall_mem_cons,
        PhaseJoin.AffineClauseLearning.pin_exact,Literal.eval_eq_true_iff,List.cons.injEq]
      exact and_congr_right fun _ => ih w tail

theorem holds_append (p q : Equations) (a : Assignment) : (p++q).Holds a ↔ p.Holds a ∧ q.Holds a := by
  simp only [AffineSystem.Holds,List.forall_mem_append]

def pairTest (g : Equations) (r s : Clause Nat) : Bool :=
  r.all (fun l => s.all fun m =>
    !XORSAT.solve (PhaseJoin.AffineClauseLearning.pin l :: PhaseJoin.AffineClauseLearning.pin m :: g))

theorem pairTest_exact (g : Equations) (r s : Clause Nat) : pairTest g r s = true ↔
    ¬ ∃ a : Assignment, g.Holds a ∧ r.eval a = true ∧ s.eval a = true := by
  let unit := PhaseJoin.AffineClauseLearning.pin
  have no (l m : Literal Nat) : (!XORSAT.solve (unit l :: unit m :: g)) = true ↔
      ¬ ∃ a : Assignment, a l.1 = l.2 ∧ a m.1 = m.2 ∧ g.Holds a := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    change (¬ XORSAT.solve (unit l :: unit m :: g) = true) ↔ _
    rw [XORSAT.solve_eq_true_iff]
    simp only [XORSAT.Satisfiable,AffineSystem.Holds,List.forall_mem_cons,unit,
      PhaseJoin.AffineClauseLearning.pin_exact,Literal.eval_eq_true_iff]
  simp only [pairTest,List.all_eq_true]
  constructor
  · rintro h ⟨a,board,left,right⟩
    obtain ⟨l,hl,lYes⟩ := (Clause.eval_eq_true_iff ..).mp left
    obtain ⟨m,hm,mYes⟩ := (Clause.eval_eq_true_iff ..).mp right
    exact (no l m).mp (h l hl m hm) ⟨a,lYes,mYes,board⟩
  · intro h l hl m hm
    apply (no l m).mpr
    rintro ⟨a,lYes,mYes,board⟩
    exact h ⟨a,board,(Clause.eval_eq_true_iff ..).mpr ⟨l,hl,lYes⟩,
      (Clause.eval_eq_true_iff ..).mpr ⟨m,hm,mYes⟩⟩

def pairs (f : Form) : List (Clause Nat × Clause Nat) := f.flatMap fun r => f.map (r,·)

theorem pairs_mem {f : Form} {r s : Clause Nat} : (r,s) ∈ pairs f ↔ r ∈ f ∧ s ∈ f := by
  simp [pairs,List.mem_flatMap,List.mem_map]

theorem pairs_count (f : Form) : (pairs f).length = f.length^2 := by simp [pairs,pow_two]

def covered (f : Form) (g : Equations) : Bool :=
  !XORSAT.solve g || (pairs f).any fun p => pairTest g p.1 p.2

theorem covered_exact (f : Form) (g : Equations) : covered f g = true ↔
    ¬ (∃ a : Assignment, g.Holds a) ∨
      ∃ r ∈ f, ∃ s ∈ f, ¬ ∃ a : Assignment, g.Holds a ∧ r.eval a = true ∧ s.eval a = true := by
  have no : (!XORSAT.solve g) = true ↔ ¬ ∃ a : Assignment, g.Holds a := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    change (¬ XORSAT.solve g = true) ↔ _
    rw [XORSAT.solve_eq_true_iff]
    rfl
  simp only [covered,Bool.or_eq_true,List.any_eq_true,no]
  apply or_congr_right
  constructor
  · rintro ⟨⟨r,s⟩,h,ok⟩
    obtain ⟨hr,hs⟩ := pairs_mem.mp h
    exact ⟨r,hr,s,hs,(pairTest_exact g r s).mp ok⟩
  · rintro ⟨r,hr,s,hs,ok⟩
    exact ⟨(r,s),pairs_mem.mpr ⟨hr,hs⟩,(pairTest_exact g r s).mpr ok⟩

def inspect (ctx : Context) (e : Eqn) : Bool :=
  (choices e.vars.length).all fun w =>
    wordParity w == e.rhs || covered ctx.2 (pins e.vars w ++ ctx.1)

theorem inspect_exact {ctx : Context} {e : Eqn} (width : e.vars.length ≤ 3) :
    inspect ctx e = true ↔
    ∀ w : Word, w.length = e.vars.length → wordParity w ≠ e.rhs →
      covered ctx.2 (pins e.vars w ++ ctx.1) = true := by
  simp only [inspect,List.all_eq_true,choices_exact width,Bool.or_eq_true,beq_iff_eq]
  constructor
  · intro h w hw wrong
    exact (h w hw).resolve_left wrong
  · intro h w hw
    by_cases equal : wordParity w = e.rhs
    · exact .inl equal
    · exact .inr (h w hw equal)

theorem inspect_sound {ctx : Context} {e : Eqn} (width : e.vars.length ≤ 3) (check : inspect ctx e = true)
    {a : Assignment} (g : ctx.1.Holds a) (f : ctx.2.eval a = true) : e.Holds a := by
  by_contra fail
  let w := e.vars.map a
  have len : w.length = e.vars.length := List.length_map _
  have wrong : wordParity w ≠ e.rhs := by simpa only [w,wordParity_eq_sum,AffineEquation.Holds] using fail
  have holds : (pins e.vars w ++ ctx.1).Holds a :=
    (holds_append _ _ _).mpr ⟨(pins_exact _ _ len _).mpr rfl,g⟩
  rcases (covered_exact _ _).mp ((inspect_exact width).mp check w len wrong) with dead | local'
  · exact dead ⟨a,holds⟩
  · obtain ⟨r,hr,s,hs,dead⟩ := local'
    exact dead ⟨a,holds,(CNF.eval_eq_true_iff ..).mp f _ hr,(CNF.eval_eq_true_iff ..).mp f _ hs⟩

def triples (ns : Names) : List Names :=
  ns.flatMap fun x => ns.flatMap fun y => ns.map fun z => [x,y,z]

def catalog (ns : Names) : Equations := ((supports ns) ++ triples ns).flatMap alternatives

theorem catalog_triple {ns : Names} {x y z : Nat} (hx : x ∈ ns) (hy : y ∈ ns) (hz : z ∈ ns) (p : Bool) :
    (AffineEquation.mk [x,y,z] p) ∈ catalog ns := by
  refine List.mem_flatMap.mpr ⟨[x,y,z],List.mem_append_right _
    (List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,List.mem_map_of_mem hz⟩⟩),?_⟩
  cases p <;> simp [alternatives]

theorem catalog_width {ns : Names} {e : Eqn} (used : e ∈ catalog ns) : e.vars.length ≤ 3 := by
  obtain ⟨vs,hvs,qe⟩ := List.mem_flatMap.mp used
  have eq : e.vars = vs := by
    simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at qe
    rcases qe with rfl | rfl <;> rfl
  rcases List.mem_append.mp hvs with small | wide
  · have row : (AffineEquation.mk vs false) ∈ AffineExchange.candidates ns :=
      List.mem_flatMap.mpr ⟨_,small,by simp [alternatives]⟩
    rw [eq]
    exact (candidates_short row).trans (by decide)
  · obtain ⟨_,_,first⟩ := List.mem_flatMap.mp wide
    obtain ⟨_,_,next⟩ := List.mem_flatMap.mp first
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp next
    simp [eq]

private theorem flat_count {α β : Type} (xs : List α) (make : α → List β) (n : Nat)
    (bound : ∀ x ∈ xs, (make x).length = n) : (xs.flatMap make).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp [List.flatMap_cons,List.length_append,bound x List.mem_cons_self,
      ih (fun y hy => bound y (List.mem_cons_of_mem _ hy)),Nat.add_mul,Nat.add_comm]

theorem catalog_count (ns : Names) : (catalog ns).length = 2*(1+ns.length+ns.length^2+ns.length^3) := by
  have p : (ns.flatMap fun x => ns.map fun y => [x,y]).length = ns.length*ns.length :=
    flat_count _ _ _ (fun _ _ => List.length_map _)
  have q : (triples ns).length = ns.length*(ns.length*ns.length) := flat_count _ _ _ (fun _ _ =>
    flat_count _ _ _ (fun _ _ => List.length_map _))
  unfold catalog
  rw [flat_count _ _ 2 (fun _ _ => rfl),List.length_append,q]
  simp only [supports,List.length_cons,List.length_append,List.length_map,p]
  ring

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover

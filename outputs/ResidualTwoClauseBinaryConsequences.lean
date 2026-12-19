import ResidualSeedDomainClauseClosure
import ResidualConsequenceClosureNative

/-! Two residual clauses can be queried jointly through a single binary implication table. -/
namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open BranchAgreement (Lit)
open ImplicationCover (Oracle check_model base base_width)

abbrev Rows := Clause Nat × Clause Nat
abbrev Query := CNF Nat × Rows

def full (p : Query) : CNF Nat := p.1 ++ [p.2.1,p.2.2]

def available (o : Oracle) (pins r : Clause Nat) : Clause Nat :=
  r.filter fun l => ProjectedPins.Shared.extend o l pins

def compatiblePair (o : Oracle) (r s : Clause Nat) : Bool :=
  r.any fun l => s.any (ProjectedPins.Shared.compatible o l)

def joint (o : Oracle) (pins : Clause Nat) (rows : Rows) : Bool :=
  ProjectedPins.Shared.check o pins &&
    compatiblePair o (available o pins rows.1) (available o pins rows.2)

def denial (r : Clause Nat) : Clause Nat := r.map Std.Sat.Literal.negate

def impliesRow (o : Oracle) (rows : Rows) (r : Clause Nat) : Bool :=
  !joint o (denial r) rows

def candidates (f : CNF Nat) : CNF Nat :=
  ConsequenceClosure.shortWords (GuardImplicationTable.vertices f) 2

def hull (p : Query) : CNF Nat :=
  let o := GuardImplicationTable.build p.1
  (candidates (full p)).filter (impliesRow o p.2)

private theorem fits_one {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) {pins : Clause Nat}
    {l : Lit} (live : ProjectedPins.Shared.check (GuardImplicationTable.build f) pins = true) :
    ProjectedPins.Shared.extend (GuardImplicationTable.build f) l pins = true ↔
      ∃ a, f.eval a = true ∧ ∀ q ∈ l::pins, a q.1 = q.2 := by
  have old : ProjectedPins.viable f pins = true := (ProjectedPins.Shared.pairwise_extend width _).symm.trans live
  rw [ProjectedPins.Shared.extend_exact width old,ProjectedPins.viable_exact width]

theorem compatible_from_model {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) {a : Nat → Bool}
    (model : f.eval a = true) {l m : Lit} (hasL : a l.1 = l.2) (hasM : a m.1 = m.2) :
    ProjectedPins.Shared.compatible (GuardImplicationTable.build f) l m = true := by
  have h : ProjectedPins.Shared.check (GuardImplicationTable.build f) [l,m] = true :=
    (check_model width _).mpr ⟨a,model,by
      intro q hq
      rcases List.mem_pair.mp hq with rfl | rfl
      · exact hasL
      · exact hasM⟩
  have all := (Bool.and_eq_true_iff.mp h).2
  exact List.all_eq_true.mp (List.all_eq_true.mp all l List.mem_cons_self) m (by simp)

theorem joint_exact {p : Query} (width : ∀ r ∈ p.1,r.length ≤ 2) (pins : Clause Nat) :
    joint (GuardImplicationTable.build p.1) pins p.2 = true ↔
      ∃ a, (full p).eval a = true ∧ ∀ l ∈ pins, a l.1 = l.2 := by
  let o := GuardImplicationTable.build p.1
  constructor
  · intro h
    obtain ⟨live,pair⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨l,hl,next⟩ := List.any_eq_true.mp pair
    obtain ⟨m,hm,compatible⟩ := List.any_eq_true.mp next
    obtain ⟨inLeft,left⟩ := List.mem_filter.mp hl
    obtain ⟨inRight,right⟩ := List.mem_filter.mp hm
    have rightModel := (fits_one width live (l := m)).mp right
    have rightLive := (check_model width (m::pins)).mpr rightModel
    have now : ProjectedPins.Shared.extend o l (m::pins) = true := by
      obtain ⟨self,tail⟩ := Bool.and_eq_true_iff.mp left
      exact Bool.and_eq_true_iff.mpr ⟨self,Bool.and_eq_true_iff.mpr ⟨compatible,tail⟩⟩
    obtain ⟨a,model,values⟩ := (fits_one width rightLive).mp now
    have pLeft := (Clause.eval_eq_true_iff ..).mpr
      ⟨l,inLeft,values l List.mem_cons_self⟩
    have pRight := (Clause.eval_eq_true_iff ..).mpr
      ⟨m,inRight,values m (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    refine ⟨a,?_,fun q hq => values q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))⟩
    simp [full,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,model,pLeft,pRight]
  · rintro ⟨a,model,pinValues⟩
    have modelParts : p.1.eval a = true ∧ p.2.1.eval a = true ∧ p.2.2.eval a = true := by
      simpa [full,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Bool.and_eq_true] using model
    obtain ⟨l,hl,valueL⟩ := (Clause.eval_eq_true_iff ..).mp modelParts.2.1
    obtain ⟨m,hm,valueM⟩ := (Clause.eval_eq_true_iff ..).mp modelParts.2.2
    have live := (check_model width pins).mpr ⟨a,modelParts.1,pinValues⟩
    have keep (q : Lit) (value : a q.1 = q.2) : ProjectedPins.Shared.extend o q pins = true := by
      apply (fits_one width live).mpr
      refine ⟨a,modelParts.1,fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | rest
      · exact value
      · exact pinValues z rest
    refine Bool.and_eq_true_iff.mpr ⟨live,List.any_eq_true.mpr ⟨l,List.mem_filter.mpr ⟨hl,keep l valueL⟩,?_⟩⟩
    exact List.any_eq_true.mpr ⟨m,List.mem_filter.mpr ⟨hm,keep m valueM⟩,
      compatible_from_model width modelParts.1 valueL valueM⟩

private theorem opposed (a : Nat → Bool) (l : Lit) :
    a l.negate.1 = l.negate.2 ↔ a l.1 ≠ l.2 := by
  rcases l with ⟨v,b⟩
  cases b <;> cases h : a v <;> simp [Std.Sat.Literal.negate,h]

theorem denial_exact (a : Nat → Bool) (r : Clause Nat) :
    (∀ l ∈ denial r, a l.1 = l.2) ↔ r.eval a = false := by
  rw [denial,List.forall_mem_map,Bool.eq_false_iff]
  simp only [Ne,opposed,Clause.eval_eq_true_iff,not_exists,not_and]

theorem impliesRow_exact {p : Query} (width : ∀ r ∈ p.1,r.length ≤ 2) (r : Clause Nat) :
    impliesRow (GuardImplicationTable.build p.1) p.2 r = true ↔
      ∀ a, (full p).eval a = true → r.eval a = true := by
  simp only [impliesRow,Bool.not_eq_true',Bool.eq_false_iff,Ne,joint_exact width,denial_exact]
  constructor
  · intro no a model
    by_contra h
    exact no ⟨a,model,h⟩
  · exact fun all ⟨a,model,no⟩ => no (all a model)

theorem candidates_exact {f : CNF Nat} {r : Clause Nat} :
    r ∈ candidates f ↔ r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ f.vars := by
  rw [candidates,ConsequenceClosure.mem_shortWords]
  exact and_congr_right fun _ => ⟨fun sub l hl => (GuardImplicationTable.vertices_mem f l).mp (sub hl),
    fun named l hl => (GuardImplicationTable.vertices_mem f l).mpr (named l hl)⟩

theorem hull_exact {p : Query} (width : ∀ r ∈ p.1,r.length ≤ 2) {r : Clause Nat} :
    r ∈ hull p ↔ (r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ (full p).vars) ∧
      ∀ a, (full p).eval a = true → r.eval a = true := by
  rw [hull,List.mem_filter,candidates_exact,impliesRow_exact width]

theorem hull_width (p : Query) : ∀ r ∈ hull p,r.length ≤ 2 :=
  fun _ h => (candidates_exact.mp (List.mem_filter.mp h).1).1

theorem full_models_hull {p : Query} (width : ∀ r ∈ p.1,r.length ≤ 2)
    {a : Nat → Bool} (model : (full p).eval a = true) : (hull p).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun _ h => (hull_exact width).mp h |>.2 a model

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences

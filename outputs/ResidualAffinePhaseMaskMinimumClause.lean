import ResidualAffinePhaseMaskImplicationAbsorption
import ResidualSharedAffineDenialReplay
import ResidualAffineCertificate

/-! Find minimum-width exact clauses relative to one shared affine background. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.MinimumClause

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Satisfiable deny deny_exact opposite)
open AffineRelativeBasis (holds_append)
open SharedAffineDenialReplay (Book build survives survives_exact)

def test (b : Book) (kept : Row) (l : Literal Nat) : Bool :=
  survives b (SharedAffineDenialReplay.condition b kept) [opposite l]

def step (b : Book) (kept : Row) (l : Literal Nat) : Row :=
  if test b kept l then l :: kept else kept

def selected (b : Book) (r : Row) : Row := r.foldl (step b) []

def live (b : Book) (r : Row) : Bool := survives b (SharedAffineDenialReplay.condition b r) []

def trim (p : Book × Row) : Option Row :=
  if live p.1 p.2 then some (selected p.1 p.2).reverse else none

theorem live_exact {F : Equations} {r : Row} (cover : SharedAffineDenialReplay.Covers F r) :
    live (build F) r = true ↔ XORSAT.Satisfiable (deny r ++ F) := by
  rw [live,survives_exact F cover (by simp [SharedAffineDenialReplay.Covers])]
  simp [Clause.eval_nil,XORSAT.Satisfiable,holds_append,deny_exact,and_comm]

private theorem test_exact {F : Equations} {kept : Row} {l : Literal Nat}
    (covered : SharedAffineDenialReplay.Covers F kept) (named : l.1 ∈ XORSAT.labels F) :
    test (build F) kept l = true ↔
      ¬ AffineWidthTwo.implies (deny kept ++ F,AffineClauseLearning.pin (opposite l)) = true := by
  have pin : SharedAffineDenialReplay.Covers F [opposite l] := by
    simpa [SharedAffineDenialReplay.Covers,opposite] using named
  rw [test,survives_exact F covered pin,AffineWidthTwo.implies_exact]
  push Not
  simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,holds_append,deny_exact]
  have sign (a : Assignment) : (opposite l).eval a = false ↔ ¬ (AffineClauseLearning.pin (opposite l)).Holds a := by
    rw [AffineClauseLearning.pin_exact]
    exact Bool.eq_false_iff
  simp only [sign,and_assoc,and_left_comm]

theorem step_denial {F : Equations} {kept : Row} {l : Literal Nat}
    (covered : SharedAffineDenialReplay.Covers F kept) (named : l.1 ∈ XORSAT.labels F) :
    deny (step (build F) kept l) =
      AffineRelativeBasis.step F (deny kept) (AffineClauseLearning.pin (opposite l)) := by
  by_cases known : AffineWidthTwo.implies (deny kept ++ F,AffineClauseLearning.pin (opposite l)) = true
  · have notTest : ¬ test (build F) kept l = true := fun yes => (test_exact covered named).mp yes known
    simp [step,AffineRelativeBasis.step,known,notTest]
  · have yes := (test_exact covered named).mpr known
    simp only [step,AffineRelativeBasis.step,known,yes,ite_true]
    rfl

theorem selected_denial {F : Equations} {r : Row} (covered : SharedAffineDenialReplay.Covers F r) :
    deny (selected (build F) r) = AffineRelativeBasis.select F (deny r) := by
  have loop (todo kept : Row) (ct : SharedAffineDenialReplay.Covers F todo)
      (ck : SharedAffineDenialReplay.Covers F kept) :
      deny (todo.foldl (step (build F)) kept) = (deny todo).foldl (AffineRelativeBasis.step F) (deny kept) := by
    induction todo generalizing kept with
    | nil => rfl
    | cons l todo ih =>
      have named := ct l List.mem_cons_self
      have scope : SharedAffineDenialReplay.Covers F (step (build F) kept l) := by
        intro k hk
        unfold step at hk
        split at hk
        · exact (List.mem_cons.mp hk).elim (fun eq => eq.symm ▸ named) (ck k)
        · exact ck k hk
      rw [List.foldl_cons,ih _ (fun k hk => ct k (List.mem_cons_of_mem _ hk)) scope,step_denial ck named]
      rfl
  exact loop r [] covered (by simp [SharedAffineDenialReplay.Covers])

private theorem selected_sublist_reversed (b : Book) (r : Row) : (selected b r).Sublist r.reverse := by
  have loop (todo kept : Row) : (todo.foldl (step b) kept).Sublist (todo.reverse ++ kept) := by
    induction todo generalizing kept with
    | nil => simp
    | cons l todo ih =>
      rw [List.foldl_cons,List.reverse_cons,List.append_assoc]
      have localSub : (step b kept l).Sublist (l::kept) := by
        unfold step
        split
        · exact List.Sublist.refl _
        · exact (List.Sublist.refl _).cons _
      exact (ih _).trans (localSub.append_left _)
  simpa [selected] using loop r []

theorem trim_sublist {b : Book} {r s : Row} (hit : trim (b,r) = some s) : s.Sublist r := by
  by_cases good : live b r = true
  · have eq : (selected b r).reverse = s := by simpa [trim,good] using hit
    rw [← eq]
    simpa using (selected_sublist_reversed b r).reverse
  · simp [trim,good] at hit

private theorem deny_reverse (r : Row) (a : Assignment) : (deny r.reverse).Holds a ↔ (deny r).Holds a := by
  simp only [deny,List.map_reverse,AffineSystem.Holds,List.mem_reverse]

theorem selected_exact {F : Equations} {r : Row} (cover : SharedAffineDenialReplay.Covers F r) {a : Assignment}
    (background : F.Holds a) : Clause.eval a (selected (build F) r).reverse = r.eval a := by
  apply Bool.eq_iff_iff.mpr
  have chosen : (deny (selected (build F) r)).Holds a ↔ (deny r).Holds a := by
    rw [selected_denial cover]
    exact AffineRelativeBasis.select_exact F (deny r) a background
  have no : Clause.eval a (selected (build F) r).reverse = false ↔ r.eval a = false := by
    rw [← deny_exact,← deny_exact]
    exact (deny_reverse (selected (build F) r) a).trans chosen
  cases s : Clause.eval a (selected (build F) r).reverse <;> cases t : r.eval a <;> simp_all

theorem trim_exact {F : Equations} {r : Row} (cover : SharedAffineDenialReplay.Covers F r) {a : Assignment}
    (background : F.Holds a) : ((trim (build F,r)).map (Clause.eval a)).getD true = r.eval a := by
  by_cases good : live (build F) r = true
  · simp [trim,good,selected_exact cover background]
  · have yes : r.eval a = true := by
      cases hr : r.eval a
      · exact (good ((live_exact cover).mpr ⟨a,(holds_append ..).mpr ⟨(deny_exact ..).mpr hr,background⟩⟩)).elim
      · rfl
    simp [trim,good,yes]

theorem trim_none_iff {F : Equations} {r : Row} (cover : SharedAffineDenialReplay.Covers F r) :
    trim (build F,r) = none ↔ ∀ a : Assignment, F.Holds a → r.eval a = true := by
  constructor
  · intro none a board
    simpa [none] using (trim_exact cover board).symm
  · intro entailed
    by_cases good : live (build F) r = true
    · obtain ⟨a,denied⟩ := (live_exact cover).mp good
      obtain ⟨no,base⟩ := (holds_append ..).mp denied
      have off := (deny_exact r a).mp no
      rw [entailed a base] at off
      cases off
    · simp [trim,good]

/-- Even a replacement using literals outside the input clause cannot be shorter. -/
theorem trim_minimum {F : Equations} {r s : Row} (cover : SharedAffineDenialReplay.Covers F r)
    (hit : trim (build F,r) = some s)
    {alternative : Row} (same : ∀ a : Assignment, F.Holds a → alternative.eval a = r.eval a) :
    s.length ≤ alternative.length := by
  have good : live (build F) r = true := by
    by_contra no
    simp [trim,no] at hit
  have hs : (selected (build F) r).reverse = s := by simpa [trim,good] using hit
  have appears : AffineRelativeBasis.Presents F (deny r) (deny alternative) := by
    intro a ha
    rw [deny_exact,deny_exact,same a ha]
  have least := AffineRelativeBasis.select_minimal F (deny r) (deny alternative) ((live_exact cover).mp good) appears
  rw [← selected_denial cover] at least
  simpa [← hs,deny] using least

theorem trim_width_iff {F : Equations} {r s : Row} (cover : SharedAffineDenialReplay.Covers F r)
    (hit : trim (build F,r) = some s) (k : Nat) :
    s.length ≤ k ↔ ∃ alt : Row, alt.length ≤ k ∧ ∀ a : Assignment, F.Holds a → alt.eval a = r.eval a := by
  refine ⟨fun h => ⟨s,h,?_⟩,fun ⟨alt,length,eq⟩ => (trim_minimum cover hit eq).trans length⟩
  intro a ha
  simpa [hit] using trim_exact cover ha

def body (p : Book × CNF Nat) : CNF Nat := p.2.filterMap (fun r => trim (p.1,r))

theorem body_exact {F : Equations} {f : CNF Nat} {a : Assignment} (board : F.Holds a)
    (cover : ∀ r ∈ f, SharedAffineDenialReplay.Covers F r) : (body (build F,f)).eval a = f.eval a := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    have row := trim_exact (cover r List.mem_cons_self) board
    have rest := ih (fun c hc => cover c (List.mem_cons_of_mem _ hc))
    cases test : trim (build F,r) <;>
      simp only [body,List.filterMap_cons,test,Option.map_none,Option.map_some,Option.getD_none,
        Option.getD_some,CNF.eval_cons] at row rest ⊢
    · rw [← row,Bool.true_and,rest]
    · rw [row,rest]

def normalize (q : Query) : Query := (q.1,body (build (SeedBinary.extend q),q.2))

theorem normalize_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (normalize q) a ↔ AffineUnitPropagation.Holds q a := by
  refine and_congr_right fun base => ?_
  have cover (r : Row) (used : r ∈ q.2) : SharedAffineDenialReplay.Covers (SeedBinary.extend q) r :=
    fun _ => SeedBinary.ordinary_named used
  rw [show (normalize q).2.eval a = q.2.eval a from
    body_exact ((SeedBinary.extend_holds q a).mpr base) cover]

theorem normalize_width_iff (q : Query) (k : Nat) :
    (∀ s ∈ (normalize q).2, s.length ≤ k) ↔ ∀ r ∈ q.2,
      (∀ a : Assignment, q.1.Holds a → r.eval a = true) ∨
      ∃ s : Row, s.length ≤ k ∧ ∀ a : Assignment, q.1.Holds a → s.eval a = r.eval a := by
  let F := SeedBinary.extend q
  have cover (r : Row) (used : r ∈ q.2) : SharedAffineDenialReplay.Covers F r :=
    fun _ => SeedBinary.ordinary_named used
  constructor
  · intro width r used
    cases h : trim (build F,r) with
    | none => exact Or.inl fun a ha => (trim_none_iff (cover r used)).mp h a ((SeedBinary.extend_holds q a).mpr ha)
    | some s =>
      have occurs : s ∈ (normalize q).2 := List.mem_filterMap.mpr ⟨r,used,h⟩
      have fit := (trim_width_iff (cover r used) h k).mp (width s occurs)
      obtain ⟨alt,small,law⟩ := fit
      exact Or.inr ⟨alt,small,fun a ha => law a ((SeedBinary.extend_holds q a).mpr ha)⟩
  · intro all s seen
    obtain ⟨r,used,h⟩ := List.mem_filterMap.mp seen
    rcases all r used with always | ⟨alt,small,law⟩
    · have no := (trim_none_iff (cover r used)).mpr (fun a ha => always a ((SeedBinary.extend_holds q a).mp ha))
      rw [no] at h
      cases h
    · exact (trim_minimum (cover r used) h (fun a ha => law a ((SeedBinary.extend_holds q a).mp ha))).trans small

def solve (q : Query) : Option Bool :=
  (ImplicationAbsorption.solve (normalize q)).orElse (fun _ => ImplicationAbsorption.solve q)

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Satisfiable q := by
  cases chosen : ImplicationAbsorption.solve (normalize q) with
  | none => exact ImplicationAbsorption.solve_exact (by simpa [solve,chosen] using hit)
  | some answer =>
    have result : answer = b := by simpa [solve,chosen] using hit
    subst b
    exact (ImplicationAbsorption.solve_exact chosen).trans (exists_congr (normalize_exact q))

theorem solve_retains {q : Query} {b : Bool} (prior : ImplicationAbsorption.solve q = some b) : solve q = some b := by
  cases found : solve q with
  | none =>
    unfold solve at found
    cases candidate : ImplicationAbsorption.solve (normalize q) <;> simp [candidate,prior] at found
  | some answer =>
    have same : answer = true ↔ b = true := (solve_exact found).trans (ImplicationAbsorption.solve_exact prior).symm
    cases answer <;> cases b <;> simp_all

def ofCNF (f : CNF Nat) : Query := (AffineCertificate.extract f,f)

theorem ofCNF_exact (f : CNF Nat) (a : Assignment) :
    AffineUnitPropagation.Holds (ofCNF f) a ↔ f.eval a = true :=
  ⟨And.right,fun h => ⟨AffineCertificate.extract_holds h,h⟩⟩

def solveCNF (f : CNF Nat) : Option Bool := solve (ofCNF f)

theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) : b = true ↔ f.Satisfiable :=
  (solve_exact hit).trans (exists_congr (ofCNF_exact f))

def tryMask (p : Probe) : Option Bool := solve (compileMixed p)

theorem tryMask_exact {p : Probe} {b : Bool} (hit : tryMask p = some b) : b = true ↔ HasMask p :=
  (solve_exact hit).trans (compileMixed_exact p)

def prune (p : Probe) : Query :=
  if tryMask p == some true then pinState p.1 p.2.1 (!p.2.2) else p.1

theorem prune_sat (p : Probe) : Satisfiable (prune p) ↔ Satisfiable p.1 := by
  unfold prune
  split
  · rename_i verified
    exact hasMask_prune ((tryMask_exact (beq_iff_eq.mp verified)).mp rfl)
  · rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.MinimumClause

import ResidualPinnedBalancedPaddingNative

namespace CanonicalResidual.PinnedBalancedPadding.Phases

open Cslib.Logic.PL Cslib.Complexity
open FourLiteralCollapse
open DenseLinearPadding (home)
open SignedPropagationSubstitution (restore rename rewrite rewrite_eval)

set_option maxRecDepth 19500
set_option maxHeartbeats 2200000

def scheme (v : Nat) : Nat × Bool := (v / 16,Balanced.template.value (v % 16))

def privateRow (r : Row) : Row := r.filter fun l => !homeName l.1

def privateRows (f : Rows) : Rows :=
  (f.filter fun r => !homeRow r).map privateRow

def board (f : Rows) : Rows := HornPair.clean (rewrite scheme (privateRows f))

def Certifies (f : Rows) (p : Nat → Bool) : Prop :=
  ∀ r ∈ f,homeRow r = false →
    ∃ l ∈ r,homeName l.1 = false ∧ Literal.eval (SignedPropagationSubstitution.restore scheme p) l = true

theorem board_exact (f : Rows) (p : Nat → Bool) : (board f).eval p = true ↔ Certifies f p := by
  rw [board,HornPair.clean_eval,rewrite_eval,CNF.eval_eq_true_iff]
  constructor
  · intro result r hr mixed
    have h : privateRow r ∈ privateRows f :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,by simp [mixed]⟩)
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp (result _ h)
    obtain ⟨old,off⟩ := List.mem_filter.mp hl
    exact ⟨l,old,(by simpa only [Bool.not_eq_true'] using off),(Literal.eval_eq_true_iff ..).mpr yes⟩
  · intro result r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨old,mixed⟩ := List.mem_filter.mp hq
    obtain ⟨l,hl,off,yes⟩ := result q old (by simpa only [Bool.not_eq_true'] using mixed)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨hl,by simp [off]⟩,(Literal.eval_eq_true_iff ..).mp yes⟩

def join (a p : Nat → Bool) (v : Nat) : Bool :=
  if homeName v then a (v / 16) else SignedPropagationSubstitution.restore scheme p v

private theorem join_home (a p : Nat → Bool) : join a p ∘ home = a := by
  funext v
  have zero : home v % 16 = 0 := by unfold home; omega
  have div : home v / 16 = v := by unfold home; omega
  simp [join,homeName,zero,div]

theorem project_of_certificate {f : Rows} {p : Nat → Bool} (cert : Certifies f p) (a : Nat → Bool) :
    (∃ b : Nat → Bool,b ∘ home = a ∧ f.eval b = true) ↔ (strip f).eval a = true := by
  constructor
  · rintro ⟨b,same,good⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨q,seen,rfl⟩ := List.mem_map.mp hr
    obtain ⟨orig,root⟩ := List.mem_filter.mp seen
    exact (root_clause q same root).trans ((CNF.eval_eq_true_iff ..).mp good q orig)
  · intro good
    have same := join_home a p
    refine ⟨join a p,same,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    cases root : homeRow r
    · obtain ⟨l,hl,tag,yes⟩ := cert r hr root
      have key : join a p l.1 = SignedPropagationSubstitution.restore scheme p l.1 := by simp [join,tag]
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by
        rw [key]
        exact (Literal.eval_eq_true_iff ..).mp yes⟩
    · have kept : r.relabel (·/16) ∈ strip f := List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,root⟩)
      exact (root_clause r same root).symm.trans ((CNF.eval_eq_true_iff ..).mp good _ kept)

theorem fixed_mask_certificate {f g : Rows} (allowed : PinnedBalancedPadding.recover f = some g) :
    (board f).eval (fun _ => false) = true := by
  apply (board_exact ..).mpr
  intro r hr mixed
  unfold PinnedBalancedPadding.recover at allowed
  split at allowed
  next covered =>
    have fits := List.all_eq_true.mp covered r hr
    rw [mixed,Bool.false_or] at fits
    obtain ⟨l,seen,localPaid⟩ := List.any_eq_true.mp fits
    obtain ⟨off,yes⟩ := Bool.and_eq_true_iff.mp localPaid
    refine ⟨l,seen,(by simpa only [Bool.not_eq_true'] using off),(Literal.eval_eq_true_iff ..).mpr ?_⟩
    have truth : Balanced.template.value (l.1 % 16) = l.2 := beq_iff_eq.mp yes
    change SignedPropagationSubstitution.signedValue false (Balanced.template.value (l.1 % 16)) = l.2
    rw [truth]
    cases l.2 <;> rfl
  next => contradiction

def thin (g : Rows) : Bool := g.all fun r => decide (r.length ≤ 2)

theorem thin_exact (g : Rows) : thin g = true ↔ ∀ r ∈ g,r.length ≤ 2 := by
  simp [thin,List.all_eq_true]

def check (g : Rows) : Bool :=
  if thin g then TwoSAT.solve g else PinnedBalancedPadding.solve g == some true

theorem check_sound {g : Rows} (yes : check g = true) : g.Satisfiable := by
  by_cases small : thin g = true
  · have accepted : TwoSAT.solve g = true := by simpa only [check,ite_eq_left small] using yes
    exact ((TwoSAT.solve_eq_true_iff g).mp accepted).2
  · have accepted : PinnedBalancedPadding.solve g = some true :=
      beq_iff_eq.mp (by simpa only [check,ite_eq_right small] using yes)
    exact ((PinnedBalancedPadding.solve_exact accepted).mp rfl).2

theorem binary_check_exact (f : Rows) (small : thin (board f) = true) :
    check (board f) = true ↔ ∃ p : Nat → Bool,Certifies f p := by
  rw [check,ite_eq_left small,TwoSAT.solve_eq_true_iff,and_iff_right ((thin_exact _).mp small)]
  exact exists_congr (board_exact f)

def recover (f : Rows) : Option Rows :=
  if check (board f) then some (strip f) else none

theorem recover_project {f g : Rows} (hit : recover f = some g) (a : Nat → Bool) :
    (∃ b : Nat → Bool,b ∘ home = a ∧ f.eval b = true) ↔ g.eval a = true := by
  unfold recover at hit
  split at hit
  next yes =>
    injection hit with marked
    rw [← marked]
    obtain ⟨p,model⟩ := check_sound yes
    exact project_of_certificate ((board_exact ..).mp model) a
  next => contradiction

theorem recover_sat {f g : Rows} (hit : recover f = some g) : f.Satisfiable ↔ g.Satisfiable := by
  constructor
  · rintro ⟨b,model⟩
    exact ⟨b ∘ home,(recover_project hit _).mp ⟨b,rfl,model⟩⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,_,good⟩ := (recover_project hit a).mpr model
    exact ⟨b,good⟩

#print axioms board_exact
#print axioms project_of_certificate
#print axioms fixed_mask_certificate
#print axioms binary_check_exact
#print axioms recover_project
#print axioms recover_sat

end CanonicalResidual.PinnedBalancedPadding.Phases

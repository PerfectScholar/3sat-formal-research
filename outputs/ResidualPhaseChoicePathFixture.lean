import ResidualPhaseChoicePathExact
import ResidualPhaseChoicePathNative

namespace CanonicalResidual.ProjectionWidth.ChoicePath

open Cslib.Logic.PL
open BinaryAffine (Lit blocked boundary binaryCore setup)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def first : Clause Nat := [(0,true),(1,true),(2,true)]
def middle : Clause Nat := [(3,true),(4,true),(5,true)]
def last : Clause Nat := [(6,true),(7,true),(8,true)]
def sources : CNF Nat := [first,middle,last]

def forbid (a b : Lit) : Clause Nat := [Unate.flip a,Unate.flip b]

def chainBase : CNF Nat :=
  (first.flatMap (fun a => (middle.take 2).map (forbid a))) ++ last.map (fun b => forbid b (5,true))

def chain : CNF Nat := chainBase ++ sources

theorem chain_core : binaryCore chain = chainBase := by decide +kernel
theorem chain_sources : remaining chain = sources := by decide +kernel

private theorem across_from_model {f : CNF Nat} {p r : Clause Nat} (pUsed : p ∈ f) (rUsed : r ∈ f)
    (a : Nat → Bool) (model : (binaryCore f).eval a = true)
    (aP : BoundaryStates.Fits a p) (aR : BoundaryStates.Fits a r) : across (setup f).2 p r = true := by
  have scope {row : Clause Nat} {l : Lit} (used : row ∈ f) (member : l ∈ row) :
      Unate.flip l ∈ boundary f := ConsequenceClosure.signedNames_mem.mpr
      (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨row,used,l.2,member⟩))
  apply List.all_eq_true.mpr
  intro l hl
  apply List.all_eq_true.mpr
  intro k hk
  apply (Iff.of_eq (Bool.not_eq_true' _)).mpr
  apply (unblocked_iff (BinaryAffine.binaryCore_width f) (pins := [l,k]) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact scope pUsed hl
    · cases List.mem_singleton.mp hx
      exact scope rUsed hk)).mpr
  exact ⟨a,model,by simp [BoundaryStates.Fits,aP l hl,aR k hk]⟩

private theorem across_ends : across (setup chain).2 first last = true := by
  let a (v : Nat) := v < 3 || v ≥ 6
  exact across_from_model (by decide +kernel) (by decide +kernel) a
    (by rw [chain_core]; decide +kernel) (by
      intro l hl
      simp only [first,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl <;> decide +kernel) (by
      intro l hl
      simp only [last,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl <;> decide +kernel)

theorem chain_ordered : ordered (setup chain).2 (remaining chain) = true := by
  rw [chain_sources]
  simp [ordered,sources,across_ends]

private theorem forbidding_denies {a : Nat → Bool} {l k : Lit}
    (holdsL : a l.1 = l.2) (holdsK : a k.1 = k.2) : Clause.eval a (forbid l k) = false := by
  have p : l.eval a = true := by simp [Literal.eval,holdsL]
  have q : k.eval a = true := by simp [Literal.eval,holdsK]
  simp [forbid,Clause.eval_cons,Unate.eval_flip,p,q]

theorem chain_unsatisfiable : ¬ chain.Satisfiable := by
  rintro ⟨a,model⟩
  have holds := (CNF.eval_eq_true_iff ..).mp model
  have pick (r : Clause Nat) (hr : r ∈ sources) :=
    (Clause.eval_eq_true_iff ..).mp (holds r (List.mem_append_right _ hr))
  obtain ⟨l,hl,lTrue⟩ := pick first (by simp [sources])
  obtain ⟨k,hk,kTrue⟩ := pick middle (by simp [sources])
  obtain ⟨r,hr,rTrue⟩ := pick last (by simp [sources])
  have blocks {x y : Lit} (present : forbid x y ∈ chainBase) (hx : a x.1 = x.2) (hy : a y.1 = y.2) : False :=
    Bool.false_ne_true ((forbidding_denies hx hy).symm.trans (holds _ (List.mem_append_left _ present)))
  have split : k ∈ middle.take 2 ∨ k = (5,true) := by
    simp [middle] at hk ⊢
    tauto
  rcases split with early | rfl
  · exact blocks (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l,hl,List.mem_map_of_mem early⟩)) lTrue kTrue
  · exact blocks (List.mem_append_right _ (List.mem_map_of_mem hr)) rTrue kTrue

theorem omit_any_source {row : Clause Nat} (chosen : row ∈ sources) :
    (chainBase ++ sources.filter (· != row)).Satisfiable := by
  simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at chosen
  rcases chosen with rfl | rfl | rfl
  · exact ⟨fun v => v == 3 || v == 6,by decide +kernel⟩
  · exact ⟨fun v => v == 0 || v == 6,by decide +kernel⟩
  · exact ⟨fun v => v == 0 || v == 5,by decide +kernel⟩

theorem any_two_sources_satisfiable {rows : CNF Nat} (sub : rows ⊆ sources) (small : rows.length ≤ 2) :
    (chainBase ++ rows).Satisfiable := by
  classical
  have missing : ∃ r ∈ sources, r ∉ rows := by
    by_contra h
    have rev : sources ⊆ rows := fun r hr => Classical.byContradiction (fun notHere => h ⟨r,hr,notHere⟩)
    have nodup : sources.Nodup := by decide +kernel
    have enough : 3 ≤ rows.length := nodup.length_le_of_subset rev
    omega
  obtain ⟨r,hr,gone⟩ := missing
  obtain ⟨a,model⟩ := omit_any_source hr
  have incl : chainBase ++ rows ⊆ chainBase ++ sources.filter (· != r) := by
    intro s hs
    rcases List.mem_append.mp hs with core | added
    · exact List.mem_append_left _ core
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨sub added,by
        have distinct : s ≠ r := fun eq => gone (eq ▸ added)
        simp [distinct]⟩)
  exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun s hs => (CNF.eval_eq_true_iff ..).mp model s (incl hs))⟩

theorem one_source_misses_empty : [] ∉ BinaryAffine.facts chain := by
  intro found
  obtain ⟨_,_,r,hr,entails⟩ := BinaryAffine.facts_exact.mp found
  have localSat : (chainBase ++ [r]).Satisfiable := by
    rcases List.mem_append.mp hr with inBase | inSources
    · have yes : chainBase.eval (fun _ => false) = true := by decide +kernel
      exact ⟨fun _ => false,by simp [CNF.eval_append,CNF.eval_cons,yes,(CNF.eval_eq_true_iff ..).mp yes r inBase]⟩
    · exact any_two_sources_satisfiable (by simpa [List.subset_def] using inSources) (by change 1 ≤ 2; decide)
  obtain ⟨a,world⟩ := localSat
  have both : chainBase.eval a = true ∧ r.eval a = true := by simpa [CNF.eval_append,CNF.eval_cons] using world
  have active : (binaryCore chain).eval a = true := by simpa only [chain_core] using both.1
  exact Bool.false_ne_true (entails a active both.2)

theorem chain_rejected : refute chain = some true := by
  have no : ¬ possible ((setup chain).2,[]) (remaining chain) = true :=
    fun h => chain_unsatisfiable ((possible_input chain_ordered).mp h)
  have impossible : possible ((setup chain).2,[]) (remaining chain) = false := Bool.eq_false_iff.mpr no
  simp [refute,attempt,chain_ordered,impossible]

def changed : CNF Nat := chainBase.filter (· != forbid (0,true) (3,true)) ++ sources

theorem changed_accepted : refute changed = some false := by
  have shape : remaining changed = sources := by decide +kernel
  have core : binaryCore changed = chainBase.filter (· != forbid (0,true) (3,true)) := by decide +kernel
  have ends : across (setup changed).2 first last = true := by
    let a (v : Nat) := v < 3 || v ≥ 6
    exact across_from_model (by decide +kernel) (by decide +kernel) a (by rw [core]; decide +kernel) (by
        intro l hl
        simp only [first,List.mem_cons,List.not_mem_nil,or_false] at hl
        rcases hl with rfl | rfl | rfl <;> decide +kernel) (by
        intro l hl
        simp only [last,List.mem_cons,List.not_mem_nil,or_false] at hl
        rcases hl with rfl | rfl | rfl <;> decide +kernel)
  have order : ordered (setup changed).2 (remaining changed) = true := by
    rw [shape]
    simp [ordered,sources,ends]
  have sat : changed.Satisfiable := ⟨fun v => v == 0 || v == 3 || v == 6,by decide +kernel⟩
  have yes := (possible_input order).mpr sat
  simp [refute,attempt,order,yes]

end CanonicalResidual.ProjectionWidth.ChoicePath

#print axioms CanonicalResidual.ProjectionWidth.ChoicePath.any_two_sources_satisfiable
#print axioms CanonicalResidual.ProjectionWidth.ChoicePath.one_source_misses_empty
#print axioms CanonicalResidual.ProjectionWidth.ChoicePath.chain_rejected
#print axioms CanonicalResidual.ProjectionWidth.ChoicePath.changed_accepted

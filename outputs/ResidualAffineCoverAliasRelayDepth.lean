import ResidualAffineCoverAliasLinearFuel

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.Relay

open Cslib.Logic.PL
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 7500
set_option maxHeartbeats 1100000

def headRow (p : Nat) (b : Bool) : Clause Nat := [(p,true),(0,b)]

def linkRow (p : Nat) (b : Bool) : Clause Nat := [(p,false),(p+1,true),(0,b)]

def links (p : Nat) : Nat → CNF Nat
  | 0 => []
  | n+1 => linkRow p true :: linkRow p false :: links (p+1) n

def state (p : Nat) : Nat → CNF Nat
  | 0 => []
  | n+1 => headRow p true :: headRow p false :: links p n

private def head (p : Nat) : CNF Nat := [headRow p true,headRow p false]

private theorem links_no_short (p n : Nat) : SourceTorso.binaryRows (links p n) = [] := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    change (links (p+1) n).filter (fun r => decide (r.length ≤ 2)) = []
    exact ih (p+1)

private theorem scaffold (p n : Nat) : SourceTorso.binaryRows (state p (n+1)) = head p := by
  change head p ++ SourceTorso.binaryRows (links p n) = head p
  rw [links_no_short,List.append_nil]

private theorem head_eval (p : Nat) (a : Nat → Bool) : (head p).eval a = a p := by
  cases atRoot : a p <;> cases atHelper : a 0 <;>
    simp [head,headRow,Clause.eval_cons,CNF.eval_cons,Literal.eval,atRoot,atHelper]

private theorem scaffold_width (f : CNF Nat) :
    ∀ r ∈ SourceTorso.binaryRows f,r.length ≤ 2 := fun _ hr => (SourceTorso.mem_binary.mp hr).2

private theorem head_forces {f : CNF Nat} {p : Nat} (seed : SourceTorso.binaryRows f = head p) :
    (Backbone.lookup (table f,p)).1 = some true := by
  have inHead : headRow p true ∈ SourceTorso.binaryRows f := by rw [seed]; exact List.mem_cons_self
  have used := CNF.mem_vars.mpr ⟨headRow p true,(SourceTorso.mem_binary.mp inHead).1,true,List.mem_cons_self⟩
  have listed : p ∈ (scope f).2 := (List.perm_insertionSort ..).mem_iff.mpr (CNF.mem_distinctVars.mpr used)
  have sat : (SourceTorso.binaryRows f).Satisfiable := ⟨fun _ => true,by rw [seed,head_eval]⟩
  unfold table
  rw [lookup_entry _ listed]
  exact (Backbone.choose_fixed_exact (scaffold_width f) sat (ordered f) p true).mpr
    (fun a model => by rwa [seed,head_eval] at model)

private theorem outside_head {f : CNF Nat} {p x : Nat} (seed : SourceTorso.binaryRows f = head p)
    (away : x ≠ p) : Backbone.lookup (table f,x) = (none,(x,true)) := by
  have model (a : Nat → Bool) (atRoot : a p = true) : Backbone.restore (table f) a = a := by
    apply Backbone.restore_model (scaffold_width f)
    rwa [seed,head_eval]
  rcases reading : Backbone.lookup (table f,x) with ⟨known,⟨v,sign⟩⟩
  cases known with
  | some bit =>
    let a : Nat → Bool := fun z => if z = p then true else !bit
    have equal := congrFun (model a (by simp [a])) x
    cases bit <;> simp [Backbone.restore,reading,a,away] at equal
  | none =>
    have allOn := congrFun (model (fun _ => true) rfl) x
    have positive : sign = true := by simpa [Backbone.restore,reading,Literal.eval] using allOn
    subst sign
    by_cases eq : v = x
    · subst v
      rfl
    · by_cases atRoot : v = p
      · let a : Nat → Bool := fun z => decide (z = p)
        have equal := congrFun (model a (by simp [a])) x
        simp [Backbone.restore,reading,Literal.eval,a,away,atRoot] at equal
      · let a : Nat → Bool := fun z => decide (z = p ∨ z = x)
        have equal := congrFun (model a (by simp [a])) x
        simp [Backbone.restore,reading,Literal.eval,a,atRoot,eq] at equal

private theorem view_free {f : CNF Nat} {p x : Nat} (seed : SourceTorso.binaryRows f = head p)
    (away : x ≠ p) (b : Bool) : Backbone.view (table f,(x,b)) = (none,(x,b)) := by
  unfold Backbone.view
  rw [outside_head seed away]
  cases b <;> rfl

private theorem view_root {f : CNF Nat} {p : Nat} (seed : SourceTorso.binaryRows f = head p) (b : Bool) :
    (Backbone.view (table f,(p,b))).1 = some b := by
  change (Backbone.lookup (table f,p)).1.map (fun x => x == b) = some b
  rw [head_forces seed]
  cases b <;> rfl

private theorem head_clean {p : Nat} (pos : 0 < p) (b : Bool) :
    (headRow p b).Nodup ∧ SignedPropagationSubstitution.tautology (headRow p b) = false := by
  cases b <;> simp [headRow,SignedPropagationSubstitution.tautology,PropagationRepair.opposite,pos.ne',
    pos.ne, Prod.ext_iff]

private theorem link_clean {p : Nat} (pos : 0 < p) (b : Bool) :
    (linkRow p b).Nodup ∧ SignedPropagationSubstitution.tautology (linkRow p b) = false := by
  cases b <;> simp [linkRow,SignedPropagationSubstitution.tautology,PropagationRepair.opposite,pos.ne',
    pos.ne,Prod.ext_iff]

theorem state_normalized {p : Nat} (pos : 0 < p) (n : Nat) : Normalized (state p n) := by
  have later (q n : Nat) (hq : 0 < q) : Normalized (links q n) := by
    induction n generalizing q with
    | zero => simp [links,Normalized]
    | succ n ih =>
      intro r used
      rcases List.mem_cons.mp used with rfl | tail
      · exact link_clean hq true
      rcases List.mem_cons.mp tail with rfl | tail
      · exact link_clean hq false
      · exact ih (q+1) (by omega) r tail
  cases n with
  | zero => simp [state,Normalized]
  | succ n =>
    intro r used
    rcases List.mem_cons.mp used with rfl | tail
    · exact head_clean pos true
    rcases List.mem_cons.mp tail with rfl | tail
    · exact head_clean pos false
    · exact later p n pos r tail

private theorem drop_head {f : CNF Nat} {p : Nat} (seed : SourceTorso.binaryRows f = head p) (b : Bool) :
    Backbone.row (table f,headRow p b) = none := by
  have root := view_root seed true
  simp [Backbone.row,Backbone.residual,headRow,root]

private theorem trim_link {f : CNF Nat} {p : Nat} (seed : SourceTorso.binaryRows f = head p)
    (pos : 0 < p) (b : Bool) : Backbone.row (table f,linkRow p b) = some (headRow (p+1) b) := by
  have root := view_root seed false
  have next : p + 1 ≠ p := by omega
  rcases hit : Backbone.view (table f,(p,false)) with ⟨known,l⟩
  have pin : known = some false := by simpa only [hit] using root
  subst known
  simp [Backbone.row,Backbone.residual,linkRow,view_free seed next true,view_free seed pos.ne b,hit,headRow]

private theorem keep_link {f : CNF Nat} {p q : Nat} (seed : SourceTorso.binaryRows f = head p)
    (pos : 0 < p) (later : p < q) (b : Bool) :
    Backbone.row (table f,linkRow q b) = some (linkRow q b) := by
  have away : q ≠ p := by omega
  have next : q + 1 ≠ p := by omega
  have dedup := List.dedup_eq_self.mpr (link_clean (p := q) (by omega) b).1
  simpa [Backbone.row,Backbone.residual,linkRow,view_free seed away false,view_free seed next true,
    view_free seed pos.ne b] using dedup

private theorem rewrite_later {f : CNF Nat} {p : Nat} (seed : SourceTorso.binaryRows f = head p)
    (pos : 0 < p) (q n : Nat) (later : p < q) : Backbone.rewrite (table f,links q n) = links q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    have tail := ih (q+1) (by omega)
    unfold Backbone.rewrite at tail ⊢
    simp only [links,List.filterMap_cons,keep_link seed pos later,List.filter_cons,
      (link_clean (p := q) (by omega) true).2,(link_clean (p := q) (by omega) false).2,
      Bool.not_false,ite_true,tail]

theorem state_step {p : Nat} (pos : 0 < p) (n : Nat) : quotient (state p (n+1)) = state (p+1) n := by
  cases n with
  | zero =>
    let t := table (state p 1)
    have h₁ : Backbone.row (t,headRow p true) = none := drop_head (scaffold p 0) true
    have h₂ : Backbone.row (t,headRow p false) = none := drop_head (scaffold p 0) false
    change Backbone.rewrite (t,[headRow p true,headRow p false]) = []
    simp [Backbone.rewrite,h₁,h₂]
  | succ n =>
    let t := table (state p (n+1+1))
    have seed := scaffold p (n+1)
    have h₁ : Backbone.row (t,headRow p true) = none := drop_head seed true
    have h₂ : Backbone.row (t,headRow p false) = none := drop_head seed false
    have r₁ : Backbone.row (t,linkRow p true) = some (headRow (p+1) true) := trim_link seed pos true
    have r₂ : Backbone.row (t,linkRow p false) = some (headRow (p+1) false) := trim_link seed pos false
    have tail : Backbone.rewrite (t,links (p+1) n) = links (p+1) n :=
      rewrite_later seed pos (p+1) n (by omega)
    change Backbone.rewrite (t,headRow p true :: headRow p false ::
      linkRow p true :: linkRow p false :: links (p+1) n) =
      headRow (p+1) true :: headRow (p+1) false :: links (p+1) n
    unfold Backbone.rewrite at tail
    simp only [Backbone.rewrite,List.filterMap_cons,h₁,h₂,r₁,r₂,
      List.filter_cons,(head_clean (p := p+1) (by omega) true).2,(head_clean (p := p+1) (by omega) false).2,
      Bool.not_false,ite_true,tail]

private theorem links_length (p n : Nat) : (links p n).length = 2*n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [links,List.length_cons,ih]; omega

theorem state_length (p n : Nat) : (state p n).length = 2*n := by
  cases n with
  | zero => rfl
  | succ n => simp only [state,List.length_cons,links_length]; omega

private theorem vars_cons (r : Clause Nat) (f : CNF Nat) :
    CNF.vars (r :: f) = r.map Prod.fst ++ f.vars := by
  simp [CNF.vars]

private theorem links_vars (p n v : Nat) :
    v ∈ (links p n).vars ↔ 0 < n ∧ (v = 0 ∨ (p ≤ v ∧ v ≤ p+n)) := by
  induction n generalizing p with
  | zero => simp [links,CNF.vars]
  | succ n ih =>
    simp only [links,vars_cons,linkRow,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      List.mem_cons,ih]
    omega

theorem state_vars (p n v : Nat) : v ∈ (state p (n+1)).vars ↔ v = 0 ∨ (p ≤ v ∧ v ≤ p+n) := by
  simp only [state,vars_cons,headRow,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.mem_cons,links_vars]
  omega

theorem state_names (n : Nat) : (state 1 (n+1)).distinctVars.length = n+2 := by
  have names : (state 1 (n+1)).vars.toFinset = Finset.range (n+2) := by
    ext v
    rw [List.mem_toFinset,state_vars,Finset.mem_range]
    omega
  rw [CNF.length_distinctVars]
  change (state 1 (n+1)).vars.toFinset.card = n+2
  rw [names,Finset.card_range]

theorem exact_trajectory {p : Nat} (pos : 0 < p) (r n : Nat) :
    quotient^[r] (state p (r+n)) = state (p+r) n := by
  induction r generalizing p with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, Nat.succ_add,state_step pos,ih (by omega : 0 < p+1)]
    congr 1
    omega

theorem rounds_exact {p : Nat} (pos : 0 < p) (n : Nat) :
    quotient^[n] (state p n) = [] ∧ ∀ d < n, ¬ Fixed (quotient^[d] (state p n)) := by
  refine ⟨by simpa [state] using exact_trajectory pos n 0,?_⟩
  intro d hd
  have total : n = d + (n-d) := by omega
  rw [total,exact_trajectory pos]
  have amount : n-d = (n-d-1)+1 := by omega
  rw [amount]
  change quotient (state (p+d) ((n-d-1)+1)) ≠ state (p+d) ((n-d-1)+1)
  rw [state_step (by omega : 0 < p+d)]
  intro equal
  have lengths := congrArg List.length equal
  simp only [state_length] at lengths
  omega

theorem empty_after_n (n : Nat) : quotient^[n] (state 1 n) = [] := (rounds_exact (by omega) n).1

theorem tick_active_before {p n d : Nat} (pos : 0 < p) (early : d < n) :
    (tick^[d] (false,state p n)).1 = false := by
  cases flag : (tick^[d] (false,state p n)).1 with
  | false => rfl
  | true =>
    have stable := (rounds (state p n) d).1 flag
    rw [(rounds (state p n) d).2] at stable
    exact ((rounds_exact pos n).2 d early stable).elim

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.Relay

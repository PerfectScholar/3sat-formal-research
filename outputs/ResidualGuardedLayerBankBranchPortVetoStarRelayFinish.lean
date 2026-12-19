import ResidualGuardedLayerBankBranchPortVetoStarRelay

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Star.Relay

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ExteriorScope.GuardMiddleCut
open LocalBinary (Binary)

set_option maxHeartbeats 500000

private theorem foldPinned (core todo : CNF Nat) (binary : Binary core)
    (pin : ∀ r ∈ todo, ∃ a b c, r = [a,b,c] ∧ [a] ∈ core) :
    (todo.foldl LocalBinary.insertRow (core,[])).2 = [] := by
  induction todo generalizing core with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨a,b,c,rfl,unit⟩ := pin r List.mem_cons_self
    have decline : LocalBinary.probe core a b c = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨v,model,off,_,_⟩ := (LocalBinary.probe_iff binary a b c).mp yes
      have on := (CNF.eval_eq_true_iff ..).mp model [a] unit
      simp [Clause.eval_cons,Clause.eval_nil,off] at on
    simp only [List.foldl_cons,LocalBinary.insertRow,LocalBinary.tryRow,LocalBinary.shorten,decline,
      Bool.false_eq_true,ite_false]
    exact ih ([a,b] :: core)
      (fun r hr => (List.mem_cons.mp hr).elim (fun eq => by subst r; exact Nat.le_refl 2) (binary r))
      (fun r hr => by
        obtain ⟨l,m,n,asRow,old⟩ := pin r (List.mem_cons_of_mem _ hr)
        exact ⟨l,m,n,asRow,List.mem_cons_of_mem _ old⟩)

theorem pending_empty_of_pinned_first (f : CNF Nat)
    (pin : ∀ r ∈ (LocalBinary.start f).2, ∃ a b c, r = [a,b,c] ∧ [a] ∈ (LocalBinary.start f).1) :
    (LocalBinary.saturate f).2 = [] := by
  let s := LocalBinary.sweep (LocalBinary.start f)
  have empty : s.2 = [] := by
    change (((LocalBinary.start f).2.foldl LocalBinary.insertRow ((LocalBinary.start f).1,[])).2).reverse = []
    rw [foldPinned _ _ (LocalBinary.start_binary f) pin]
    rfl
  have fixed : LocalBinary.Fixed s := by simp [LocalBinary.Fixed,empty]
  unfold LocalBinary.saturate
  rw [Function.iterate_succ_apply,Function.iterate_fixed (LocalBinary.sweep_of_fixed fixed)]
  exact empty

private theorem widthFalse : ∀ r ∈ instanceCNF false,r.length ≤ 3 := by
  have pass : StarConsequences.widthCheck (instanceCNF false) = true := by decide +kernel
  simpa [StarConsequences.widthCheck,List.all_eq_true] using pass

attribute [local irreducible] grow StarConsequences.catalog in
private theorem included (n : Nat) : rounds (setup (instanceCNF false)) n ⊆ closure (instanceCNF false) := by
  induction n with
  | zero => exact List.nil_subset _
  | succ n ih =>
    have within : closure (instanceCNF false) ⊆ StarConsequences.catalog (instanceCNF false) :=
      (rounds_sublist (setup (instanceCNF false)) (StarConsequences.catalog (instanceCNF false)).length).subset
    have mono := grow_monotone widthFalse (rounds_sublist (setup (instanceCNF false)) n).subset within ih
    simp only [closure_fixed] at mono
    simpa only [rounds,Function.iterate_succ_apply'] using mono

private theorem carry {f : CNF Nat} {k : Nat} {r : Clause Nat} (h : r ∈ rounds (setup f) k) :
    r ∈ rounds (setup f) (k+1) := by
  have prior := (rounds_sublist (setup f) k).subset h
  rw [show rounds (setup f) (k+1) = grow (setup f) (rounds (setup f) k) from Function.iterate_succ_apply' ..]
  exact List.mem_filter.mpr ⟨prior,by simp [keep,h]⟩

private theorem gate_cover (r : Clause Nat) (used : r ∈ instanceCNF false) :
    ∃ a b c, r = [a,b,c] ∧ (a = x ∨ a = z ∨ a = y) := by
  have scan : (instanceCNF false).all (fun row => decide
      (row.length = 3 ∧ (row.headD (0,false) = x ∨ row.headD (0,false) = z ∨ row.headD (0,false) = y))) = true :=
    by decide +kernel
  obtain ⟨len,gate⟩ := of_decide_eq_true (List.all_eq_true.mp scan r used)
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩
  · cases len
  · cases len
  · cases len
  · exact ⟨a,b,c,rfl,gate⟩
  · simp only [List.length_cons] at len
    omega

private def onModel (v : Nat) : Bool := v == 0 || v == 10 || v == 20

attribute [local irreducible] grow StarConsequences.catalog LocalBinary.saturate TwoSAT.solve in
theorem relay_solved : solve (instanceCNF false) = some true := by
  let f := instanceCNF false
  let k := closure f
  have xOn : [x] ∈ k := included 2 (carry (first_learns_gates false).1)
  have zOn : [z] ∈ k := included 2 (carry (first_learns_gates false).2)
  have yOn : [y] ∈ k := included 2 second_learns_relay
  have narrow : Binary k := fun r hr =>
    ((StarConsequences.catalog_mem f r).mp ((rounds_sublist (setup f) _).subset hr)).1
  have pending : (LocalBinary.saturate (f ++ k)).2 = [] := by
    apply pending_empty_of_pinned_first
    intro r used
    obtain ⟨present,long⟩ := List.mem_filter.mp used
    have inF : r ∈ f := (List.mem_append.mp present).resolve_right (fun inK => by
      have test : LocalBinary.isBinary r = true := decide_eq_true (narrow r inK)
      simp [test] at long)
    obtain ⟨a,b,c,shape,atGate⟩ := gate_cover r inF
    have unit : [a] ∈ k := by
      rcases atGate with rfl | rfl | rfl
      · exact xOn
      · exact zOn
      · exact yOn
    exact ⟨a,b,c,shape,List.mem_filter.mpr ⟨List.mem_append_right _ unit,rfl⟩⟩
  have modelF : f.eval onModel = true := by
    change (instanceCNF false).eval onModel = true
    decide +kernel
  have modelK : k.eval onModel = true := rounds_model widthFalse onModel modelF _
  have modelAll : (f ++ k : CNF Nat).eval onModel = true := by simp [CNF.eval_append,modelF,modelK]
  have satCore : TwoSAT.solve ((LocalBinary.start f).1 ++ k) = true := by
    apply (TwoSAT.solve_eq_true_iff _).mpr
    refine ⟨fun r hr => (List.mem_append.mp hr).elim (LocalBinary.start_binary f r) (narrow r),onModel,?_⟩
    have base : (LocalBinary.start f).1.eval onModel = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      exact fun r hr => (CNF.eval_eq_true_iff ..).mp modelF r (List.mem_filter.mp hr).1
    simp [CNF.eval_append,base,modelK]
  have terminalCore : TwoSAT.solve (LocalBinary.saturate (f ++ k)).1 = true := by
    have spec := LocalBinary.saturate_preserves (f ++ k) onModel
    apply (TwoSAT.solve_eq_true_iff _).mpr
    exact ⟨spec.1,onModel,by simpa [LocalBinary.output,pending,modelAll] using spec.2⟩
  have small : StarConsequences.widthCheck f = true := by
    change StarConsequences.widthCheck (instanceCNF false) = true
    decide +kernel
  change (if StarConsequences.widthCheck f then StarConsequences.finish f k else none) = some true
  change (if StarConsequences.widthCheck f then
    (if TwoSAT.solve ((LocalBinary.start f).1 ++ k) then LocalBinary.tryBinary (f ++ k) else some false)
    else none) = some true
  simp [small,satCore,LocalBinary.tryBinary,LocalBinary.finishBinary,pending,terminalCore]

theorem each_pin_alone_leaves_relay_off :
    ∃ a b : Nat → Bool,
      CNF.eval a ([[x]] ++ join false) = true ∧ a 20 = false ∧
      CNF.eval b ([[z]] ++ join false) = true ∧ b 20 = false := by
  refine ⟨fun v => v == 0 || v == 21,fun v => v == 10,?_⟩
  decide +kernel

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Star.Relay

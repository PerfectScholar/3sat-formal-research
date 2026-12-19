import ResidualGuardedParityDelayedSyndromeLearning
import ResidualGuardedParityDelayedSyndromeClusterCycle

/-! Two opposite guards hide the contradiction from every sufficiently small affine query. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.MaskedCycle

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)

def tag (side : Bool) (v : Nat) : Nat := if side then 2*v+2 else 2*v+1

private def assemble (switch : Bool) (left right : Assignment) : Assignment := fun u =>
  if u = 0 then switch else if u%2 = 0 then right ((u-2)/2) else left (u/2)

private theorem at_switch (s : Bool) (x y : Assignment) : assemble s x y 0 = s := by simp [assemble]

private theorem at_left (s : Bool) (x y : Assignment) (v : Nat) : assemble s x y (tag false v) = x v := by
  have index : (2*v+1)/2 = v := by omega
  simp [tag,assemble,index]

private theorem at_right (s : Bool) (x y : Assignment) (v : Nat) : assemble s x y (tag true v) = y v := by
  have even : (2*v+2)%2 = 0 := by omega
  simp [tag,assemble,even]

private theorem assemble_original (a : Assignment) :
    assemble (a 0) (a ∘ tag false) (a ∘ tag true) = a := by
  funext u
  by_cases zero : u=0
  · simp [assemble,zero]
  · by_cases even : u%2=0
    · simp [assemble,zero,even,tag,show 2*((u-2)/2)+2=u by omega]
    · simp [assemble,zero,even,tag,show 2*(u/2)+1=u by omega]

def tagged (s : Bool) (c : Clause Nat) : Clause Nat := (0,!s) :: c.relabel (tag s)

def formula (n : Nat) : CNF Nat :=
  (GuardCycle.bare n).map (tagged false) ++ (GuardCycle.bare n).map (tagged true)

theorem formula_length (n : Nat) : (formula n).length = 4*n := by
  simp only [formula,List.length_append,List.length_map,GuardCycle.bare_length]
  omega

theorem tagged_eval (s : Bool) (c : Clause Nat) (a : Assignment) :
    (tagged s c).eval a = true ↔ a 0 ≠ s ∨ c.eval (a ∘ tag s) = true := by
  cases s <;> cases bit : a 0 <;> simp [tagged,Clause.eval_cons,Literal.eval,bit]

theorem tagged_mem {n : Nat} {c : Clause Nat} (hc : c ∈ GuardCycle.bare n) (s : Bool) :
    tagged s c ∈ formula n := by
  cases s
  · exact List.mem_append_left _ (List.mem_map_of_mem hc)
  · exact List.mem_append_right _ (List.mem_map_of_mem hc)

theorem formula_unsat {n : Nat} (enough : 3 ≤ n) : ¬ (formula n).Satisfiable := by
  rintro ⟨a,sat⟩
  apply GuardCycle.bare_unsat enough
  refine ⟨a ∘ tag (a 0),(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro c hc
  have yes := (CNF.eval_eq_true_iff ..).mp sat _ (tagged_mem hc (a 0))
  exact ((tagged_eval ..).mp yes).resolve_left (fun neq => neq rfl)

theorem formula_width {n : Nat} (enough : 3 ≤ n) : ∀ c ∈ formula n, c.length = 3 := by
  intro c hc
  rcases List.mem_append.mp hc with h | h <;>
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h <;>
    obtain ⟨_,_,_,_,rfl,_,_,_⟩ := GuardCycle.bare_row enough hr <;> rfl

private theorem assemble_tagged (s switch : Bool) (c : Clause Nat) (x y : Assignment) :
    (tagged s c).eval (assemble switch x y) = true ↔
      switch ≠ s ∨ c.eval (if s then y else x) = true := by
  rw [tagged_eval,at_switch]
  cases s with
  | false =>
    rw [show (assemble switch x y ∘ tag false) = x from funext (at_left switch x y)]
    rfl
  | true =>
    rw [show (assemble switch x y ∘ tag true) = y from funext (at_right switch x y)]
    rfl

private theorem split_small (n : Nat) (todo : CNF Nat) (sub : todo ⊆ formula n) :
    ∃ l r : CNF Nat, l ⊆ GuardCycle.bare n ∧ r ⊆ GuardCycle.bare n ∧
      l.length+r.length ≤ todo.length ∧
      ∀ (s : Bool) (x y : Assignment),
        (if s then r.eval y else l.eval x) = true → todo.eval (assemble s x y) = true := by
  induction todo with
  | nil => exact ⟨[],[],by simp,by simp,by simp,by simp⟩
  | cons c rest ih =>
    obtain ⟨l,r,hl,hr,total,tail⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    rcases List.mem_append.mp (sub List.mem_cons_self) with first | second
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp first
      refine ⟨a::l,r,fun _ h => (List.mem_cons.mp h).elim (· ▸ ha) (fun h => hl h),hr,by
        simp only [List.length_cons]; omega,?_⟩
      intro s x y model
      rw [CNF.eval_cons,Bool.and_eq_true]
      cases s
      · have hm : a.eval x = true ∧ l.eval x = true := by simpa [CNF.eval_cons] using model
        exact ⟨(assemble_tagged ..).mpr (Or.inr hm.1),tail false x y hm.2⟩
      · exact ⟨(assemble_tagged ..).mpr (Or.inl (by decide)),tail true x y model⟩
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp second
      refine ⟨l,a::r,hl,fun _ h => (List.mem_cons.mp h).elim (· ▸ ha) (fun h => hr h),by
        simp only [List.length_cons]; omega,?_⟩
      intro s x y model
      rw [CNF.eval_cons,Bool.and_eq_true]
      cases s
      · exact ⟨(assemble_tagged ..).mpr (Or.inl (by decide)),tail false x y model⟩
      · have hm : a.eval y = true ∧ r.eval y = true := by simpa [CNF.eval_cons] using model
        exact ⟨(assemble_tagged ..).mpr (Or.inr hm.1),tail true x y hm.2⟩

def mix (a b c : Assignment) : Assignment := fun v => a v+b v+c v

private theorem mix_assemble (s t u : Bool) (a b c d e f : Assignment) :
    mix (assemble s a b) (assemble t c d) (assemble u e f) =
      assemble (s+t+u) (mix a c e) (mix b d f) := by
  funext v
  unfold mix assemble
  split <;> first | rfl | split <;> rfl

private theorem twice (a b : Bool) : a+b+b = a := by cases a <;> cases b <;> decide

private theorem cancel_right (a b : Bool) : a+(a+b)+false = b := by cases a <;> cases b <;> decide

theorem small_mix {n : Nat} {todo : CNF Nat} (sub : todo ⊆ formula n) (short : todo.length<n)
    (wanted : Assignment) :
    ∃ a b c : Assignment, todo.eval a = true ∧ todo.eval b = true ∧ todo.eval c = true ∧ mix a b c = wanted := by
  obtain ⟨l,r,ls,rs,total,models⟩ := split_small n todo sub
  obtain ⟨x,_,left⟩ := GuardCycle.bare_small_pinned (v := 1) (by decide) false ls (by omega)
  obtain ⟨y,_,right⟩ := GuardCycle.bare_small_pinned (v := 1) (by decide) false rs (by omega)
  let lx := wanted ∘ tag false
  let ry := wanted ∘ tag true
  cases bit : wanted 0
  · refine ⟨assemble false x ry,assemble true (fun v => x v+lx v) y,assemble true (fun _ => false) y,
      models false _ _ left,models true _ _ right,models true _ _ right,?_⟩
    rw [mix_assemble]
    have side : false+true+true = wanted 0 := bit.symm
    rw [side,show mix x (fun v => x v+lx v) (fun _ => false) = lx from funext (fun v => cancel_right ..),
      show mix ry y y = ry from funext (fun v => twice ..)]
    exact assemble_original wanted
  · refine ⟨assemble true lx y,assemble false x (fun v => y v+ry v),assemble false x (fun _ => false),
      models true _ _ right,models false _ _ left,models false _ _ left,?_⟩
    rw [mix_assemble]
    have side : true+false+false = wanted 0 := bit.symm
    rw [side,show mix lx x x = lx from funext (fun v => twice ..),
      show mix y (fun v => y v+ry v) (fun _ => false) = ry from funext (fun v => cancel_right ..)]
    exact assemble_original wanted

def splice (f : CNF Nat) (outside source : Assignment) : Assignment := fun v =>
  if v ∈ XORSAT.labels (encode f).1 then lift source v else outside v

theorem splice_guard (f : CNF Nat) (outside source : Assignment) :
    (encode f).1.Holds (splice f outside source) := by
  intro e he
  unfold AffineEquation.Holds
  have agrees (v : Nat) (hv : v ∈ e.vars) : splice f outside source v = lift source v :=
    ite_eq_left (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)
  rw [List.map_congr_left agrees]
  exact lift_guard f source e he

theorem splice_clusters (f : CNF Nat) (outside source : Assignment) {cs : Body}
    (sub : cs ⊆ (encode f).2) (model : Holds cs (lift source)) :
    Holds cs (splice f outside source) := by
  intro g hg
  have used := sub hg
  change g ∈ baseFactor f :: f.zipIdx.map clauseFactor at used
  rcases List.mem_cons.mp used with rfl | other
  · exact ⟨[],List.mem_cons_self,by simp [AffineSystem.Holds]⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp other
    obtain ⟨l,hl,yes⟩ := (clauseFactor_exact ..).mp (model _ hg)
    have seen : copy p.2 l.1 ∈ XORSAT.labels (encode f).1 := XORSAT.mem_labels.mpr
      ⟨link p.2 l.1,List.mem_flatMap.mpr ⟨p,hp,List.mem_map_of_mem hl⟩,by simp [link]⟩
    exact (clauseFactor_exact ..).mpr ⟨l,hl,(ite_eq_left seen).trans yes⟩

theorem splice_original (f : CNF Nat) (a : Assignment) (guard : (encode f).1.Holds a) :
    splice f a (a ∘ master) = a := by
  funext v
  unfold splice
  split
  · rename_i linked
    obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp linked
    obtain ⟨p,_,used⟩ := List.mem_flatMap.mp he
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp used
    have equal := (link_exact ..).mp (guard _ he)
    change v ∈ [master l.1,copy p.2 l.1] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · change (if (2*l.1)%2=0 then a (master ((2*l.1)/2))
        else a (master (Symbolic.index (2*l.1)))) = a (master l.1)
      rw [ite_eq_left (by omega),show (2*l.1)/2=l.1 by omega]
    · exact (lift_copy ..).trans equal
  · rfl

theorem splice_mix (f : CNF Nat) (outside a b c : Assignment) :
    mix (splice f outside a) (splice f outside b) (splice f outside c) =
      splice f outside (mix a b c) := by
  funext v
  by_cases seen : v ∈ XORSAT.labels (encode f).1
  · simp only [mix,splice,ite_eq_left seen]
    by_cases even : v%2=0 <;> simp [lift,mix,even]
  · simp only [mix,splice,ite_eq_right seen,twice]

theorem small_factor_affine {n : Nat} {cs : Body} (sub : cs ⊆ (encode (formula n)).2)
    (short : cs.length<n) {e : Eqn}
    (entails : ∀ a : Assignment, (encode (formula n)).1.Holds a → Holds cs a → e.Holds a)
    (wanted : Assignment) (guard : (encode (formula n)).1.Holds wanted) : e.Holds wanted := by
  let f := formula n
  obtain ⟨todo,todoSub,cap,model⟩ := cluster_subformula (formula n) cs sub
  obtain ⟨a,b,c,ha,hb,hc,span⟩ := small_mix todoSub (by omega) (wanted ∘ master)
  have sing (z : Assignment) (yes : todo.eval z = true) : AffineSystem.Holds [e] (splice f wanted z) := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact entails _ (splice_guard f wanted z) (splice_clusters f wanted z sub (model z yes))
  have spanLift := AffineWidthTwo.mix3 (sing a ha) (sing b hb) (sing c hc)
  change AffineSystem.Holds [e] (mix (splice f wanted a) (splice f wanted b) (splice f wanted c)) at spanLift
  rw [splice_mix,span,splice_original f wanted guard] at spanLift
  exact spanLift e List.mem_cons_self

theorem iterate_entailed (k n : Nat) (bounded : k<n) (candidates : Equations) (i : Nat)
    (wanted : Assignment) (guard : (encode (formula n)).1.Holds wanted) :
    ((Learning.advance k (encode (formula n)).1 (encode (formula n)).2 candidates)^[i] []).Holds
      wanted := by
  let p := encode (formula n)
  induction i generalizing wanted with
  | zero => simp [AffineSystem.Holds]
  | succ i ih =>
    let known := (Learning.advance k p.1 p.2 candidates)^[i] []
    rw [Function.iterate_succ_apply']
    change (Learning.advance k p.1 p.2 candidates known).Holds wanted
    intro e he
    rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp he).2 with present | learned
    · exact ih wanted guard e (List.contains_iff_mem.mp present)
    · obtain ⟨cs,len,sub,entails⟩ := (Learning.learns_exact ..).mp learned
      exact small_factor_affine sub (by simpa only [len] using bounded) (fun a ha body => entails a (by
        simpa only [AffineSystem.Holds,List.forall_mem_append] using
          And.intro ha (ih a ha)) body) wanted guard

theorem masked_guard_equivalent (k n : Nat) (bounded : k<n) (a : Assignment) :
    let p := encode (formula n)
    (Learning.guard k p.1 p.2).Holds a ↔ p.1.Holds a := by
  let p := encode (formula n)
  constructor
  · exact fun h e he => h e (List.mem_append_left _ he)
  · intro h e he
    rcases List.mem_append.mp he with old | new
    · exact h e old
    · change e ∈ Learning.close k p.1 p.2 at new
      rw [Learning.close_eq_iterate] at new
      exact iterate_entailed k n bounded (Learning.pool p.1 p.2) (Learning.pool p.1 p.2).length a h e new

private theorem context_on_lift (k n : Nat) (enough : 3≤n) (bounded : k<n) (a : Assignment) :
    (Target.context (Learning.guard k (encode (formula n)).1 (encode (formula n)).2)
      (encode (formula n)).2).Holds (lift a) := by
  let p := encode (formula n)
  intro e he
  rcases List.mem_append.mp he with fromGuard | common
  · exact (masked_guard_equivalent k n bounded (lift a)).mpr (lift_guard (formula n) a) e fromGuard
  · obtain ⟨g,hg,selected⟩ := List.mem_flatMap.mp common
    have sub : ([g] : Body) ⊆ p.2 := fun f hf => List.mem_singleton.mp hf ▸ hg
    exact small_factor_affine sub (by simp; omega)
      (fun _ _ model => Target.common_holds (model g List.mem_cons_self) e selected) (lift a) (lift_guard (formula n) a)

private theorem options_nonempty (n : Nat) (enough : 3≤n) :
    ((encode (formula n)).2.any fun g => g.2.isEmpty) = false := by
  apply Bool.eq_false_iff.mpr
  intro empty
  obtain ⟨g,hg,none⟩ := List.any_eq_true.mp empty
  have sub : ([g] : Body) ⊆ (encode (formula n)).2 := fun f hf => List.mem_singleton.mp hf ▸ hg
  obtain ⟨todo,todoSub,cap,model⟩ := cluster_subformula (formula n) [g] sub
  have length : todo.length<n := by change todo.length≤1 at cap; omega
  obtain ⟨a,_,_,yes,_,_,_⟩ := small_mix todoSub length (fun _ => false)
  obtain ⟨F,hF,_⟩ := model a yes g List.mem_cons_self
  rw [List.isEmpty_iff.mp none] at hF
  exact List.not_mem_nil hF

theorem masked_learning_unknown (k n : Nat) (enough : 3≤n) (bounded : k<n) :
    let p := encode (formula n)
    Learning.probe k p.1 p.2 = none := by
  let p := encode (formula n)
  let H := Learning.guard k p.1 p.2
  have live : XORSAT.solve (Target.context H p.2) = true :=
    (XORSAT.solve_eq_true_iff ..).mpr ⟨_,context_on_lift k n enough bounded (fun _ => false)⟩
  have noEmpty : (p.2.any fun g => g.2.isEmpty) = false := options_nonempty n enough
  change Target.probe H p.2 = none
  cases found : Target.probe H p.2 with
  | none => rfl
  | some b =>
    exfalso
    cases b
    · simp only [Target.probe,live,noEmpty,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false] at found
      split at found <;> cases found
    · obtain ⟨a,guard,body⟩ := (Learning.probe_exact k p.1 p.2 found).mp rfl
      exact formula_unsat enough ((encode_exact _).mp ⟨a,body,guard⟩)

theorem masked_prepared_unknown (k n : Nat) (enough : 3≤n) (bounded : k<n) :
    let p := prepared (formula n)
    Learning.probe k p.1 p.2 = none := by
  have admissible : AffinePropagationBarrier.admissible (formula n) = true := by
    apply (AffinePropagationBarrier.admissible_iff _).mpr
    intro c hc
    rw [formula_width enough c hc]
    decide
  simpa only [prepared,Barrier.prepare,ite_eq_left admissible] using masked_learning_unknown k n enough bounded

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.MaskedCycle

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.MaskedCycle.small_factor_affine
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.MaskedCycle.masked_guard_equivalent
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.MaskedCycle.masked_prepared_unknown

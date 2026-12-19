import ResidualBinarySaturationThreePin
import ResidualSharedAffineBinaryProbeWidth
import ResidualBinarySaturationIncrementalQuery

/-! A failed shortening probe uses at most two conflicting pins once the
binary context is consistent. Compile implication paths and the shortening
itself back to resolution while carrying the outer pin guard. -/
namespace CanonicalResidual.LocalBinary.ResolveWidth

open Cslib.Logic.PL
open UnitCutWidth (Bounded Covered covered_empty)
open CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Width (Taut weaken resolve)
open CanonicalResidual.LiteralSelector.NAEMotif (neg)
open LocalBinary.Incremental (pins_extend_iff)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

abbrev Lit := Literal Nat
abbrev Explained (w : Nat) (f : CNF Nat) (r : Clause Nat) := Taut r ∨ Covered w f r

theorem explains_input {w : Nat} {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) (size : r.length ≤ w) :
    Explained w f r :=
  .inr ⟨r,.input hr ((List.toFinset_card_le r).trans size),fun _ => id⟩

private theorem append_mono (g : Clause Nat) {r s : Clause Nat} (sub : r ⊆ s) :
    g ++ r ⊆ g ++ s :=
  fun _ h => (List.mem_append.mp h).elim (List.mem_append_left _) (fun q => List.mem_append_right _ (sub q))

private theorem width_guard {g r : Clause Nat} {w : Nat} (h : g.length + r.length ≤ w) :
    (g ++ r).width ≤ w := (List.toFinset_card_le _).trans (by simpa only [List.length_append] using h)

private theorem guarded_resolvent (g r s : Clause Nat) (v : Nat) :
    (g ++ r).resolvent (g ++ s) v ⊆ g ++ r.resolvent s v := by
  intro l hl
  rcases Clause.mem_resolvent.mp hl with ⟨hl,off⟩ | ⟨hl,off⟩
  · exact (List.mem_append.mp hl).elim (List.mem_append_left _)
      (fun h => List.mem_append_right _ (Clause.mem_resolvent.mpr (.inl ⟨h,off⟩)))
  · exact (List.mem_append.mp hl).elim (List.mem_append_left _)
      (fun h => List.mem_append_right _ (Clause.mem_resolvent.mpr (.inr ⟨h,off⟩)))

private theorem guarded_binary {f b : CNF Nat} {g : Clause Nat} {w : Nat} (cap : g.length + 2 ≤ w)
    (thin : Binary b) (why : ∀ r ∈ b, Explained w f (g ++ r)) {r : Clause Nat} (proof : b.Derives r) :
    r.length ≤ 2 ∧ Explained w f (g ++ r) := by
  induction proof with
  | mem used => exact ⟨thin _ used,why _ used⟩
  | @resolvent left right v _ _ pos negative ih₁ ih₂ =>
    have dropL : (left.filter (· ≠ (v,true))).length < left.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨_,pos,by simp⟩
    have dropR : (right.filter (· ≠ (v,false))).length < right.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨_,negative,by simp⟩
    have size : (left.resolvent right v).length ≤ 2 := by
      rw [Clause.resolvent,List.length_append]
      have := ih₁.1
      have := ih₂.1
      omega
    exact ⟨size,resolve ih₁.2 ih₂.2 (width_guard ((Nat.add_le_add_left size _).trans cap))
      (guarded_resolvent g left right v)⟩

private theorem guarded_dead {f b : CNF Nat} {g : Clause Nat} {w : Nat} (cap : g.length + 2 ≤ w)
    (thin : Binary b) (why : ∀ r ∈ b, Explained w f (g ++ r)) (dead : ¬ b.Satisfiable) :
    Explained w f g := by
  simpa only [List.append_nil] using
    (guarded_binary cap thin why (CNF.derives_nil_of_not_satisfiable dead)).2

private theorem step_join (x y z : Lit) :
    (if y.2 then Clause.resolvent [neg x,y] [neg y,z] y.1 else Clause.resolvent [neg y,z] [neg x,y] y.1) ⊆ [neg x,z] := by
  obtain ⟨v,bit⟩ := y
  cases bit <;> intro l hl <;> simp [Clause.resolvent,neg] at hl ⊢ <;> tauto

private theorem reach_explained {f b : CNF Nat} {g : Clause Nat} {w : Nat} (cap : g.length + 2 ≤ w)
    (why : ∀ r ∈ b, Explained w f (g ++ r)) {x y : Lit} (path : Relation.ReflTransGen b.Implies x y) :
    Explained w f (g ++ [neg x,y]) := by
  induction path with
  | refl =>
    obtain ⟨v,b⟩ := x
    cases b <;> exact .inl ⟨v,List.mem_append_right _ (by simp [neg]),
      List.mem_append_right _ (by simp [neg])⟩
  | @tail y z _ arc ih =>
    obtain ⟨r,hr,_,_,only⟩ := arc
    have edge : Explained w f (g ++ [neg y,z]) :=
      weaken (why r hr) (append_mono g (fun l hl => by simpa [neg,Std.Sat.Literal.negate] using only l hl))
    have bound : (g ++ [neg x,z]).width ≤ w := width_guard cap
    have sub := step_join x y z
    cases h : y.2
    · apply resolve (v := y.1) edge ih bound
      intro l hl
      exact append_mono g (by simpa only [h,Bool.false_eq_true,ite_false] using sub) (guarded_resolvent g _ _ _ hl)
    · apply resolve (v := y.1) ih edge bound
      intro l hl
      exact append_mono g (by simpa only [h,ite_true] using sub) (guarded_resolvent g _ _ _ hl)

theorem cancel_last {f : CNF Nat} {w : Nat} {p : Clause Nat} (size : p.length ≤ w)
    (l : Lit) (yes : Explained w f (p ++ [l])) (no : Explained w f (p ++ [neg l])) :
    Explained w f p := by
  obtain ⟨v,b⟩ := l
  have width : p.width ≤ w := (List.toFinset_card_le _).trans size
  cases b
  · apply resolve (v := v) no yes width
    intro k hk
    rcases Clause.mem_resolvent.mp hk with ⟨mem,away⟩ | ⟨mem,away⟩ <;>
      simpa [neg,away] using mem
  · apply resolve (v := v) yes no width
    intro k hk
    rcases Clause.mem_resolvent.mp hk with ⟨mem,away⟩ | ⟨mem,away⟩ <;>
      simpa [neg,away] using mem

private theorem probe_refutes_pins {b : CNF Nat} (thin : Binary b) {a c d : Lit} (no : probe b a c d = false) :
    ¬ ∃ x : Nat → Bool, b.eval x = true ∧ ∀ l ∈ [neg a,neg c,d], x l.1 = l.2 := by
  rintro ⟨x,model,bits⟩
  have misses (l : Lit) (agree : x (neg l).1 = (neg l).2) : l.eval x = false := by
    obtain ⟨v,pol⟩ := l
    cases pol <;> cases hv : x v <;> simp_all [neg,Literal.eval]
  have yes := (probe_iff thin a c d).mpr ⟨x,model,misses a (bits _ (by simp)),
    misses c (bits _ (by simp)), (Literal.eval_eq_true_iff ..).mpr (bits _ (by simp))⟩
  simp [no] at yes

private theorem shorten_explained {f b : CNF Nat} {g : Clause Nat} {w : Nat} {a c d : Lit}
    (cap : g.length + 2 ≤ w) (thin : Binary b) (why : ∀ r ∈ b, Explained w f (g ++ r))
    (wide : Explained w f (g ++ [a,c,d])) (no : probe b a c d = false) :
    Explained w f (g ++ [a,c]) := by
  by_cases live : b.Satisfiable
  · have failed := (pins_extend_iff thin [neg a,neg c,d]).not.mp (probe_refutes_pins thin no)
    have obstruction : ∃ l ∈ [neg a,neg c,d], ∃ k ∈ [neg a,neg c,d],
        Relation.ReflTransGen b.Implies l k.negate := by
      have off := not_and.mp failed live
      push Not at off
      exact off
    obtain ⟨l,hl,k,hk,path⟩ := obstruction
    have eq : k.negate = neg k := rfl
    rw [eq] at path
    have companions (l : Lit) (hl : l ∈ [neg a,neg c,d]) : neg l ∈ [a,c,neg d] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl ⊢
      rcases hl with rfl | rfl | rfl <;> simp [UnitCutWidth.neg_twice]
    have right : Explained w f ((g ++ [a,c]) ++ [neg d]) := by
      rw [List.append_assoc]
      apply weaken (reach_explained cap why path) (append_mono g ?_)
      intro u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl
      · exact companions l hl
      · exact companions k hk
    have left : Explained w f ((g ++ [a,c]) ++ [d]) := by simpa only [List.append_assoc,List.cons_append,List.nil_append] using wide
    exact cancel_last (by simpa only [List.length_append,List.length_cons,List.length_nil] using cap) d left right
  · exact weaken (guarded_dead cap thin why live) (fun _ h => List.mem_append_left _ h)

private theorem chosen_probe {b : CNF Nat} {r d : Clause Nat} (hit : tryRow b r = some d) :
    ∃ a c e : Lit, r ⊆ [a,c,e] ∧ d = [a,c] ∧ probe b a c e = false := by
  rcases r with _ | ⟨a,_ | ⟨c,_ | ⟨e,_ | ⟨u,tail⟩⟩⟩⟩ <;> simp only [tryRow,reduceCtorEq] at hit
  cases first : probe b a c e
  · simp [shorten,first] at hit
    exact ⟨a,c,e,(fun _ => id),hit.symm,first⟩
  cases second : probe b a e c
  · simp [shorten,first,second] at hit
    exact ⟨a,e,c,by simp [or_comm],hit.symm,second⟩
  cases third : probe b c e a
  · simp [shorten,first,second,third] at hit
    exact ⟨c,e,a,by simp [or_comm],hit.symm,third⟩
  · simp [shorten,first,second,third] at hit

private def Invariant (w : Nat) (f : CNF Nat) (g : Clause Nat) (s : State) : Prop :=
  Binary s.1 ∧ (∀ r ∈ s.1, Explained w f (g ++ r)) ∧ ∀ r ∈ s.2, Explained w f (g ++ r)

private theorem insert_invariant {w : Nat} {f : CNF Nat} {g : Clause Nat} {s : State}
    (cap : g.length + 2 ≤ w) (prior : Invariant w f g s) {r : Clause Nat} (source : Explained w f (g ++ r)) :
    Invariant w f g (insertRow s r) := by
  cases selected : tryRow s.1 r with
  | none =>
    rw [insertRow,selected]
    exact ⟨prior.1,prior.2.1,fun _ h => (List.mem_cons.mp h).elim (fun eq => eq ▸ source) (prior.2.2 _)⟩
  | some d =>
    obtain ⟨a,c,e,sub,rfl,no⟩ := chosen_probe selected
    have learned := shorten_explained cap prior.1 prior.2.1 (weaken source (append_mono g sub)) no
    rw [insertRow,selected]
    exact ⟨fun _ h => (List.mem_cons.mp h).elim (fun eq => eq ▸ (by simp : ([a,c] : Clause Nat).length ≤ 2))
      (prior.1 _),fun _ h => (List.mem_cons.mp h).elim (fun eq => eq ▸ learned) (prior.2.1 _),prior.2.2⟩

private theorem fold_invariant {w : Nat} {f : CNF Nat} {g : Clause Nat} {s : State} (cap : g.length + 2 ≤ w)
    (prior : Invariant w f g s) {todo : CNF Nat} (rows : ∀ r ∈ todo, Explained w f (g ++ r)) :
    Invariant w f g (todo.foldl insertRow s) := by
  induction todo generalizing s with
  | nil => exact prior
  | cons r todo ih =>
    exact ih (insert_invariant cap prior (rows r List.mem_cons_self))
      (fun r hr => rows r (List.mem_cons_of_mem _ hr))

private theorem sweep_invariant {w : Nat} {f : CNF Nat} {g : Clause Nat} {s : State}
    (cap : g.length + 2 ≤ w) (prior : Invariant w f g s) : Invariant w f g (sweep s) := by
  have why := fold_invariant cap (s := (s.1,[])) ⟨prior.1,prior.2.1,by simp⟩ prior.2.2
  exact ⟨why.1,why.2.1,fun r hr => why.2.2 r (List.mem_reverse.mp hr)⟩

theorem saturate_explained {w : Nat} {f h : CNF Nat} {g : Clause Nat} (cap : g.length + 2 ≤ w)
    (source : ∀ r ∈ h, Explained w f (g ++ r)) :
    ∀ r ∈ (saturate h).1, Explained w f (g ++ r) := by
  have iter (n : Nat) : Invariant w f g ((sweep^[n]) (start h)) := by
    induction n with
    | zero => exact ⟨start_binary h,fun r hr => source r (List.mem_filter.mp hr).1,
        fun r hr => source r (List.mem_filter.mp hr).1⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact sweep_invariant cap ih
  exact (iter _).2.1

theorem core_rejection_explained {w : Nat} {f h : CNF Nat} {g : Clause Nat} (cap : g.length + 2 ≤ w)
    (source : ∀ r ∈ h, Explained w f (g ++ r))
    (hit : CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback.rejectCore h = true) :
    Explained w f g := by
  apply guarded_dead cap (saturate_preserves h (fun _ => false)).1 (saturate_explained cap source)
  exact (CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback.core_rejects_iff h).mp hit

#print axioms cancel_last
#print axioms saturate_explained
#print axioms core_rejection_explained

end CanonicalResidual.LocalBinary.ResolveWidth

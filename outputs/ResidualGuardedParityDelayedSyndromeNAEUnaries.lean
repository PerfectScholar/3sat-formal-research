import ResidualGuardedParityDelayedSyndromeLearningMaskedCycle
import ResidualNAEClosureBarrier
import ResidualNAEDirectionalSpan

/-! Small-union NAE instances defeat all one-coordinate affine closures at bounded group width. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseLearning (pin)
open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (Hypergraph ThreeUniform LargeUnions Coloring)
open MaskedCycle (splice_guard splice_clusters splice_mix splice_original)

theorem nae_local_edges {edges : Hypergraph} {todo : CNF Nat}
    (sub : todo ⊆ NAE.encode edges) :
    ∃ chosen : Hypergraph, chosen ⊆ edges ∧ chosen.card ≤ todo.length ∧
      ∀ a : Assignment, Coloring chosen a → todo.eval a = true := by
  induction todo with
  | nil => exact ⟨∅,by simp,by simp,by simp⟩
  | cons c tail ih =>
    obtain ⟨chosen,inside,cap,models⟩ := ih (fun r hr => sub (List.mem_cons_of_mem c hr))
    obtain ⟨e,he,b,rfl⟩ := NAE.mem_encode.mp (sub List.mem_cons_self)
    refine ⟨insert e chosen,Finset.insert_subset_iff.mpr ⟨he,inside⟩,
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ cap),fun a colored => ?_⟩
    obtain ⟨x,hx,y,hy,yes,no⟩ := colored e (Finset.mem_insert_self ..)
    have head : (NAE.row e b).eval a = true := by
      cases b
      · exact NAE.eval_row.mpr ⟨y,hy,no⟩
      · exact NAE.eval_row.mpr ⟨x,hx,yes⟩
    simp only [CNF.eval_cons,Bool.and_eq_true]
    exact ⟨head,models a (fun q hq => colored q (Finset.mem_insert_of_mem hq))⟩

theorem encoded_source_pin (f : CNF Nat) (wanted : Assignment)
    (base : (encode f).1.Holds wanted) (v : Nat) :
    ∃ p : Nat, ∀ a : Assignment,
      a p = wanted (master p) → MaskedCycle.splice f wanted a v = wanted v := by
  by_cases linked : v ∈ XORSAT.labels (encode f).1
  · obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp linked
    obtain ⟨entry,_,used⟩ := List.mem_flatMap.mp he
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp used
    refine ⟨l.1,fun a same => ?_⟩
    have equal := (link_exact ..).mp (base _ he)
    change v ∈ [master l.1,copy entry.2 l.1] at hv
    rw [MaskedCycle.splice,ite_eq_left linked]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · change (if (2*l.1)%2=0 then a ((2*l.1)/2) else a (Symbolic.index (2*l.1))) = _
      rw [ite_eq_left (by omega),show (2*l.1)/2=l.1 by omega]
      exact same
    · exact (lift_copy ..).trans (same.trans equal)
  · exact ⟨0,fun _ _ => ite_eq_right linked⟩

theorem nae_affine_under_pin {edges : Hypergraph} {k : Nat} (uniform : ThreeUniform edges)
    (expand : LargeUnions edges k) {cs : Body} (sub : cs ⊆ (encode (NAE.encode edges)).2)
    (few : cs.length ≤ k) (v : Nat) (b : Bool) (e : Eqn)
    (learn : ∀ a : Assignment, AffineSystem.Holds (pin (v,b)::(encode (NAE.encode edges)).1) a →
      Holds cs a → e.Holds a) (wanted : Assignment)
    (legal : AffineSystem.Holds (pin (v,b)::(encode (NAE.encode edges)).1) wanted) :
    e.Holds wanted := by
  let f := NAE.encode edges
  have base : (encode f).1.Holds wanted := fun r hr => legal r (List.mem_cons_of_mem _ hr)
  obtain ⟨todo,inSource,cap,models⟩ := cluster_subformula f cs sub
  obtain ⟨localEdges,inside,count,colors⟩ := nae_local_edges inSource
  obtain ⟨p,agrees⟩ := encoded_source_pin f wanted base v
  let P : Assignment → Prop := fun a => AffineSystem.Holds [e] (MaskedCycle.splice f wanted a)
  have closed (a b c : Assignment) (A : P a) (B : P b) (C : P c) :
      P (fun w => a w + b w + c w) := by
    have together := AffineWidthTwo.mix3 A B C
    change AffineSystem.Holds [e] (MaskedCycle.mix (MaskedCycle.splice f wanted a)
      (MaskedCycle.splice f wanted b) (MaskedCycle.splice f wanted c))
      at together
    rwa [splice_mix] at together
  have consistent (a : Assignment) (pinSource : a p = (wanted ∘ master) p)
      (colored : Coloring localEdges a) : P a := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    have pinBit : (pin (v,b)).Holds (MaskedCycle.splice f wanted a) :=
      (AffineClauseVolume.pin_holds ..).mpr
        ((agrees a pinSource).trans ((AffineClauseVolume.pin_holds ..).mp (legal _ List.mem_cons_self)))
    have shared := splice_guard f wanted a
    exact learn _ (by simpa only [AffineSystem.Holds,List.forall_mem_cons] using And.intro pinBit shared)
      (splice_clusters f wanted a sub (models a (colors a colored)))
  have result := NAE.spans_pin_slice (fun q hq => uniform q (inside hq))
    (fun t ht nonempty small => expand t (ht.trans inside) nonempty (small.trans (count.trans (cap.trans few))))
    p (wanted ∘ master) closed consistent
  have single : AffineSystem.Holds [e] wanted := by
    simpa only [P,splice_original f wanted base] using result
  exact single _ List.mem_cons_self

private theorem nae_affine_unpinned {edges : Hypergraph} {k : Nat}
    (uniform : ThreeUniform edges) (expand : LargeUnions edges k)
    {cs : Body} (sub : cs ⊆ (encode (NAE.encode edges)).2) (few : cs.length ≤ k) (e : Eqn)
    (learn : ∀ a : Assignment, (encode (NAE.encode edges)).1.Holds a → Holds cs a → e.Holds a)
    (wanted : Assignment) (legal : (encode (NAE.encode edges)).1.Holds wanted) : e.Holds wanted := by
  apply nae_affine_under_pin uniform expand sub few 0 (wanted 0) e
  · exact fun a hp => learn a (fun r hr => hp r (List.mem_cons_of_mem _ hr))
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | old
    · exact (AffineClauseVolume.pin_holds ..).mpr rfl
    · exact legal r old

private theorem nae_no_denial {edges : Hypergraph} {k : Nat}
    (uniform : ThreeUniform edges) (expand : LargeUnions edges k) (v : Nat) (b : Bool) :
    Conditional.denies k (encode (NAE.encode edges)).1 (encode (NAE.encode edges)).2 (pin (v,b)) = false := by
  let f := NAE.encode edges
  let G : Equations := pin (v,b)::(encode f).1
  let w := lift (fun _ => b)
  have fixed (a : Assignment) : (Learning.guard k G (encode f).2).Holds a ↔ G.Holds a :=
    Conditional.redundant_guard k G (encode f).2
      (fun cs len sub e h a ha => nae_affine_under_pin uniform expand sub len.le v b e h a ha) a
  have base : G.Holds w := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | old
    · exact (AffineClauseVolume.pin_holds ..).mpr (by simp [w,lift])
    · exact lift_guard f (fun _ => b) r old
  exact Bool.eq_false_iff.mpr (fun h => (Conditional.denies_exact ..).mp h ⟨w,(fixed w).mpr base⟩)

theorem nae_conditional_guard {edges : Hypergraph} {k : Nat}
    (uniform : ThreeUniform edges) (expand : LargeUnions edges k) :
    Conditional.guard k (encode (NAE.encode edges)).1 (encode (NAE.encode edges)).2 =
      (encode (NAE.encode edges)).1 := by
  let pack := encode (NAE.encode edges)
  have empty : ((Conditional.phases pack.1 pack.2).filter (Conditional.denies k pack.1 pack.2)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    obtain ⟨v,b,rfl⟩ := Conditional.phase_unary he
    exact fun applies => Bool.false_ne_true ((nae_no_denial uniform expand v b).symm.trans applies)
  unfold Conditional.guard Conditional.deductions
  rw [empty]
  exact List.append_nil _

theorem nae_target_none {edges : Hypergraph} {k : Nat}
    (uniform : ThreeUniform edges) (expand : LargeUnions edges k) (positive : 0 < k)
    (bad : ¬ ∃ a, Coloring edges a) (G : Equations)
    (equiv : ∀ a, G.Holds a ↔ (encode (NAE.encode edges)).1.Holds a) :
    Target.probe G (encode (NAE.encode edges)).2 = none := by
  let f := NAE.encode edges
  let pack := encode f
  let a := lift (fun _ => false)
  have base : pack.1.Holds a := lift_guard f _
  have live : XORSAT.solve (Target.context G pack.2) = true := by
    apply (XORSAT.solve_eq_true_iff ..).mpr
    refine ⟨a,fun e he => ?_⟩
    rcases List.mem_append.mp he with old | learned
    · exact (equiv a).mpr base e old
    · obtain ⟨g,hg,keep⟩ := List.mem_flatMap.mp learned
      have sub : ([g] : Body) ⊆ pack.2 := fun q hq => List.mem_singleton.mp hq ▸ hg
      exact nae_affine_unpinned uniform expand sub (by change 1 ≤ k; omega)
        e (fun _ _ h => Target.common_holds (h _ List.mem_cons_self) e keep) a base
  have nonempty : (pack.2.any (fun g => g.2.isEmpty)) = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨g,hg,empty⟩ := List.any_eq_true.mp found
    have sub : ([g] : Body) ⊆ pack.2 := fun q hq => List.mem_singleton.mp hq ▸ hg
    obtain ⟨todo,includes,cap,model⟩ := cluster_subformula f [g] sub
    obtain ⟨chosen,inside,size,localModel⟩ := nae_local_edges includes
    obtain ⟨w,_,colored⟩ := NAE.direction_with_pin (fun q hq => uniform q (inside hq))
      (fun t ht nonempty small => expand t (ht.trans inside) nonempty
        (small.trans (size.trans (cap.trans (by change 1 ≤ k; omega))))) 0 1 false
    obtain ⟨F,hF,_⟩ := model _ (localModel _ (colored false)) g List.mem_cons_self
    rw [List.isEmpty_iff.mp empty] at hF
    exact List.not_mem_nil hF
  change Target.probe G pack.2 = none
  cases found : Target.probe G pack.2 with
  | none => rfl
  | some bit =>
    exfalso
    cases bit
    · simp only [Target.probe,live,nonempty,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false] at found
      split at found <;> cases found
    · obtain ⟨w,guard,body⟩ := (Target.probe_exact _ _ found).mp rfl
      obtain ⟨model,hmodel⟩ := (encode_exact f).mp ⟨w,body,(equiv w).mp guard⟩
      exact bad ⟨model,NAE.eval_encode.mp hmodel⟩

theorem nae_unary_probes_none {edges : Hypergraph} {k : Nat}
    (uniform : ThreeUniform edges) (expand : LargeUnions edges k) (positive : 0 < k)
    (bad : ¬ ∃ a, Coloring edges a) :
    Learning.probe k (encode (NAE.encode edges)).1 (encode (NAE.encode edges)).2 = none ∧
      Conditional.probe k (encode (NAE.encode edges)).1 (encode (NAE.encode edges)).2 = none := by
  constructor
  · unfold Learning.probe
    exact nae_target_none uniform expand positive bad _ (Conditional.redundant_guard k _ _
      (fun cs len sub e h a ha => nae_affine_unpinned uniform expand sub len.le e h a ha))
  · rw [Conditional.probe,nae_conditional_guard uniform expand]
    exact nae_target_none uniform expand positive bad _ (fun _ => Iff.rfl)

theorem nae_prepared {edges : Hypergraph} (uniform : ThreeUniform edges) :
    prepared (NAE.encode edges) = encode (NAE.encode edges) := by
  have ready : AffinePropagationBarrier.admissible (NAE.encode edges) = true := by
    apply (AffinePropagationBarrier.admissible_iff _).mpr
    intro c hc
    obtain ⟨e,he,b,rfl⟩ := NAE.mem_encode.mp hc
    simp [NAE.row,uniform e he]
  simp only [prepared,Barrier.prepare,ite_eq_left ready]

theorem nae_unary_entry_none {edges : Hypergraph} (uniform : ThreeUniform edges)
    (expand : LargeUnions edges 2) (bad : ¬ ∃ a, Coloring edges a) :
    unaryProbe (prepared (NAE.encode edges)) = none := by
  obtain ⟨learning,conditional⟩ := nae_unary_probes_none uniform expand (by decide) bad
  simp only [nae_prepared uniform,unaryProbe,learning,conditional]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.nae_affine_under_pin
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.nae_unary_entry_none

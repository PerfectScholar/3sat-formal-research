import ResidualAffineCoverProjectedTriangleSource
import ResidualAffineCoverTwoCutsIterationInference

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query)
open AffineCoverTwoCuts (ask)
open AffineRelativeBasis (holds_append select_sublist select_length)
open AffineCoverGuard.Restriction (rank rank_drop_le rank_two_activation rank_zero_iff)
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
  (NoTriangle)

set_option maxRecDepth 14700
set_option maxHeartbeats 1900000

def SparseMixed (f : CNF Nat) : Prop :=
  (∀ r ∈ f, (r.length = 3 ∨ r.length = 4) ∧ (support r).card = r.length) ∧
    ∀ c ∈ f, c.length = 3 → ∀ d ∈ f, c ≠ d → (support c ∩ support d).card ≤ 1

theorem prepared_sparse {f : CNF Nat} (linear : HornPair.LinearThree f) (quiet : NoTriangle f) :
    SparseMixed (ordered (prepare f)) := by
  obtain ⟨trace⟩ := prepare_traced linear quiet
  have order : (ordered (prepare f)).Perm (prepare f) := List.perm_insertionSort ..
  exact ⟨fun r used => (trace.origin r (order.mem_iff.mp used)).arity linear,
    fun c hc three d hd diff => (trace.overlap linear quiet (order.mem_iff.mp hc)
      (order.mem_iff.mp hd) diff).2 (Or.inl three)⟩

private noncomputable def pointPins (names : Finset Nat) (a : Assignment) : Equations :=
  names.toList.map fun v => ⟨[v],a v⟩

private theorem pointPins_exact (names : Finset Nat) (a b : Assignment) :
    (pointPins names a).Holds b ↔ ∀ v ∈ names,b v = a v := by
  simp only [pointPins,AffineSystem.Holds,List.forall_mem_map,Finset.mem_toList,
    AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

private theorem deny_pins (r : Clause Nat) (a : Assignment) :
    (deny r).Holds a ↔ ∀ l ∈ r,a l.1 = !l.2 := by
  simp only [deny,AffineClauseLearning.pin,AffineSystem.Holds,List.forall_mem_map,AffineEquation.Holds,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

theorem denial_consistent {r : Clause Nat} (distinct : (r.map Prod.fst).Nodup) :
    XORSAT.Satisfiable (deny r) := by
  induction r with
  | nil => exact ⟨fun _ => false,by simp [deny,AffineSystem.Holds]⟩
  | cons l r ih =>
    have data := List.nodup_cons.mp distinct
    obtain ⟨a,ha⟩ := ih data.2
    refine ⟨Function.update a l.1 (!l.2),(deny_pins _ _).mpr ?_⟩
    intro m used
    rcases List.mem_cons.mp used with same | rest
    · subst m
      exact Function.update_self _ _ _
    · have away : m.1 ≠ l.1 := fun eq => data.1 (eq ▸ List.mem_map_of_mem rest)
      rw [Function.update_of_ne away]
      exact (deny_pins r a).mp ha m rest

theorem rank_ge_free_pins {c : Clause Nat} {board : Equations} {names : Finset Nat} {fixed : Assignment}
    (pins : ∀ a,board.Holds a ↔ ∀ v ∈ names,a v = fixed v)
    (live : XORSAT.Satisfiable (deny c ++ board)) :
    (support c \ names).card ≤ rank board (deny c) := by
  obtain ⟨a,both⟩ := live
  obtain ⟨onDeny,onBase⟩ := (holds_append ..).mp both
  let selected := AffineRelativeBasis.select board (deny c)
  let vars := (selected.map fun e => e.vars.headD 0).toFinset
  have included : support c \ names ⊆ vars := by
    intro v hv
    obtain ⟨fromClause,free⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨l,hl,atV⟩ := support_mem.mp fromClause
    let e := AffineClauseLearning.pin (l.1,!l.2)
    have needed : e ∈ selected := by
      by_contra missing
      let changed : Assignment := fun w => if w=v then !a w else a w
      have remains : board.Holds changed :=
        (pins _).mpr fun w pinned => by
          have apart : w ≠ v := fun eq => free (eq ▸ pinned)
          simpa [changed,apart] using (pins a).mp onBase w pinned
      have satisfies : selected.Holds changed := by
        intro b picked
        have original := List.mem_reverse.mp ((select_sublist board (deny c)).subset picked)
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp original
        have bit := (deny_pins c a).mp onDeny k hk
        have other : k.1 ≠ v := by
          intro eq
          have same : k.1 = l.1 := eq.trans atV.symm
          have clue := (deny_pins c a).mp onDeny l hl
          have rhs : (!k.2) = !l.2 := bit.symm.trans ((congrArg a same).trans clue)
          have ident : AffineClauseLearning.pin (k.1,!k.2) = e := by
            simp [e,AffineClauseLearning.pin,same,rhs]
          exact missing (ident ▸ picked)
        simpa [AffineClauseLearning.pin,AffineEquation.Holds,
          List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,changed,other] using bit
      have verified := (AffineRelativeBasis.select_exact board (deny c) changed remains).mp satisfies
      have before := (deny_pins c a).mp onDeny l hl
      have after := (deny_pins c changed).mp verified l hl
      rw [atV] at before after
      simp [changed,before] at after
    change v ∈ (List.map (fun e : Eqn => e.vars.headD 0) selected).toFinset
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨e,needed,atV⟩
  have cap := List.toFinset_card_le (selected.map fun e => e.vars.headD 0)
  rw [List.length_map] at cap
  exact (Finset.card_le_card included).trans cap

theorem distinct_pin_names {c : Clause Nat} (size : (support c).card = c.length) :
    (c.map Prod.fst).Nodup := by
  have count : (support c).card = (c.map Prod.fst).length := size.trans (List.length_map ..).symm
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp count

theorem denial_rank {c : Clause Nat} (size : (support c).card = c.length) :
    rank [] (deny c) = c.length := by
  have live : XORSAT.Satisfiable (deny c ++ []) := by
    simpa using denial_consistent (distinct_pin_names size)
  have lower := rank_ge_free_pins (names := ∅) (fixed := fun _ => false)
    (fun a => by simp [AffineSystem.Holds]) live
  have upper := select_length [] (deny c)
  rw [Finset.sdiff_empty,size] at lower
  exact Nat.le_antisymm (by simpa [rank,deny] using upper) lower

private theorem recover_scope {c : Clause Nat} {h : Equations}
    (entails : ∀ a : Assignment,(deny c).Holds a → h.Holds a)
    {a b m : Assignment} (on : h.Holds a) (meets : (deny c).Holds m)
    (agrees : ∀ v ∈ support c,b v = a v) : h.Holds b := by
  let mix : Assignment := fun v => a v + b v + m v
  have mixDenies : (deny c).Holds mix := by
    apply (deny_pins _ _).mpr
    intro l hl
    have there := (deny_pins c m).mp meets l hl
    have same := agrees l.1 (support_mem.mpr ⟨l,hl,rfl⟩)
    have cancel : ∀ x y : Bool,x+x+y=y := by decide
    exact (show mix l.1 = m l.1 by
      unfold mix
      rw [same,cancel]).trans there
  have glued := AffineWidthTwo.mix3 on (entails m meets) (entails mix mixDenies)
  have same : (fun v => a v + m v + mix v) = b := by
    funext v
    have cancel : ∀ x y z : Bool,x+z+(x+y+z)=y := by decide
    exact cancel (a v) (b v) (m v)
  rwa [same] at glued

theorem sparse_rank_two_open {g : CNF Nat} (thin : SparseMixed g)
    {h : Equations} (small : rank [] h ≤ 2) (live : XORSAT.Satisfiable h) :
    ask (h,g.map deny) ≠ some false := by
  intro bad
  apply (ask_refutes_iff_closed_inconsistent (h,g.map deny)).mp bad
  by_cases unchanged : AffineCoverClosure.Stable (g.map deny) h
  · obtain ⟨a,on⟩ := live
    exact ⟨a,AffineCoverClosure.close_greatest (h,g.map deny) (fun _ h => h) unchanged a on⟩
  have activated : ∃ d ∈ g.map deny,XORSAT.Satisfiable (d ++ h) ∧ rank h d ≤ 1 := by
    by_contra absent
    apply unchanged
    intro d hd liveD
    change 1 < rank h d
    by_contra size
    exact absent ⟨d,hd,liveD,by omega⟩
  obtain ⟨d,used,dLive,dSmall⟩ := activated
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
  have asAppend : XORSAT.Satisfiable (deny c ++ (h ++ [])) := by simpa using dLive
  have absolute := denial_rank (thin.1 c hc).2
  have dropped := rank_drop_le asAppend
  rw [List.append_nil,absolute] at dropped
  have three : c.length = 3 := by rcases (thin.1 c hc).1 with s | s <;> omega
  have trig := (rank_two_activation asAppend (absolute.trans three) small).mp (by simpa using dSmall)
  have forced (a : Assignment) (on : (deny c).Holds a) : h.Holds a :=
    trig.2 a (by simpa using on)
  have outside : ¬ AffineCoverGuard.Restriction.Entails h (deny c) := by
    intro covers
    have zero := (rank_zero_iff dLive).mpr covers
    omega
  classical
  obtain ⟨a,notImp⟩ := not_forall.mp outside
  obtain ⟨on,off⟩ := not_imp.mp notImp
  obtain ⟨m,mBoth⟩ := dLive
  have mDeny := ((holds_append ..).mp mBoth).1
  let board := pointPins (support c) a
  have within : AffineCoverClosure.Within board h :=
    fun b onBoard => recover_scope forced on mDeny ((pointPins_exact ..).mp onBoard)
  have stable : AffineCoverClosure.Stable (g.map deny) board := by
    intro d entry dOn
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp entry
    by_cases eq : r = c
    · subst r
      obtain ⟨x,both⟩ := dOn
      obtain ⟨denyX,pinned⟩ := (holds_append ..).mp both
      apply False.elim
      apply off
      apply (deny_pins c a).mpr
      intro l hl
      have agrees := (pointPins_exact ..).mp pinned l.1 (support_mem.mpr ⟨l,hl,rfl⟩)
      exact agrees.symm.trans ((deny_pins c x).mp denyX l hl)
    · have overlap := thin.2 c hc three r hr (Ne.symm eq)
      have split := Finset.card_sdiff_add_card_inter (support r) (support c)
      rw [Finset.inter_comm] at overlap
      have shape := thin.1 r hr
      have rank := rank_ge_free_pins (pointPins_exact (support c) a) dOn
      change (support r \ support c).card ≤ AffineCoverGuard.Restriction.rank board (deny r) at rank
      change 1 < AffineCoverGuard.Restriction.rank board (deny r)
      rcases shape.1 with len | len <;> omega
  have atBoard : board.Holds a := (pointPins_exact ..).mpr (fun _ _ => rfl)
  exact ⟨a,AffineCoverClosure.close_greatest (h,g.map deny) within stable a atBoard⟩

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier


import ResidualAffineBinaryPacketsSolve

/-! Partition a mixed instance by the joint supports of its equations and clauses. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open PhaseJoin
open AffineRows (Eqn Equations)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (localRows mem_local)
open TwoTerminal.SignedIncidence
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions region_cover region_closed region_agree componentQuery)

abbrev Scope := List Nat

def rowSupport (e : Eqn) : Clause Nat := e.vars.map fun v => (v,true)

def scaffold (s : State) : CNF Nat := s.2 ++ s.1.map rowSupport

def scopes (s : State) : List Scope := regions (scaffold s)

def localState (s : State) (ns : Scope) : State :=
  (s.1.filter (fun e => e.vars.any ns.contains),localRows s.2 ns)

def impossibleRow (e : Eqn) : Bool := e.vars.isEmpty && e.rhs

def inconsistent (s : State) : Bool := s.2.contains [] || s.1.any impossibleRow

def mergeAnswers (replies : List (Option Bool)) : Option Bool :=
  if replies.contains (some false) then some false
  else if replies.all (fun r => r == some true) then some true else none

def run (solve : State → Option Bool) (s : State) : Option Bool :=
  if inconsistent s then some false
  else mergeAnswers ((scopes s).map fun ns => solve (localState s ns))

private theorem in_affine {s : State} {ns : Scope} {e : Eqn} :
    e ∈ (localState s ns).1 ↔ e ∈ s.1 ∧ ∃ v ∈ e.vars, v ∈ ns := by
  simp only [localState,List.mem_filter,List.any_eq_true,List.contains_iff_mem]

private theorem affine_row {s : State} {e : Eqn} (used : e ∈ s.1) : rowSupport e ∈ scaffold s :=
  List.mem_append_right _ (List.mem_map_of_mem used)

private theorem affine_literal {e : Eqn} {v : Nat} (used : v ∈ e.vars) : (v,true) ∈ rowSupport e :=
  List.mem_map_of_mem used

theorem affine_closed {s : State} {ns : Scope} (scope : ns ∈ scopes s)
    {e : Eqn} (used : e ∈ (localState s ns).1) : e.vars ⊆ ns := by
  obtain ⟨source,w,hw,inside⟩ := in_affine.mp used
  have touch : rowSupport e ∈ localRows (scaffold s) ns :=
    mem_local.mpr ⟨affine_row source,(w,true),affine_literal hw,inside⟩
  exact fun v hv => region_closed scope touch (affine_literal hv)

theorem ordinary_closed {s : State} {ns : Scope} (scope : ns ∈ scopes s)
    {r : Clause Nat} (used : r ∈ (localState s ns).2) : ∀ l ∈ r,l.1 ∈ ns := by
  obtain ⟨source,l,hl,inside⟩ := mem_local.mp used
  have touch : r ∈ localRows (scaffold s) ns :=
    mem_local.mpr ⟨List.mem_append_left _ source,l,hl,inside⟩
  exact fun m hm => region_closed scope touch hm

theorem satisfies_local {s : State} (sat : Satisfiable s) (ns : Scope) :
    Satisfiable (localState s ns) := by
  obtain ⟨a,base,ordinary⟩ := sat
  refine ⟨a,fun e used => base e (in_affine.mp used).1,?_⟩
  exact (CNF.eval_eq_true_iff ..).mpr fun r used => (CNF.eval_eq_true_iff ..).mp ordinary r (mem_local.mp used).1

private theorem inconsistent_false_of_sat {s : State} (model : Satisfiable s) :
    inconsistent s = false := by
  obtain ⟨a,affine,ordinary⟩ := model
  apply Bool.eq_false_iff.mpr
  intro stop
  have cause : s.2.contains [] = true ∨ s.1.any impossibleRow = true := by
    simpa only [inconsistent,Bool.or_eq_true] using stop
  rcases cause with dead | dead
  · have h := (CNF.eval_eq_true_iff ..).mp ordinary [] (List.contains_iff_mem.mp dead)
    simp at h
  · obtain ⟨e,used,h⟩ := List.any_eq_true.mp dead
    obtain ⟨empty,rhs⟩ := Bool.and_eq_true_iff.mp h
    have invalid := affine e used
    simp [AffineEquation.Holds,List.isEmpty_iff.mp empty,rhs] at invalid

theorem factor_exact {s : State} (live : inconsistent s = false) :
    Satisfiable s ↔ ∀ ns ∈ scopes s,Satisfiable (localState s ns) := by
  constructor
  · exact fun hs ns _ => satisfies_local hs ns
  · intro solved
    classical
    choose model aff cnf using solved
    let a (v : Nat) : Bool :=
      if h : ∃ ns ∈ scopes s,v ∈ ns then model (Classical.choose h) (Classical.choose_spec h).1 v else false
    have agrees {ns : Scope} (found : ns ∈ scopes s) {v : Nat} (present : v ∈ ns) :
        a v = model ns found v := by
      have picked : ∃ scope ∈ scopes s, v ∈ scope := ⟨ns,found,present⟩
      have same : Classical.choose picked = ns :=
        region_agree (Classical.choose_spec picked).1 found (Classical.choose_spec picked).2 present
      unfold a
      rw [dite_eq_left picked]
      cases same
      rfl
    refine ⟨a,?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    · intro e used
      by_cases empty : e.vars = []
      · have rhs : e.rhs = false := Bool.eq_false_iff.mpr fun bad => by
          have dead : s.1.any impossibleRow = true :=
            List.any_eq_true.mpr ⟨e,used,by simp [impossibleRow,empty,bad]⟩
          have stop : inconsistent s = true := by
            unfold inconsistent
            rw [dead,Bool.or_true]
          exact Bool.noConfusion (stop.symm.trans live)
        simp [AffineEquation.Holds,empty,rhs,← Bool.zero_eq_false]
      · obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil e.vars empty
        obtain ⟨ns,active,hit⟩ := region_cover
          (CNF.mem_vars.mpr ⟨rowSupport e,affine_row used,true,affine_literal hv⟩)
        have localUsed : e ∈ (localState s ns).1 := in_affine.mpr ⟨used,v,hv,hit⟩
        have same := List.map_congr_left (fun w hw => agrees active (affine_closed active localUsed hw))
        change (e.vars.map a).sum = e.rhs
        rw [same]
        exact aff ns active e localUsed
    · intro r used
      have nonempty : r ≠ [] := fun h => by
        have dead : s.2.contains [] = true := List.contains_iff_mem.mpr (h ▸ used)
        have stop : inconsistent s = true := by
          unfold inconsistent
          rw [dead,Bool.true_or]
        exact Bool.noConfusion (stop.symm.trans live)
      obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r nonempty
      obtain ⟨ns,active,hit⟩ := region_cover (CNF.mem_vars.mpr ⟨r,List.mem_append_left _ used,l.2,hl⟩)
      have localUsed : r ∈ (localState s ns).2 := mem_local.mpr ⟨used,l,hl,hit⟩
      have same := Clause.eval_congr (fun m hm => agrees active (ordinary_closed active localUsed m hm))
      exact same.trans ((CNF.eval_eq_true_iff ..).mp (cnf ns active) r localUsed)

theorem run_exact {solve : State → Option Bool}
    (sound : ∀ {s b}, solve s = some b → (b = true ↔ Satisfiable s))
    {s : State} {b : Bool} (hit : run solve s = some b) : b = true ↔ Satisfiable s := by
  by_cases bad : inconsistent s = true
  · have out : false = b := by simpa only [run,bad,ite_true,Option.some.injEq] using hit
    subst b
    exact iff_of_false (by decide) (fun good => Bool.noConfusion (bad.symm.trans (inconsistent_false_of_sat good)))
  · have live := Bool.eq_false_iff.mpr bad
    let replies := (scopes s).map fun ns => solve (localState s ns)
    have found : mergeAnswers replies = some b := by simpa only [run,live,Bool.false_eq_true,ite_false] using hit
    by_cases dead : replies.contains (some false) = true
    · have out : false = b := by simpa only [mergeAnswers,dead,ite_true,Option.some.injEq] using found
      subst b
      obtain ⟨ns,_,answer⟩ := List.mem_map.mp (List.contains_iff_mem.mp dead)
      exact iff_of_false (by decide) (fun global =>
        Bool.noConfusion ((sound answer).mpr (satisfies_local global ns)))
    · have no := Bool.eq_false_iff.mpr dead
      by_cases complete : replies.all (fun r => r == some true) = true
      · have out : true = b := by
          simpa only [mergeAnswers,no,Bool.false_eq_true,ite_false,complete,ite_true,Option.some.injEq] using found
        subst b
        refine ⟨fun _ => (factor_exact live).mpr ?_,fun _ => rfl⟩
        intro ns used
        have selected : solve (localState s ns) ∈ replies := List.mem_map_of_mem used
        exact (sound (beq_iff_eq.mp (List.all_eq_true.mp complete _ selected))).mp rfl
      · simp only [mergeAnswers,no,Bool.false_eq_true,ite_false,ite_eq_right complete,reduceCtorEq] at found

theorem run_total {solve : State → Option Bool} {s : State}
    (ready : ∀ ns ∈ scopes s,(solve (localState s ns)).isSome = true) :
    (run solve s).isSome = true := by
  unfold run
  split
  · rfl
  · let replies := (scopes s).map fun ns => solve (localState s ns)
    have all : ∀ r ∈ replies,r.isSome = true := by
      intro r used
      obtain ⟨ns,member,rfl⟩ := List.mem_map.mp used
      exact ready ns member
    change (mergeAnswers replies).isSome = true
    unfold mergeAnswers
    split
    · rfl
    · rename_i no
      have yes : replies.all (fun r => r == some true) = true := by
        apply List.all_eq_true.mpr
        intro r used
        obtain ⟨b,rfl⟩ := Option.isSome_iff_exists.mp (all r used)
        cases b
        · exact (no (List.contains_iff_mem.mpr used)).elim
        · rfl
      rw [ite_eq_left yes]
      rfl

/-- A constraint-respecting tag is constant on each discovered joint support. -/
theorem scope_tag {s : State} (tag : Nat → Nat)
    (stable : ∀ r ∈ scaffold s, ∀ a ∈ r, ∀ b ∈ r, tag a.1 = tag b.1)
    {ns : Scope} (active : ns ∈ scopes s) :
    ∃ t, (∃ v, v ∈ ns) ∧ ∀ v ∈ ns, tag v = t := by
  let q := componentQuery (scaffold s)
  have listed : ns ∈ Components.catalogue q := Components.discover_mem.mp active
  obtain ⟨root,rootActive,same⟩ := Cofactor.Blocks.block_cases listed
  refine ⟨tag root,⟨root,same ▸ Components.seed_hit rootActive⟩,?_⟩
  have preserved {v : Nat} (path : Relation.ReflTransGen (Components.hop q) root v) : tag v = tag root := by
    induction path with
    | refl => rfl
    | tail _ edge earlier =>
      obtain ⟨_,r,used,⟨x,hx⟩,⟨y,hy⟩⟩ := edge
      exact (stable r used _ hy _ hx).trans earlier
  exact fun v seen => preserved (Components.block_walk rootActive same seen)

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents

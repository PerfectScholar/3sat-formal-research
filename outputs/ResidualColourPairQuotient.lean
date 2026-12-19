import ResidualColourApexLiftNative

/-! Test opposite colour relations with one certified refuter, then keep the forced relation. -/
namespace CanonicalResidual.ColourApexFold.PairQuotient

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

set_option maxHeartbeats 1450000

def pool (vs : List Nat) : List Edge :=
  vs.flatMap fun x => (vs.filter fun y => x ≤ y).map fun y => (x,y)

def normalize (g : Graph) : Graph := (g.1,(pool g.1).filter fun e => adjacent g e.1 e.2)

def missing (g : Graph) (e : Edge) : Bool := e.1 < e.2 && !adjacent g e.1 e.2

def candidates (g : Graph) : List Edge := (pool g.1).filter (missing g)

def addEdge (g : Graph) (e : Edge) : Graph := (g.1,e :: g.2)

def rename (e : Edge) (x : Nat) : Nat := if x == e.2 then e.1 else x

def identify (g : Graph) (e : Edge) : Graph :=
  (g.1.filter (· != e.2),g.2.map fun l => (rename e l.1,rename e l.2))

def dead (g : Graph) : Bool := g.1.any (fun u => adjacent g u u) || ApexLift.rejects g

def probe (g : Graph) (e : Edge) : Option (Option Graph) :=
  let different := addEdge g e
  let same := identify g e
  if dead different then
    if dead same then some none else some (some (normalize same))
  else if dead same then some (some (normalize different)) else none

def step (g : Graph) : Option Graph :=
  if dead g then none else ((candidates g).findSome? (probe g)).getD (some g)

def advance (s : Option Graph) : Option Graph := s.bind step

def potential (g : Graph) : Nat := g.1.length + (candidates g).length

def fuel (g : Graph) : Nat := 1 + g.1.length + g.1.length * g.1.length

def run (g : Graph) : Option Graph := advance^[fuel g] (some (normalize g))

def ScopedEdges (g : Graph) : Prop := ∀ e ∈ g.2,e.1 ∈ g.1 ∧ e.2 ∈ g.1
def Feasible (st : Option Graph) : Prop := st.elim False (fun g => Colourable g 3)

theorem mem_pool {vs : List Nat} {e : Edge} : e ∈ pool vs ↔ e.1 ∈ vs ∧ e.2 ∈ vs ∧ e.1 ≤ e.2 := by
  constructor
  · intro h
    obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    exact ⟨hx,(List.mem_filter.mp hy).1,of_decide_eq_true (List.mem_filter.mp hy).2⟩
  · rintro ⟨hx,hy,le⟩
    exact List.mem_flatMap.mpr ⟨e.1,hx,List.mem_map.mpr ⟨e.2,List.mem_filter.mpr ⟨hy,decide_eq_true le⟩,Prod.eta _⟩⟩

theorem pool_sublist {xs ys : List Nat} (sub : xs.Sublist ys) : (pool xs).Sublist (pool ys) := by
  unfold pool
  exact (List.Sublist.flatMap_right xs (fun u _ => (sub.filter (fun v => u ≤ v)).map (u,·))).trans
    (sub.flatMap (fun u => (ys.filter fun v => u ≤ v).map (u,·)))

theorem pool_count (vs : List Nat) : (pool vs).length ≤ vs.length * vs.length := by
  have sub : (pool vs).Sublist (vs.flatMap fun u => vs.map (u,·)) :=
    List.Sublist.flatMap_right vs (fun u _ => List.filter_sublist.map (u,·))
  have count : ∀ xs : List Nat, (xs.flatMap fun u => vs.map (u,·)).length = xs.length * vs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons u xs ih => simp [ih,Nat.add_mul,Nat.add_comm]
  exact sub.length_le.trans_eq (count vs)

theorem mem_candidates {g : Graph} {e : Edge} : e ∈ candidates g ↔
    e.1 ∈ g.1 ∧ e.2 ∈ g.1 ∧ e.1 < e.2 ∧ adjacent g e.1 e.2 = false := by
  simp only [candidates,List.mem_filter,mem_pool,missing,Bool.and_eq_true_iff,decide_eq_true_eq,Bool.not_eq_true']
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2.1,h.2.2⟩,
    fun h => ⟨⟨h.1,h.2.1,h.2.2.1.le⟩,h.2.2.1,h.2.2.2⟩⟩

theorem normalize_scoped (g : Graph) : ScopedEdges (normalize g) := by
  intro e he
  have h := mem_pool.mp (List.mem_filter.mp he).1
  exact ⟨h.1,h.2.1⟩

theorem normalize_edges (g : Graph) : (normalize g).2.Sublist (pool g.1) := List.filter_sublist

theorem normalize_adjacent {g : Graph} {u v : Nat} (hu : u ∈ g.1) (hv : v ∈ g.1) :
    adjacent (normalize g) u v = adjacent g u v := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro edge
    rcases adjacent_iff.mp edge with first | next
    · exact (List.mem_filter.mp first).2
    · rw [adjacent_symm]
      exact (List.mem_filter.mp next).2
  · intro edge
    apply adjacent_iff.mpr
    rcases le_total u v with first | next
    · exact .inl (List.mem_filter.mpr ⟨mem_pool.mpr ⟨hu,hv,first⟩,edge⟩)
    · exact .inr (List.mem_filter.mpr ⟨mem_pool.mpr ⟨hv,hu,next⟩,(adjacent_symm g u v) ▸ edge⟩)

theorem normalize_exact (g : Graph) (k : Nat) : Colourable (normalize g) k ↔ Colourable g k := by
  apply exists_congr
  intro a
  constructor <;> intro good <;> intro u hu v hv edge
  · exact good u hu v hv (by rwa [normalize_adjacent (g := g) hu hv])
  · exact good u hu v hv (by rwa [normalize_adjacent (g := g) hu hv] at edge)

theorem add_exact {g : Graph} {e : Edge} (hu : e.1 ∈ g.1) (hv : e.2 ∈ g.1) (k : Nat) :
    Colourable (addEdge g e) k ↔ ∃ a : Nat → Fin k,Proper g a ∧ a e.1 ≠ a e.2 := by
  constructor
  · rintro ⟨a,fit⟩
    refine ⟨a,fun u hu' v hv' link => fit u hu' v hv' ?_,fit _ hu _ hv (adjacent_iff.mpr (.inl List.mem_cons_self))⟩
    exact adjacent_iff.mpr ((adjacent_iff.mp link).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))
  · rintro ⟨a,fit,diff⟩
    refine ⟨a,fun u hu' v hv' link => ?_⟩
    rcases adjacent_iff.mp link with fwd | bwd
    · rcases List.mem_cons.mp fwd with same | old
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        exact diff
      · exact fit u hu' v hv' (adjacent_iff.mpr (.inl old))
    · rcases List.mem_cons.mp bwd with same | old
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        exact diff.symm
      · exact fit u hu' v hv' (adjacent_iff.mpr (.inr old))

private theorem rename_mem {g : Graph} {e : Edge} {x : Nat} (hu : e.1 ∈ g.1) (distinct : e.1 ≠ e.2)
    (used : x ∈ g.1) : rename e x ∈ (identify g e).1 := by
  by_cases same : x = e.2
  · exact List.mem_filter.mpr ⟨by simpa [rename,same] using hu,by simp [rename,same,distinct]⟩
  · exact List.mem_filter.mpr ⟨by simpa [rename,same] using used,by simp [rename,same]⟩

theorem identify_exact {g : Graph} {e : Edge} (scope : ScopedEdges g) (hu : e.1 ∈ g.1) (distinct : e.1 ≠ e.2)
    (k : Nat) : Colourable (identify g e) k ↔ ∃ a : Nat → Fin k,Proper g a ∧ a e.1 = a e.2 := by
  constructor
  · rintro ⟨a,fit⟩
    refine ⟨a ∘ rename e,?_,by simp [rename,distinct]⟩
    intro u oldU v oldV edge
    have related : adjacent (identify g e) (rename e u) (rename e v) = true := by
      apply adjacent_iff.mpr
      exact (adjacent_iff.mp edge).imp List.mem_map_of_mem List.mem_map_of_mem
    exact fit _ (rename_mem hu distinct oldU) _ (rename_mem hu distinct oldV) related
  · rintro ⟨a,fit,equal⟩
    have preserved (x : Nat) : a (rename e x) = a x := by
      by_cases same : x = e.2
      · simpa [rename,same] using equal
      · simp [rename,same]
    have direct (u v : Nat) (link : (u,v) ∈ (identify g e).2) : a u ≠ a v := by
      obtain ⟨old,used,proof⟩ := List.mem_map.mp link
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj proof.symm
      rw [preserved,preserved]
      exact fit _ (scope old used).1 _ (scope old used).2 (adjacent_iff.mpr (.inl used))
    refine ⟨a,fun u _ v _ link => ?_⟩
    rcases adjacent_iff.mp link with first | next
    · exact direct u v first
    · exact (direct v u next).symm

theorem dead_sound {g : Graph} (hit : dead g = true) : ¬ Colourable g 3 := by
  rcases Bool.or_eq_true_iff.mp hit with self | lifted
  · obtain ⟨u,used,loop⟩ := List.any_eq_true.mp self
    rintro ⟨a,fit⟩
    exact fit u used u used loop rfl
  · exact ApexLift.rejects_sound lifted

theorem probe_exact {g : Graph} {e : Edge} {out : Option Graph} (scope : ScopedEdges g)
    (used : e ∈ candidates g) (hit : probe g e = some out) : Feasible out ↔ Colourable g 3 := by
  obtain ⟨hu,hv,lt,_⟩ := mem_candidates.mp used
  have agree := identify_exact scope hu (Nat.ne_of_lt lt) 3
  have differ := add_exact hu hv 3
  cases hd : dead (addEdge g e) <;> cases hs : dead (identify g e) <;> simp [probe,hd,hs] at hit
  · obtain rfl := hit.symm
    refine (normalize_exact _ _).trans ⟨fun yes => ?_,fun yes => ?_⟩
    · obtain ⟨a,fit,_⟩ := differ.mp yes
      exact ⟨a,fit⟩
    · obtain ⟨a,fit⟩ := yes
      have no : a e.1 ≠ a e.2 := fun same => dead_sound hs (agree.mpr ⟨a,fit,same⟩)
      exact differ.mpr ⟨a,fit,no⟩
  · obtain rfl := hit.symm
    refine (normalize_exact _ _).trans ⟨fun yes => ?_,fun yes => ?_⟩
    · obtain ⟨a,fit,_⟩ := agree.mp yes
      exact ⟨a,fit⟩
    · obtain ⟨a,fit⟩ := yes
      have support := Classical.byContradiction (fun distinct => dead_sound hd (differ.mpr ⟨a,fit,distinct⟩))
      exact agree.mpr ⟨a,fit,support⟩
  · obtain rfl := hit.symm
    refine iff_of_false (by simp [Feasible]) ?_
    rintro ⟨a,fit⟩
    by_cases same : a e.1 = a e.2
    · exact dead_sound hs (agree.mpr ⟨a,fit,same⟩)
    · exact dead_sound hd (differ.mpr ⟨a,fit,same⟩)

theorem candidates_shrink {g next : Graph} (vs : next.1.Sublist g.1)
    (edges : ∀ u ∈ next.1,∀ v ∈ next.1,adjacent g u v = true → adjacent next u v = true) :
    (candidates next).Sublist (candidates g) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨candidates next,List.filter_sublist.trans (pool_sublist vs),?_⟩
  apply (List.filter_eq_self.mpr ?_).symm
  intro e used
  obtain ⟨hu,hv,lt,no⟩ := mem_candidates.mp used
  have before : adjacent g e.1 e.2 = false := Bool.eq_false_iff.mpr
    (fun yes => Bool.false_ne_true (no.symm.trans (edges e.1 hu e.2 hv yes)))
  simp [missing,lt,before]

theorem add_progress {g : Graph} {e : Edge} (used : e ∈ candidates g) :
    potential (normalize (addEdge g e)) < potential g := by
  let t := normalize (addEdge g e)
  have grows (u : Nat) (hu : u ∈ t.1) (v : Nat) (hv : v ∈ t.1) (edge : adjacent g u v = true) :
      adjacent t u v = true := by
    change adjacent (normalize (addEdge g e)) u v = true
    rw [normalize_adjacent (g := addEdge g e) hu hv]
    exact adjacent_iff.mpr ((adjacent_iff.mp edge).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))
  have sub := candidates_shrink (g := g) (next := t) (List.Sublist.refl _) grows
  have gone : e ∉ candidates t := by
    intro remains
    obtain ⟨hu,hv,_,no⟩ := mem_candidates.mp remains
    have added : adjacent t e.1 e.2 = true := by
      change adjacent (normalize (addEdge g e)) e.1 e.2 = true
      rw [normalize_adjacent (g := addEdge g e) hu hv]
      exact adjacent_iff.mpr (.inl List.mem_cons_self)
    exact Bool.false_ne_true (no.symm.trans added)
  have fewer : (candidates t).length < (candidates g).length :=
    Nat.lt_of_not_ge (fun ge => gone ((sub.eq_of_length_le ge).symm ▸ used))
  change g.1.length + (candidates t).length < g.1.length + (candidates g).length
  omega

theorem identify_progress {g : Graph} {e : Edge} (used : e ∈ candidates g) :
    potential (normalize (identify g e)) < potential g := by
  let t := normalize (identify g e)
  have grows (u : Nat) (hu : u ∈ t.1) (v : Nat) (hv : v ∈ t.1) (edge : adjacent g u v = true) :
      adjacent t u v = true := by
    have uStay := bne_iff_ne.mp (List.mem_filter.mp hu).2
    have vStay := bne_iff_ne.mp (List.mem_filter.mp hv).2
    change adjacent (normalize (identify g e)) u v = true
    rw [normalize_adjacent (g := identify g e) hu hv]
    apply adjacent_iff.mpr
    rcases adjacent_iff.mp edge with first | next
    · exact .inl (List.mem_map.mpr ⟨(u,v),first,by simp [rename,uStay,vStay]⟩)
    · exact .inr (List.mem_map.mpr ⟨(v,u),next,by simp [rename,uStay,vStay]⟩)
  have sub := candidates_shrink (g := g) (next := t) List.filter_sublist grows
  have fewer : t.1.length < g.1.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨e.2,(mem_candidates.mp used).2.1,by simp⟩
  unfold potential
  exact Nat.add_lt_add_of_lt_of_le fewer sub.length_le

theorem probe_progress {g t : Graph} {e : Edge} (used : e ∈ candidates g) (hit : probe g e = some (some t)) :
    t.1.Sublist g.1 ∧ t.2.Sublist (pool t.1) ∧ potential t < potential g := by
  cases hd : dead (addEdge g e) <;> cases hs : dead (identify g e) <;> simp [probe,hd,hs] at hit
  · obtain rfl := hit.symm
    exact ⟨List.Sublist.refl _,normalize_edges _,add_progress used⟩
  · obtain rfl := hit.symm
    exact ⟨List.filter_sublist,normalize_edges _,identify_progress used⟩

theorem step_exact {g : Graph} (scope : ScopedEdges g) : Feasible (step g) ↔ Colourable g 3 := by
  unfold step
  split
  · rename_i bad
    exact iff_of_false (by simp [Feasible]) (dead_sound bad)
  · cases found : (candidates g).findSome? (probe g) with
    | none => simp [Feasible]
    | some out =>
      obtain ⟨e,he,hit⟩ := List.exists_of_findSome?_eq_some found
      exact probe_exact scope he hit

theorem step_progress {g t : Graph} (h : step g = some t) :
    t = g ∨ (t.1.Sublist g.1 ∧ t.2.Sublist (pool t.1) ∧ potential t < potential g) := by
  unfold step at h
  split at h
  · contradiction
  · cases found : (candidates g).findSome? (probe g) with
    | none =>
      have same : some g = some t := by simpa only [found,Option.getD_none] using h
      exact .inl (Option.some.inj same).symm
    | some out =>
      have outEq : out = some t := by simpa only [found,Option.getD_some] using h
      subst out
      obtain ⟨e,he,hit⟩ := List.exists_of_findSome?_eq_some found
      exact .inr (probe_progress he hit)

def Within (original : Graph) (s : Option Graph) : Prop :=
  ∀ g, s = some g → g.1.Sublist original.1 ∧ g.2.Sublist (pool original.1)

theorem initial_within (g : Graph) : Within g (some (normalize g)) := by
  intro h same
  obtain rfl := Option.some.inj same
  exact ⟨List.Sublist.refl _,normalize_edges g⟩

theorem advance_within {g : Graph} {s : Option Graph} (bound : Within g s) : Within g (advance s) := by
  intro t created
  cases s with
  | none => contradiction
  | some old =>
    have before := bound old rfl
    rcases step_progress created with rfl | ⟨smaller,edges,_⟩
    · exact before
    · have inside := smaller.trans before.1
      exact ⟨inside,edges.trans (pool_sublist inside)⟩

private theorem advance_exact (s : Option Graph) (domain : ∀ h,s = some h → ScopedEdges h) :
    Feasible (advance s) ↔ Feasible s := by
  cases s with
  | none => rfl
  | some g => exact step_exact (domain g rfl)

private theorem step_scoped {g h : Graph} (scope : ScopedEdges g) (used : step g = some h) : ScopedEdges h := by
  rcases step_progress used with rfl | ⟨_,subset,_⟩
  · exact scope
  · intro e he
    obtain ⟨x,y,_⟩ := mem_pool.mp (subset.subset he)
    exact ⟨x,y⟩

theorem iterate_exact (g : Graph) (n : Nat) : Feasible (advance^[n] (some (normalize g))) ↔ Colourable g 3 := by
  have stableScope (i : Nat) : ∀ h, advance^[i] (some (normalize g)) = some h → ScopedEdges h := by
    induction i with
    | zero => intro h found; obtain rfl := Option.some.inj found; exact normalize_scoped g
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      generalize advance^[i] (some (normalize g)) = state at ih ⊢
      intro h done
      cases state with
      | none => contradiction
      | some old => exact step_scoped (ih old rfl) done
  induction n with
  | zero => exact normalize_exact g 3
  | succ n ih => rw [Function.iterate_succ_apply']; exact (advance_exact _ (stableScope n)).trans ih

private theorem stable_after (s : Option Graph) (n : Nat)
    (budget : ∀ g,s = some g → potential g < n) : advance (advance^[n] s) = advance^[n] s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | none => rfl
    | some g => exact (Nat.not_lt_zero _ (budget g rfl)).elim
  | succ n ih =>
    by_cases equal : advance s = s
    · rw [Function.iterate_fixed equal,equal]
    · rw [Function.iterate_succ_apply]
      apply ih
      intro t hit
      cases s with
      | none => contradiction
      | some g =>
        rcases step_progress hit with same | ⟨_,_,decrease⟩
        · exact (equal (by rw [hit,same])).elim
        · have prior := budget g rfl
          omega

theorem run_fixed (g : Graph) : advance (run g) = run g := by
  apply stable_after
  intro t found
  obtain rfl := Option.some.inj found
  have cap := (List.length_filter_le (missing (normalize g)) (pool g.1)).trans (pool_count g.1)
  change g.1.length + (candidates (normalize g)).length < 1 + g.1.length + g.1.length*g.1.length
  change (candidates (normalize g)).length ≤ g.1.length*g.1.length at cap
  omega

theorem run_exact (g : Graph) : Feasible (run g) ↔ Colourable g 3 := iterate_exact g (fuel g)

theorem run_exhausts {g t : Graph} (found : run g = some t) :
    dead t = false ∧ ∀ e ∈ candidates t, probe t e = none := by
  have done : step t = some t := by
    have fixed := run_fixed g
    rw [found] at fixed
    exact fixed
  have live : dead t = false := Bool.eq_false_iff.mpr (fun hit => by simp [step,hit] at done)
  refine ⟨live,List.findSome?_eq_none_iff.mp ?_⟩
  cases selected : (candidates t).findSome? (probe t) with
  | none => rfl
  | some out =>
    have eq : out = some t := by simpa only [step,live,Bool.false_eq_true,ite_false,selected,Option.getD_some] using done
    subst out
    obtain ⟨e,used,hit⟩ := List.exists_of_findSome?_eq_some selected
    exact (Nat.lt_irrefl _ (probe_progress used hit).2.2).elim

theorem run_none_of_round (g : Graph) {n : Nat} (within : n ≤ fuel g)
    (hit : advance^[n] (some (normalize g)) = none) : run g = none := by
  have beyond : fuel g = (fuel g - n) + n := by omega
  unfold run
  rw [beyond,Function.iterate_add_apply,hit]
  exact Function.iterate_fixed (f := advance) (x := none) rfl _

def rejects (g : Graph) : Bool := !(run g).isSome

theorem rejects_sound {g : Graph} (hit : rejects g = true) : ¬ Colourable g 3 := by
  have empty : run g = none := by simpa [rejects,Option.isSome_iff_ne_none] using hit
  exact fun yes => (by simpa [empty,Feasible] using (run_exact g).mpr yes)

def attempt (s : Mixed) : Option Bool :=
  match readGraph s with
  | some g => if rejects g then some false else none
  | none => none

theorem attempt_exact {s : Mixed} {b : Bool} (hit : attempt s = some b) : b = true ↔ Satisfiable s := by
  unfold attempt at hit
  cases found : readGraph s with
  | none => simp [found] at hit
  | some g =>
    cases bad : rejects g
    · simp [found,bad] at hit
    · have no : b = false := by simpa [found,bad] using hit.symm
      subst b
      exact iff_of_false Bool.false_ne_true (fun sat => rejects_sound bad ((read_graph_exact found).mp sat))

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt (Raw.decode f)).orElse fun _ => ApexLift.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at hit
  cases direct : attempt (Raw.decode f) with
  | none =>
    rw [direct,Option.orElse_none] at hit
    exact ApexLift.solve_cnf_exact hit
  | some d =>
    rw [direct,Option.orElse_some,Option.some.injEq] at hit
    subst d
    exact (attempt_exact direct).trans (Raw.decode_sat f)

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (prior : ApexLift.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  rw [solveCNF]
  cases direct : attempt (Raw.decode f) with
  | none => exact prior
  | some a =>
    have agrees : a = true ↔ b = true :=
      ((attempt_exact direct).trans (Raw.decode_sat f)).trans (ApexLift.solve_cnf_exact prior).symm
    exact congrArg some (Bool.eq_iff_iff.mpr agrees)

end CanonicalResidual.ColourApexFold.PairQuotient

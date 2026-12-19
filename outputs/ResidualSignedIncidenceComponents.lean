import ResidualSignedIncidenceComponent
import ResidualPhaseRelativeBorderSearchNative

/-! Discover the signed-incidence components once each from an active-name worklist. -/
namespace CanonicalResidual.TwoTerminal.SignedIncidence.Components

open Cslib.Logic.PL
open PhaseJoin.Cofactor
open ProjectionWidth.RelativeBorder.Search (fuel full_reach_closed)

set_option maxHeartbeats 900000

abbrev State := Names × List Names

def query (f : CNF Nat) : Trim.Query := (f,inside f)

def atSeed (q : Trim.Query) (v : Nat) : Names := Blocks.offer (fuel q) q v

def catalogue (q : Trim.Query) : List Names := Blocks.blocks (fuel q) q

def tick (q : Trim.Query) (s : State) : State :=
  match s.1 with
  | [] => s
  | v :: rest =>
    let b := atSeed q v
    (rest.filter (fun w => !b.contains w), b :: s.2)

def discover (q : Trim.Query) : List Names :=
  ((tick q)^[fuel q] (Blocks.active q,[])).2

theorem seed_hit {q : Trim.Query} {v : Nat} (active : v ∈ Blocks.active q) : v ∈ atSeed q v :=
  (Blocks.offer_mem active).mpr (Blocks.reach_active active _).1

theorem seed_catalogued {q : Trim.Query} {v : Nat} (active : v ∈ Blocks.active q) :
    atSeed q v ∈ catalogue q :=
  List.mem_dedup.mpr (List.mem_map_of_mem active)

theorem catalogue_closed {q : Trim.Query} {b : Names} (used : b ∈ catalogue q) : Blocks.Closed q b := by
  obtain ⟨v,active,rfl⟩ := Blocks.block_cases used
  intro r hr l hl permitted
  obtain ⟨inQ,w,hw,here⟩ := mem_local.mp hr
  have inReach := (Blocks.offer_mem active).mp here
  exact (Blocks.offer_mem active).mpr ((full_reach_closed active) r (mem_local.mpr ⟨inQ,w,hw,inReach⟩)
    l hl permitted)

theorem catalogue_ready (q : Trim.Query) : Blocks.ready (fuel q) q = true := by
  apply List.all_eq_true.mpr
  intro b used
  exact Blocks.check_iff.mpr
    ⟨(Blocks.block_unique used).length_le_of_subset (Blocks.block_scope used),catalogue_closed used⟩

private structure Invariant (q : Trim.Query) (s : State) : Prop where
  active : s.1 ⊆ Blocks.active q
  found : s.2 ⊆ catalogue q
  todo : ∀ b ∈ catalogue q, b ∈ s.2 ∨ ∃ v ∈ s.1, v ∈ b
  separated : ∀ v ∈ s.1,∀ b ∈ s.2,v ∉ b
  unique : s.2.Nodup

private theorem initial_invariant (q : Trim.Query) : Invariant q (Blocks.active q,[]) := by
  refine ⟨fun _ h => h,fun _ h => (List.not_mem_nil h).elim,?_,?_,List.nodup_nil⟩
  · intro b used
    obtain ⟨v,active,rfl⟩ := Blocks.block_cases used
    exact .inr ⟨v,active,seed_hit active⟩
  · intro v _ b hb
    exact (List.not_mem_nil hb).elim

private theorem tick_keeps {q : Trim.Query} {s : State} (good : Invariant q s) : Invariant q (tick q s) := by
  rcases s with ⟨front,done⟩
  cases front with
  | nil => exact good
  | cons v rest =>
    let b := atSeed q v
    have live := good.active List.mem_cons_self
    have known := seed_catalogued live
    have atB := seed_hit live
    have before {w : Nat} (hw : w ∈ rest.filter (fun w => !b.contains w)) : w ∈ v :: rest :=
      List.mem_cons_of_mem _ (List.mem_filter.mp hw).1
    have remains {w : Nat} (hw : w ∈ rest.filter (fun w => !b.contains w)) : w ∉ b := by
      simpa using (List.mem_filter.mp hw).2
    change Invariant q (rest.filter (fun w => !b.contains w),b :: done)
    refine ⟨fun w hw => good.active (before hw),?_,?_,?_,?_⟩
    · intro c hc
      exact (List.mem_cons.mp hc).elim (fun eq => eq.symm ▸ known) (fun inDone => good.found inDone)
    · intro c hc
      rcases good.todo c hc with earlier | ⟨w,work,atC⟩
      · exact .inl (List.mem_cons_of_mem _ earlier)
      · by_cases common : w ∈ b
        · have eq := Blocks.overlap_equal (catalogue_ready q) hc known atC common
          exact .inl (eq.symm ▸ List.mem_cons_self)
        · have notRoot : w ≠ v := fun eq => common (eq.symm ▸ atB)
          have onTail := (List.mem_cons.mp work).resolve_left notRoot
          exact .inr ⟨w,List.mem_filter.mpr ⟨onTail,by simpa using common⟩,atC⟩
    · intro w hw c hc
      rcases List.mem_cons.mp hc with rfl | old
      · exact remains hw
      · exact good.separated w (before hw) c old
    · exact List.nodup_cons.mpr ⟨fun h => good.separated v List.mem_cons_self b h atB,good.unique⟩

private theorem iterate_invariant (q : Trim.Query) (k : Nat) :
    Invariant q ((tick q)^[k] (Blocks.active q,[])) := by
  induction k with
  | zero => exact initial_invariant q
  | succ k ih => rw [Function.iterate_succ_apply']; exact tick_keeps ih

private theorem exhausted (q : Trim.Query) (s : State) (k : Nat) (enough : s.1.length ≤ k) :
    ((tick q)^[k] s).1 = [] := by
  induction k generalizing s with
  | zero => exact List.length_eq_zero_iff.mp (by simpa using enough)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    obtain ⟨front,done⟩ := s
    cases front with
    | nil => exact Nat.zero_le _
    | cons v rest =>
      exact (List.length_filter_le ..).trans (Nat.le_of_succ_le_succ enough)

theorem discover_mem {q : Trim.Query} {b : Names} : b ∈ discover q ↔ b ∈ catalogue q := by
  have all := iterate_invariant q (fuel q)
  constructor
  · exact fun h => all.found h
  · intro h
    rcases all.todo b h with done | ⟨v,onList,_⟩
    · exact done
    · rw [exhausted q (Blocks.active q,[]) (fuel q) (le_rfl)] at onList
      exact (List.not_mem_nil onList).elim

theorem discover_nodup (q : Trim.Query) : (discover q).Nodup :=
  (iterate_invariant q (fuel q)).unique

theorem discover_count (q : Trim.Query) : (discover q).length ≤ (Blocks.active q).length := by
  have less := (discover_nodup q).length_le_of_subset (fun _ h => discover_mem.mp h)
  exact less.trans ((List.dedup_sublist _).length_le.trans (List.length_map _).le)

theorem active_query (f : CNF Nat) : Blocks.active (query f) = inside f := by
  change f.distinctVars.filter (inside f).contains = f.distinctVars.filter (eligible f)
  apply List.filter_congr
  intro v hv
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,inside,List.mem_filter,hv,true_and]

def hop (q : Trim.Query) (x y : Nat) : Prop :=
  y ∈ Blocks.active q ∧ ∃ r ∈ q.1, (∃ bit : Bool,(x,bit) ∈ r) ∧ (∃ bit : Bool,(y,bit) ∈ r)

private theorem reach_walk {q : Trim.Query} {root z : Nat} {k : Nat} (seen : z ∈ Blocks.reach k q root) :
    Relation.ReflTransGen (hop q) root z := by
  induction k generalizing z with
  | zero =>
    have eq : z = root := List.mem_singleton.mp seen
    subst z
    exact .refl
  | succ k ih =>
    rw [Blocks.reach_succ] at seen
    obtain ⟨live,earlier | adjacent⟩ := Blocks.mem_grow.mp seen
    · exact ih earlier
    · obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp adjacent)
      obtain ⟨inQ,⟨u,c⟩,uIn,before⟩ := mem_local.mp hr
      exact (ih before).tail ⟨live,r,inQ,⟨c,uIn⟩,⟨b,used⟩⟩

theorem block_walk {q : Trim.Query} {b : Names} {root : Nat} (active : root ∈ Blocks.active q)
    (eq : atSeed q root = b) {z : Nat} (inB : z ∈ b) : Relation.ReflTransGen (hop q) root z :=
  reach_walk ((Blocks.offer_mem active).mp (eq.symm ▸ inB))

end CanonicalResidual.TwoTerminal.SignedIncidence.Components

import ResidualAffineObservationRankBalance
import ResidualAffinePhaseMaskSeparatorSolver

/-! Exact sharing across the independent packets of every cut phase. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations Eqn)
open AffineClauseVolume (Query Satisfiable)
open Cofactor (Assignment)
open ClosedComponentSqueeze (assignments)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 2100000
set_option maxRecDepth 13500

abbrev Menus := List (List Query)
abbrev Reply := Query × Option Bool

def rawMenus (k : Nat) (q : Query) (cut : List Nat) : Menus :=
  (assignments k (cutBasis q.1 cut)).map (phasePackets q cut)

def pool (ps : List Query) : Query :=
  ((ps.flatMap Prod.fst).dedup,(ps.flatMap Prod.snd).dedup)

def key (p q : Query) : Query :=
  (p.1.filter fun e => q.1.contains e,p.2.filter fun c => q.2.contains c)

def menus (k : Nat) (q : Query) (cut : List Nat) : Menus :=
  let raw := rawMenus k q cut
  let p := pool raw.flatten
  raw.map (List.map (key p))

def keys (ms : Menus) : List Query := ms.flatten.dedup

theorem keys_nodup (ms : Menus) : (keys ms).Nodup := List.nodup_dedup _

theorem key_board {ps : List Query} {q : Query} (used : q ∈ ps) (e : Eqn) :
    e ∈ (key (pool ps) q).1 ↔ e ∈ q.1 := by
  change e ∈ ((ps.flatMap Prod.fst).dedup.filter fun e => q.1.contains e) ↔ _
  rw [List.mem_filter,List.contains_iff_mem,List.mem_dedup]
  exact ⟨And.right,fun h => ⟨List.mem_flatMap.mpr ⟨q,used,h⟩,h⟩⟩

theorem key_clause {ps : List Query} {q : Query} (used : q ∈ ps) (c : Clause Nat) :
    c ∈ (key (pool ps) q).2 ↔ c ∈ q.2 := by
  change c ∈ ((ps.flatMap Prod.snd).dedup.filter fun c => q.2.contains c) ↔ _
  rw [List.mem_filter,List.contains_iff_mem,List.mem_dedup]
  exact ⟨And.right,fun h => ⟨List.mem_flatMap.mpr ⟨q,used,h⟩,h⟩⟩

theorem key_satisfiable {ps : List Query} {q : Query} (used : q ∈ ps) :
    Satisfiable (key (pool ps) q) ↔ Satisfiable q := by
  apply exists_congr
  intro a
  simp only [AffineSystem.Holds,CNF.eval_eq_true_iff,key_board used,key_clause used]

private theorem key_scope {ps : List Query} {q : Query} (used : q ∈ ps) (v : Nat) :
    v ∈ (key (pool ps) q).2.distinctVars ↔ v ∈ q.2.distinctVars := by
  simp only [CNF.mem_distinctVars,CNF.mem_vars,key_clause used]

private theorem rank_homogeneous (F : Equations) (ns : List Nat) :
    rank (homogeneous F) ns = rank F ns := by
  simp only [rank,cutBasis,homogeneous,List.map_map,Function.comp_def]

private theorem homogeneous_live (F : Equations) : XORSAT.Satisfiable (homogeneous F) := by
  refine ⟨fun _ => false,AffineTriangularPivots.zero_model ?_⟩
  intro e he
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp he
  rfl

private theorem rank_transfer {F G : Equations} {ns ms : List Nat}
    (live : XORSAT.Satisfiable F) (sub : ns ⊆ ms)
    (preserve : ∀ a : Assignment, F.Holds a → G.Holds a) : rank F ns ≤ rank G ms := by
  apply free_length_le_rank (cutBasis_nodup F ns)
    (fun _ h => sub (List.mem_dedup.mp ((cutBasis_sublist F ns).subset h)))
  intro wanted
  obtain ⟨a,ha,reads⟩ := cutBasis_realizes live ns wanted
  exact ⟨a,preserve a ha,reads⟩

/-- Transport the observation rank even when the affine equations are inconsistent. -/
theorem key_rank {ps : List Query} {q : Query} (used : q ∈ ps) :
    observationRank (key (pool ps) q) = observationRank q := by
  let child := key (pool ps) q
  have same (a : Assignment) : (homogeneous child.1).Holds a ↔ (homogeneous q.1).Holds a := by
    simp only [homogeneous,AffineSystem.Holds,List.forall_mem_map,child,key_board used]
  have forward := rank_transfer (homogeneous_live child.1)
    (fun v h => (key_scope used v).mp h) (fun a => (same a).mp)
  have backward := rank_transfer (homogeneous_live q.1)
    (fun v h => (key_scope used v).mpr h) (fun a => (same a).mpr)
  simpa only [observationRank,rank_homogeneous,child] using Nat.le_antisymm forward backward

/-- Exact equivalence of the disjunction of the packet conjunctions after sharing. -/
theorem menus_exact {k : Nat} {q : Query} {cut : List Nat} (fit : rank q.1 cut ≤ k) :
    Satisfiable q ↔ ∃ ps ∈ menus k q cut, ∀ p ∈ ps, Satisfiable p := by
  let raw := rawMenus k q cut
  let p := pool raw.flatten
  have original : Satisfiable q ↔ ∃ rs ∈ raw, ∀ r ∈ rs, Satisfiable r := by
    rw [phase_cases q (cutBasis q.1 cut) fit]
    constructor
    · rintro ⟨word,used,sat⟩
      exact ⟨_,List.mem_map_of_mem used,(Components.pieces_sat _).mp sat⟩
    · rintro ⟨rs,used,all⟩
      obtain ⟨word,listed,rfl⟩ := List.mem_map.mp used
      exact ⟨word,listed,(Components.pieces_sat _).mpr all⟩
  rw [original]
  constructor
  · rintro ⟨rs,used,all⟩
    refine ⟨rs.map (key p),List.mem_map_of_mem used,?_⟩
    intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    exact (key_satisfiable (List.mem_flatten.mpr ⟨rs,used,hr⟩)).mpr (all r hr)
  · rintro ⟨ps,used,all⟩
    obtain ⟨rs,hr,rfl⟩ := List.mem_map.mp used
    exact ⟨rs,hr,fun r present =>
      (key_satisfiable (List.mem_flatten.mpr ⟨rs,hr,present⟩)).mp (all _ (List.mem_map_of_mem present))⟩

def table (answer : Query → Option Bool) (ms : Menus) : List Reply :=
  (keys ms).map fun p => (p,answer p)

def lookup (ts : List Reply) (p : Query) : Option Bool :=
  ((ts.find? (fun entry => entry.1 == p)).getD (([],[]),none)).2

theorem table_count (answer : Query → Option Bool) (ms : Menus) :
    (table answer ms).length = (keys ms).length := List.length_map _

theorem lookup_exact {answer : Query → Option Bool} {ms : Menus} {p : Query}
    (used : p ∈ ms.flatten) : lookup (table answer ms) p = answer p := by
  unfold lookup
  cases h : (table answer ms).find? (fun entry => entry.1 == p) with
  | none =>
    have member : (p,answer p) ∈ table answer ms := List.mem_map_of_mem (List.mem_dedup.mpr used)
    have absent := List.find?_eq_none.mp h _ member
    simp at absent
  | some entry =>
    obtain ⟨child,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    have same : child = p := beq_iff_eq.mp (List.find?_some (p := fun entry : Reply => entry.1 == p) h)
    simp only [Option.getD_some,same]

def collectRows (ts : List Reply) (ms : Menus) : Option Bool :=
  Separator.somePhase (ms.map fun ps => GuardFactor.collect (ps.map (lookup ts)))

def evaluate (answer : Query → Option Bool) (ms : Menus) : Option Bool :=
  collectRows (table answer ms) ms

theorem evaluate_eq (answer : Query → Option Bool) (ms : Menus) :
    evaluate answer ms = Separator.somePhase (ms.map fun ps => GuardFactor.collect (ps.map answer)) := by
  unfold evaluate collectRows
  congr 1
  apply List.map_congr_left
  intro ps hps
  congr 1
  exact List.map_congr_left (fun p hp => lookup_exact (List.mem_flatten.mpr ⟨ps,hps,hp⟩))

private theorem and_exact {answer : Query → Option Bool} {ps : List Query} {b : Bool}
    (correct : ∀ p ∈ ps, ∀ bit, answer p = some bit → (bit = true ↔ Satisfiable p))
    (hit : GuardFactor.collect (ps.map answer) = some b) :
    b = true ↔ ∀ p ∈ ps, Satisfiable p := by
  by_cases bad : (ps.map answer).any (· == some false) = true
  · have eq : false = b := by simpa [GuardFactor.collect,bad] using hit
    subst b
    obtain ⟨_,listed,reply⟩ := List.any_eq_true.mp bad
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp listed
    exact iff_of_false Bool.false_ne_true fun all =>
      Bool.false_ne_true ((correct p hp false (beq_iff_eq.mp reply)).mpr (all p hp))
  · by_cases yes : (ps.map answer).all (· == some true) = true
    · have eq : true = b := by simpa [GuardFactor.collect,bad,yes] using hit
      subst b
      exact iff_of_true rfl (fun p hp => (correct p hp true
        (beq_iff_eq.mp (List.all_eq_true.mp yes _ (List.mem_map_of_mem hp)))).mp rfl)
    · simp [GuardFactor.collect,bad,yes] at hit

theorem evaluate_exact {answer : Query → Option Bool} {ms : Menus} {b : Bool}
    (correct : ∀ p ∈ keys ms, ∀ bit, answer p = some bit → (bit = true ↔ Satisfiable p))
    (hit : evaluate answer ms = some b) :
    b = true ↔ ∃ ps ∈ ms, ∀ p ∈ ps, Satisfiable p := by
  rw [evaluate_eq] at hit
  let rs := ms.map fun ps => GuardFactor.collect (ps.map answer)
  have localExact (ps : List Query) (used : ps ∈ ms) (out : Bool)
      (done : GuardFactor.collect (ps.map answer) = some out) : out = true ↔ ∀ p ∈ ps,Satisfiable p :=
    and_exact (fun p hp => correct p (List.mem_dedup.mpr (List.mem_flatten.mpr ⟨ps,used,hp⟩))) done
  by_cases yes : rs.any (· == some true) = true
  · have eq : true = b := by simpa [Separator.somePhase,rs,yes] using hit
    subst b
    obtain ⟨_,listed,reply⟩ := List.any_eq_true.mp yes
    obtain ⟨ps,used,rfl⟩ := List.mem_map.mp listed
    exact iff_of_true rfl ⟨ps,used,(localExact ps used true (beq_iff_eq.mp reply)).mp rfl⟩
  · by_cases no : rs.all (· == some false) = true
    · have eq : false = b := by simpa [Separator.somePhase,rs,yes,no] using hit
      subst b
      refine iff_of_false Bool.false_ne_true ?_
      rintro ⟨ps,used,all⟩
      have reply := beq_iff_eq.mp (List.all_eq_true.mp no _ (List.mem_map_of_mem used))
      exact Bool.false_ne_true ((localExact ps used false reply).mpr all)
    · simp [Separator.somePhase,rs,yes,no] at hit

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared
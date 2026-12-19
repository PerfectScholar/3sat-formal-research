import ResidualParallelBinaryPivotPackets
import ResidualProjectedPinsSharedOracle

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateBinaryPackets

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin Cofactor
open GuardComponents (Block Query accepts)
open PrivatePivotBinaryInterface (raw blocks inside_kept)
open BinaryComponentInterface (inside)
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffinePairPackets (Models)
open BinaryExactClosurePackets (entails entails_exact)
open ParallelBinaryPivotPackets (SplitRow live live_exact unitOnly key summary_width)
open GuardImplicationTable (Oracle build conflict_exact)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
  (boundary_exact)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 450000
set_option maxRecDepth 22500

def body (b : Block) : CNF Nat := (b.filter fun r => r.1.isEmpty).map Prod.snd
def demands (b : Block) : Block := b.filter fun r => !r.1.isEmpty

def narrow (g : CNF Nat) : Bool := g.all fun r => decide (r.length ≤ 2)

theorem narrow_exact (g : CNF Nat) : narrow g = true ↔ ∀ r ∈ g,r.length ≤ 2 := by
  simp [narrow,List.all_eq_true]

def active (b : Block) (x : Assignment) : Clause Nat :=
  (b.filter fun r => !(r.1.eval x)).map key

def guardUnion (r s : SplitRow) : Clause Nat := (r.1 ++ s.1).dedup

def collisions (o : Oracle) (b : Block) : CNF Nat :=
  b.flatMap fun r => (b.filter fun s => !ProjectedPins.Shared.compatible o (key r) (key s)).map (guardUnion r)

theorem guard_union_exact (r s : SplitRow) (x : Assignment) :
    (guardUnion r s).eval x = true ↔ r.1.eval x = true ∨ s.1.eval x = true := by
  simp only [guardUnion,Clause.eval_eq_true_iff,List.mem_dedup,List.mem_append]
  constructor
  · rintro ⟨l,hl,h⟩
    exact hl.elim (fun got => Or.inl ⟨l,got,h⟩) (fun got => Or.inr ⟨l,got,h⟩)
  · rintro (⟨l,hl,h⟩|⟨l,hl,h⟩)
    · exact ⟨l,Or.inl hl,h⟩
    · exact ⟨l,Or.inr hl,h⟩

private theorem active_member {b : Block} {x : Assignment} {l : Literal Nat} :
    l ∈ active b x ↔ ∃ r ∈ b, r.1.eval x ≠ true ∧ key r = l := by
  simp [active,List.mem_map,List.mem_filter,and_assoc]

theorem collisions_exact (o : Oracle) (b : Block) (x : Assignment) :
    (collisions o b).eval x = true ↔
      (active b x).all (fun l => (active b x).all (ProjectedPins.Shared.compatible o l)) = true := by
  constructor
  · intro on
    apply List.all_eq_true.mpr
    intro l used
    apply List.all_eq_true.mpr
    intro k seen
    obtain ⟨r,hr,noR,rfl⟩ := active_member.mp used
    obtain ⟨s,hs,noS,rfl⟩ := active_member.mp seen
    apply Bool.eq_true_of_not_eq_false
    intro bad
    have row : guardUnion r s ∈ collisions o b :=
      List.mem_flatMap.mpr ⟨r,hr,List.mem_map_of_mem (List.mem_filter.mpr ⟨hs,by simp [bad]⟩)⟩
    exact ((guard_union_exact r s x).mp ((CNF.eval_eq_true_iff ..).mp on _ row)).elim noR noS
  · intro works
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨r,hr,rows⟩ := List.mem_flatMap.mp hc
    obtain ⟨s,seen,rfl⟩ := List.mem_map.mp rows
    obtain ⟨hs,bad⟩ := List.mem_filter.mp seen
    apply (guard_union_exact r s x).mpr
    by_cases on : r.1.eval x = true
    · exact Or.inl on
    · refine Or.inr ?_
      by_contra noS
      have rk : key r ∈ active b x := active_member.mpr ⟨r,hr,on,rfl⟩
      have sk : key s ∈ active b x := active_member.mpr ⟨s,hs,noS,rfl⟩
      have yes := List.all_eq_true.mp (List.all_eq_true.mp works _ rk) _ sk
      simp [yes] at bad

theorem split_accepts {b : Block} (units : unitOnly (demands b) = true) (x a : Assignment) :
    accepts b x a ↔ (body b).eval a = true ∧ ∀ l ∈ active (demands b) x,a l.1 = l.2 := by
  have single (r : SplitRow) (used : r ∈ demands b) : r.2.eval a = true ↔ a (key r).1 = (key r).2 := by
    obtain ⟨l,eq⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp (List.all_eq_true.mp units r used))
    simp only [key,eq,List.headD_cons,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval_eq_true_iff]
  constructor
  · intro good
    constructor
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro c used
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
      have empty : r.1 = [] := by simpa using (List.mem_filter.mp hr).2
      exact (good _ (List.mem_filter.mp hr).1).resolve_left (by simp [empty,Clause.eval_nil])
    · intro l hl
      obtain ⟨r,used,off,rfl⟩ := active_member.mp hl
      exact (single r used).mp ((good r (List.mem_filter.mp used).1).resolve_left off)
  · rintro ⟨base,requires⟩ r used
    by_cases empty : r.1 = []
    · exact Or.inr ((CNF.eval_eq_true_iff ..).mp base r.2
        (List.mem_map_of_mem (f := Prod.snd) (List.mem_filter.mpr ⟨used,by simp [empty]⟩)))
    · by_cases on : r.1.eval x = true
      · exact Or.inl on
      · have found : r ∈ demands b := List.mem_filter.mpr ⟨used,by simpa using empty⟩
        exact Or.inr ((single r found).mpr (requires _ (active_member.mpr ⟨r,found,on,rfl⟩)))

theorem private_extension {b : Block} (thin : ∀ r ∈ body b,r.length ≤ 2)
    (units : unitOnly (demands b) = true) (x : Assignment) :
    (∃ a,accepts b x a) ↔ (build (body b)).1 = false ∧
       (collisions (build (body b)) (demands b)).eval x = true := by
  simp only [split_accepts units]
  rw [← ProjectedPins.viable_exact thin,← ProjectedPins.Shared.pairwise_extend thin,
    ProjectedPins.Shared.check,Bool.and_eq_true_iff,Bool.not_eq_true',
    ← collisions_exact]

def trim (g f : CNF Nat) : CNF Nat := f.filter fun r => !entails g r

theorem trim_exact {g f : CNF Nat} (thin : ∀ r ∈ g,r.length ≤ 2) (x : Assignment)
    (base : g.eval x = true) : (trim g f).eval x = true ↔ f.eval x = true := by
  simp only [CNF.eval_eq_true_iff,trim]
  constructor
  · intro ok r used
    by_cases test : entails g r = true
    · exact (entails_exact thin r).mp test x base
    · exact ok r (List.mem_filter.mpr ⟨used,by simpa using test⟩)
  · exact fun ok r used => ok r (List.mem_filter.mp used).1

def buildSummary (g : CNF Nat) (t : Block) (o : Oracle) : Option (CNF Nat) :=
  if o.1 then some [[]] else
    let extra := trim g (collisions o (demands t))
    if narrow extra then some (g ++ extra) else none

def compile (g : CNF Nat) (b : Block) : Option (CNF Nat) :=
  let t := live g b
  if narrow (body t) && unitOnly (demands t) then buildSummary g t (build (body t)) else none

theorem build_summary_exact {g h : CNF Nat} {t : Block} (thin : ∀ r ∈ g,r.length ≤ 2)
    (hidden : ∀ r ∈ body t,r.length ≤ 2) (units : unitOnly (demands t) = true)
    (hit : buildSummary g t (build (body t)) = some h) :
    (∀ r ∈ h,r.length ≤ 2) ∧
    ∀ x : Assignment,h.eval x = true ↔ g.eval x = true ∧ ∃ a,accepts t x a := by
  simp only [buildSummary] at hit
  split at hit
  · rename_i dead
    obtain rfl := (Option.some.inj hit).symm
    refine ⟨by simp,?_⟩
    intro x
    constructor
    · intro impossible
      simp [CNF.eval_cons,Clause.eval_nil] at impossible
    · rintro ⟨_,model⟩
      have alive := ((private_extension hidden units x).mp model).1
      exact False.elim (Bool.noConfusion (alive.symm.trans dead))
  · rename_i notDead
    split at hit
    · rename_i size
      obtain rfl := (Option.some.inj hit).symm
      refine ⟨fun r hr => (List.mem_append.mp hr).elim (thin r) ((narrow_exact _).mp size r),?_⟩
      intro x
      rw [CNF.eval_append,Bool.and_eq_true_iff,private_extension hidden units]
      have alive : (build (body t)).1 = false := by simpa using notDead
      exact and_congr_right fun base => by simp only [alive,true_and,trim_exact thin x base]
    · contradiction

theorem compile_exact {g h : CNF Nat} {b : Block} (thin : ∀ r ∈ g,r.length ≤ 2)
    (hit : compile g b = some h) :
    (∀ r ∈ h,r.length ≤ 2) ∧
    ∀ x : Assignment,h.eval x = true ↔ g.eval x = true ∧ ∃ a,accepts b x a := by
  simp only [compile] at hit
  split at hit
  · rename_i ready
    obtain ⟨hidden,units⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨width,exact_⟩ := build_summary_exact thin ((narrow_exact _).mp hidden) units hit
    exact ⟨width,fun x => (exact_ x).trans (and_congr_right fun on => exists_congr (live_exact thin on))⟩
  · contradiction

def certify (b : Block) : Option (CNF Nat) :=
  (compile [] b).orElse fun _ => compile (ParallelBinaryPivotPackets.summary b) b

theorem certify_unconditional {b : Block} {h : CNF Nat} (done_ : compile [] b = some h) :
    certify b = some h := by simp [certify,done_]

def report (b : Block) : Option State :=
  ((certify b).map (fun g => (([],g) : State))).orElse (fun _ => ParallelBinaryPivotPackets.report b)

theorem report_exact {q : Query} {b : Block} {out : State} (used : b ∈ blocks q)
    (hit : report b = some out) :
    (∀ r ∈ out.2,r.length ≤ 2) ∧
    (∀ x,Models out x → ∃ a,accepts b x a) ∧
    (∀ x a,accepts b x a → Models out (blend q.2 x a)) := by
  cases h : certify b with
  | none => exact ParallelBinaryPivotPackets.report_exact used (by simpa [report,h] using hit)
  | some g =>
    have shape : ([],g) = out := by simpa [report,h] using hit
    subst out
    have preserve (seed : CNF Nat) (width : ∀ r ∈ seed,r.length ≤ 2)
        (result : compile seed b = some g)
        (sound : ∀ x a,accepts b x a → seed.eval (blend q.2 x a) = true) :
        (∀ r ∈ g,r.length ≤ 2) ∧
        (∀ x,Models ([],g) x → ∃ a,accepts b x a) ∧
        (∀ x a,accepts b x a → Models ([],g) (blend q.2 x a)) := by
      obtain ⟨thin,exact_⟩ := compile_exact width result
      refine ⟨thin,fun x model => ((exact_ x).mp model.2).2,?_⟩
      intro x a old
      refine ⟨by simp [AffineSystem.Holds],(exact_ _).mpr ⟨sound x a old,a,?_⟩⟩
      exact (BinaryComponentInterface.accepts_inside_congr
        (fun v hv => by simp [blend,inside_kept used hv])).mpr old
    cases first : compile [] b with
    | none =>
      have result : compile (ParallelBinaryPivotPackets.summary b) b = some g := by simpa [certify,first] using h
      apply preserve (ParallelBinaryPivotPackets.summary b) (summary_width b) result
      intro x a model
      unfold ParallelBinaryPivotPackets.summary
      apply (boundary_exact (BinaryPivotClosurePackets.collect_width _) _ _).mpr
      exact ⟨_,BinaryPivotClosurePackets.collect_sound ((PrivatePivotBinaryInterface.raw_eval used x a).mpr model),
        fun _ _ => rfl⟩
    | some g' =>
      have result : compile [] b = some g := by simpa [certify,first] using h
      exact preserve [] (by simp) result (fun _ _ _ => rfl)


def prepare (q : Query) : Option State := AffinePairPackets.merge ((blocks q).map report)

theorem prepare_exact {q : Query} {out : State} (hit : prepare q = some out) :
    (∀ r ∈ out.2,r.length ≤ 2) ∧ (Satisfiable out ↔ q.1.Satisfiable) :=
  AffinePairPackets.merge_exact hit (fun _ used _ => report_exact used)

def decideCut (q : Query) : Option Bool := (prepare q).bind AffinePairPackets.finish

theorem cut_exact {q : Query} {ans : Bool} (got : decideCut q = some ans) :
    ans = true ↔ q.1.Satisfiable := by
  obtain ⟨out,built,finished⟩ := Option.bind_eq_some_iff.mp got
  exact (AffinePairPackets.finish_exact finished).trans (prepare_exact built).2

def locate (f : CNF Nat) : Option Bool :=
  (CoveredPairClosure.candidates f).findSome? (fun s => decideCut (f,s))

def solveWith (cap : Nat) (f : CNF Nat) : Option Bool :=
  (locate f).orElse (fun _ => ParallelBinaryPivotPackets.solveWith cap f)

def solve (f : CNF Nat) : Option Bool := solveWith (CheckedBinaryInterface.budget f) f

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : solveWith cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : locate f with
  | none => exact ParallelBinaryPivotPackets.solve_with_exact (by simpa [solveWith,h] using hit)
  | some c =>
    obtain ⟨_,s,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have eq : c = b := by simpa [solveWith,h] using hit
    exact eq ▸ cut_exact ans

theorem extends_parallel_pivot {cap : Nat} {f : CNF Nat} {b : Bool}
    (got : ParallelBinaryPivotPackets.solveWith cap f = some b) : solveWith cap f = some b := by
  cases h : locate f with
  | none => simpa [solveWith,h] using got
  | some c =>
    obtain ⟨_,s,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((cut_exact ans).trans (ParallelBinaryPivotPackets.solve_with_exact got).symm)
    simp [solveWith,h,same]

end CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateBinaryPackets


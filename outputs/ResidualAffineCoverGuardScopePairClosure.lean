import ResidualAffineCoverGuardScopePair

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.ScopePair

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverLeaf (Query Denials)
open DistinctSupports (support support_mem)
open Linear (Nonzero query)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family
  (make shift shift_good encode_sat)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet (cross)

set_option maxRecDepth 13500
set_option maxHeartbeats 2900000

abbrev Packed := CNF Nat × Denials
abbrev Hit := ParentPair × Equations

def offer (p : ParentPair) : Option Hit := (pairTwo p).map (p,·)

def pick (f : CNF Nat) : Option Hit := (cross f).findSome? offer

def stripClause (f : CNF Nat) (c : Clause Nat) : CNF Nat := f.filter (· != c)

def merge (p : Packed) (h : Hit) : Packed :=
  (stripClause (stripClause p.1 h.1.1) h.1.2,h.2 :: p.2)

def step (p : Packed) : Packed := (pick p.1).elim p (merge p)

def close (f : CNF Nat) : Packed := step^[f.length] (f,[])

def compile (p : Packed) : Query := ([],p.2 ++ p.1.map make)

def run (f : CNF Nat) : Option Bool :=
  if EUThreeSAT.syntaxCheck f then AffineCoverPairClosure.run (compile (close (shift f))) else none

theorem pick_spec {f : CNF Nat} {h : Hit} (hit : pick f = some h) :
    h.1.1 ∈ f ∧ h.1.2 ∈ f ∧ pairTwo h.1 = some h.2 := by
  obtain ⟨p,used,found⟩ := List.exists_of_findSome?_eq_some hit
  change offer p = some h at found
  obtain ⟨g,out,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨c,hc,rest⟩ := List.mem_flatMap.mp used
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp rest
  exact ⟨hc,hd,out⟩

theorem pick_none (f : CNF Nat) :
    pick f = none ↔ ∀ c ∈ f, ∀ d ∈ f, pairTwo (c,d) = none := by
  simp only [pick,List.findSome?_eq_none_iff,offer,Option.map_eq_none_iff]
  constructor
  · intro all c hc d hd
    exact all (c,d) (List.mem_flatMap.mpr ⟨c,hc,List.mem_map_of_mem hd⟩)
  · intro all p used
    obtain ⟨c,hc,rest⟩ := List.mem_flatMap.mp used
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp rest
    exact all c hc d hd

theorem step_sublist (p : Packed) : (step p).1.Sublist p.1 := by
  cases hit : pick p.1 with
  | none => simp [step,hit]
  | some g =>
    have first : (stripClause p.1 g.1.1).Sublist p.1 := List.filter_sublist
    have second : (stripClause (stripClause p.1 g.1.1) g.1.2).Sublist (stripClause p.1 g.1.1) :=
      List.filter_sublist
    simpa [step,hit,merge] using second.trans first

private theorem strip_short {f : CNF Nat} {c : Clause Nat} (used : c ∈ f) :
    (stripClause f c).length < f.length := by
  have subset : (stripClause f c).Sublist f := List.filter_sublist
  apply lt_of_le_of_ne subset.length_le
  intro eq
  have same := subset.eq_of_length eq
  have absent : c ∉ stripClause f c := by simp [stripClause]
  exact absent (same.symm ▸ used)

theorem step_short {p : Packed} {h : Hit} (hit : pick p.1 = some h) :
    (step p).1.length < p.1.length := by
  have second : (stripClause (stripClause p.1 h.1.1) h.1.2).Sublist (stripClause p.1 h.1.1) :=
    List.filter_sublist
  simpa [step,hit,merge] using second.length_le.trans_lt (strip_short (pick_spec hit).1)

theorem step_exact {p : Packed} (shape : p.1.IsExactThreeDistinct) (nz : Nonzero p.1)
    (a : Assignment) : AffineCoverClosure.Holds (compile (step p)) a ↔
      AffineCoverClosure.Holds (compile p) a := by
  cases hit : pick p.1 with
  | none => simp [step,hit]
  | some h =>
    obtain ⟨hc,hd,got⟩ := pick_spec hit
    have union := (pairTwo_sound (shape _ hc) (shape _ hd) (nz _ hc) got).2.2
    simp only [step,hit,Option.elim_some,merge,compile,AffineCoverClosure.Holds,List.cons_append,
      List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map]
    constructor
    · rintro ⟨base,notMerged,old,new⟩
      refine ⟨base,old,fun c hc' => ?_⟩
      by_cases first : c = h.1.1
      · exact fun denied => notMerged ((union a).mpr (Or.inl (first ▸ denied)))
      · by_cases second : c = h.1.2
        · exact fun denied => notMerged ((union a).mpr (Or.inr (second ▸ denied)))
        · exact new c (by simp [stripClause,hc',first,second])
    · rintro ⟨base,old,prior⟩
      refine ⟨base,fun on => ((union a).mp on).elim (prior _ hc) (prior _ hd),old,?_⟩
      intro c used
      exact prior c (List.mem_filter.mp (List.mem_filter.mp used).1).1

theorem rounds_invariants (f : CNF Nat) (n : Nat) :
    let p := (step^[n]) (f,[])
    p.1.Sublist f ∧ p.2.length ≤ n ∧
      ∀ g ∈ p.2, ∃ pair ∈ cross f,pairTwo pair = some g := by
  induction n with
  | zero => exact ⟨List.Sublist.refl _,Nat.zero_le _,by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let p : Packed := (step^[n]) (f,[])
    obtain ⟨order,bound,src⟩ := ih
    refine ⟨(step_sublist p).trans order,?_⟩
    cases hit : pick p.1 with
    | none =>
      change (step p).2.length ≤ n + 1 ∧ ∀ g ∈ (step p).2, _
      simp only [step,hit,Option.elim_none]
      exact ⟨bound.trans (Nat.le_succ _),src⟩
    | some h =>
      obtain ⟨hc,hd,found⟩ := pick_spec hit
      change (step p).2.length ≤ n + 1 ∧ ∀ g ∈ (step p).2, _
      simp only [step,hit,Option.elim_some,merge,List.length_cons,List.forall_mem_cons]
      exact ⟨Nat.succ_le_succ bound,
        ⟨h.1,List.mem_flatMap.mpr ⟨_,order.subset hc,List.mem_map_of_mem (order.subset hd)⟩,found⟩,src⟩

theorem rounds_exact {f : CNF Nat} (shape : f.IsExactThreeDistinct) (nz : Nonzero f)
    (n : Nat) (a : Assignment) :
    AffineCoverClosure.Holds (compile (step^[n] (f,[]))) a ↔
      AffineCoverClosure.Holds (query f) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have subset := (rounds_invariants f n).1.subset
    exact (step_exact (fun c hc => shape c (subset hc)) (fun c hc => nz c (subset hc)) a).trans ih

theorem close_stops (f : CNF Nat) : pick (close f).1 = none := by
  have stop (n : Nat) (p : Packed) (count : p.1.length ≤ n) : pick (step^[n] p).1 = none := by
    induction n generalizing p with
    | zero =>
      change pick p.1 = none
      cases hit : pick p.1 with
      | none => rfl
      | some h =>
        have strict := step_short hit
        omega
    | succ n ih =>
      cases hit : pick p.1 with
      | none =>
        have fixed : step p = p := by simp [step,hit]
        rwa [Function.iterate_fixed fixed]
      | some h =>
        have strict := step_short hit
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact stop _ _ le_rfl

theorem close_no_pair {f : CNF Nat} (shape : f.IsExactThreeDistinct) {c d : Clause Nat}
    (hc : c ∈ (close f).1) (hd : d ∈ (close f).1) : ¬ Separation c d := by
  have sub := (rounds_invariants f f.length).1.subset
  intro sep
  obtain ⟨g,hit⟩ := pairTwo_complete (shape _ (sub hc)) (shape _ (sub hd)) sep
  rw [(pick_none _).mp (close_stops f) c hc d hd] at hit
  contradiction

theorem pick_linear_none {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f) :
    pick f = none := by
  cases chosen : pick f with
  | none => rfl
  | some h =>
    obtain ⟨hc,hd,got⟩ := pick_spec chosen
    have shape := CoveredPivot.Linear.exact_three linear
    obtain ⟨⟨same,v,hv,diff⟩,_,_⟩ := pairTwo_sound (shape _ hc) (shape _ hd) (nz _ hc) got
    have distinct : h.1.1 ≠ h.1.2 := fun eq => diff (by rw [eq])
    have overlap := linear.2 _ hc _ hd distinct
    rw [← same,Finset.inter_self,(linear.1 _ hc).2] at overlap
    omega

theorem run_exact {f : CNF Nat} {bit : Bool} (hit : run f = some bit) :
    bit = true ↔ f.Satisfiable := by
  unfold run at hit
  split at hit
  · rename_i well
    have shape := (EUThreeSAT.syntaxCheck_iff _).mp well
    have good := shift_good shape
    have nz : Nonzero (shift f) := by
      intro c hc zero
      obtain ⟨l,used,eq⟩ := support_mem.mp zero
      have check := List.all_eq_true.mp (good.2 c hc) l used
      simp [eq] at check
    have same : AffineCoverLeaf.SAT (compile (close (shift f))) ↔
        AffineCoverLeaf.SAT (query (shift f)) :=
      exists_congr (rounds_exact good.1 nz (shift f).length)
    have compiled : AffineCoverLeaf.SAT (query (shift f)) ↔ f.Satisfiable := by
      rw [← encode_sat shape]
      simp [query,AffineCoverLeaf.SAT,AffineSystem.Holds,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Avoids,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode]
    exact (AffineCoverPairClosure.run_exact hit).trans (same.trans compiled)
  · contradiction

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.ScopePair


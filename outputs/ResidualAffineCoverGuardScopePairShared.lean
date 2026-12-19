import ResidualAffineCoverPairClosureSubsumption
import ResidualAffineCoverGuardScopePairNative

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.ScopePair.Shared

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverLeaf (Query Denials)
open AffineCoverPairClosure (Subsumed)
open DistinctSupports (support_mem)
open Linear (Nonzero query)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (make shift shift_good encode_sat)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet (cross)

set_option maxRecDepth 13500
set_option maxHeartbeats 4100000

def hits (f : CNF Nat) : List Hit :=
  (cross f).flatMap fun p => (offer p).toList

def touches (c : Clause Nat) (h : Hit) : Bool :=
  (h.1.1 == c) || (h.1.2 == c)

def marked (hs : List Hit) (c : Clause Nat) : Bool := hs.any (touches c)

def assemble (p : CNF Nat × List Hit) : Query :=
  ([],((p.2.map Prod.snd) ++ ((p.1.filter fun c => !marked p.2 c).map make)).dedup)

def compile (f : CNF Nat) : Query := assemble (f,hits f)

def run (f : CNF Nat) : Option Bool :=
  if EUThreeSAT.syntaxCheck f then AffineCoverPairClosure.run (compile (shift f)) else none

theorem hits_mem {f : CNF Nat} {h : Hit} :
    h ∈ hits f ↔ h.1.1 ∈ f ∧ h.1.2 ∈ f ∧ pairTwo h.1 = some h.2 := by
  simp only [hits,List.mem_flatMap,Option.mem_toList]
  constructor
  · rintro ⟨p,seen,made⟩
    obtain ⟨g,found,rfl⟩ := Option.map_eq_some_iff.mp made
    obtain ⟨c,hc,remain⟩ := List.mem_flatMap.mp seen
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp remain
    exact ⟨hc,hd,found⟩
  · rintro ⟨left,right,found⟩
    refine ⟨h.1,List.mem_flatMap.mpr ⟨h.1.1,left,List.mem_map_of_mem right⟩,?_⟩
    simp [offer,found]

theorem marked_exact (hs : List Hit) (c : Clause Nat) :
    marked hs c = true ↔ ∃ h ∈ hs,h.1.1 = c ∨ h.1.2 = c := by
  simp only [marked,List.any_eq_true,touches,Bool.or_eq_true,beq_iff_eq]

theorem compile_mem {f : CNF Nat} {g : Equations} :
    g ∈ (compile f).2 ↔
      (∃ h ∈ hits f,h.2 = g) ∨ (∃ c ∈ f,marked (hits f) c = false ∧ make c = g) := by
  simp only [compile,assemble,List.mem_dedup,List.mem_append,List.mem_map,List.mem_filter,
    Bool.not_eq_true',and_assoc]

theorem each_source_is_covered (f : CNF Nat) (shape : f.IsExactThreeDistinct) (nz : Nonzero f)
    {c : Clause Nat} (used : c ∈ f) :
    ∃ g ∈ (compile f).2,∀ a : Assignment,(make c).Holds a → g.Holds a := by
  cases mark : marked (hits f) c with
  | false => exact ⟨make c,compile_mem.mpr (Or.inr ⟨c,used,mark,rfl⟩),fun _ on => on⟩
  | true =>
    obtain ⟨h,seen,touch⟩ := (marked_exact _ _).mp mark
    obtain ⟨left,right,made⟩ := hits_mem.mp seen
    have law := (pairTwo_sound (shape _ left) (shape _ right) (nz _ left) made).2.2
    refine ⟨h.2,compile_mem.mpr (Or.inl ⟨h,seen,rfl⟩),fun a on => (law a).mpr ?_⟩
    rcases touch with rfl | rfl
    · exact Or.inl on
    · exact Or.inr on

theorem each_target_is_sound (f : CNF Nat) (shape : f.IsExactThreeDistinct) (nz : Nonzero f)
    {g : Equations} (used : g ∈ (compile f).2) {a : Assignment} (on : g.Holds a) :
    ∃ c ∈ f,(make c).Holds a := by
  rcases compile_mem.mp used with ⟨h,seen,rfl⟩ | ⟨c,hc,_,rfl⟩
  · obtain ⟨left,right,made⟩ := hits_mem.mp seen
    have law := (pairTwo_sound (shape _ left) (shape _ right) (nz _ left) made).2.2
    rcases (law a).mp on with bad | bad
    · exact ⟨_,left,bad⟩
    · exact ⟨_,right,bad⟩
  · exact ⟨c,hc,on⟩

theorem compile_exact {f : CNF Nat} (shape : f.IsExactThreeDistinct) (nz : Nonzero f) (a : Assignment) :
    AffineCoverClosure.Holds (compile f) a ↔ AffineCoverClosure.Holds (query f) a := by
  constructor
  · rintro ⟨base,avoid⟩
    refine ⟨base,?_⟩
    intro d used on
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
    obtain ⟨g,hg,contains⟩ := each_source_is_covered f shape nz hc
    exact avoid g hg (contains a on)
  · rintro ⟨base,avoid⟩
    refine ⟨base,?_⟩
    intro g hg on
    obtain ⟨c,used,hit⟩ := each_target_is_sound f shape nz hg on
    exact avoid (make c) (List.mem_map_of_mem used) hit

theorem covers_packed {f : CNF Nat} {p : Packed}
    (shape : f.IsExactThreeDistinct) (nz : Nonzero f)
    (original : p.1 ⊆ f) (generated : ∀ g ∈ p.2, ∃ pair ∈ cross f,pairTwo pair = some g) :
    Subsumed [] (ScopePair.compile p).2 (compile f).2 := by
  intro e used
  change e ∈ p.2 ++ p.1.map make at used
  rcases List.mem_append.mp used with learned | raw
  · obtain ⟨pair,seen,made⟩ := generated e learned
    obtain ⟨c,hc,tail⟩ := List.mem_flatMap.mp seen
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp tail
    have listed : ((c,d),e) ∈ hits f := hits_mem.mpr ⟨hc,hd,made⟩
    exact ⟨e,compile_mem.mpr (Or.inl ⟨_,listed,rfl⟩),fun _ _ on => on⟩
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp raw
    obtain ⟨g,hg,includes⟩ := each_source_is_covered f shape nz (original hc)
    exact ⟨g,hg,fun a _ => includes a⟩

theorem keeps_packed_decision {f : CNF Nat} {p : Packed}
    (shape : f.IsExactThreeDistinct) (nz : Nonzero f)
    (original : p.1 ⊆ f) (generated : ∀ g ∈ p.2, ∃ pair ∈ cross f,pairTwo pair = some g)
    (equiv : ∀ a : Assignment,AffineCoverClosure.Holds (ScopePair.compile p) a ↔
      AffineCoverClosure.Holds (query f) a) {bit : Bool}
    (old : AffineCoverPairClosure.run (ScopePair.compile p) = some bit) :
    AffineCoverPairClosure.run (compile f) = some bit := by
  apply AffineCoverPairClosure.run_of_subsumed (covers_packed shape nz original generated) _ old
  intro d used a base on
  obtain ⟨c,hc,bad⟩ := each_target_is_sound f shape nz used on
  by_contra no
  have oldModel : AffineCoverClosure.Holds (ScopePair.compile p) a := by
    refine ⟨base,fun e he eOn => no ⟨e,he,eOn⟩⟩
  exact ((equiv a).mp oldModel).2 (make c) (List.mem_map_of_mem hc) bad

private theorem shifted_nonzero {f : CNF Nat} (shape : f.IsExactThreeDistinct) : Nonzero (shift f) := by
  intro c hc zero
  obtain ⟨l,used,eq⟩ := support_mem.mp zero
  have check := List.all_eq_true.mp ((shift_good shape).2 c hc) l used
  simp [eq] at check

theorem keeps_greedy_decision {f : CNF Nat} {bit : Bool} (old : ScopePair.run f = some bit) :
    run f = some bit := by
  unfold ScopePair.run at old
  split at old
  · rename_i ready
    have shape := (EUThreeSAT.syntaxCheck_iff f).mp ready
    have nz := shifted_nonzero shape
    have invariants := rounds_invariants (shift f) (shift f).length
    have exactRound := rounds_exact (shift_good shape).1 nz (shift f).length
    rw [run,ite_eq_left ready]
    exact keeps_packed_decision (shift_good shape).1 nz invariants.1.subset invariants.2.2 exactRound old
  · contradiction

theorem run_exact {f : CNF Nat} {bit : Bool} (hit : run f = some bit) :
    bit = true ↔ f.Satisfiable := by
  unfold run at hit
  split at hit
  · rename_i ready
    have shape := (EUThreeSAT.syntaxCheck_iff f).mp ready
    have exactSnap : AffineCoverLeaf.SAT (compile (shift f)) ↔ AffineCoverLeaf.SAT (query (shift f)) :=
      exists_congr (compile_exact (shift_good shape).1 (shifted_nonzero shape))
    have link : AffineCoverLeaf.SAT (query (shift f)) ↔ f.Satisfiable := by
      rw [← encode_sat shape]
      simp [query,AffineCoverLeaf.SAT,AffineSystem.Holds,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Avoids,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode]
    exact (AffineCoverPairClosure.run_exact hit).trans (exactSnap.trans link)
  · contradiction

theorem compile_same_membership {f g : CNF Nat} (same : ∀ c : Clause Nat,c ∈ f ↔ c ∈ g) :
    ∀ d : Equations,d ∈ (compile f).2 ↔ d ∈ (compile g).2 := by
  have records (h : Hit) : h ∈ hits f ↔ h ∈ hits g := by
    simp only [hits_mem,same]
  have marks (c : Clause Nat) : marked (hits f) c = false ↔ marked (hits g) c = false := by
    have recognized : marked (hits f) c = true ↔ marked (hits g) c = true := by
      simp only [marked_exact,records]
    cases a : marked (hits f) c <;> cases b : marked (hits g) c <;> simp_all
  intro d
  simp only [compile_mem,records,marks,same]

theorem run_same_clause_membership {f g : CNF Nat} (same : ∀ c : Clause Nat,c ∈ f ↔ c ∈ g) :
    run f = run g := by
  have shapes : f.IsExactThreeDistinct ↔ g.IsExactThreeDistinct := by
    exact ⟨fun h c hc => h c ((same c).mpr hc),fun h c hc => h c ((same c).mp hc)⟩
  have checked : EUThreeSAT.syntaxCheck f = EUThreeSAT.syntaxCheck g := by
    have eq := ((EUThreeSAT.syntaxCheck_iff f).trans shapes).trans (EUThreeSAT.syntaxCheck_iff g).symm
    cases d : EUThreeSAT.syntaxCheck f <;> cases e : EUThreeSAT.syntaxCheck g <;> simp_all
  have shifted (c : Clause Nat) : c ∈ shift f ↔ c ∈ shift g := by
    change c ∈ f.map _ ↔ c ∈ g.map _
    simp only [List.mem_map,same]
  unfold run
  rw [checked]
  split
  · exact AffineCoverPairClosure.run_same_membership [] (compile_same_membership shifted)
  · rfl

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.ScopePair.Shared


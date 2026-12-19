import ResidualScopeQuadraticTableHullNative
import ResidualScopeQuadraticBlockHull

/-! Every sparse table row extends to the intersection of all full quadratic table hulls. -/
namespace CanonicalResidual.NAE.QuadraticMoments.TableHull

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table value)
open ScopeConsistency (Names Word Tables Reads Models)
open ScopeAffineSamples (AffineReads visible)

theorem affine_expand_of_full_hull {t : Table} {block : Hypergraph} {m : Nat → Bool}
    (names : t.1.toFinset = block.biUnion id)
    (reads : ∀ a, Reads t a ↔ Coloring block a) (hull : FullHull block m) :
    AffineReads (expand t) m := by
  obtain ⟨points,odd,localModels,represent⟩ := hull
  let pts := points.map interpret
  have within (p : Nat → Bool) (used : p ∈ pts) : AffineReads (expand t) p := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp used
    exact ScopeAffineSamples.reads_affine ((reads_expand t a).mpr ((reads a).mpr (localModels a ha)))
  have parity : (pts.map (fun _ => true)).sum = true := by
    simpa only [pts,List.map_map,Function.comp_def] using odd
  apply (ScopeAffineSamples.affineReads_congr (t := expand t) (a := fun v => (pts.map (· v)).sum)
    (b := m) (fun k hk => ?_)).mp (ScopeAffineSamples.odd_sum_affine _ pts within parity)
  obtain ⟨x,hx,y,hy,rfl⟩ := column_source hk
  have inside {x : Nat} (hx : x ∈ t.1) : x ∈ block.biUnion id := by
    rw [← names]
    exact List.mem_toFinset.mpr hx
  simpa only [pts,List.map_map,Function.comp_def,interpret_pair] using represent x (inside hx) y (inside hy)

theorem supported_expand {ts : Tables} {t : Table} {w : Word}
    (base : ScopeConsistency.supported ts t w = true) :
    ScopeConsistency.supported (ts.map expand) (expand t) (liftWord t.1 (coordinates t.1) w) = true := by
  apply (ScopeConsistency.supported_exact ..).mpr
  intro q hq
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
  obtain ⟨word,used,check⟩ := (ScopeConsistency.supported_exact ..).mp base u hu
  exact ⟨liftWord u.1 (coordinates u.1) word,List.mem_map_of_mem used,agrees_expand check⟩

theorem expanded_full_hull_fixed {es : Hypergraph} (uniform : ThreeUniform es)
    (expands : LargeUnions es 4) :
    let ts := lifted (ScopeConsistency.tables (encode es))
    ScopeAffineFeedback.advance ts = ts ∧ ScopeConsistency.emptyTable ts = false := by
  let base := ScopePairLift.lift (ScopeConsistency.tables (encode es))
  let ts := base.map expand
  have expandTwo : LargeUnions es 2 := fun p h live small => expands p h live (small.trans (by decide))
  obtain ⟨inputFixed,inputLive⟩ := ScopeAffineFeedback.expanded_nae_fixed uniform expands
  change ScopeAffineFeedback.advance ts = ts ∧ ScopeConsistency.emptyTable ts = false
  refine ⟨(ScopeAffineFeedback.advance_fixed_iff ts).mpr ?_,Bool.eq_false_iff.mpr ?_⟩
  · intro row inTs vw hw
    obtain ⟨t,old,rfl⟩ := List.mem_map.mp inTs
    obtain ⟨w,used,rfl⟩ := List.mem_map.mp hw
    have fromOverlap := ((ScopeAffineFeedback.advance_fixed_iff base).mp inputFixed t old w used).1
    refine ⟨supported_expand fromOverlap,(ScopeAffineFeedback.testWord_exact ..).mpr ?_⟩
    obtain ⟨b,sub,small,names,correct⟩ := ScopeAffineFeedback.lifted_description uniform old
    let anchor := value t.1 w
    have color : Coloring b anchor := (correct anchor).mp ⟨w,used,fun _ _ => rfl⟩
    obtain ⟨m,model,pins⟩ := expanded_anchor_extends uniform expands sub small color
    have hulls (q : Table) (seen : q ∈ ts) : AffineReads q m := by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp seen
      obtain ⟨block,part,few,dom,reads⟩ := ScopeAffineFeedback.lifted_description uniform hu
      have local_ : (equations (encode block)).Holds m := (edge_eqs (fun e he => uniform e (part he))).mpr
        (fun e he => (edge_eqs uniform).mp model e (part he))
      exact affine_expand_of_full_hull dom reads (block_full_hull_of_equations uniform expandTwo part few local_)
    obtain ⟨a,board,visibleBits⟩ := (ScopeAffineSamples.board_exact ts m).mpr hulls
    refine ⟨a,board,fun i hi => (visibleBits i).trans ?_⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := column_source hi
    have anchored {x : Nat} (hx : x ∈ t.1) : x ∈ b.biUnion id := by
      change t.1.toFinset = b.biUnion id at names
      rw [← names]
      exact List.mem_toFinset.mpr hx
    have pairHere := column_complete hx hy
    change m (pair x y) = value (columns t.1) (liftWord t.1 (coordinates t.1) w) (pair x y)
    rw [value_exact _ _ pairHere,interpret_pair,pins.2 x (anchored hx),pins.1 y (anchored hy)]
  · intro rejected
    obtain ⟨u,hu,empty⟩ := List.any_eq_true.mp rejected
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    have dead : t.2.isEmpty = true := by simpa [expand] using empty
    have bad : ScopeConsistency.emptyTable base = true := List.any_eq_true.mpr ⟨t,ht,dead⟩
    simp [base,inputLive] at bad

theorem expanded_full_hull_declines {es : Hypergraph} (uniform : ThreeUniform es) (expands : LargeUnions es 4) :
    attempt (encode es) = none := by
  obtain ⟨fixed,live⟩ := expanded_full_hull_fixed uniform expands
  have no : rejects (ScopeConsistency.tables (encode es)) = false := by
    rw [rejects,ScopeAffineFeedback.closeEarly_exact,ScopeAffineFeedback.close,Function.iterate_fixed fixed]
    exact live
  simp [attempt,no]

theorem sparse_full_hull_incomplete :
    ∃ f : CNF Nat, (∀ r ∈ f, r.length = 3) ∧ ¬ f.Satisfiable ∧ attempt f = none := by
  obtain ⟨es,uniform,expands,bad⟩ := SparseConstruction.exists_expanding_uncolorable 4
  refine ⟨encode es,fun r used => (uniform_encode _ uniform r used).1,?_,
    expanded_full_hull_declines uniform expands⟩
  rintro ⟨a,model⟩
  exact bad ⟨a,eval_encode.mp model⟩

end CanonicalResidual.NAE.QuadraticMoments.TableHull

import ResidualAffineBoundarySyndromeGuardPathFactors

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.Factors

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (holds_agree)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Edge Wire Arc ReachEnd active clash clash_exact Agree valid decoded decode_exact)

set_option maxHeartbeats 1700000

abbrev Block := Edge × CNF Nat
abbrev Cuts := List (CNF Nat)

def vertices (ws : List Wire) : List Nat :=
  (0 :: 1 :: ws.flatMap (fun w => [w.2.1,w.2.2])).dedup

def pairs (ns : List Nat) : List Edge := ns.flatMap fun u => ns.map (u, ·)

def block (cap : Nat) (ws : List Wire) (e : Edge) : Option Block :=
  if precedes ws e.1 e.2 && precedes ws e.2 1 then
    (summarize cap (localize ws e.1 e.2)).map (e, ·)
  else none

def blocks (cap : Nat) (ws : List Wire) : List Block :=
  (pairs (vertices ws)).filterMap (block cap ws)

def network (bs : List Block) : List Edge := bs.map Prod.fst

def coverByBlocks (bs : List Block) : Option Cuts :=
  if clash (network bs) then some (bs.map Prod.snd) else none

def factor (cap : Nat) (ws : List Wire) : Option Cuts := coverByBlocks (blocks cap ws)

theorem vertices_wire {ws : List Wire} {w : Wire} (mem : w ∈ ws) :
    w.2.1 ∈ vertices ws ∧ w.2.2 ∈ vertices ws := by
  have use (i : Nat) (hi : i ∈ [w.2.1,w.2.2]) : i ∈ vertices ws := by
    apply List.mem_dedup.mpr
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨w,mem,hi⟩))
  exact ⟨use _ List.mem_cons_self,use _ (by simp)⟩

theorem vertices_start (ws : List Wire) : 0 ∈ vertices ws := List.mem_dedup.mpr List.mem_cons_self

theorem vertices_finish (ws : List Wire) : 1 ∈ vertices ws :=
  List.mem_dedup.mpr (List.mem_cons_of_mem _ List.mem_cons_self)

theorem blocks_sound {cap : Nat} {ws : List Wire} {e : Edge} {f : CNF Nat}
    (used : (e,f) ∈ blocks cap ws) :
    precedes ws e.1 e.2 = true ∧ precedes ws e.2 1 = true ∧
    f.length ≤ cap ∧ Covers (localize ws e.1 e.2) f := by
  obtain ⟨site,_,hit⟩ := List.mem_filterMap.mp used
  unfold block at hit
  split at hit
  · rename_i passed
    cases h : summarize cap (localize ws site.1 site.2) with
    | none => simp [h] at hit
    | some body =>
      have same : (site,body) = (e,f) := by simpa only [h,Option.map_some,Option.some.injEq] using hit
      cases same
      rw [Bool.and_eq_true] at passed
      exact ⟨passed.1,passed.2,summarize_exact h⟩
  · contradiction

theorem blocks_discovers {cap : Nat} {ws : List Wire} {u v : Nat}
    (hu : u ∈ vertices ws) (hv : v ∈ vertices ws)
    (left : precedes ws u v = true) (right : precedes ws v 1 = true)
    {g : CNF Nat} (summary : Covers (localize ws u v) g) (few : g.length ≤ cap) :
    (u,v) ∈ network (blocks cap ws) := by
  have found := summarize_complete few summary
  cases h : summarize cap (localize ws u v) with
  | none => simp [h] at found
  | some body =>
    apply List.mem_map.mpr
    refine ⟨((u,v),body),List.mem_filterMap.mpr ⟨(u,v),?_,?_⟩,rfl⟩
    · exact List.mem_flatMap.mpr ⟨u,hu,List.mem_map_of_mem hv⟩
    · simp [block,left,right,h]

theorem network_reads {cap : Nat} {ws : List Wire} (connects : ReachEnd (network (blocks cap ws)))
    (flag : Literal Nat → Bool) :
    ReachEnd (active ws flag) ↔ ∀ q ∈ blocks cap ws, Between (active ws flag) q.1.1 q.1.2 := by
  constructor
  · intro route q hq
    obtain ⟨left,right,_,_⟩ := blocks_sound hq
    exact (precedes_extract left (precedes_extract right route).1).2
  · intro all
    have stitch {v : Nat} (walk : Between (network (blocks cap ws)) 0 v) : Between (active ws flag) 0 v := by
      induction walk with
      | refl => exact .refl
      | @tail u v prior edge ih =>
        obtain ⟨q,m,side⟩ := List.mem_map.mp edge
        have pass := all q m
        rw [side] at pass
        exact ih.trans pass
    exact stitch connects

theorem factor_exists {cap : Nat} {ws : List Wire} (route : ReachEnd (network (blocks cap ws))) :
    (factor cap ws).isSome = true := by
  simp [factor,coverByBlocks,(clash_exact _).mpr route]

theorem factor_shape {cap : Nat} {ws : List Wire} {gs : Cuts} (found : factor cap ws = some gs) :
    ∀ g ∈ gs, g.length ≤ cap := by
  unfold factor coverByBlocks at found
  split at found
  · obtain rfl := Option.some.inj found
    intro g hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact (blocks_sound hq).2.2.1
  · contradiction

theorem factor_exact {cap : Nat} {ws : List Wire} {gs : Cuts} (found : factor cap ws = some gs)
    (a : Assignment) : (∃ g ∈ gs, g.eval a = true) ↔ ¬ ReachEnd (active ws fun l => !l.eval a) := by
  unfold factor coverByBlocks at found
  split at found
  · rename_i yes
    obtain rfl := Option.some.inj found
    rw [network_reads ((clash_exact _).mp yes)]
    simp only [List.mem_map,not_forall]
    constructor
    · rintro ⟨g,⟨q,hq,rfl⟩,passed⟩
      have h := (blocks_sound hq).2.2.2
      exact ⟨q,hq,fun path => (cover_eval h a).mp passed ((localize_exact ..).mpr path)⟩
    · rintro ⟨q,hq,notReach⟩
      have h := (blocks_sound hq).2.2.2
      exact ⟨q.2,⟨q,hq,rfl⟩,(cover_eval h a).mpr (fun path => notReach ((localize_exact ..).mp path))⟩
  · contradiction

def discover (cap : Nat) (ns : List Nat) (f : CNF Nat) : Option Cuts :=
  if valid ns f then factor cap (decoded ns f) else none

theorem discover_exact {cap : Nat} {ns : List Nat} {f : CNF Nat} {gs : Cuts}
    (found : discover cap ns f = some gs) (a : Assignment) :
    (∀ g ∈ gs, g.length ≤ cap) ∧
      ((∃ g ∈ gs, g.eval a = true) ↔ ∃ b : Assignment, Agree ns a b ∧ f.eval b = true) := by
  unfold discover at found
  split at found
  · rename_i valid
    exact ⟨factor_shape found,(factor_exact found a).trans (decode_exact valid a)⟩
  · contradiction

def solveCuts (cap : Nat) (F : Equations) (gs : Cuts) : Bool :=
  gs.any fun g => solveProjected cap F g

theorem solveCuts_exact {cap : Nat} {F : Equations} {gs : Cuts} (small : ∀ g ∈ gs, g.length ≤ cap) :
    solveCuts cap F gs = true ↔ ∃ a : Assignment, F.Holds a ∧ ∃ g ∈ gs, g.eval a = true := by
  simp only [solveCuts,List.any_eq_true]
  constructor
  · rintro ⟨g,hg,h⟩
    obtain ⟨a,frame,body⟩ := (solveProjected_exact (small g hg)).mp h
    exact ⟨a,frame,g,hg,body⟩
  · rintro ⟨a,frame,g,hg,body⟩
    exact ⟨g,hg,(solveProjected_exact (small g hg)).mpr ⟨a,frame,body⟩⟩

def solveAt (cap : Nat) (q : State) (extra : List Nat) : Option Bool :=
  (discover cap (visible q.1 extra) q.2).map (solveCuts cap q.1)

theorem solveAt_exact {cap : Nat} {q : State} {extra : List Nat} {b : Bool}
    (found : solveAt cap q extra = some b) : b = true ↔ Satisfiable q := by
  unfold solveAt at found
  cases h : discover cap (visible q.1 extra) q.2 with
  | none => simp [h] at found
  | some gs =>
    have got : solveCuts cap q.1 gs = b := by simpa [h] using found
    rw [← got,solveCuts_exact (discover_exact h (fun _ => false)).1]
    constructor
    · rintro ⟨a,frame,model⟩
      obtain ⟨v,agree,passed⟩ := (discover_exact h a).2.mp model
      have preserved : q.1.Holds a ↔ q.1.Holds v := by
        apply holds_agree (ns := visible q.1 extra)
        · intro e he l hl
          exact List.mem_append_right _ (XORSAT.mem_labels.mpr ⟨e,he,hl⟩)
        · exact agree
      exact ⟨v,preserved.mp frame,passed⟩
    · rintro ⟨a,frame,body⟩
      exact ⟨a,frame,(discover_exact h a).2.mpr ⟨a,fun _ _ => rfl,body⟩⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.Factors

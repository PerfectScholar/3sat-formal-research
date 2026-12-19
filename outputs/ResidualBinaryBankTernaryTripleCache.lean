import ResidualTernaryTripleBinaryConsequences
import ResidualBinaryBankTernaryCache

/-! Cache each seed and its one-row responses. After a pivot query filters
the surviving responses, opposite units witness a three-premise condition. -/
namespace CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples

open Cslib.Logic.PL
open BoundedInputResolution (opposite without)
open PairProjection (Input outsideRows touches)

set_option maxHeartbeats 980000
set_option maxRecDepth 12500

abbrev Exposure := Literal Nat × Clause Nat
abbrev Seed := (Literal Nat × Clause Nat) × List Exposure

def exposure (q : Clause Nat) (x : Literal Nat) (r : Clause Nat) : Option Exposure :=
  match afterUnit x (remaining q r) with
  | some [l] => some (l,r)
  | _ => none

def buildSeed (f : CNF Nat) (r : Clause Nat) (x : Literal Nat) : Seed :=
  let q := without x r
  ((x,q),f.filterMap (exposure q x))

def cache (f : CNF Nat) : List Seed := f.flatMap fun r => r.map (buildSeed f r)

def visible (p : Nat × Nat) (s : Seed) : List (Literal Nat) :=
  (s.2.filter fun e => !touches p e.2).map Prod.fst

def conflicts (ls : List (Literal Nat)) : Bool := ls.any fun l => ls.contains (opposite l)

def checked (p : Nat × Nat) (s : Seed) : Bool :=
  !touches p (s.1.1 :: s.1.2) && conflicts (visible p s)

def collect (ss : List Seed) (p : Nat × Nat) : CNF Nat :=
  (ss.filter (checked p)).map fun s => s.1.2

theorem exposure_exact {q r : Clause Nat} {x : Literal Nat} {e : Exposure} :
    exposure q x r = some e ↔ afterUnit x (remaining q r) = some [e.1] ∧ r = e.2 := by
  rcases e with ⟨a,s⟩
  cases result : afterUnit x (remaining q r) with
  | none => simp [exposure,result]
  | some row =>
    cases row with
    | nil => simp [exposure,result]
    | cons y tail => cases tail <;> simp [exposure,result,Prod.mk.injEq]

private theorem visible_exact {f : CNF Nat} {p : Nat × Nat} {body : Clause Nat} {x l : Literal Nat} :
    l ∈ visible p (buildSeed f body x) ↔
      ∃ s ∈ outsideRows (f,p), afterUnit x (remaining (without x body) s) = some [l] := by
  unfold visible buildSeed
  simp only [List.mem_map,List.mem_filter,List.mem_filterMap]
  constructor
  · rintro ⟨e,⟨⟨s,hs,hit⟩,clear⟩,rfl⟩
    obtain ⟨single,name⟩ := exposure_exact.mp hit
    exact ⟨s,List.mem_filter.mpr ⟨hs,by rwa [name]⟩,single⟩
  · rintro ⟨s,hs,unit⟩
    obtain ⟨used,clear⟩ := List.mem_filter.mp hs
    exact ⟨(l,s),⟨⟨s,used,exposure_exact.mpr ⟨unit,rfl⟩⟩,clear⟩,rfl⟩

private theorem seed_scope {r : Clause Nat} (shape : r.IsExactThreeDistinct) {x : Literal Nat}
    (used : x ∈ r) (p : Nat × Nat) :
    touches p (x :: without x r) = touches p r := by
  have nd := shape.2.of_map Prod.fst
  have form : r.Perm (x :: without x r) := by
    simpa only [without,← nd.erase_eq_filter x] using List.perm_cons_erase used
  exact form.symm.any_eq

theorem collect_exact {p : Input} (shape : p.1.IsExactThreeDistinct) {q : Clause Nat} :
    q ∈ collect (cache p.1) p.2 ↔ ∃ r ∈ outsideRows p, ∃ x ∈ r,
      ∃ s ∈ outsideRows p, ∃ t ∈ outsideRows p, ∃ y : Literal Nat, q = without x r ∧
        afterUnit x (remaining q s) = some [y] ∧ afterUnit x (remaining q t) = some [opposite y] := by
  constructor
  · intro found
    unfold collect at found
    obtain ⟨seed,saved,matched⟩ := List.mem_map.mp found
    obtain ⟨listed,passed⟩ := List.mem_filter.mp saved
    obtain ⟨r,hr,person⟩ := List.mem_flatMap.mp listed
    obtain ⟨x,hx,evidence⟩ := List.mem_map.mp person
    subst seed
    change without x r = q at matched
    subst q
    have ⟨off,seen⟩ := Bool.and_eq_true_iff.mp passed
    change (!touches p.2 (x::without x r)) = true at off
    rw [seed_scope (shape r hr) hx] at off
    obtain ⟨y,hY,hO⟩ := List.any_eq_true.mp seen
    obtain ⟨s,hs,reads⟩ := visible_exact.mp hY
    obtain ⟨t,ht,opposes⟩ := visible_exact.mp (List.contains_iff_mem.mp hO)
    exact ⟨r,List.mem_filter.mpr ⟨hr,off⟩,x,hx,s,hs,t,ht,y,rfl,reads,opposes⟩
  · rintro ⟨r,hr,x,hx,s,hs,t,ht,y,rfl,onS,onT⟩
    obtain ⟨before,off⟩ := List.mem_filter.mp hr
    apply List.mem_map.mpr
    refine ⟨buildSeed p.1 r x,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
    · exact List.mem_flatMap.mpr ⟨r,before,List.mem_map_of_mem hx⟩
    · apply Bool.and_eq_true_iff.mpr
      change (!touches p.2 (x::without x r)) = true ∧ conflicts (visible p.2 (buildSeed p.1 r x)) = true
      rw [seed_scope (shape r before) hx]
      exact ⟨off,List.any_eq_true.mpr ⟨y,visible_exact.mpr ⟨s,hs,onS⟩,
        List.contains_iff_mem.mpr (visible_exact.mpr ⟨t,ht,onT⟩)⟩⟩

theorem collect_sound {p : Input} (shape : p.1.IsExactThreeDistinct) {a : Nat → Bool}
    (model : (outsideRows p).eval a = true) : (collect (cache p.1) p.2).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro q hq
  obtain ⟨r,hr,x,hx,s,hs,t,ht,y,rfl,left,right⟩ := (collect_exact shape).mp hq
  have seed := remaining_seed (shape r (List.mem_filter.mp hr).1) hx
  exact seed_pattern_sound ⟨x,y,seed,left,right⟩ a
    ((CNF.eval_eq_true_iff ..).mp model r hr) ((CNF.eval_eq_true_iff ..).mp model s hs)
    ((CNF.eval_eq_true_iff ..).mp model t ht)

theorem collect_width {p : Input} (shape : p.1.IsExactThreeDistinct) :
    ∀ q ∈ collect (cache p.1) p.2, q.length = 2 := by
  intro q hq
  obtain ⟨r,hr,x,hx,_,_,_,_,_,rfl,_,_⟩ := (collect_exact shape).mp hq
  exact TernaryPairs.without_size (shape r (List.mem_filter.mp hr).1) hx

private theorem remaining_perm_left {q v : Clause Nat} (perm : q.Perm v) (r : Clause Nat) :
    remaining q r = remaining v r := by
  apply List.filter_congr
  intro l _
  have same : q.contains l = v.contains l := Bool.eq_iff_iff.mpr (by simp only [List.contains_iff_mem,perm.mem_iff])
  rw [same]

theorem collect_covers_triple {p : Input} (shape : p.1.IsExactThreeDistinct) {q r s t : Clause Nat}
    (short : q.length ≤ 2) (hr : r ∈ outsideRows p) (hs : s ∈ outsideRows p) (ht : t ∈ outsideRows p)
    (rs : PairCountermodel q r s) (st : PairCountermodel q s t) (tr : PairCountermodel q t r)
    (strong : Concludes q r s t) : ∃ v ∈ collect (cache p.1) p.2, v.Perm q := by
  have distinct (c : Clause Nat) (hc : c ∈ outsideRows p) := shape c (List.mem_filter.mp hc).1
  have use (c d e : Clause Nat) (hc : c ∈ outsideRows p) (hd : d ∈ outsideRows p) (he : e ∈ outsideRows p)
      (pattern : UnitPattern (remaining q c) (remaining q d) (remaining q e)) :
      ∃ v ∈ collect (cache p.1) p.2, v.Perm q := by
    obtain ⟨x,y,unit,left,right⟩ := pattern
    obtain ⟨inside,rep⟩ := seed_of_remaining (distinct c hc) short unit
    have hD := remaining_perm_left rep d
    have hE := remaining_perm_left rep e
    refine ⟨without x c,(collect_exact shape).mpr ⟨c,hc,x,inside,d,hd,e,he,y,rfl,?_,?_⟩,rep⟩
    · rwa [hD]
    · rwa [hE]
  rcases (three_entails_iff (distinct r hr) (distinct s hs) (distinct t ht) rs st tr).mp strong with h | h | h
  · exact use r s t hr hs ht h
  · exact use s t r hs ht hr h
  · exact use t r s ht hr hs h

theorem cache_seed_count {f : CNF Nat} (shape : f.IsExactThreeDistinct) : (cache f).length = 3 * f.length := by
  have count (fs : CNF Nat) (all : fs.IsExactThreeDistinct) :
      (fs.flatMap fun r => r.map (buildSeed f r)).length = 3 * fs.length := by
    induction fs with
    | nil => rfl
    | cons r rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
      rw [(all r List.mem_cons_self).1,ih (fun c hc => all c (List.mem_cons_of_mem _ hc))]
      omega
  exact count f shape

theorem cache_exposure_count {f : CNF Nat} {s : Seed} (used : s ∈ cache f) : s.2.length ≤ f.length := by
  obtain ⟨r,_,rows⟩ := List.mem_flatMap.mp used
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp rows
  exact List.length_filterMap_le _ _

end CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples

import ResidualSemanticSupportChoiceMatchingCapacityLists
import ResidualCNFParityEliminationContractionNative

namespace CanonicalResidual.SemanticSupport.ChoiceMatching.Relations.Capacity

open Cslib.Logic.PL ProjectionWidth
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (Linked)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (rep rep_eq_iff)

set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

abbrev Observations := List ((Choice × Choice) × Bool)
abbrev Graph := List (Nat × Nat)
abbrev Colors := List (Choice × Choice)
abbrev Pairs := List (Choice × (Choice × Choice))

def observe (compat : Choice → Choice → Bool) (pool : List Choice) : Observations :=
  pool.flatMap fun a => pool.map fun b => ((a,b),conflict compat a b)

theorem observe_length (compat : Choice → Choice → Bool) (pool : List Choice) :
    (observe compat pool).length = pool.length * pool.length := by
  have tally (left : List Choice) :
      (left.flatMap fun a => pool.map fun b => ((a,b),conflict compat a b)).length =
        left.length * pool.length := by
    induction left with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih,Nat.succ_mul]
      omega
  exact tally pool

private theorem observed {compat : Choice → Choice → Bool} {pool : List Choice} {a b : Choice} {e : Bool} :
    ((a,b),e) ∈ observe compat pool ↔ a ∈ pool ∧ b ∈ pool ∧ e = conflict compat a b := by
  constructor
  · intro used
    obtain ⟨x,hx,tail⟩ := List.mem_flatMap.mp used
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp tail
    obtain ⟨p,bit⟩ := Prod.mk.inj eq
    obtain ⟨xEq,yEq⟩ := Prod.mk.inj p
    subst x
    subst y
    exact ⟨hx,hy,bit.symm⟩
  · rintro ⟨ha,hb,rfl⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem hb⟩

def code (x : Choice) : Nat := Nat.pair x.1 (Nat.pair x.2.1 x.2.2.toNat)

private def decode (n : Nat) : Choice :=
  (n.unpair.1,n.unpair.2.unpair.1,n.unpair.2.unpair.2 == 1)

private theorem decode_code (a : Choice) : decode (code a) = a := by
  rcases a with ⟨i,v,b⟩
  cases b <;> simp [code,decode,Nat.unpair_pair]

def graph (seen : Observations) : Graph :=
  seen.filterMap fun p => if p.2 then some (code p.1.1,code p.1.2) else none

private theorem graph_edge {compat : Choice → Choice → Bool} {pool : List Choice} {e : Nat × Nat} :
    e ∈ graph (observe compat pool) ↔
      ∃ a ∈ pool, ∃ b ∈ pool, Edge compat a b ∧ e = (code a,code b) := by
  constructor
  · intro used
    obtain ⟨⟨⟨a,b⟩,bit⟩,present,out⟩ := List.mem_filterMap.mp used
    have info := observed.mp present
    cases bit
    · simp at out
    · exact ⟨a,info.1,b,info.2.1,info.2.2.symm,(Option.some.inj out).symm⟩
  · rintro ⟨a,ha,b,hb,hit,rfl⟩
    exact List.mem_filterMap.mpr ⟨((a,b),true),observed.mpr ⟨ha,hb,hit.symm⟩,rfl⟩

private theorem graph_exact {compat : Choice → Choice → Bool} {pool : List Choice} {a b : Choice} :
    Linked (graph (observe compat pool)) (code a) (code b) ↔ Connected compat pool a b := by
  constructor
  · intro path
    suffices lift : ∀ x y, Linked (graph (observe compat pool)) x y →
        Connected compat pool (decode x) (decode y) by
      simpa only [decode_code] using lift _ _ path
    intro x y path
    induction path with
    | rel x y edge =>
      obtain ⟨p,hp,q,hq,hit,eq⟩ := graph_edge.mp edge
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simpa only [decode_code] using connected_edge hp hq hit
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ first last => exact .trans _ _ _ first last
  · intro path
    induction path with
    | rel x y e => exact .rel _ _ (graph_edge.mpr ⟨x,e.1,y,e.2.1,e.2.2,rfl⟩)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ first last => exact .trans _ _ _ first last

def colors (pool : List Choice) (edges : Graph) : Colors :=
  let ns := pool.map code
  pool.map fun a => (a,0,rep ns edges (code a),false)

def lookup {β : Type} (pairs : List (Choice × β)) (a : Choice) : Option β :=
  ((pairs.find? fun p => p.1 == a).map Prod.snd)

theorem lookup_source {β : Type} {pairs : List (Choice × β)} {a : Choice} {b : β}
    (hit : lookup pairs a = some b) : (a,b) ∈ pairs := by
  unfold lookup at hit
  cases found : pairs.find? (fun p => p.1 == a) with
  | none => simp [found] at hit
  | some p =>
    have test : (p.1 == a) = true := List.find?_some (p := fun p : Choice × β => p.1 == a) found
    have key := beq_iff_eq.mp test
    have value := Option.some.inj (by simpa only [found,Option.map_some] using hit)
    have equal : p = (a,b) := Prod.ext key value
    exact equal ▸ List.mem_of_find?_eq_some found

theorem has_lookup {β : Type} {pairs : List (Choice × β)} {a : Choice} {b : β}
    (present : (a,b) ∈ pairs) : ∃ v, lookup pairs a = some v := by
  unfold lookup
  cases found : pairs.find? (fun p => p.1 == a) with
  | none =>
    exact ((List.find?_eq_none.mp found) _ present (beq_self_eq_true a)).elim
  | some q => exact ⟨q.2,rfl⟩

def colorOf (ts : Colors) (a : Choice) : Choice := (lookup ts a).getD a

private theorem color_entry {pool : List Choice} (edges : Graph) {a : Choice} (ha : a ∈ pool) :
    colorOf (colors pool edges) a = (0,rep (pool.map code) edges (code a),false) := by
  have listed : (a,0,rep (pool.map code) edges (code a),false) ∈ colors pool edges :=
    List.mem_map_of_mem ha
  obtain ⟨v,hit⟩ := has_lookup listed
  obtain ⟨x,_,eq⟩ := List.mem_map.mp (lookup_source hit)
  have xa := congrArg Prod.fst eq
  change x = a at xa
  subst x
  exact (by simpa only [colorOf,hit,Option.getD_some] using congrArg Prod.snd eq.symm)

theorem colors_exact {compat : Choice → Choice → Bool} {pool : List Choice} {a b : Choice}
    (ha : a ∈ pool) (hb : b ∈ pool) :
    let ts := colors pool (graph (observe compat pool))
    colorOf ts a = colorOf ts b ↔ Connected compat pool a b := by
  dsimp only
  rw [color_entry _ ha,color_entry _ hb]
  simp only [Prod.mk.injEq,true_and,and_true]
  exact (rep_eq_iff (List.mem_map_of_mem ha)).trans graph_exact

def candidates (ts : Colors) (seen : Observations) : Pairs :=
  seen.filterMap fun p =>
    let a := p.1.1
    let b := p.1.2
    let c := colorOf ts a
    if (!p.2 && a.1 != b.1) && c == colorOf ts b then some (c,(a,b)) else none

private theorem candidate_exact {compat : Choice → Choice → Bool} {pool : List Choice} {ts : Colors}
    {c : Choice} {p : Choice × Choice} :
    (c,p) ∈ candidates ts (observe compat pool) ↔
      p.1 ∈ pool ∧ p.2 ∈ pool ∧ p.1.1 ≠ p.2.1 ∧ ¬ Edge compat p.1 p.2 ∧
        colorOf ts p.1 = c ∧ colorOf ts p.2 = c := by
  constructor
  · intro used
    obtain ⟨⟨⟨a,b⟩,e⟩,listed,checked⟩ := List.mem_filterMap.mp used
    have data := observed.mp listed
    change (if ((!e && a.1 != b.1) && colorOf ts a == colorOf ts b) then
      some (colorOf ts a,(a,b)) else none) = some (c,p) at checked
    split at checked
    · rename_i test
      obtain ⟨⟨notEdge,apart⟩,same⟩ := Bool.and_eq_true_iff.mp test |>.imp_left Bool.and_eq_true_iff.mp
      obtain ⟨col,rfl⟩ := Prod.mk.inj (Option.some.inj checked)
      exact ⟨data.1,data.2.1,bne_iff_ne.mp apart,by simpa [Edge,← data.2.2] using notEdge,
        col,(beq_iff_eq.mp same).symm.trans col⟩
    · contradiction
  · rintro ⟨ha,hb,apart,missing,hueA,hueB⟩
    have no : conflict compat p.1 p.2 = false := Bool.eq_false_iff.mpr missing
    refine List.mem_filterMap.mpr ⟨(p,false),observed.mpr ⟨ha,hb,no.symm⟩,?_⟩
    simp [apart,hueA,hueB]

def confined (ts : Colors) (ws : Pairs) (a : Choice) : Bool :=
  match lookup ws (colorOf ts a) with
  | none => true
  | some (first,last) => a.1 == first.1 || a.1 == last.1

private theorem confined_of_wedge {compat : Choice → Choice → Bool} {pool : List Choice}
    (symm : ∀ a b, compat a b = compat b a) (closed : WedgeClosed compat pool) :
    let ts := colors pool (graph (observe compat pool))
    pool.all (confined ts (candidates ts (observe compat pool))) = true := by
  dsimp only
  apply List.all_eq_true.mpr
  intro a ha
  let ts := colors pool (graph (observe compat pool))
  unfold confined
  cases seen : lookup (candidates ts (observe compat pool)) (colorOf ts a) with
  | none => rfl
  | some p =>
    obtain ⟨hp,hq,apart,no,hueP,hueQ⟩ := candidate_exact.mp (lookup_source seen)
    have pq := (colors_exact hp hq).mp (hueP.trans hueQ.symm)
    have pa := (colors_exact hp ha).mp hueP
    have two := component_two_rows symm closed hp pq apart no pa
    obtain ⟨first,last⟩ := p
    simpa only [Bool.or_eq_true,beq_iff_eq] using two

private theorem plan_of_confined {compat : Choice → Choice → Bool} {pool : List Choice}
    (ok : let ts := colors pool (graph (observe compat pool))
      pool.all (confined ts (candidates ts (observe compat pool))) = true) :
    let ts := colors pool (graph (observe compat pool))
    Plan compat pool (colorOf ts) (lookup (candidates ts (observe compat pool))) := by
  dsimp only at ok ⊢
  let ts := colors pool (graph (observe compat pool))
  let ws := candidates ts (observe compat pool)
  refine ⟨?_,?_,?_⟩
  · intro a ha b hb ab
    exact (colors_exact ha hb).mpr (connected_edge ha hb ab)
  · intro a ha b hb apart same missing
    by_contra no
    have use : (colorOf ts a,(a,b)) ∈ ws :=
      candidate_exact.mpr ⟨ha,hb,apart,no,rfl,same.symm⟩
    obtain ⟨_,hit⟩ := has_lookup use
    rw [missing] at hit
    contradiction
  · intro c p found
    obtain ⟨ha,hb,apart,no,left,right⟩ := candidate_exact.mp (lookup_source found)
    have good : compat p.1 p.2 = true := by
      cases eq : compat p.1 p.2
      · exact (no (by simp [Edge,conflict,apart,eq])).elim
      · rfl
    refine ⟨ha,hb,left,right,apart,good,?_⟩
    intro a seen eq
    have member : confined ts ws a = true := List.all_eq_true.mp ok a seen
    have found' : lookup ws (colorOf ts a) = some p := by
      change colorOf ts a = c at eq
      rw [eq]
      exact found
    rw [confined,found'] at member
    obtain ⟨first,last⟩ := p
    simpa only [Bool.or_eq_true,beq_iff_eq] using member

private theorem plan_wedge {compat : Choice → Choice → Bool} {pool : List Choice}
    {color : Choice → Choice} {witness : Witnesses} (plan : Plan compat pool color witness) :
    WedgeClosed compat pool := by
  intro a b c ha hb hc ab bc apart
  have ca := plan.all_conflicts a ha b hb ab
  have cb := plan.all_conflicts b hb c hc bc
  cases found : witness (color a) with
  | none => exact plan.closed a ha c hc apart (ca.trans cb) found
  | some p =>
    obtain ⟨_,_,_,_,_,_,rows⟩ := plan.open_pair _ _ found
    have first := rows a ha rfl
    have second := rows b hb ca.symm
    have third := rows c hc (ca.trans cb).symm
    have abApart := edge_rows ab
    have bcApart := edge_rows bc
    exact (by omega : False).elim

/-- Cache the conflict table before computing connected components and their
capacities. An accepted plan goes straight to the existing matching instance. -/
def prepare (compat : Choice → Choice → Bool) (rows : CNF Nat) : Option ChoiceMatching.Lists :=
  let pool := ChoicePair.options rows.zipIdx
  let seen := observe compat pool
  let ts := colors pool (graph seen)
  let ws := candidates ts seen
  if pool.all (confined ts ws) then some (capacityLists rows (colorOf ts) (lookup ws)) else none

def run (compat : Choice → Choice → Bool) (rows : CNF Nat) : Option Bool :=
  (prepare compat rows).map decideMatch

theorem run_returns_iff {compat : Choice → Choice → Bool} {rows : CNF Nat}
    (symm : ∀ a b, compat a b = compat b a) :
    (run compat rows).isSome = true ↔ WedgeClosed compat (ChoicePair.options rows.zipIdx) := by
  unfold run prepare
  dsimp only
  split
  · rename_i ok
    simp only [Option.map_some,Option.isSome_some,true_iff]
    exact plan_wedge (plan_of_confined ok)
  · rename_i bad
    simp only [Option.map_none,Option.isSome_none,Bool.false_eq_true,false_iff]
    exact fun closed => bad (confined_of_wedge symm closed)

theorem run_exact {compat : Choice → Choice → Bool} {rows : CNF Nat} {b : Bool}
    (symm : ∀ a b, compat a b = compat b a) (hit : run compat rows = some b) :
    b = true ↔ Selects compat rows := by
  unfold run prepare at hit
  dsimp only at hit
  split at hit
  · rename_i ok
    have plan := plan_of_confined ok
    have matched := Option.some.inj hit
    rw [← matched]
    exact (decideMatch_exact _).trans (selects_iff_matching symm plan).symm
  · contradiction

end CanonicalResidual.SemanticSupport.ChoiceMatching.Relations.Capacity

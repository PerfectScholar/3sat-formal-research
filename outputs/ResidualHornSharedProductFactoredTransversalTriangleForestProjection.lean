import ResidualHornSharedProductFactoredTransversalTriangleForest

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (Pins read)
open Fans (Adj)

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000

abbrev Request := (CNF Nat × Fans.Graph) × Plan

def outside (s : Plan) (v : Nat) : Bool := !(groups s).contains (v/3)

def blockList (g : Fans.Graph) (s : Plan) (i j : Nat) : List Nat :=
  (neighbours g i j).filter (outside s)

def startMask (g : Fans.Graph) (s : Plan) (i : Nat) (ps : Pins) : Mask :=
  (clearBit (blockList g s i 0) ps,clearBit (blockList g s i 1) ps,clearBit (blockList g s i 2) ps)

def start (g : Fans.Graph) (s : Plan) (ps : Pins) : Table :=
  s.map fun e => (e.1,startMask g s e.1 ps)

def Cover (g : Fans.Graph) (s : Plan) : Prop :=
  ∀ e ∈ g,e.1/3 ∈ groups s → e.2/3 ∈ groups s → e.1/3 ≠ e.2/3 →
    (e.1/3,some (e.2/3)) ∈ s ∨ (e.2/3,some (e.1/3)) ∈ s

def Valid (p : Request) : Prop :=
  Ordered p.2 ∧ (∀ i ∈ groups p.2,i < p.1.1.length+1) ∧ Cover p.1.2 p.2

def testParent (s : List Nat) (p : Option Nat) : Bool := p.elim true s.contains

def orderPush (state : Bool × List Nat) (e : PlanRow) : Bool × List Nat :=
  (state.1 && !(state.2.contains e.1) && testParent state.2 e.2,e.1::state.2)

def orderCheck (s : Plan) : Bool := (s.reverse.foldl orderPush (true,[])).1

def linked (s : Plan) (u v : Nat) : Bool :=
  !(groups s).contains u || !(groups s).contains v || (u == v) ||
    s.contains (u,some v) || s.contains (v,some u)

def check (p : Request) : Bool :=
  orderCheck p.2 && (groups p.2).all (fun i => decide (i < p.1.1.length+1)) &&
    p.1.2.all (fun e => linked p.2 (e.1/3) (e.2/3))

def remainingEdges (g : Fans.Graph) (s : Plan) : CNF Nat :=
  edgeRows (g.filter fun e => outside s e.1 && outside s e.2)

def remainingBoard (f : CNF Nat) (s : Plan) : AffineRows.Equations :=
  ((List.range (f.length+1)).filter (fun i => !(groups s).contains i)).map row

def attempt (p : Request) (ps : Pins) : Option Bool :=
  if check p then some (run p.1.2 p.2 (start p.1.2 p.2 ps)) else none

def Agrees (s : Plan) (w a : Assignment) : Prop :=
  ∀ v,v/3 ∉ groups s → w v = a v

theorem outside_exact (s : Plan) (v : Nat) : outside s v = true ↔ v/3 ∉ groups s := by
  simp [outside]

private theorem contains_off (xs : List Nat) (v : Nat) : xs.contains v = false ↔ v ∉ xs := by
  rw [Bool.eq_false_iff]
  simp only [ne_eq,List.contains_iff_mem]

theorem order_check_exact (s : Plan) : orderCheck s = true ↔ Ordered s := by
  have book (s : Plan) : let r := s.reverse.foldl orderPush (true,[])
      (r.1 = true ↔ Ordered s) ∧ r.2 = groups s := by
    induction s with
    | nil => simp [Ordered,groups]
    | cons e s ih =>
      rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
      have parentNeed (ls : List Nat) : testParent ls e.2 = true ↔
          ∀ u, e.2 = some u → u ∈ ls := by
        cases e.2 <;> simp [testParent]
      simp only [orderPush,Bool.and_eq_true,Bool.not_eq_true',contains_off,
        parentNeed,ih.1,ih.2,Ordered,groups,List.map_cons,and_true]
      tauto
  exact (book s).1

theorem check_exact (p : Request) : check p = true ↔ Valid p := by
  simp only [check,Bool.and_eq_true,order_check_exact,List.all_eq_true,decide_eq_true_eq,Valid,Cover]
  have edge (e : Nat × Nat) : linked p.2 (e.1/3) (e.2/3) = true ↔
      e.1/3 ∈ groups p.2 → e.2/3 ∈ groups p.2 → e.1/3 ≠ e.2/3 →
        (e.1/3,some (e.2/3)) ∈ p.2 ∨ (e.2/3,some (e.1/3)) ∈ p.2 := by
    classical
    simp only [linked,Bool.or_eq_true,Bool.not_eq_true',contains_off,List.contains_iff_mem,beq_iff_eq]
    tauto
  simp only [edge]
  tauto

theorem compatible_exact (g : Fans.Graph) (x j y k : Nat) :
    compatible g x j y k = true ↔ ¬ Adj g (slot x j) (slot y k) := by
  simp [compatible,Fans.adjacent,Adj]

theorem block_list_mem {g : Fans.Graph} {s : Plan} {i j v : Nat} (inside : i ∈ groups s) :
    v ∈ blockList g s i j ↔ v/3 ∉ groups s ∧ Adj g v (slot i j) := by
  rw [blockList,List.mem_filter,outside_exact,neighbour_mem]
  constructor
  · rintro ⟨⟨_,edgeUsed⟩,off⟩
    exact ⟨off,edgeUsed⟩
  · rintro ⟨off,edgeUsed⟩
    exact ⟨⟨fun eq => off (eq.symm ▸ inside),edgeUsed⟩,off⟩

theorem lookup_start {g : Fans.Graph} {s : Plan} {v : Nat} (used : v ∈ groups s) (ps : Pins) :
    lookup (start g s ps) v = startMask g s v ps := by
  unfold start
  suffices ∀ (rows : Plan), v ∈ groups rows →
      lookup (rows.map (fun e => (e.1,startMask g s e.1 ps))) v = startMask g s v ps by
    exact this s used
  intro rows
  induction rows with
  | nil => intro h; exact (List.not_mem_nil h).elim
  | cons head rest ih =>
    intro h
    by_cases same : v = head.1
    · subst v
      simp [lookup_cons]
    · have tail : v ∈ groups rest := (List.mem_cons.mp h).resolve_left same
      simpa [lookup_cons,same] using ih tail

theorem start_exact {g : Fans.Graph} {s : Plan} {i j : Nat}
    (used : i ∈ groups s) (small : j < 3) (ps : Pins) :
    bit (lookup (start g s ps) i) j = true ↔
      ∀ v,v/3 ∉ groups s → Adj g v (slot i j) → read ps v = false := by
  rw [lookup_start used]
  have decideClear : bit (startMask g s i ps) j = true ↔ Clear (blockList g s i j) (read ps) := by
    have possibilities : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases possibilities with rfl | rfl | rfl <;> exact clear_bit_exact _ _
  exact decideClear.trans ⟨fun ok v off h => ok v ((block_list_mem used).mpr ⟨off,h⟩),
    fun ok v ht => let haveFacts := (block_list_mem used).mp ht; ok v haveFacts.1 haveFacts.2⟩

private def selected (a : Assignment) (v : Nat) : Nat :=
  if a (slot v 0) then 0 else if a (slot v 1) then 1 else 2

private theorem selected_small (a : Assignment) (v : Nat) : selected a v < 3 := by
  unfold selected
  split <;> (try split) <;> decide

private theorem selected_true {a : Assignment} {v : Nat} (parity : (row v).Holds a) :
    a (slot v (selected a v)) = true := by
  have odd := (row_exact v a).mp parity
  by_cases h0 : a (slot v 0) = true
  · simp [selected,h0]
  · by_cases h1 : a (slot v 1) = true
    · simp [selected,h0,h1]
    · simpa [selected,h0,h1,Bool.eq_false_iff.mpr h0,Bool.eq_false_iff.mpr h1] using odd

private theorem no_selected_edge {g : Fans.Graph} {a : Assignment} (edges : (edgeRows g).eval a = true)
    {x y : Nat} (hit : Adj g x y) (hx : a x = true) (hy : a y = true) : False := by
  rcases hit with hit | hit
  · exact (edge_exact ..).mp ((CNF.eval_eq_true_iff ..).mp edges _ (List.mem_map_of_mem hit)) ⟨hx,hy⟩
  · exact (edge_exact ..).mp ((CNF.eval_eq_true_iff ..).mp edges _ (List.mem_map_of_mem hit)) ⟨hy,hx⟩

private theorem interior_models {p : Request} (valid : Valid p) {ps : Pins}
    {a : Assignment} (same : Agrees p.2 a (read ps))
    (ord : (edgeRows p.1.2).eval a = true) (aff : (board p.1.1).Holds a) :
    Models p.1.2 p.2 (start p.1.2 p.2 ps) (selected a) := by
  have mark (v : Nat) (used : v ∈ groups p.2) : a (slot v (selected a v)) = true := by
    apply selected_true
    exact aff _ (List.mem_map_of_mem (List.mem_range.mpr (valid.2.1 v used)))
  intro row existsRow
  have incl : row.1 ∈ groups p.2 := List.mem_map_of_mem existsRow
  refine ⟨(start_exact incl (selected_small a row.1) ps).mpr ?_,?_⟩
  · intro v outside edgeUsed
    apply Bool.eq_false_iff.mpr
    exact fun yes => no_selected_edge ord edgeUsed ((same v outside).trans yes) (mark _ incl)
  · intro u parent
    have other := parent_in_groups valid.1 existsRow parent
    exact (compatible_exact ..).mpr
      (fun edgeUsed => no_selected_edge ord edgeUsed (mark _ incl) (mark _ other))

def install (s : Plan) (c : Nat → Nat) (a : Assignment) : Assignment := fun v =>
  if outside s v then a v else v%3 == c (v/3)

theorem install_agrees (s : Plan) (c : Nat → Nat) (a : Assignment) :
    Agrees s (install s c a) a := fun _ off => ite_eq_left ((outside_exact ..).mpr off)

private theorem install_slot (s : Plan) (c : Nat → Nat) (a : Assignment)
    {i j : Nat} (inside : i ∈ groups s) (small : j < 3) :
    install s c a (slot i j) = (j == c i) := by
  have div := Fans.slot_block i small
  have modEq : slot i j%3 = j := by dsimp [slot]; omega
  have off : outside s (slot i j) ≠ true := fun h => ((outside_exact ..).mp h) (div.symm ▸ inside)
  unfold install
  rw [ite_eq_right off,modEq,div]

private theorem installed_group {p : Request} {ps : Pins} {c : Nat → Nat}
    (on : Models p.1.2 p.2 (start p.1.2 p.2 ps) c) {i : Nat} (inside : i ∈ groups p.2) :
    c i < 3 ∧ ∀ v,v/3 ∉ groups p.2 → Adj p.1.2 v (slot i (c i)) → read ps v = false := by
  obtain ⟨e,used,rfl⟩ := List.mem_map.mp inside
  have bits := (on e used).1
  have small := bit_in_range bits
  exact ⟨small,(start_exact inside small ps).mp bits⟩

private theorem install_edge {p : Request} {ps : Pins} {c : Nat → Nat}
    (valid : Valid p) (shaped : Fans.Shaped p.1.1 p.1.2)
    (seen : (remainingEdges p.1.2 p.2).eval (read ps) = true)
    (chosen : Models p.1.2 p.2 (start p.1.2 p.2 ps) c) :
    (edgeRows p.1.2).eval (install p.2 c (read ps)) = true := by
  let w := install p.2 c (read ps)
  let s := p.2
  have same : Agrees s w (read ps) := install_agrees s c (read ps)
  have picked (v : Nat) (inside : v/3 ∈ groups s) (on : w v = true) : v%3 = c (v/3) := by
    have read := install_slot s c (read ps) (i := v/3) (j := v%3) inside (by omega)
    have eq : slot (v/3) (v%3) = v := by dsimp [slot]; omega
    rw [eq] at read
    exact beq_iff_eq.mp (read.symm.trans on)
  have boundary (x y : Nat) (inside : x/3 ∈ groups s) (off : y/3 ∉ groups s)
      (edgeUsed : Adj p.1.2 y x) (xOn : w x = true) (yOn : w y = true) : False := by
    have slotEq : slot (x/3) (c (x/3)) = x := by
      rw [← picked x inside xOn]; dsimp [slot]; omega
    have blocked := (installed_group chosen inside).2 y off (slotEq.symm ▸ edgeUsed)
    exact Bool.false_ne_true (blocked.symm.trans ((same y off).symm.trans yOn))
  apply (CNF.eval_eq_true_iff ..).mpr
  intro row used
  obtain ⟨⟨u,v⟩,edgeUsed,rfl⟩ := List.mem_map.mp used
  apply (edge_exact ..).mpr
  rintro ⟨uOn,vOn⟩
  by_cases inU : u/3 ∈ groups s
  · by_cases inV : v/3 ∈ groups s
    · have uEq : slot (u/3) (c (u/3)) = u := by rw [← picked u inU uOn]; dsimp [slot]; omega
      have vEq : slot (v/3) (c (v/3)) = v := by rw [← picked v inV vOn]; dsimp [slot]; omega
      by_cases blockEq : u/3 = v/3
      · exact (shaped _ edgeUsed).1 (uEq.symm.trans ((congrArg (fun t => slot t (c t)) blockEq).trans vEq))
      · rcases valid.2.2 (u,v) edgeUsed inU inV blockEq with left | right
        · have ok := (compatible_exact ..).mp ((chosen _ left).2 _ rfl)
          exact ok (uEq.symm ▸ vEq.symm ▸ (Or.inl edgeUsed : Adj p.1.2 u v))
        · have ok := (compatible_exact ..).mp ((chosen _ right).2 _ rfl)
          exact ok (vEq.symm ▸ uEq.symm ▸ (Or.inr edgeUsed : Adj p.1.2 v u))
    · exact boundary u v inU inV (.inr edgeUsed) uOn vOn
  · by_cases inV : v/3 ∈ groups s
    · exact boundary v u inV inU (.inl edgeUsed) vOn uOn
    · have edgeKept : (u,v) ∈ p.1.2.filter (fun e => outside s e.1 && outside s e.2) :=
        List.mem_filter.mpr ⟨edgeUsed,Bool.and_eq_true_iff.mpr ⟨(outside_exact ..).mpr inU,(outside_exact ..).mpr inV⟩⟩
      exact no_selected_edge (g := p.1.2.filter (fun e => outside s e.1 && outside s e.2)) seen
        (.inl edgeKept) ((same u inU).symm.trans uOn) ((same v inV).symm.trans vOn)

private theorem install_board {p : Request} {ps : Pins} {c : Nat → Nat}
    (seen : (remainingBoard p.1.1 p.2).Holds (read ps))
    (chosen : Models p.1.2 p.2 (start p.1.2 p.2 ps) c) :
    (board p.1.1).Holds (install p.2 c (read ps)) := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  by_cases inside : i ∈ groups p.2
  · have small := (installed_group chosen inside).1
    have options : c i = 0 ∨ c i = 1 ∨ c i = 2 := by omega
    apply (row_exact ..).mpr
    rw [install_slot p.2 c _ inside (by decide : 0 < 3),install_slot p.2 c _ inside (by decide : 1 < 3),
      install_slot p.2 c _ inside (by decide : 2 < 3)]
    rcases options with h | h | h <;> simp [h]
  · have keep : row i ∈ remainingBoard p.1.1 p.2 :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hi,by simp [inside]⟩)
    have flags := (row_exact ..).mp (seen _ keep)
    have reads (j : Nat) (hj : j < 3) :
        install p.2 c (read ps) (slot i j) = read ps (slot i j) :=
      (install_agrees p.2 c (read ps)) _ (by rwa [Fans.slot_block i hj])
    apply (row_exact ..).mpr
    rw [reads 0 (by decide),reads 1 (by decide),reads 2 (by decide)]
    exact flags

theorem forest_projection_exact {p : Request} (valid : Valid p) (shaped : Fans.Shaped p.1.1 p.1.2)
    (ps : Pins) :
    ((remainingEdges p.1.2 p.2).eval (read ps) = true ∧
      (remainingBoard p.1.1 p.2).Holds (read ps) ∧
      run p.1.2 p.2 (start p.1.2 p.2 ps) = true) ↔
    ∃ a,Agrees p.2 a (read ps) ∧ (edgeRows p.1.2).eval a = true ∧ (board p.1.1).Holds a := by
  constructor
  · rintro ⟨edges,aff,inside⟩
    obtain ⟨choice,on⟩ := (run_exact valid.1 _).mp inside
    exact ⟨install p.2 choice (read ps),install_agrees p.2 choice (read ps),
      install_edge valid shaped edges on,install_board aff on⟩
  · rintro ⟨a,same,ord,aff⟩
    refine ⟨?_,?_,(run_exact valid.1 _).mpr ⟨selected a,interior_models valid same ord aff⟩⟩
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro c hc
      obtain ⟨⟨u,v⟩,present,rfl⟩ := List.mem_map.mp hc
      obtain ⟨edgeUsed,offU,offV⟩ := (show (u,v) ∈ p.1.2 ∧ outside p.2 u = true ∧ outside p.2 v = true from
        ⟨(List.mem_filter.mp present).1,Bool.and_eq_true_iff.mp (List.mem_filter.mp present).2⟩)
      apply (edge_exact ..).mpr
      rintro ⟨hu,hv⟩
      exact no_selected_edge ord (.inl edgeUsed) ((same u ((outside_exact ..).mp offU)).trans hu)
        ((same v ((outside_exact ..).mp offV)).trans hv)
    · intro e he
      obtain ⟨i,present,rfl⟩ := List.mem_map.mp he
      obtain ⟨live,off⟩ := List.mem_filter.mp present
      have exterior : i ∉ groups p.2 := by simpa using off
      have reads (j : Nat) (hj : j < 3) : a (slot i j) = read ps (slot i j) :=
        same _ (by rwa [Fans.slot_block i hj])
      have rowOn := (row_exact i a).mp (aff _ (List.mem_map_of_mem live))
      rw [reads 0 (by decide),reads 1 (by decide),reads 2 (by decide)] at rowOn
      exact (row_exact ..).mpr rowOn

theorem attempt_exact {p : Request} (shaped : Fans.Shaped p.1.1 p.1.2) {ps : Pins} {b : Bool}
    (hit : attempt p ps = some b)
    (edgeOk : (remainingEdges p.1.2 p.2).eval (read ps) = true)
    (affineOk : (remainingBoard p.1.1 p.2).Holds (read ps)) :
    b = true ↔ ∃ a,Agrees p.2 a (read ps) ∧ (edgeRows p.1.2).eval a = true ∧ (board p.1.1).Holds a := by
  by_cases good : check p = true
  · have eq : run p.1.2 p.2 (start p.1.2 p.2 ps) = b := by simpa [attempt,good] using hit
    rw [← eq]
    exact ⟨fun h => (forest_projection_exact ((check_exact _).mp good) shaped ps).mp ⟨edgeOk,affineOk,h⟩,
      fun h => ((forest_projection_exact ((check_exact _).mp good) shaped ps).mpr h).2.2⟩
  · simp [attempt,good] at hit

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest

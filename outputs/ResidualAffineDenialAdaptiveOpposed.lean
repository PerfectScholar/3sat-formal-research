import ResidualAffineDenialAdaptiveNative
import ResidualAffineDenialPhaseCoverBarrier

/-! Opposite phases of one selector require separate sets of affine directions. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Opposed

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseLearning (pin)
open AffineClauseVolume (pin_holds)
open AffineDenialFusion (Query labels)
open PhaseCover.Controls (board core cubeModel cube_board indexed core_pair_witness mix_blocks_fusion joint)

def laneName (right : Bool) (v : Nat) : Nat := if right then v+6 else v

def move (right : Bool) (l : Literal Nat) : Literal Nat :=
  if l.1 = 5 then (5,l.2 != right) else (laneName right l.1,l.2)

def view (right : Bool) (a : Assignment) (v : Nat) : Bool :=
  if v = 5 then a 5 != right else a (laneName right v)

def laneBoard (right : Bool) : Equations :=
  board.map fun e => ⟨e.vars.map (laneName right),e.rhs⟩

def lane (right : Bool) : CNF Nat := (core false).map (List.map (move right))

def opposed : Query := (laneBoard false ++ laneBoard true,lane false ++ lane true)

theorem move_literal (right : Bool) (a : Assignment) (l : Literal Nat) :
    Literal.eval a (move right l) = Literal.eval (view right a) l := by
  rcases l with ⟨v,b⟩
  by_cases marker : v = 5
  · subst v
    cases right <;> cases b <;> cases h : a 5 <;> simp [move,view,Literal.eval,h]
  · simp [move,view,marker,Literal.eval]

theorem move_eval (right : Bool) (a : Assignment) (c : Row) :
    Clause.eval a (c.map (move right)) = c.eval (view right a) := by
  induction c with
  | nil => rfl
  | cons l rest ih => rw [List.map_cons,Clause.eval_cons,Clause.eval_cons,move_literal,ih]

theorem lane_board_exact (right : Bool) (a : Assignment) :
    (laneBoard right).Holds a ↔ board.Holds (view right a) := by
  simp only [laneBoard,AffineSystem.Holds,List.forall_mem_map]
  apply forall₂_congr
  intro e he
  have outside : 5 ∉ e.vars := by
    simp only [board,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> decide
  unfold AffineEquation.Holds
  simp only [List.map_map]
  have eq : e.vars.map (a ∘ laneName right) = e.vars.map (view right a) := by
    apply List.map_congr_left
    intro v hv
    have different : v ≠ 5 := fun eq => outside (eq ▸ hv)
    simp [view,different]
  rw [eq]

theorem opposed_board (a : Assignment) :
    opposed.1.Holds a ↔ board.Holds (view false a) ∧ board.Holds (view true a) := by
  change AffineSystem.Holds (laneBoard false ++ laneBoard true) a ↔ _
  have split : AffineSystem.Holds (laneBoard false ++ laneBoard true) a ↔
      (laneBoard false).Holds a ∧ (laneBoard true).Holds a := by
    simp only [AffineSystem.Holds,List.forall_mem_append]
  rw [split,lane_board_exact,lane_board_exact]

def laneAxes (right : Bool) : Axis := [laneName right 0,laneName right 1,laneName right 2]

private theorem lane_phase_model (r x y z : Bool) (a : Assignment)
    (h : AffineSystem.Holds (((laneAxes r).zip [x,y,z]).map pin ++ (pinState opposed 5 r).1) a) :
    (fixed ((((board,core false),PhaseCover.Controls.target),[0,1,2].zip [x,y,z]))).Holds (view r a) := by
  have parts : (AffineSystem.Holds [pin (laneName r 0,x),pin (laneName r 1,y),pin (laneName r 2,z)] a)
      ∧ (pinState opposed 5 r).1.Holds a := by
    change AffineSystem.Holds ([pin (laneName r 0,x),pin (laneName r 1,y),pin (laneName r 2,z)] ++
      (pinState opposed 5 r).1) a at h
    simpa only [AffineSystem.Holds,List.forall_mem_append] using h
  obtain ⟨root,back⟩ := (pinState_holds opposed 5 r a).mp parts.2
  have h0 := (pin_holds a (laneName r 0,x)).mp (parts.1 _ (by simp))
  have h1 := (pin_holds a (laneName r 1,y)).mp (parts.1 _ (by simp))
  have h2 := (pin_holds a (laneName r 2,z)).mp (parts.1 _ (by simp))
  have bits : [0,1,2].map (view r a) = [x,y,z] := by
    simp [view,h0,h1,h2]
  have denied : PhaseCover.Controls.target.eval (view r a) = false := by
    simp [PhaseCover.Controls.target,PhaseCover.Controls.guard,Clause.eval_cons,Literal.eval,view,root]
  have here := (opposed_board a).mp back
  have model : board.Holds (view r a) := by cases r; exacts [here.1,here.2]
  have got := fixed_model (q := (board,core false)) [0,1,2] model denied
  rw [bits] at got
  exact got

theorem lane_uniform (r : Bool) : Uniform (pinState opposed 5 r) (laneAxes r) := by
  intro words length
  have len : words.length = 3 := length
  rcases words with _ | ⟨x, _ | ⟨y, _ | ⟨z, tail⟩⟩⟩ <;> simp at len
  subst tail
  have old : emptyOrCovered
      (fixed ((((board,core false),PhaseCover.Controls.target),[0,1,2].zip [x,y,z])),core false) = true := by
    have uniform := (coversOn_uniform PhaseCover.Controls.base_covers).2 [x,y,z] rfl
    simpa only [fixed,sliceBase,List.append_assoc] using uniform
  rcases (emptyOrCovered_exact _).mp old with dead | ⟨c,hc,deny⟩
  · exact (emptyOrCovered_exact _).mpr (.inl fun ⟨a,h⟩ => dead ⟨view r a,lane_phase_model r x y z a h⟩)
  · apply (emptyOrCovered_exact _).mpr
    have listed : c.map (move r) ∈ opposed.2 := by
      cases r
      · exact List.mem_append_left _ (List.mem_map_of_mem hc)
      · exact List.mem_append_right _ (List.mem_map_of_mem hc)
    exact .inr ⟨_,listed,fun a h => (move_eval r a c).trans (deny (view r a) (lane_phase_model r x y z a h))⟩

theorem lane_visible (r : Bool) : laneAxes r ⊆ labels opposed := by
  cases r <;> decide +kernel

theorem opposed_admits : accepts 4 (opposed,[]) = true := by
  have inside : (5 : Nat) ∈ labels opposed := by decide +kernel
  have halves (r : Bool) : check 3 (labels opposed) (pinState opposed 5 r) = true :=
    check_of_uniform (lane_visible r) (by rfl) (lane_uniform r)
  exact check_split inside (halves false) (halves true)

def combine (marker : Bool) (x y : Assignment) (v : Nat) : Bool :=
  if v = 5 then marker else if v < 5 then x v else y (v-6)

private theorem view_local (r marker : Bool) (x y : Assignment) {v : Nat} (small : v < 5) :
    view r (combine marker x y) v = (if r then y else x) v := by
  have off : v ≠ 5 := by omega
  have wide : ¬ v+6 < 5 := by omega
  have other : v+6 ≠ 5 := by omega
  cases r <;> simp [view,combine,laneName,off,small,wide,other]

private theorem view_marker (r marker : Bool) (x y : Assignment) :
    view r (combine marker x y) 5 = (marker != r) := by simp [view,combine]

theorem combine_board (marker : Bool) {x y : Assignment} (hx : board.Holds x) (hy : board.Holds y) :
    opposed.1.Holds (combine marker x y) := by
  rw [opposed_board]
  have side (r : Bool) (ok : board.Holds (if r then y else x)) :
      board.Holds (view r (combine marker x y)) := by
    intro e he
    have small : ∀ v ∈ e.vars,v < 5 := by
      simp only [board,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl <;> decide
    have equal : e.vars.map (view r (combine marker x y)) = e.vars.map (if r then y else x) :=
      List.map_congr_left fun v hv => view_local r marker x y (small v hv)
    unfold AffineEquation.Holds
    rw [equal]
    exact ok e he
  exact ⟨side false hx,side true hy⟩

private theorem core_shape {c : Row} (hc : c ∈ core false) :
    (∀ l ∈ c,l.1 ≤ 5) ∧ (PhaseCover.Controls.guard ∈ c) := by
  change c ∈ [[(5,true),(1,true),(2,true)],[(5,true),(0,true),(3,false)],
    [(5,true),(1,false),(4,false)],[(5,true),(0,false),(2,false)]] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> decide

theorem eval_active_move (r : Bool) {c : Row} (hc : c ∈ core false) (x y : Assignment)
    (off : (if r then y else x) 5 = false) :
    Clause.eval (combine r x y) (c.map (move r)) = c.eval (if r then y else x) := by
  rw [move_eval]
  apply Clause.eval_congr
  intro l hl
  have bound := (core_shape hc).1 l hl
  by_cases marker : l.1 = 5
  · rw [marker,view_marker,off]
    cases r <;> rfl
  · exact view_local r r x y (by omega)

theorem eval_inactive_move {r b : Bool} (off : r ≠ b) {c : Row} (hc : c ∈ core false)
    (x y : Assignment) : Clause.eval (combine b x y) (c.map (move r)) = true := by
  rw [move_eval]
  apply (Clause.eval_eq_true_iff ..).mpr
  refine ⟨PhaseCover.Controls.guard,(core_shape hc).2,?_⟩
  change view r (combine b x y) 5 = true
  rw [view_marker]
  exact bne_iff_ne.mpr (Ne.symm off)

private theorem combine_mix (a b c : Bool) (x y u v p q : Assignment) :
    (fun n => combine a x y n + combine b u v n + combine c p q n) =
      combine (a+b+c) (fun n => x n+u n+p n) (fun n => y n+v n+q n) := by
  funext n
  by_cases marker : n = 5
  · simp [combine,marker]
  · by_cases left : n < 5 <;> simp [combine,marker,left]

private theorem index_mem (i : Fin 4) : indexed i ∈ core false := by
  fin_cases i <;> decide

private theorem find_index {c : Row} (hc : c ∈ core false) : ∃ i : Fin 4, indexed i = c := by
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hc
  exact ⟨⟨i,by simpa [core,AffineClauseVolume.BoundedOverlap.Controls.residual] using hi⟩,eq⟩

private def liftLane (r : Bool) (a : Assignment) : Assignment :=
  if r then combine true (cubeModel 0) a else combine false a (cubeModel 0)

private theorem lift_board (r : Bool) {a : Assignment} (h : board.Holds a) : opposed.1.Holds (liftLane r a) := by
  cases r
  · exact combine_board false h (cube_board 0)
  · exact combine_board true (cube_board 0) h

private theorem lift_eval (r : Bool) {c : Row} (hc : c ∈ core false) (a : Assignment)
    (h : a 5 = false) : Clause.eval (liftLane r a) (c.map (move r)) = c.eval a := by
  cases r
  · exact eval_active_move false hc a (cubeModel 0) h
  · exact eval_active_move true hc (cubeModel 0) a h

private theorem lift_mix (r : Bool) (x y z : Assignment) :
    (fun v => liftLane r x v + liftLane r y v + liftLane r z v) =
      liftLane r (fun v => x v + y v + z v) := by
  have zero : (fun v => cubeModel 0 v + cubeModel 0 v + cubeModel 0 v) = cubeModel 0 := by
    funext v
    cases cubeModel 0 v <;> rfl
  cases r <;> simp [liftLane,combine_mix,zero] <;> rfl

theorem same_lane_no_fusion (r : Bool) {c d : Row} (hc : c ∈ core false) (hd : d ∈ core false)
    (diff : c ≠ d) (t : Row) :
    AffineDenialFusion.fuses ((opposed.1,(c.map (move r),d.map (move r))),t) = false := by
  obtain ⟨i,rfl⟩ := find_index hc
  obtain ⟨j,rfl⟩ := find_index hd
  obtain ⟨x,y,z,hx,hy,hz,good⟩ := core_pair_witness i j (fun eq => diff (congrArg indexed eq))
  have marker (w : Fin 8) : cubeModel w 5 = false := rfl
  apply mix_blocks_fusion (lift_board r (cube_board x)) (lift_board r (cube_board y)) (lift_board r (cube_board z))
  · simpa only [joint,lift_eval r hc _ (marker _),lift_eval r hd _ (marker _)] using hx
  · simpa only [joint,lift_eval r hc _ (marker _),lift_eval r hd _ (marker _)] using hy
  · simpa only [joint,lift_eval r hc _ (marker _),lift_eval r hd _ (marker _)] using hz
  · rw [lift_mix]
    let mixed : Assignment := fun v => cubeModel x v+cubeModel y v+cubeModel z v
    have falseRoot : mixed 5 = false := rfl
    change joint ((indexed i).map (move r)) ((indexed j).map (move r)) (liftLane r mixed) = true
    rw [joint,lift_eval r hc mixed falseRoot,lift_eval r hd mixed falseRoot]
    exact good

private def hitWord (i : Fin 4) : Fin 8 := if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 3 else 5
private def missWord (i : Fin 4) : Fin 8 := if i = 0 then 2 else 0

private theorem hit_word (i : Fin 4) : (indexed i).eval (cubeModel (hitWord i)) = false := by
  fin_cases i <;> decide +kernel

private theorem miss_word (i : Fin 4) : (indexed i).eval (cubeModel (missWord i)) = true := by
  fin_cases i <;> decide +kernel

theorem opposed_lane_no_fusion {c d : Row} (hc : c ∈ core false) (hd : d ∈ core false) (t : Row) :
    AffineDenialFusion.fuses ((opposed.1,(c.map (move false),d.map (move true))),t) = false := by
  obtain ⟨i,rfl⟩ := find_index hc
  obtain ⟨j,rfl⟩ := find_index hd
  let x := cubeModel (hitWord i)
  let y := cubeModel (hitWord j)
  let z := cubeModel (missWord i)
  let zero := cubeModel 0
  have xFalse : x 5 = false := rfl
  have yFalse : y 5 = false := rfl
  have zFalse : z 5 = false := rfl
  let a := combine false x zero
  let b := combine true x y
  let c := combine true z y
  have root : (false+true+true : Bool) = false := rfl
  have cancelX : (fun v => x v+x v+z v) = z := by
    funext v
    cases x v <;> cases z v <;> rfl
  have cancelY : (fun v => zero v+y v+y v) = zero := by
    funext v
    cases zero v <;> cases y v <;> rfl
  have mix : (fun v => a v+b v+c v) = combine false z zero := by
    rw [show (fun v => a v+b v+c v) = _ from combine_mix false true true x zero x y z y,root,cancelX,cancelY]
  apply mix_blocks_fusion (x := a) (y := b) (z := c)
    (combine_board false (cube_board _) (cube_board _))
    (combine_board true (cube_board _) (cube_board _))
    (combine_board true (cube_board _) (cube_board _))
  · change joint _ _ (combine false x zero) = false
    rw [joint,eval_active_move false hc x zero xFalse,eval_inactive_move (by decide : true ≠ false) hd]
    simp [x,hit_word]
  · change joint _ _ (combine true x y) = false
    rw [joint,eval_active_move true hd x y yFalse,eval_inactive_move (by decide : false ≠ true) hc]
    simp [y,hit_word]
  · change joint _ _ (combine true z y) = false
    rw [joint,eval_active_move true hd z y yFalse,eval_inactive_move (by decide : false ≠ true) hc]
    simp [y,hit_word]
  · rw [mix,joint,eval_active_move false hc z zero zFalse,eval_inactive_move (by decide : true ≠ false) hd]
    simp [z,miss_word]

private theorem lane_of_mem {c : Row} (h : c ∈ opposed.2) :
    ∃ r d, d ∈ core false ∧ d.map (move r) = c := by
  rcases List.mem_append.mp h with left | right
  · obtain ⟨d,hd,eq⟩ := List.mem_map.mp left
    exact ⟨false,d,hd,eq⟩
  · obtain ⟨d,hd,eq⟩ := List.mem_map.mp right
    exact ⟨true,d,hd,eq⟩

theorem no_pair_fusion {c d : Row} (hc : c ∈ opposed.2) (hd : d ∈ opposed.2) (ne : c ≠ d)
    (t : Row) : AffineDenialFusion.fuses ((opposed.1,(c,d)),t) = false := by
  obtain ⟨s,cc,seenC,eqC⟩ := lane_of_mem hc
  obtain ⟨r,dd,seenD,eqD⟩ := lane_of_mem hd
  subst c d
  cases s <;> cases r
  · exact same_lane_no_fusion false seenC seenD (fun eq => ne (congrArg (List.map (move false)) eq)) t
  · exact opposed_lane_no_fusion seenC seenD t
  · apply Bool.eq_false_iff.mpr
    intro check
    have spec := (AffineDenialFusion.fuses_exact _ _ _ _).mp check
    have swap := (AffineDenialFusion.fuses_exact opposed.1 (dd.map (move false)) (cc.map (move true)) t).mpr
      (fun a ha => (spec a ha).trans (Bool.and_comm ..))
    rw [opposed_lane_no_fusion seenD seenC t] at swap
    contradiction
  · exact same_lane_no_fusion true seenC seenD (fun eq => ne (congrArg (List.map (move true)) eq)) t

private def laneRead (r : Bool) (v : Nat) : Bool := if r then decide (6 ≤ v) else decide (v < 5)

private theorem lane_counts (ns : Axis) :
    (ns.filter (laneRead false)).length + (ns.filter (laneRead true)).length ≤ ns.length := by
  induction ns with
  | nil => simp
  | cons v tail ih =>
    by_cases left : v < 5
    · have right : ¬ 6 ≤ v := by omega
      simp [laneRead,left,right]
      omega
    · by_cases right : 6 ≤ v <;> simp [laneRead,left,right] <;> omega

private theorem only_head (ns : Axis) (small : ns.length ≤ 1) {v : Nat} (used : v ∈ ns) :
    v = ns.headD 0 := by
  cases ns with
  | nil => simp at used
  | cons n tail =>
    have length : tail.length+1 ≤ 1 := small
    have empty : tail = [] := List.length_eq_zero_iff.mp (by omega)
    subst tail
    simpa using used

private theorem lift_read_agrees (r : Bool) (v : Nat) (a b : Assignment)
    (eq : laneRead r v = true → a (if r then v-6 else v) = b (if r then v-6 else v)) :
    liftLane r a v = liftLane r b v := by
  by_cases marker : v = 5
  · subst v
    cases r <;> rfl
  · by_cases left : v < 5
    · cases r
      · simpa [liftLane,combine,marker,left] using eq (by simp [laneRead,left])
      · simp [liftLane,combine,marker,left]
    · cases r
      · simp [liftLane,combine,marker,left]
      · have right : 6 ≤ v := by omega
        simpa [liftLane,combine,marker,left] using eq (by simp [laneRead,right])

private def witnessAt (n : Nat) : Fin 8 :=
  if n = 1 then 4 else if n = 3 then 6 else 2

private theorem witness_reads (n : Nat) : cubeModel 0 n = cubeModel (witnessAt n) n := by
  by_cases small : n < 5
  · interval_cases n <;> decide +kernel
  · have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    simp [cubeModel,h0,h1,h2,h3,h4]

private theorem witness_different (n : Nat) {c : Row} (hc : c ∈ core false) :
    ¬ (c.eval (cubeModel 0) = false ∧ c.eval (cubeModel (witnessAt n)) = false) := by
  obtain ⟨i,rfl⟩ := find_index hc
  have cases_word : witnessAt n = 2 ∨ witnessAt n = 4 ∨ witnessAt n = 6 := by
    by_cases h1 : n = 1 <;> by_cases h3 : n = 3 <;> simp [witnessAt,h1,h3]
  rcases cases_word with eq | eq | eq <;> rw [eq] <;> fin_cases i <;> decide +kernel

theorem no_small_common_cover {ns : Axis} (small : ns.length ≤ 3) : ¬ Uniform opposed ns := by
  intro cover
  have total := lane_counts ns
  have someLane : ∃ r : Bool, (ns.filter (laneRead r)).length ≤ 1 := by
    by_cases left : (ns.filter (laneRead false)).length ≤ 1
    · exact ⟨false,left⟩
    · exact ⟨true,by omega⟩
  obtain ⟨r,short⟩ := someLane
  let name := (ns.filter (laneRead r)).headD 0
  let localName := if r then name-6 else name
  let x := cubeModel 0
  let y := cubeModel (witnessAt localName)
  have same : ns.map (liftLane r x) = ns.map (liftLane r y) := by
    apply List.map_congr_left
    intro v used
    apply lift_read_agrees r v x y
    intro present
    have eq : v = name := only_head _ short (List.mem_filter.mpr ⟨used,present⟩)
    rw [eq]
    exact witness_reads localName
  obtain ⟨c,hc,one,two⟩ := uniform_common_denial cover
    (lift_board r (cube_board 0)) (lift_board r (cube_board (witnessAt localName))) same
  obtain ⟨s,base,seen,eq⟩ := lane_of_mem hc
  subst c
  by_cases matched : s = r
  · subst s
    exact witness_different localName seen
      ⟨(lift_eval r seen x rfl).symm.trans one,(lift_eval r seen y rfl).symm.trans two⟩
  · have always : Clause.eval (liftLane r x) (base.map (move s)) = true := by
      cases r
      · exact eval_inactive_move matched seen x (cubeModel 0)
      · exact eval_inactive_move matched seen (cubeModel 0) x
    exact Bool.false_ne_true (one.symm.trans always)

attribute [local irreducible] discovers accepts

theorem opposed_old_declines : discovers (opposed,[]) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨ns,_,checked⟩ := (discovers_exact _).mp h
  obtain ⟨width,cover⟩ := coversOn_uniform checked
  exact no_small_common_cover width cover

private theorem contract_certified_empty {q : Query} {k : Nat} (many : 1 < q.2.length)
    (accepted : accepts k (q,[]) = true) : contract k q = [[]] := by
  have empty : kept (q,[]) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc no
    have includes : containsDenial (q.1,(c,[])) = true :=
      (containsDenial_exact _ _ _).mpr (fun _ _ _ => rfl)
    simp [includes] at no
  have short : (replace (q,[])).length < q.2.length := by simpa [replace,empty] using many
  have works : whole k (q,[]) = true :=
    Bool.and_eq_true_iff.mpr ⟨by simp [empty],Bool.and_eq_true_iff.mpr ⟨decide_eq_true short,accepted⟩⟩
  unfold contract pick
  have first : (pool q).find? (fun t => whole k (q,t)) = some [] := by
    change ([] :: (alphabet q).flatMap (fun l => (shorts (alphabet q) 2).map (l :: ·))).find?
      (fun t => whole k (q,t)) = some []
    rw [List.find?_cons,works]
  rw [first]
  simp [replace,empty]

theorem opposed_contracts : contract 4 opposed = [[]] :=
  contract_certified_empty (by decide) opposed_admits

theorem opposed_unsat : ¬ AffineClauseVolume.Satisfiable opposed := by
  rintro ⟨a,ha,model⟩
  exact Bool.false_ne_true (accepts_entails (p := (opposed,[])) opposed_admits ha model)

private theorem empty_clause_decides (F : Equations) :
    AffineClauseVolume.BoundedOverlap.solve (F,[[]]) = some false := by
  have result : ∃ b, AffineClauseVolume.BoundedOverlap.solve (F,[[]]) = some b := by
    unfold AffineClauseVolume.BoundedOverlap.solve
    have fit : AffineClauseVolume.fits (F,[[]]) = true := rfl
    have shallow : AffineClauseVolume.BoundedOverlap.shallow (F,[[]]) = true := by
      apply (AffineClauseVolume.BoundedOverlap.shallow_exact _).mpr
      simp [AffineClauseVolume.BoundedOverlap.AtMostTwo]
    simp only [fit,shallow,Bool.and_true]
    split <;> exact ⟨_,rfl⟩
  obtain ⟨b,hit⟩ := result
  cases b
  · exact hit
  · obtain ⟨a,_,bad⟩ := (AffineClauseVolume.BoundedOverlap.solve_exact hit).mp rfl
    exact (Bool.false_ne_true bad).elim

theorem opposed_refutes : direct 4 opposed = some false := by
  unfold direct
  rw [opposed_contracts]
  exact empty_clause_decides opposed.1

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Opposed

#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Opposed.opposed_admits

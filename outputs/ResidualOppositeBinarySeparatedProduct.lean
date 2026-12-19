import ResidualOppositeBinarySeparatedChart

namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Path)
open RankOneClosure (Local)

set_option maxRecDepth 8500
set_option maxHeartbeats 2400000

def rowsEq (f g : CNF Nat) : Prop := ∀ r : Clause Nat, r ∈ f ↔ r ∈ g

def boardEq (F G : Equations) : Prop := ∀ a : Assignment,F.Holds a ↔ G.Holds a

private theorem path_mono {f g : CNF Nat} (sub : f ⊆ g) {l r : Literal Nat}
    (h : Path f l r) : Path g l r := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨c,used,front,back,width⟩ := edge
    exact ih.tail ⟨c,sub used,front,back,width⟩

private theorem path_product_aux {p : Zone} {f g j : CNF Nat}
    (left : bodyOn p f) (right : bodyOn (other p) g) (same : rowsEq j (f ++ g))
    {l r : Literal Nat} (start : p l.1 = true) (h : Path j l r) :
    p r.1 = true ∧ Path f l r := by
  induction h with
  | refl => exact ⟨start,.refl⟩
  | tail prior edge ih =>
    obtain ⟨c,used,src,dst,width⟩ := edge
    rcases List.mem_append.mp ((same c).mp used) with one | two
    · exact ⟨left c one _ dst,ih.2.tail ⟨c,one,src,dst,width⟩⟩
    · have clash := right c two _ src
      change (!p _ ) = true at clash
      have prev := ih.1
      change p _ = true at prev
      simp [Std.Sat.Literal.negate,prev] at clash

theorem path_product_left {p : Zone} {f g j : CNF Nat} (left : bodyOn p f)
    (right : bodyOn (other p) g) (same : rowsEq j (f ++ g))
    {l r : Literal Nat} (start : p l.1 = true) : Path j l r ↔ Path f l r :=
  ⟨fun run => (path_product_aux left right same start run).2,
    path_mono (fun c h => (same c).mpr (List.mem_append_left _ h))⟩

private theorem var_product {f g j : CNF Nat} (same : rowsEq j (f ++ g)) (v : Nat) :
    v ∈ j.distinctVars ↔ v ∈ f.distinctVars ∨ v ∈ g.distinctVars := by
  simp only [CNF.mem_distinctVars,CNF.mem_vars]
  constructor
  · rintro ⟨c,src,b,haveLit⟩
    exact (List.mem_append.mp ((same c).mp src)).imp (fun h => ⟨c,h,b,haveLit⟩) (fun h => ⟨c,h,b,haveLit⟩)
  · rintro (⟨c,h,b,haveLit⟩ | ⟨c,h,b,haveLit⟩)
    · exact ⟨c,(same c).mpr (List.mem_append_left _ h),b,haveLit⟩
    · exact ⟨c,(same c).mpr (List.mem_append_right _ h),b,haveLit⟩

private theorem var_on {p : Zone} {f : CNF Nat} (body : bodyOn p f) {v : Nat}
    (used : v ∈ f.distinctVars) : p v = true := by
  obtain ⟨r,inBody,b,l⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  exact body r inBody (v,b) l

private theorem sat_product {p : Zone} {f g j : CNF Nat} (left : bodyOn p f)
    (right : bodyOn (other p) g) (same : rowsEq j (f ++ g)) :
    j.Satisfiable ↔ f.Satisfiable ∧ g.Satisfiable := by
  constructor
  · rintro ⟨a,live⟩
    have so := (CNF.eval_eq_true_iff ..).mp live
    exact ⟨⟨a,(CNF.eval_eq_true_iff ..).mpr fun c h => so c ((same c).mpr (List.mem_append_left _ h))⟩,
      ⟨a,(CNF.eval_eq_true_iff ..).mpr fun c h => so c ((same c).mpr (List.mem_append_right _ h))⟩⟩
  · rintro ⟨⟨a,onL⟩,⟨b,onR⟩⟩
    refine ⟨glue p a b,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c seen
    rcases List.mem_append.mp ((same c).mp seen) with u | v
    · exact (glue_row_left (left c u) a b).trans ((CNF.eval_eq_true_iff ..).mp onL c u)
    · exact (glue_row_right (right c v) a b).trans ((CNF.eval_eq_true_iff ..).mp onR c v)

private theorem meet_product_aux {p : Zone} {f g j : CNF Nat} (left : bodyOn p f)
    (right : bodyOn (other p) g) (same : rowsEq j (f ++ g)) {x y : Nat} {b : Bool}
    (start : p x = true) : meet j x y b ↔ meet f x y b := by
  constructor
  · intro both
    have front := path_product_aux left right same (l := (x,true)) start both.1
    exact ⟨front.2,(path_product_left left right same (l := (y,b)) front.1).mp both.2⟩
  · intro both
    have incl : f ⊆ j := fun c used => (same c).mpr (List.mem_append_left _ used)
    exact ⟨path_mono incl both.1,path_mono incl both.2⟩

private theorem follows_product {p : Zone} {f g j : CNF Nat} (left : bodyOn p f)
    (right : bodyOn (other p) g) (same : rowsEq j (f ++ g)) (a : Assignment) :
    follows j a ↔ follows f a ∧ follows g a := by
  have swap : rowsEq j (g ++ f) := fun r =>
    (same r).trans (by simp only [List.mem_append,or_comm])
  have left2 : bodyOn (other (other p)) f := by simpa only [other_other] using left
  have l (x : Nat) (used : x ∈ f.distinctVars) (y : Nat) (b : Bool) : meet j x y b ↔ meet f x y b :=
    meet_product_aux left right same (var_on left used)
  have r (x : Nat) (used : x ∈ g.distinctVars) (y : Nat) (b : Bool) : meet j x y b ↔ meet g x y b :=
    meet_product_aux right left2 swap (var_on right used)
  constructor
  · intro all
    exact ⟨fun x hx y b seen => all x ((var_product same x).mpr (.inl hx)) y b ((l x hx y b).mpr seen),
      fun x hx y b seen => all x ((var_product same x).mpr (.inr hx)) y b ((r x hx y b).mpr seen)⟩
  · rintro ⟨allL,allR⟩ x hx y b seen
    rcases (var_product same x).mp hx with fromL | fromR
    · exact allL x fromL y b ((l x fromL y b).mp seen)
    · exact allR x fromR y b ((r x fromR y b).mp seen)

theorem learn_product {p : Zone} {f g j : CNF Nat} (left : bodyOn p f)
    (right : bodyOn (other p) g) (same : rowsEq j (f ++ g)) (a : Assignment) :
    (Implication.learn j).Holds a ↔ (Implication.learn f).Holds a ∧ (Implication.learn g).Holds a := by
  have pL : bodyOn p (Implication.binary f) := fun c h => left c (List.mem_filter.mp h).1
  have pR : bodyOn (other p) (Implication.binary g) := fun c h => right c (List.mem_filter.mp h).1
  have names : rowsEq (Implication.binary j) (Implication.binary f ++ Implication.binary g) := by
    intro c
    simp only [Implication.binary,List.mem_append,List.mem_filter]
    rw [same c,List.mem_append]
    tauto
  rw [learn_exact,learn_exact,learn_exact,sat_product pL pR names,follows_product pL pR names]
  tauto

private theorem close_located {p : Zone} {q : Query} (atSide : located p q) :
    located p (RankOneClosure.close q) :=
  ⟨close_board_on atSide,
    fun r here => atSide.2 r ((RankOneClosure.iterate_scope q q.2.length).2.1.subset here)⟩

private theorem learn_located {p : Zone} {q : Query} (atSide : located p q) :
    located p (Implication.strengthen q) := by
  refine ⟨?_,atSide.2⟩
  intro e used
  rcases List.mem_append.mp used with fresh | prior
  · exact learn_board_on atSide.2 e fresh
  · exact atSide.1 e prior

private theorem close_residual_congr {q t : Query}
    (sameBoard : boardEq q.1 t.1) (sameRows : rowsEq q.2 t.2) :
    rowsEq (RankOneClosure.close q).2 (RankOneClosure.close t).2 := by
  have eqCore := RankOneClosure.close_core_iff sameBoard sameRows
  intro r
  have same : Local (RankOneClosure.close q).1 r ↔ Local (RankOneClosure.close t).1 r := by
    constructor <;> rintro ⟨e,law⟩
    · exact ⟨e,fun a on => law a ((eqCore a).mpr on)⟩
    · exact ⟨e,fun a on => law a ((eqCore a).mp on)⟩
  rw [residual_row_iff,residual_row_iff,same,sameRows r]

private theorem settle_entails_first (q : Query) : RankOneClosure.Entails (settle q).1 (RankOneClosure.close q).1 :=
  fun a good => ((holds_append ..).mp (RankOneClosure.iterate_board
    (Implication.strengthen (MinimumClause.normalize (RankOneClosure.close q))) _ a good)).2

theorem settle_product {p : Zone} {q t j : Query} (left : located p q)
    (right : located (other p) t) (sameB : boardEq j.1 (joined q t).1)
    (sameR : rowsEq j.2 (joined q t).2) (a : Assignment) :
    (settle j).1.Holds a ↔ (settle q).1.Holds a ∧ (settle t).1.Holds a := by
  have first (a : Assignment) : (RankOneClosure.close j).1.Holds a ↔
      (RankOneClosure.close q).1.Holds a ∧ (RankOneClosure.close t).1.Holds a :=
    (RankOneClosure.close_core_iff sameB sameR a).trans (closes_board_product left right a)
  by_cases qLive : XORSAT.Satisfiable (RankOneClosure.close q).1
  · by_cases tLive : XORSAT.Satisfiable (RankOneClosure.close t).1
    · let n (q : Query) := MinimumClause.normalize (RankOneClosure.close q)
      let k (q : Query) := Implication.strengthen (n q)
      have atLeft := normalized_located (close_located left)
      have atRight := normalized_located (close_located right)
      have body : rowsEq (n j).2 ((n q).2 ++ (n t).2) :=
        normalized_rows_product (close_located left) (close_located right) qLive tLive first
          (fun r => (close_residual_congr sameB sameR r).trans (closes_rows_product left right qLive tLive r))
      have board (a : Assignment) : (k j).1.Holds a ↔ (joined (k q) (k t)).1.Holds a := by
        change (Implication.learn (n j).2 ++ (n j).1).Holds a ↔
          ((Implication.learn (n q).2 ++ (n q).1) ++ (Implication.learn (n t).2 ++ (n t).1)).Holds a
        simp only [holds_append,learn_product atLeft.2 atRight.2 body a]
        have eq : (n j).1.Holds a ↔ (n q).1.Holds a ∧ (n t).1.Holds a := first a
        rw [eq]
        tauto
      have product := closes_board_product (learn_located atLeft) (learn_located atRight) a
      exact (RankOneClosure.close_core_iff board body a).trans product
    · exact iff_of_false
        (fun h => tLive ⟨a,((first a).mp (settle_entails_first j a h)).2⟩)
        (fun h => tLive ⟨a,settle_entails_first t a h.2⟩)
  · exact iff_of_false
      (fun h => qLive ⟨a,((first a).mp (settle_entails_first j a h)).1⟩)
      (fun h => qLive ⟨a,settle_entails_first q a h.1⟩)

theorem settle_located_board {p : Zone} {q : Query} (loc : located p q) :
    boardOn p (settle q).1 :=
  close_board_on (learn_located (normalized_located (close_located loc)))

theorem settle_solve_product {p : Zone} {q t j : Query} (left : located p q)
    (right : located (other p) t) (sameB : boardEq j.1 (joined q t).1)
    (sameR : rowsEq j.2 (joined q t).2) :
    XORSAT.solve (settle j).1 = (XORSAT.solve (settle q).1 && XORSAT.solve (settle t).1) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,XORSAT.solve_eq_true_iff,XORSAT.solve_eq_true_iff,XORSAT.solve_eq_true_iff]
  constructor
  · rintro ⟨a,model⟩
    exact ⟨⟨a,(settle_product left right sameB sameR a |>.mp model).1⟩,
      ⟨a,(settle_product left right sameB sameR a |>.mp model).2⟩⟩
  · rintro ⟨⟨a,onL⟩,⟨b,onR⟩⟩
    exact ⟨glue p a b,(settle_product left right sameB sameR _).mpr
      ⟨glue_board_left (settle_located_board left) onL,glue_board_right (settle_located_board right) onR⟩⟩

end CanonicalResidual.OppositeBinaryBalance.Separated

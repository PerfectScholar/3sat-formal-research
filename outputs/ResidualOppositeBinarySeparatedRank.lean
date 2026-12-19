import ResidualOppositeBinarySettleBasisNative

/-! Independent name sets commute with rank-one closure. The proof tracks
both the affine models and which rows survive, before any binary search. -/
namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineRows (Eqn Equations)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open RankOneClosure (Local Stable Entails)

set_option maxRecDepth 8500
set_option maxHeartbeats 2400000

abbrev Zone := Nat → Bool

def other (p : Zone) : Zone := fun v => !p v

def boardOn (p : Zone) (F : Equations) : Prop :=
  ∀ e ∈ F, ∀ v ∈ e.vars, p v = true

def rowOn (p : Zone) (r : Clause Nat) : Prop := ∀ l ∈ r,p l.1 = true

def bodyOn (p : Zone) (f : CNF Nat) : Prop := ∀ r ∈ f,rowOn p r

def located (p : Zone) (q : Query) : Prop := boardOn p q.1 ∧ bodyOn p q.2

def joined (q t : Query) : Query := (q.1 ++ t.1,q.2 ++ t.2)

def glue (p : Zone) (a b : Assignment) : Assignment := fun v => if p v then a v else b v

theorem glue_other (p : Zone) (a b : Assignment) : glue (other p) b a = glue p a b := by
  funext v
  cases h : p v <;> simp [glue,other,h]

theorem other_other (p : Zone) : other (other p) = p := by
  funext v
  simp [other]

theorem equation_agrees {p : Zone} {e : Eqn} {a b : Assignment}
    (scope : ∀ v ∈ e.vars, p v = true) (same : ∀ v,p v = true → a v = b v) :
    e.Holds a ↔ e.Holds b := by
  have points := List.map_congr_left (l := e.vars) (fun v h => same v (scope v h))
  simp only [AffineEquation.Holds,points]

theorem glue_board_left {p : Zone} {F : Equations} (scope : boardOn p F) {a b : Assignment}
    (on : F.Holds a) : F.Holds (glue p a b) := by
  intro e used
  have eq : e.vars.map (glue p a b) = e.vars.map a := by
    apply List.map_congr_left
    intro v present
    simp [glue,scope e used v present]
  simpa only [AffineEquation.Holds,eq] using on e used

theorem glue_board_right {p : Zone} {F : Equations} (scope : boardOn (other p) F)
    {a b : Assignment} (on : F.Holds b) : F.Holds (glue p a b) := by
  rw [← glue_other]
  exact glue_board_left scope on

theorem glue_row_left {p : Zone} {r : Clause Nat} (scope : rowOn p r) (a b : Assignment) :
    r.eval (glue p a b) = r.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff]
  constructor <;> rintro ⟨l,used,h⟩ <;> exact ⟨l,used,by simpa only [glue,scope l used,ite_true] using h⟩

theorem glue_row_right {p : Zone} {r : Clause Nat} (scope : rowOn (other p) r) (a b : Assignment) :
    r.eval (glue p a b) = r.eval b := by
  rw [← glue_other]
  exact glue_row_left scope b a

private theorem sum_glue (p : Zone) (a b : Assignment) (vs : List Nat) :
    (vs.map (glue p a b)).sum =
      (((vs.filter p).map a).sum + ((vs.filter (other p)).map b).sum) := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    cases h : p v <;> simp [glue,other,h,ih,add_left_comm,add_assoc]

def cutEquation (p : Zone) (b : Assignment) (e : Eqn) : Eqn :=
  ⟨e.vars.filter p,e.rhs + ((e.vars.filter (other p)).map b).sum⟩

theorem cutEquation_exact (p : Zone) (a b : Assignment) (e : Eqn) :
    (cutEquation p b e).Holds a ↔ e.Holds (glue p a b) := by
  unfold cutEquation AffineEquation.Holds
  rw [sum_glue]
  change ((e.vars.filter p).map a).sum = e.rhs + ((e.vars.filter (other p)).map b).sum ↔
    ((e.vars.filter p).map a).sum + ((e.vars.filter (other p)).map b).sum = e.rhs
  generalize ((List.filter p e.vars).map a).sum = x
  generalize ((List.filter (other p) e.vars).map b).sum = y
  generalize e.rhs = z
  cases x <;> cases y <;> cases z <;> decide

theorem local_product_left {p : Zone} {F H : Equations} {r : Clause Nat}
    (left : boardOn p F) (right : boardOn (other p) H) (onLeft : rowOn p r) (live : XORSAT.Satisfiable H) :
    Local (F ++ H) r ↔ Local F r := by
  constructor
  · rintro ⟨e,eq⟩
    obtain ⟨b,hb⟩ := live
    refine ⟨cutEquation p b e,fun a ha => ?_⟩
    have keep : (F ++ H).Holds (glue p a b) :=
      (holds_append ..).mpr ⟨glue_board_left left ha,glue_board_right right hb⟩
    rw [cutEquation_exact,eq _ keep,glue_row_left onLeft]
  · rintro ⟨e,eq⟩
    exact ⟨e,fun a ha => eq a ((holds_append ..).mp ha).1⟩

private theorem pool_on {p : Zone} {f : CNF Nat} (scope : bodyOn p f) :
    boardOn p (RankOneClosure.pool f) := by
  intro e used v named
  change e ∈ (⟨[],false⟩ : Eqn) :: (⟨[],true⟩ : Eqn) ::
    (f.flatMap id).map AffineClauseLearning.pin at used
  rcases List.mem_cons.mp used with rfl | rest
  · simp at named
  rcases List.mem_cons.mp rest with rfl | source
  · simp at named
  obtain ⟨l,hLiteral,rfl⟩ := List.mem_map.mp source
  obtain ⟨r,hr,hl⟩ := List.mem_flatMap.mp hLiteral
  have eq : v = l.1 := List.mem_singleton.mp named
  simpa only [eq] using scope r hr l hl

theorem close_board_on {p : Zone} {q : Query} (scope : located p q) :
    boardOn p (RankOneClosure.close q).1 := by
  intro e used v hv
  have origin := (RankOneClosure.iterate_scope q q.2.length).1 used
  rcases List.mem_append.mp origin with start | grown
  · exact scope.1 e start v hv
  · exact pool_on scope.2 e grown v hv

theorem closes_board_product {p : Zone} {q t : Query} (left : located p q) (right : located (other p) t)
    (a : Assignment) :
    (RankOneClosure.close (joined q t)).1.Holds a ↔
      (RankOneClosure.close q).1.Holds a ∧ (RankOneClosure.close t).1.Holds a := by
  let F := (RankOneClosure.close q).1
  let H := (RankOneClosure.close t).1
  let J := (RankOneClosure.close (joined q t)).1
  have qStable := RankOneClosure.close_stable q
  have tStable := RankOneClosure.close_stable t
  have jStable := RankOneClosure.close_stable (joined q t)
  constructor
  · intro on
    have qPart : Stable q J :=
      ⟨fun x hx => ((holds_append ..).mp (jStable.1 x hx)).1,
        fun r used => jStable.2 r (List.mem_append_left _ used)⟩
    have tPart : Stable t J :=
      ⟨fun x hx => ((holds_append ..).mp (jStable.1 x hx)).2,
        fun r used => jStable.2 r (List.mem_append_right _ used)⟩
    exact ⟨RankOneClosure.stable_entails_close qPart a on,RankOneClosure.stable_entails_close tPart a on⟩
  · intro on
    have leftF := close_board_on left
    have rightH := close_board_on right
    have shared : Stable (joined q t) (F ++ H) := by
      refine ⟨fun x hx => ?_,?_⟩
      · obtain ⟨u,v⟩ := (holds_append ..).mp hx
        exact (holds_append ..).mpr ⟨qStable.1 x u,tStable.1 x v⟩
      · intro r used isolated x hx
        obtain ⟨baseL,baseR⟩ := (holds_append ..).mp hx
        rcases List.mem_append.mp used with source | far
        · have qLocal := (local_product_left leftF rightH (left.2 r source) ⟨x,baseR⟩).mp isolated
          exact qStable.2 r source qLocal x baseL
        · have both : Local (H ++ F) r := by
            obtain ⟨eq,model⟩ := isolated
            exact ⟨eq,fun a h => model a ((holds_append ..).mpr ((holds_append ..).mp h).symm)⟩
          have again : boardOn (other (other p)) F := by simpa only [other_other] using leftF
          have tLocal := (local_product_left rightH again (right.2 r far) ⟨x,baseL⟩).mp both
          exact tStable.2 r far tLocal x baseR
    exact RankOneClosure.stable_entails_close shared a ((holds_append ..).mpr on)

theorem residual_row_iff (q : Query) (r : Clause Nat) :
    r ∈ (RankOneClosure.close q).2 ↔ r ∈ q.2 ∧ ¬ Local (RankOneClosure.close q).1 r := by
  constructor
  · intro used
    refine ⟨(RankOneClosure.iterate_scope q q.2.length).2.1.subset used,?_⟩
    intro short
    have none := (RankOneClosure.no_change_iff _).mp (RankOneClosure.close_fixed q) r used
    have yes := RankOneClosure.inspect_complete short
    rw [none] at yes
    contradiction
  · rintro ⟨src,notLocal⟩
    by_contra missing
    apply notLocal
    refine ⟨⟨[],false⟩,fun a on => ?_⟩
    have yes := RankOneClosure.iterate_removed q q.2.length src missing on
    simp [AffineEquation.Holds,yes,Bool.zero_eq_false]

theorem closes_rows_product {p : Zone} {q t : Query} (left : located p q) (right : located (other p) t)
    (liveL : XORSAT.Satisfiable (RankOneClosure.close q).1)
    (liveR : XORSAT.Satisfiable (RankOneClosure.close t).1) (r : Clause Nat) :
    r ∈ (RankOneClosure.close (joined q t)).2 ↔
      r ∈ (RankOneClosure.close q).2 ++ (RankOneClosure.close t).2 := by
  let F := (RankOneClosure.close q).1
  let H := (RankOneClosure.close t).1
  let J := (RankOneClosure.close (joined q t)).1
  have same (a : Assignment) : J.Holds a ↔ (F ++ H).Holds a :=
    (closes_board_product left right a).trans (holds_append ..).symm
  have localBoth : Local J r ↔ Local (F ++ H) r := by
    constructor <;> rintro ⟨e,eq⟩
    · exact ⟨e,fun a h => eq a ((same a).mpr h)⟩
    · exact ⟨e,fun a h => eq a ((same a).mp h)⟩
  have localLeft (used : r ∈ q.2) : Local J r ↔ Local F r :=
    localBoth.trans (local_product_left (close_board_on left) (close_board_on right) (left.2 r used) liveR)
  have localRight (used : r ∈ t.2) : Local J r ↔ Local H r := by
    have comm : Local (F ++ H) r ↔ Local (H ++ F) r := by
      constructor <;> rintro ⟨e,eq⟩ <;>
        exact ⟨e,fun a h => eq a ((holds_append ..).mpr ((holds_append ..).mp h).symm)⟩
    have again : boardOn (other (other p)) F := by simpa only [other_other] using close_board_on left
    exact localBoth.trans (comm.trans
      (local_product_left (close_board_on right) again (right.2 r used) liveL))
  rw [residual_row_iff,List.mem_append,residual_row_iff,residual_row_iff]
  constructor
  · rintro ⟨used,no⟩
    rcases List.mem_append.mp used with qUsed | tUsed
    · exact .inl ⟨qUsed,fun la => no ((localLeft qUsed).mpr la)⟩
    · exact .inr ⟨tUsed,fun la => no ((localRight tUsed).mpr la)⟩
  · rintro (⟨qUsed,no⟩ | ⟨tUsed,no⟩)
    · exact ⟨List.mem_append_left _ qUsed,fun la => no ((localLeft qUsed).mp la)⟩
    · exact ⟨List.mem_append_right _ tUsed,fun la => no ((localRight tUsed).mp la)⟩

end CanonicalResidual.OppositeBinaryBalance.Separated

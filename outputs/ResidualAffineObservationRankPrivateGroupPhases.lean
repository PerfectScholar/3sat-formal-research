import ResidualAffineObservationRankPrivateGroupTightClosure
import ResidualAffineObservationConditionedNative

/-! Repairability through a clause group is determined by the projected
affine phases on its observation basis. Overlapping phases have equal exterior images. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Phases

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query Satisfiable)
open AffineClauseLearning (pin)
open AffineRelativeBasis (holds_append)
open PrivateGroupMass (locked locked_exact remainder mem_remainder dropGroup)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open ClosedComponentSqueeze (assignments_of_fits assignments_count)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (bitWords mem_bitWords)

set_option maxHeartbeats 3300000
set_option maxRecDepth 19500

abbrev Input := (Equations × List Nat) × CNF Nat
abbrev Tag := Equations × Bool

def basis (p : Input) : List Nat := cutBasis p.1.1 p.2.distinctVars

def phase (p : Input) (w : List Bool) : Equations :=
  phaseBoard (p.1.1,p.2) (basis p) w

private theorem phase_base {p : Input} {w : List Bool} {a : Assignment} (h : (phase p w).Holds a) :
    p.1.1.Holds a := ((holds_append ..).mp h).2

private theorem phase_scope {p : Input} {w : List Bool} (fit : w.length = (basis p).length)
    {a : Assignment} (h : (phase p w).Holds a) (b : Assignment) :
    (phase p w).Holds b ↔ p.1.1.Holds b ∧ ∀ v ∈ p.2.distinctVars, b v = a v :=
  phase_scope_exact (q := (p.1.1,p.2)) (cut := p.2.distinctVars) fit h b

private theorem phase_of_model {p : Input} {a : Assignment} (base : p.1.1.Holds a) :
    (phase p ((basis p).map a)).Holds a :=
  (holds_append ..).mpr ⟨(phasePins_exact (List.length_map _) a).mpr rfl,base⟩

private theorem same_clause_values {p : Input} {a b : Assignment}
    (agree : ∀ v ∈ p.2.distinctVars, b v = a v) {c : Clause Nat} (used : c ∈ p.2) {l : Literal Nat} (hl : l ∈ c) :
    b l.1 = a l.1 :=
  agree l.1 (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,used,l.2,hl⟩))

def phaseAccept (F : Equations) (g : CNF Nat) : Bool :=
  g.all fun c => c.any fun l => XORSAT.solve (pin l :: F)

theorem phase_accept_exact {p : Input} {w : List Bool} (fit : w.length = (basis p).length)
    {a : Assignment} (ha : (phase p w).Holds a) :
    phaseAccept (phase p w) p.2 = true ↔ p.2.eval a = true := by
  rw [CNF.eval_eq_true_iff,phaseAccept,List.all_eq_true]
  apply forall₂_congr
  intro c used
  rw [List.any_eq_true,Clause.eval_eq_true_iff]
  apply exists_congr
  intro l
  refine and_congr_right fun hl => ?_
  constructor
  · intro truePin
    obtain ⟨b,hb⟩ := (XORSAT.solve_eq_true_iff _).mp truePin
    obtain ⟨pinB,baseB⟩ := (PairHalf.holds_cons ..).mp hb
    have equal := same_clause_values ((phase_scope fit ha b).mp baseB).2 used hl
    exact equal.symm.trans ((AffineClauseVolume.pin_holds ..).mp pinB)
  · intro yes
    exact (XORSAT.solve_eq_true_iff _).mpr
      ⟨a,(PairHalf.holds_cons ..).mpr ⟨(AffineClauseVolume.pin_holds ..).mpr yes,ha⟩⟩

def projected (p : Input) (w : List Bool) : Equations := image (phase p w) p.1.2

private theorem cancel_front (x y : Bool) : x + x + y = y := by cases x <;> cases y <;> rfl

private theorem cancel_back (x y : Bool) : x + y + y = x := by cases x <;> cases y <;> rfl

private theorem transport {p : Input} {u v : List Bool} (fitU : u.length = (basis p).length)
    (fitV : v.length = (basis p).length) {a : Assignment} (hU : (projected p u).Holds a)
    (hV : (projected p v).Holds a) {b : Assignment} (target : (projected p u).Holds b) :
    (projected p v).Holds b := by
  obtain ⟨x,hx,rx⟩ := (image_exact ..).mp hU
  obtain ⟨y,hy,ry⟩ := (image_exact ..).mp hV
  obtain ⟨z,hz,rz⟩ := (image_exact ..).mp target
  let switched : Assignment := fun i => z i + x i + y i
  have on : p.1.1.Holds switched := AffineWidthTwo.mix3 (phase_base hz) (phase_base hx) (phase_base hy)
  apply (image_exact ..).mpr
  refine ⟨switched,(phase_scope fitV hy switched).mpr ⟨on,?_⟩,?_⟩
  · intro i hi
    have same := ((phase_scope fitU hx z).mp hz).2 i hi
    simp only [switched,same,cancel_front]
  · intro i hi
    have same := (rx i hi).trans (ry i hi).symm
    simpa only [switched,same,cancel_back] using rz i hi

/-- The projected phases are either disjoint or equal, even though elimination
may have produced different lists of equations for the same exterior region. -/
theorem intersecting_projected_phases_equal {p : Input} {u v : List Bool}
    (fitU : u.length = (basis p).length) (fitV : v.length = (basis p).length)
    (overlap : XORSAT.Satisfiable (projected p u ++ projected p v)) :
    ∀ b : Assignment, (projected p u).Holds b ↔ (projected p v).Holds b := by
  obtain ⟨a,ha⟩ := overlap
  obtain ⟨hu,hv⟩ := (holds_append ..).mp ha
  exact fun _ => ⟨transport fitU fitV hu hv,transport fitV fitU hv hu⟩

def tag (p : Input) (w : List Bool) : Tag :=
  let board := phase p w
  (image board p.1.2,phaseAccept board p.2)

def words (cap : Nat) (ns : List Nat) : List (List Bool) :=
  if ns.length ≤ cap then bitWords ns.length else []

theorem words_of_fits {cap : Nat} {ns : List Nat} (fits : ns.length ≤ cap) :
    words cap ns = bitWords ns.length := by simp [words,fits]

def tags (cap : Nat) (p : Input) : List Tag := (words cap (basis p)).map (tag p)

def overlaps (r s : Tag) : Bool := XORSAT.solve (r.1 ++ s.1)

theorem tag_overlap_exact {p : Input} {cap : Nat} (fits : (basis p).length ≤ cap)
    {r s : Tag} (hr : r ∈ tags cap p) (hs : s ∈ tags cap p) (meet : overlaps r s = true) :
    ∀ b : Assignment, r.1.Holds b ↔ s.1.Holds b := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
  rw [words_of_fits fits] at hu hv
  exact intersecting_projected_phases_equal ((mem_bitWords ..).mp hu) ((mem_bitWords ..).mp hv)
    ((XORSAT.solve_eq_true_iff _).mp meet)

theorem tags_count {p : Input} {cap : Nat} (fits : (basis p).length ≤ cap) :
    (tags cap p).length = 2^(basis p).length := by
  simpa only [tags,List.length_map,words_of_fits fits,assignments_of_fits fits] using assignments_count fits

theorem tag_cover {p : Input} {cap : Nat} (fits : (basis p).length ≤ cap) (a : Assignment) :
    (∃ r ∈ tags cap p, r.1.Holds a) ↔ (image p.1.1 p.1.2).Holds a := by
  constructor
  · rintro ⟨r,hr,yes⟩
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨b,hb,same⟩ := (image_exact ..).mp yes
    exact (image_exact ..).mpr ⟨b,phase_base hb,same⟩
  · intro visible
    obtain ⟨b,hb,same⟩ := (image_exact ..).mp visible
    let w := (basis p).map b
    have word : w ∈ words cap (basis p) := by
      rw [words_of_fits fits]
      exact (mem_bitWords ..).mpr (List.length_map _)
    exact ⟨tag p w,List.mem_map_of_mem word,(image_exact ..).mpr ⟨b,phase_of_model hb,same⟩⟩

theorem repair_cover {p : Input} {cap : Nat} (fits : (basis p).length ≤ cap) (a : Assignment) :
    (∃ r ∈ tags cap p, r.2 = true ∧ r.1.Holds a) ↔ Satisfiable (locked p.1.1 p.1.2 a,p.2) := by
  constructor
  · rintro ⟨r,hr,yes,holds⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    rw [words_of_fits fits] at hw
    obtain ⟨b,hb,same⟩ := (image_exact ..).mp holds
    exact ⟨b,(locked_exact ..).mpr ⟨phase_base hb,same⟩,(phase_accept_exact ((mem_bitWords ..).mp hw) hb).mp yes⟩
  · rintro ⟨b,h,solved⟩
    obtain ⟨hb,same⟩ := (locked_exact ..).mp h
    let w := (basis p).map b
    have width : w.length = (basis p).length := List.length_map _
    have word : w ∈ words cap (basis p) := by
      rw [words_of_fits fits]
      exact (mem_bitWords ..).mpr width
    have phaseHolds : (phase p w).Holds b := phase_of_model hb
    exact ⟨tag p w,List.mem_map_of_mem word,(phase_accept_exact width phaseHolds).mpr solved,
      (image_exact ..).mpr ⟨b,phaseHolds,same⟩⟩

def hasRepair (good : List Tag) (r : Tag) : Bool := good.any (overlaps r)

def blockerIn (table : List Tag) : Bool :=
  let good := table.filter Prod.snd
  table.any fun r => (!r.2 && XORSAT.solve r.1) && !hasRepair good r

def decideBlock (cap : Nat) (p : Input) : Option Bool :=
  if (basis p).length ≤ cap then some (blockerIn (tags cap p)) else none

theorem blocker_exact {p : Input} {cap : Nat} (fits : (basis p).length ≤ cap) :
    blockerIn (tags cap p) = true ↔ ∃ a : Assignment, p.1.1.Holds a ∧
      ¬ Satisfiable (locked p.1.1 p.1.2 a,p.2) := by
  simp only [blockerIn,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨r,hr,⟨_,live⟩,no⟩
    obtain ⟨x,hx⟩ := (XORSAT.solve_eq_true_iff _).mp live
    let vis := (tag_cover fits x).mp ⟨r,hr,hx⟩
    obtain ⟨a,ha,same⟩ := (image_exact ..).mp vis
    refine ⟨a,ha,fun existsRepair => ?_⟩
    obtain ⟨s,hs,good,ys⟩ := (repair_cover fits a).mpr existsRepair
    have sx : s.1.Holds x := by
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hs
      obtain ⟨y,hy,views⟩ := (image_exact ..).mp ys
      exact (image_exact ..).mpr ⟨y,hy,fun i hi => (views i hi).trans (same i hi)⟩
    have overlapsGood : hasRepair ((tags cap p).filter Prod.snd) r = true :=
      List.any_eq_true.mpr ⟨s,List.mem_filter.mpr ⟨hs,good⟩,
        (XORSAT.solve_eq_true_iff _).mpr ⟨x,(holds_append ..).mpr ⟨hx,sx⟩⟩⟩
    simp [overlapsGood] at no
  · rintro ⟨a,ha,blocked⟩
    obtain ⟨r,hr,holds⟩ := (tag_cover fits a).mpr ((image_exact ..).mpr ⟨a,ha,fun _ _ => rfl⟩)
    have bad : r.2 = false := Bool.eq_false_iff.mpr fun yes =>
      blocked ((repair_cover fits a).mp ⟨r,hr,yes,holds⟩)
    refine ⟨r,hr,⟨bad,(XORSAT.solve_eq_true_iff _).mpr ⟨a,holds⟩⟩,?_⟩
    apply Bool.eq_false_iff.mpr
    intro matched
    obtain ⟨s,filtered,meet⟩ := List.any_eq_true.mp matched
    obtain ⟨hs,good⟩ := List.mem_filter.mp filtered
    exact blocked ((repair_cover fits a).mp ⟨s,hs,good,(tag_overlap_exact fits hr hs meet a).mp holds⟩)

theorem decideBlock_exact {cap : Nat} {p : Input} {b : Bool} (hit : decideBlock cap p = some b) :
    b = true ↔ ∃ a : Assignment, p.1.1.Holds a ∧ ¬ Satisfiable (locked p.1.1 p.1.2 a,p.2) := by
  by_cases fits : (basis p).length ≤ cap
  · have same : blockerIn (tags cap p) = b := by simpa [decideBlock,fits] using hit
    exact same ▸ blocker_exact fits
  · simp [decideBlock,fits] at hit

theorem decideBlock_total (cap : Nat) (p : Input) :
    (decideBlock cap p).isSome = true ↔ (basis p).length ≤ cap := by
  by_cases h : (basis p).length ≤ cap <;> simp [decideBlock,h]

theorem fits_bounded_width {p : Input} {width : Nat} (small : ∀ c ∈ p.2, c.length ≤ width) :
    (basis p).length ≤ width*p.2.length := by
  have each (l : CNF Nat) (fit : ∀ c ∈ l, c.length ≤ width) :
      (l.map List.length).sum ≤ width*l.length := by
    induction l with
    | nil => simp
    | cons c cs ih =>
      have head := fit c List.mem_cons_self
      have tail := ih (fun d hd => fit d (List.mem_cons_of_mem _ hd))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  apply (cutBasis_bound p.1.1 p.2.distinctVars).trans
  have listBound : p.2.distinctVars.length ≤ p.2.vars.length :=
    (CNF.nodup_distinctVars p.2).length_le_of_subset (fun _ h => CNF.mem_distinctVars.mp h)
  exact listBound.trans (by simpa [CNF.vars,List.length_flatMap,Function.comp_def] using each p.2 small)

def eligible (cap : Nat) (q : Query) (g : CNF Nat) : Bool :=
  decideBlock cap ((q.1,(remainder q.2 g).distinctVars),g) == some false

theorem eligible_exact {cap : Nat} {q : Query} {g : CNF Nat} :
    eligible cap q g = true ↔ (cutBasis q.1 g.distinctVars).length ≤ cap ∧
      ∀ a : Assignment, q.1.Holds a → Satisfiable (locked q.1 (remainder q.2 g).distinctVars a,g) := by
  unfold eligible decideBlock
  split
  · rename_i h
    have law := blocker_exact h
    simp only [basis] at h
    simp only [h,true_and,beq_iff_eq,Option.some.injEq]
    rw [← Bool.not_eq_true,law]
    push Not
    rfl
  · rename_i h
    simp [basis] at h
    simp [h]

theorem drop_exact {cap : Nat} {q : Query} {g : CNF Nat} (hit : eligible cap q g = true) :
    Satisfiable (dropGroup q g) ↔ Satisfiable q := by
  constructor
  · rintro ⟨a,ha,old⟩
    obtain ⟨b,hb,group⟩ := eligible_exact.mp hit |>.2 a ha
    obtain ⟨base,same⟩ := (locked_exact ..).mp hb
    refine ⟨b,base,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    by_cases belongs : c ∈ g
    · exact (CNF.eval_eq_true_iff ..).mp group c belongs
    · have inside := mem_remainder.mpr ⟨hc,belongs⟩
      have sameClause : c.eval b = c.eval a := Clause.eval_congr fun l hl =>
        same l.1 (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,inside,l.2,hl⟩))
      exact sameClause.trans ((CNF.eval_eq_true_iff ..).mp old _ inside)
  · rintro ⟨a,ha,body⟩
    exact ⟨a,ha,(CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp body c (mem_remainder.mp hc).1⟩

/-- A single exact removal step for an explicitly supplied group. -/
def offer (cap : Nat) (q : Query) (g : CNF Nat) : Option Query :=
  if eligible cap q g then some (dropGroup q g) else none

theorem offer_exact {cap : Nat} {q t : Query} {g : CNF Nat} (hit : offer cap q g = some t) :
    Satisfiable t ↔ Satisfiable q := by
  by_cases yes : eligible cap q g = true
  · have same : dropGroup q g = t := by simpa [offer,yes] using hit
    exact same ▸ drop_exact yes
  · simp [offer,yes] at hit

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Phases


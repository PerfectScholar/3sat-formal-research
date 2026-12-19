import ResidualAffineObservationRankPrivateDirectionBoundary
import ResidualAffinePhaseMaskSmallCoverage
import ResidualAffinePhaseMaskSharedCoverMass

/-! Upper-bound the fraction of each exterior fibre forbidden by a group of clauses.
    If the bound is strictly below one, every exterior reading lifts through the group. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupMass

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Query Satisfiable Covered deny bad worlds rejected mem_worlds)
open AffineRelativeBasis (holds_append select)
open AffineClauseLearning (pin)
open AffineTriangularPivots (cold)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Hardness (kernel_xor_exact)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

def locked (F : Equations) (ns : List Nat) (a : Assignment) : Equations :=
  ns.map (fun v => pin (v,a v)) ++ F

theorem locked_exact (F : Equations) (ns : List Nat) (a b : Assignment) :
    (locked F ns a).Holds b ↔ F.Holds b ∧ ∀ v ∈ ns, b v = a v := by
  unfold locked
  rw [holds_append,and_comm]
  simp [AffineSystem.Holds,AffineClauseVolume.pin_holds]

def directions (F : Equations) (ns : List Nat) : Equations := cold ns ++ homogeneous F

theorem homogeneous_locked (F : Equations) (ns : List Nat) (a : Assignment) :
    homogeneous (locked F ns a) = directions F ns := by
  simp [locked,directions,homogeneous,cold,List.map_map,AffineClauseLearning.pin,Function.comp_def]

theorem homogeneous_deny (c : Clause Nat) : homogeneous (deny c) = cold (c.map Prod.fst) := by
  simp [homogeneous,deny,cold,List.map_map,AffineClauseLearning.pin,AffineClauseVolume.opposite,Function.comp_def]

private theorem xor_twice (a b : Assignment) :
    FlipNormalization.xor a (FlipNormalization.xor a b) = b := by
  funext v
  change (a v ^^ (a v ^^ b v)) = b v
  cases a v <;> cases b v <;> rfl

private theorem homogeneous_implies {F : Equations} {e : Eqn} {a : Assignment}
    (base : F.Holds a) (key : e.Holds a) :
    AffineWidthTwo.implies (homogeneous F,⟨e.vars,false⟩) = AffineWidthTwo.implies (F,e) := by
  apply Bool.eq_iff_iff.mpr
  rw [AffineWidthTwo.implies_exact,AffineWidthTwo.implies_exact]
  have onList : AffineSystem.Holds ([e] : Equations) a := by simpa [AffineSystem.Holds] using key
  have baseLaw (b : Assignment) :
      (homogeneous F).Holds (FlipNormalization.xor a b) ↔ F.Holds b :=
    kernel_xor_exact base b
  have keyLaw (b : Assignment) :
      (⟨e.vars,false⟩ : Eqn).Holds (FlipNormalization.xor a b) ↔ e.Holds b := by
    have h : (homogeneous ([e] : Equations)).Holds (FlipNormalization.xor a b) ↔
        AffineSystem.Holds ([e] : Equations) b := kernel_xor_exact onList b
    simpa [homogeneous,AffineSystem.Holds] using h
  constructor
  · intro entails b hb
    exact (keyLaw b).mp (entails _ ((baseLaw b).mpr hb))
  · intro entails d hd
    have b := (baseLaw (FlipNormalization.xor a d)).mp ((xor_twice a d).symm ▸ hd)
    have use := (keyLaw (FlipNormalization.xor a d)).mpr (entails _ b)
    rwa [xor_twice] at use

private theorem homogeneous_fold (F D selected : Equations) {a : Assignment}
    (base : F.Holds a) (todo : D.Holds a) (kept : selected.Holds a) :
    homogeneous (D.foldl (AffineRelativeBasis.step F) selected) =
      (homogeneous D).foldl (AffineRelativeBasis.step (homogeneous F)) (homogeneous selected) := by
  induction D generalizing selected with
  | nil => rfl
  | cons e rest ih =>
    have bit : e.Holds a := todo _ List.mem_cons_self
    have tail : AffineSystem.Holds rest a := fun r hr => todo r (List.mem_cons_of_mem _ hr)
    have yes : (selected ++ F).Holds a := (holds_append ..).mpr ⟨kept,base⟩
    have comparison :
        AffineWidthTwo.implies (homogeneous selected ++ homogeneous F,⟨e.vars,false⟩) =
          AffineWidthTwo.implies (selected ++ F,e) := by
      simpa only [homogeneous,List.map_append] using homogeneous_implies yes bit
    change homogeneous (rest.foldl (AffineRelativeBasis.step F) (AffineRelativeBasis.step F selected e)) =
      (homogeneous rest).foldl (AffineRelativeBasis.step (homogeneous F))
        (AffineRelativeBasis.step (homogeneous F) (homogeneous selected) ⟨e.vars,false⟩)
    by_cases known : AffineWidthTwo.implies (selected ++ F,e) = true
    · simpa only [AffineRelativeBasis.step,known,comparison,ite_true] using ih selected tail kept
    · have next : AffineSystem.Holds (e::selected) a := by
        simp only [AffineSystem.Holds,List.forall_mem_cons]
        exact ⟨bit,kept⟩
      have left : AffineRelativeBasis.step F selected e = e::selected := by
        simp only [AffineRelativeBasis.step,ite_eq_right known]
      have right : AffineRelativeBasis.step (homogeneous F) (homogeneous selected) ⟨e.vars,false⟩ =
          homogeneous (e::selected) := by
        rw [AffineRelativeBasis.step,comparison,ite_eq_right known]
        rfl
      rw [left,right]
      exact ih (e::selected) tail next

/-- For a consistent denial, the residual codimension depends on the equations'
    left-hand sides only. -/
theorem homogeneous_select_length {F D : Equations} (live : XORSAT.Satisfiable (D ++ F)) :
    (select (homogeneous F) (homogeneous D)).length = (select F D).length := by
  obtain ⟨a,ha⟩ := live
  obtain ⟨denyWorld,base⟩ := (holds_append ..).mp ha
  have eq := congrArg List.length (homogeneous_fold F D [] base denyWorld (by simp [AffineSystem.Holds]))
  simpa only [select,homogeneous,List.map_nil,List.length_map] using eq.symm

def charge (width : Nat) (H : Equations) (c : Clause Nat) : Nat :=
  2 ^ (width - (select H (cold (c.map Prod.fst))).length)

def bill (width : Nat) (H : Equations) (f : CNF Nat) : Nat := (f.map (charge width H)).sum

theorem charge_bounds_fibre {width : Nat} {F : Equations} {ns : List Nat} {a : Assignment}
    {c : Clause Nat} {scope : Finset Nat} (base : Covered scope (locked F ns a))
    (uses : Covered scope (deny c)) (fits : c.length ≤ width) :
    2 ^ width * (bad scope (locked F ns a) c).card ≤
      charge width (directions F ns) c * (worlds scope (locked F ns a)).card := by
  have amount := SmallCoverage.mass_exact (budget := width) base uses
    (show (deny c).length ≤ width from by simpa [deny] using fits)
  rw [DenialRank.bad_eq_worlds,← amount]
  apply Nat.mul_le_mul_right
  by_cases live : XORSAT.solve (deny c ++ locked F ns a) = true
  · have ranks := homogeneous_select_length ((XORSAT.solve_eq_true_iff _).mp live)
    rw [homogeneous_locked,homogeneous_deny] at ranks
    simp [SmallCoverage.mass,SmallCoverage.scale,live,charge,ranks]
  · simp [SmallCoverage.mass,live]

private theorem bill_bounds_fibre {width : Nat} {F : Equations} {ns : List Nat} {a : Assignment}
    {f : CNF Nat} {scope : Finset Nat} (base : Covered scope (locked F ns a))
    (uses : ∀ c ∈ f, Covered scope (deny c)) (fits : ∀ c ∈ f, c.length ≤ width) :
    2 ^ width * (rejected scope (locked F ns a) f).card ≤
      bill width (directions F ns) f * (worlds scope (locked F ns a)).card := by
  induction f with
  | nil => simp [bill,rejected]
  | cons c cs ih =>
    rw [DenialRank.rejected_cons]
    calc
      _ ≤ 2 ^ width * ((bad scope (locked F ns a) c).card +
            (rejected scope (locked F ns a) cs).card) := Nat.mul_le_mul_left _ (Finset.card_union_le ..)
      _ ≤ _ := by
        rw [Nat.mul_add]
        have head := charge_bounds_fibre base (uses c List.mem_cons_self) (fits c List.mem_cons_self)
        have tail := ih (fun r hr => uses r (List.mem_cons_of_mem _ hr))
          (fun r hr => fits r (List.mem_cons_of_mem _ hr))
        simpa only [bill,List.map_cons,List.sum_cons,Nat.add_mul] using Nat.add_le_add head tail

/-- Strictly less than one total forbidden mass guarantees a repair for every
    feasible exterior reading, including when no individual clause is removable. -/
theorem repair_fibre {width : Nat} {F : Equations} {ns : List Nat} {a : Assignment} {g : CNF Nat}
    (board : F.Holds a) (fits : ∀ c ∈ g, c.length ≤ width)
    (low : bill width (directions F ns) g < 2^width) :
    ∃ b : Assignment, F.Holds b ∧ g.eval b = true ∧ ∀ v ∈ ns, b v = a v := by
  let H := locked F ns a
  let s := AffineClauseVolume.scopeOf (H,g)
  have base : Covered s H := AffineClauseVolume.eqnsScope (H,g)
  have uses (c : Clause Nat) (hc : c ∈ g) : Covered s (deny c) := by
    intro e he v hv
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    have name : v = l.1 := List.mem_singleton.mp hv
    subst v
    exact AffineClauseVolume.cnfScope (H,g) c hc l hl
  have live : XORSAT.Satisfiable H := ⟨a,(locked_exact F ns a a).mpr ⟨board,fun _ _ => rfl⟩⟩
  have positive := Finset.card_pos.mpr ((AffineClauseVolume.nonempty_worlds base).mpr live)
  have bound := bill_bounds_fibre base uses fits
  have mul := Nat.mul_lt_mul_of_pos_right low positive
  have strict := bound.trans_lt mul
  have sat := (AffineClauseVolume.rejected_lt_worlds (H,g)).mp (Nat.lt_of_mul_lt_mul_left strict)
  obtain ⟨b,hb,yes⟩ := sat
  obtain ⟨good,same⟩ := (locked_exact F ns a b).mp hb
  exact ⟨b,good,yes,same⟩

theorem rejected_fibre_requires_charge {width : Nat} {F : Equations} {ns : List Nat}
    {a : Assignment} {g : CNF Nat} (board : F.Holds a) (fits : ∀ c ∈ g, c.length ≤ width)
    (blocked : ¬ ∃ b : Assignment, F.Holds b ∧ g.eval b = true ∧ ∀ v ∈ ns, b v = a v) :
    2^width ≤ bill width (directions F ns) g :=
  Nat.le_of_not_gt fun small => blocked (repair_fibre board fits small)

/-- A blocked fibre needs at least 2^r distinct clauses if each denial
    has residual codimension at least r when it is consistent. -/
theorem rejected_fibre_requires_rows {width r : Nat} {F : Equations} {ns : List Nat}
    {a : Assignment} {g : CNF Nat} (board : F.Holds a) (fits : ∀ c ∈ g, c.length ≤ width)
    (range : r ≤ width)
    (ranks : ∀ c ∈ g, r ≤ (select (directions F ns) (cold (c.map Prod.fst))).length)
    (blocked : ¬ ∃ b : Assignment, F.Holds b ∧ g.eval b = true ∧ ∀ v ∈ ns, b v = a v) :
    2^r ≤ g.dedup.length := by
  let H := directions F ns
  let unit : Nat := 2^(width-r)
  have individual (c : Clause Nat) (hc : c ∈ g) : charge width H c ≤ unit := by
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (ranks c hc) width)
  have total (f : CNF Nat) (sub : f ⊆ g) : bill width H f ≤ f.length * unit := by
    induction f with
    | nil => simp [bill]
    | cons c cs ih =>
      have first := individual c (sub List.mem_cons_self)
      have rest := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simpa only [bill,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
        using Nat.add_le_add first rest
  have need : 2^width ≤ bill width H g.dedup :=
    rejected_fibre_requires_charge board (fun c hc => fits c (List.mem_dedup.mp hc)) (by
      rintro ⟨b,hb,yes,same⟩
      exact blocked ⟨b,hb,(CNF.eval_eq_true_iff ..).mpr fun c hc =>
        (CNF.eval_eq_true_iff ..).mp yes c (List.mem_dedup.mpr hc),same⟩)
  have required := need.trans (total _ (fun _ h => List.mem_dedup.mp h))
  have identity : 2^r * unit = 2^width := by dsimp [unit]; rw [← Nat.pow_add,Nat.add_sub_of_le range]
  rw [← identity] at required
  exact Nat.le_of_mul_le_mul_right required (by dsimp [unit]; positivity)

def remainder (f g : CNF Nat) : CNF Nat := f.filter (fun c => !(g.contains c))

theorem mem_remainder {f g : CNF Nat} {c : Clause Nat} :
    c ∈ remainder f g ↔ c ∈ f ∧ c ∉ g := by simp [remainder]

def dropGroup (q : Query) (g : CNF Nat) : Query := (q.1,remainder q.2 g)

def eligible (width : Nat) (q : Query) (g : CNF Nat) : Bool :=
  !g.isEmpty && (g.all fun c => decide (c.length ≤ width)) &&
    decide (bill width (directions q.1 (remainder q.2 g).distinctVars) g < 2^width)

theorem eligible_exact {width : Nat} {q : Query} {g : CNF Nat} (hit : eligible width q g = true) :
    Satisfiable (dropGroup q g) ↔ Satisfiable q := by
  constructor
  · rintro ⟨a,ha,body⟩
    have small : ∀ c ∈ g, c.length ≤ width := by
      intro c hc
      exact of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp hit).1).2) c hc)
    have bound : bill width (directions q.1 (remainder q.2 g).distinctVars) g < 2^width :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp hit).2
    obtain ⟨b,hb,group,same⟩ := repair_fibre ha small bound
    refine ⟨b,hb,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    by_cases belongs : c ∈ g
    · exact (CNF.eval_eq_true_iff ..).mp group c belongs
    · have inside := mem_remainder.mpr ⟨hc,belongs⟩
      have keep : c.eval b = c.eval a := Clause.eval_congr fun l hl =>
        same l.1 (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,inside,l.2,hl⟩))
      exact keep.trans ((CNF.eval_eq_true_iff ..).mp body _ inside)
  · rintro ⟨a,ha,body⟩
    exact ⟨a,ha,(CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp body c (mem_remainder.mp hc).1⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupMass


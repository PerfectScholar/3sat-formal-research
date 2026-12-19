import ResidualAffineCoverSlackHull
import ResidualAffineCoverBranchHullFeedback

/-! Saturate an affine background under all positive quadratic windows. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverSlackHull.Closure

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations Board)
open AffineCoverLeaf (Query Denials SAT bottom)
open AffineCoverMultiplicity (hits tally_le)
open AffineRelativeBasis (select select_exact holds_append)
open AffineCoverBranchHull (Plan Bounded plan)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull
open Saturation (Scoped append_select_bounded compacted_length_le)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream (Table value indicator)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support

set_option maxRecDepth 17000
set_option maxHeartbeats 3200000

def Inside (f g : Equations) : Prop := ∀ a : Assignment,f.Holds a → g.Holds a

private theorem table_activity {k : Nat} {q : Query} {a : Assignment} :
    value a (table k q) ≠ 0 ↔ q.1.Holds a ∧ hits a q.2 ≠ k ∧ hits a q.2 ≠ k+1 := by
  classical
  rw [table_value]
  by_cases base : q.1.Holds a
  · simp only [indicator,base,ite_true,one_mul,true_and,mul_ne_zero_iff,sub_ne_zero]
    have eq : ((hits a q.2 : Int)-(k : Int) ≠ 1) ↔ hits a q.2 ≠ k+1 := by omega
    rw [eq]
    omega
  · simp [indicator,base]

theorem envelope_mono (k : Nat) (ds : Denials) {f g : Equations} (sub : Inside f g) :
    Inside (envelope k (f,ds)) (envelope k (g,ds)) := by
  apply envelope_least k (f,ds)
  intro a active
  obtain ⟨base,h₁,h₂⟩ := table_activity.mp active
  exact envelope_contains (table_activity.mpr ⟨sub a base,h₁,h₂⟩)

theorem same_window_idempotent (k : Nat) (q : Query) (a : Assignment) :
    (envelope k (envelope k q,q.2)).Holds a ↔ (envelope k q).Holds a := by
  refine ⟨envelope_refines k (envelope k q,q.2),?_⟩
  apply envelope_least k q
  intro x activity
  have h := table_activity.mp activity
  exact envelope_contains (table_activity.mpr ⟨envelope_contains activity,h.2⟩)

private theorem twist_cancel (a b s : Assignment) :
    twist (twist a b s) b s = a := by
  funext v
  unfold twist
  simp only [Bool.add_eq_xor]
  cases a v <;> cases b v <;> cases s v <;> rfl

theorem separated_windows_inconsistent (q : Query) {k l : Nat} (apart : k+1 < l)
    (missK : ∃ a : Assignment,q.1.Holds a ∧ ¬ (envelope k q).Holds a)
    (missL : ∃ b : Assignment,q.1.Holds b ∧ ¬ (envelope l q).Holds b) :
    ¬ XORSAT.Satisfiable (envelope k q ++ envelope l q) := by
  classical
  obtain ⟨a,ha,na⟩ := missK
  obtain ⟨b,hb,nb⟩ := missL
  have either {x : Assignment} (on : q.1.Holds x) :
      (envelope k q).Holds x ∨ (envelope l q).Holds x := by
    by_cases hit : hits x q.2 = k ∨ hits x q.2 = k+1
    · exact Or.inr (envelope_contains (table_activity.mpr ⟨on,by omega,by omega⟩))
    · exact Or.inl (envelope_contains (table_activity.mpr ⟨on,by omega,by omega⟩))
  rintro ⟨s,hs⟩
  obtain ⟨sk,sl⟩ := (holds_append ..).mp hs
  have bc := (either hb).resolve_right nb
  have ac := (either ha).resolve_left na
  let c := twist a b s
  have hc : q.1.Holds c := twist_holds ha hb (envelope_refines k q sk)
  rcases either hc with left | right
  · have yes := twist_holds left bc sk
    exact na (by simpa only [c,twist_cancel] using yes)
  · have swapped : c = twist b a s := by
      funext v
      exact congrArg (· + s v) (add_comm (a v) (b v))
    have yes := twist_holds (swapped ▸ right) ac sl
    exact nb (by simpa only [twist_cancel] using yes)

private theorem outside_range (q : Query) {k : Nat} (big : q.2.length < k) :
    Inside q.1 (envelope k q) := by
  intro a on
  have bound : hits a q.2 ≤ q.2.length := tally_le _ _
  exact envelope_contains (table_activity.mpr ⟨on,by omega,by omega⟩)

private theorem hull_board {ts : Table} {h : Equations} (found : Nonnegative.hull ts = some h) :
    Board (names ts) h := by
  unfold Nonnegative.hull at found
  obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp found
  have good (work : List Nat) (f : Equations) (board : Board (names ts) f) :
      Board (names ts) (work.foldl (fun b _ => Nonnegative.extendHull ((ts,names ts),b)) f) := by
    induction work generalizing f with
    | nil => exact board
    | cons _ rest ih => exact ih _ (Nonnegative.extend_board_length board).1
  exact good _ _ (seed_board _)

private theorem table_scope {ns : List Nat} {q : Query}
    (base : Local ns q.1) (pending : Local ns q.2.flatten) (k : Nat) :
    names (table k q) ⊆ ns := by
  intro v hv
  obtain ⟨e,used,hv⟩ := XORSAT.mem_labels.mp hv
  obtain ⟨t,fromTable,has⟩ := List.mem_flatMap.mp used
  have original {d : Equations} (hd : d ∈ q.2) : Local ns d :=
    fun r hr => pending r (List.mem_flatten.mpr ⟨d,hd,hr⟩)
  simp only [table,List.cons_append,List.mem_cons,List.mem_append] at fromTable
  rcases fromTable with rfl | single | pair
  · exact base e has hv
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp single
    rcases List.mem_append.mp has with inside | inside
    · exact original hd e inside hv
    · exact base e inside hv
  · obtain ⟨de,hd,rfl⟩ := List.mem_map.mp pair
    have both : de.1 ∈ q.2 ∧ de.2 ∈ q.2 := by
      have part {ds : Denials} {r : Equations × Equations} (used : r ∈ AffineCoverMultiplicity.pairs ds) :
          r.1 ∈ ds ∧ r.2 ∈ ds := by
        induction ds with
        | nil => contradiction
        | cons d ds ih =>
          simp only [AffineCoverMultiplicity.pairs_cons,List.mem_append] at used
          rcases used with first | later
          · obtain ⟨_,he,rfl⟩ := List.mem_map.mp first
            exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ he⟩
          · exact ⟨List.mem_cons_of_mem _ (ih later).1,List.mem_cons_of_mem _ (ih later).2⟩
      exact part hd
    rcases List.mem_append.mp has with inside | inside
    · rcases List.mem_append.mp inside with left | right
      · exact original both.1 e left hv
      · exact original both.2 e right hv
    · exact base e inside hv

theorem envelope_scope {ns : List Nat} {q : Query} (base : Local ns q.1)
    (pending : Local ns q.2.flatten) (k : Nat) : Scoped ns (envelope k q) := by
  unfold envelope
  cases found : Nonnegative.hull (table k q) with
  | none => simp [bottom,Scoped]
  | some h =>
    intro e he
    have row := hull_board found e he
    exact ⟨row.nodup (XORSAT.nodup_labels _),fun v hv => table_scope base pending k (row.subset hv)⟩

abbrev Prepared := Equations × Denials × Denials

def prepare (q : Query) : Prepared :=
  (q.1,q.2.map (· ++ q.1),(AffineCoverMultiplicity.pairs q.2).map fun (d,e) => (d ++ e) ++ q.1)

def weightedTable (k : Nat) (w : Prepared) : Table :=
  (w.1,(k : Int)*((k : Int)+1)) ::
    (w.2.1.map fun d => (d,-2*(k : Int))) ++ (w.2.2.map fun d => (d,2))

def report (k : Nat) (w : Prepared) : Equations :=
  (Nonnegative.hull (weightedTable k w)).getD bottom

theorem report_eq (k : Nat) (q : Query) : report k (prepare q) = envelope k q := by
  simp only [report,weightedTable,prepare,envelope,table,List.map_map,Function.comp_def]

def collect (p : Plan) (h : Equations) : Equations :=
  let w := prepare (h,p.2)
  (List.range p.2.length).flatMap fun i => report (i+1) w

theorem collect_exact (p : Plan) (h : Equations) :
    collect p h = (List.range p.2.length).flatMap fun i => envelope (i+1) (h,p.2) := by
  simp only [collect,report_eq]

def advance (p : Plan) (h : Equations) : Equations :=
  select h (collect p h) ++ h

def Stable (ds : Denials) (h : Equations) : Prop :=
  ∀ k : Nat,0 < k → Inside h (envelope k (h,ds))

private theorem original_scope (q : Query) : Local (plan q).1 (plan q).2.flatten := by
  intro e used v hv
  exact XORSAT.mem_labels.mpr ⟨e,List.mem_append_right _ used,hv⟩

theorem advance_bounded {p : Plan} {h : Equations} (fits : Bounded p h)
    (pending : Local p.1 p.2.flatten) : Bounded p (advance p h) := by
  apply append_select_bounded fits
  intro e present
  rw [collect_exact] at present
  obtain ⟨i,_,used⟩ := List.mem_flatMap.mp present
  exact envelope_scope (fun r hr => (fits.1 r hr).2) pending (i+1) e used

theorem advance_exact (p : Plan) (h : Equations) (a : Assignment) :
    (advance p h).Holds a ↔ h.Holds a ∧ (collect p h).Holds a := by
  rw [advance,holds_append]
  exact ⟨fun ⟨chosen,base⟩ => ⟨base,(select_exact h _ a base).mp chosen⟩,
    fun ⟨base,all⟩ => ⟨(select_exact h _ a base).mpr all,base⟩⟩

theorem advance_models (p : Plan) (h : Equations) (a : Assignment) :
    AffineCoverClosure.Holds (advance p h,p.2) a ↔ AffineCoverClosure.Holds (h,p.2) a := by
  constructor
  · rintro ⟨now,todo⟩
    exact ⟨((advance_exact p h a).mp now).1,todo⟩
  · intro before
    refine ⟨(advance_exact p h a).mpr ⟨before.1,?_⟩,before.2⟩
    intro e used
    rw [collect_exact] at used
    obtain ⟨i,_,derived⟩ := List.mem_flatMap.mp used
    exact (envelope_contains (model_has_slack (Nat.succ_pos i) before)) e derived

private theorem advance_rises {p : Plan} {h : Equations} (strict : advance p h ≠ h) :
    h.length < (advance p h).length := by
  have present : select h (collect p h) ≠ [] := fun empty => strict (by simp [advance,empty])
  have amount := List.length_pos_iff.mpr present
  simp only [advance,List.length_append]
  omega

theorem advance_fixed_iff (p : Plan) (h : Equations) : advance p h = h ↔ Stable p.2 h := by
  constructor
  · intro fixed k positive a base
    by_cases big : p.2.length < k
    · exact outside_range (h,p.2) big a base
    · have all := ((advance_exact p h a).mp (by simpa only [fixed] using base)).2
      rw [collect_exact] at all
      refine fun e used => all e (List.mem_flatMap.mpr ⟨k-1,List.mem_range.mpr (by omega),?_⟩)
      simpa only [Nat.sub_add_cancel positive] using used
  · intro common
    have all (a : Assignment) (base : h.Holds a) : (collect p h).Holds a := by
      intro e used
      rw [collect_exact] at used
      obtain ⟨i,_,he⟩ := List.mem_flatMap.mp used
      exact common (i+1) (Nat.succ_pos i) a base e he
    have discard (ds : Equations) (inherited : Inside h ds) : select h ds = [] := by
      induction ds with
      | nil => rfl
      | cons d ds ih =>
        have known := (AffineWidthTwo.implies_exact ([] ++ h) d).mpr fun a base =>
          inherited a (by simpa using base) d List.mem_cons_self
        have later : Inside h ds := fun a base e used => inherited a base e (List.mem_cons_of_mem _ used)
        simpa only [select,List.foldl_cons,AffineRelativeBasis.step,known,ite_true] using ih later
    simp [advance,discard _ all]

theorem advance_mono (p : Plan) {f g : Equations} (sub : Inside f g) :
    Inside (advance p f) (advance p g) := by
  intro a model
  obtain ⟨base,keeps⟩ := (advance_exact p f a).mp model
  refine (advance_exact p g a).mpr ⟨sub a base,?_⟩
  intro e listed
  rw [collect_exact] at listed keeps
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp listed
  exact envelope_mono (i+1) p.2 sub a
    (fun r hr => keeps r (List.mem_flatMap.mpr ⟨i,hi,hr⟩)) e he

def rounds (q : Query) (k : Nat) : Equations :=
  (advance (plan q))^[k] (Saturation.initial q.1)

def close (q : Query) : Equations := rounds q ((plan q).1.length+1)

theorem rounds_bounded (q : Query) (k : Nat) : Bounded (plan q) (rounds q k) := by
  induction k with
  | zero => exact AffineCoverBranchHull.initial_bounded q
  | succ k ih =>
    unfold rounds at *
    rw [Function.iterate_succ_apply']
    exact advance_bounded ih (original_scope q)

private theorem fixed_after {p : Plan} {h : Equations} (fits : Bounded p h)
    (pending : Local p.1 p.2.flatten) {k : Nat} (enough : p.1.length+1 ≤ h.length+k) :
    advance p ((advance p)^[k] h) = (advance p)^[k] h := by
  induction k generalizing h with
  | zero =>
    change advance p h = h
    by_contra moves
    have strict := advance_rises moves
    have expanded := advance_bounded fits pending
    have bound := compacted_length_le expanded.1 expanded.2
    change (advance p h).length ≤ p.1.length+1 at bound
    omega
  | succ k ih =>
    by_cases fixed : advance p h = h
    · rwa [Function.iterate_fixed fixed]
    · rw [Function.iterate_succ_apply]
      have rises := advance_rises fixed
      exact ih (advance_bounded fits pending) (by omega)

theorem close_fixed (q : Query) : advance (plan q) (close q) = close q :=
  fixed_after (AffineCoverBranchHull.initial_bounded q) (original_scope q) (by omega)

theorem close_common (q : Query) : Stable q.2 (close q) :=
  (advance_fixed_iff (plan q) (close q)).mp (close_fixed q)

theorem close_greatest (q : Query) {h : Equations} (fits : Inside h q.1) (stable : Stable q.2 h) :
    Inside h (close q) := by
  have fixed : advance (plan q) h = h := (advance_fixed_iff (plan q) h).mpr stable
  have below (n : Nat) : Inside h (rounds q n) := by
    induction n with
    | zero => exact fun a on => (Saturation.initial_exact q.1 a).mpr (fits a on)
    | succ n ih =>
      unfold rounds at *
      rw [Function.iterate_succ_apply']
      intro a on
      exact advance_mono (plan q) ih a (by simpa only [fixed] using on)
  exact below _

theorem close_inside (q : Query) : Inside (close q) q.1 := by
  have refinement (n : Nat) : Inside (rounds q n) q.1 := by
    induction n with
    | zero => exact fun a holds => (Saturation.initial_exact q.1 a).mp holds
    | succ n ih =>
      unfold rounds at *
      rw [Function.iterate_succ_apply']
      exact fun a on => ih a ((advance_exact (plan q) _ a).mp on).1
  exact refinement _

def schedule (q : Query) (windows : List Nat) : Equations :=
  windows.foldl (fun h k => envelope k (h,q.2)) (Saturation.initial q.1)

theorem schedule_agrees (q : Query) (windows : List Nat) (positive : ∀ k ∈ windows,0 < k)
    (stable : Stable q.2 (schedule q windows)) (a : Assignment) :
    (schedule q windows).Holds a ↔ (close q).Holds a := by
  have bounds (ws : List Nat) (h : Equations) (above : Inside (close q) h) (below : Inside h q.1)
      (pos : ∀ k ∈ ws,0 < k) :
      let result := ws.foldl (fun g k => envelope k (g,q.2)) h
      Inside (close q) result ∧ Inside result q.1 := by
    induction ws generalizing h with
    | nil => exact ⟨above,below⟩
    | cons k ws ih =>
      exact ih (envelope k (h,q.2))
        (fun x on => envelope_mono k q.2 above x (close_common q k (pos k List.mem_cons_self) x on))
        (fun x on => below x (envelope_refines k (h,q.2) on))
        (fun i used => pos i (List.mem_cons_of_mem _ used))
  have both := bounds windows (Saturation.initial q.1)
    (fun x on => (Saturation.initial_exact q.1 x).mpr (close_inside q x on))
    (fun x on => (Saturation.initial_exact q.1 x).mp on) positive
  exact ⟨close_greatest q both.2 stable a,both.1 a⟩

theorem rounds_exact (q : Query) (k : Nat) (a : Assignment) :
    AffineCoverClosure.Holds (rounds q k,q.2) a ↔ AffineCoverClosure.Holds q a := by
  induction k with
  | zero => exact (Saturation.initial_exact q.1 a).and Iff.rfl
  | succ k ih =>
    unfold rounds at *
    rw [Function.iterate_succ_apply']
    exact (advance_models (plan q) _ a).trans ih

abbrev Frame := Bool × Equations

def tick (p : Plan) (s : Frame) : Frame :=
  if s.1 then s else
    let next := advance p s.2
    (next == s.2,next)

private theorem tick_valid (p : Plan) (s : Frame) (known : s.1 = true → advance p s.2 = s.2) :
    ((tick p s).1 = true → advance p (tick p s).2 = (tick p s).2) ∧
      (tick p s).2 = advance p s.2 := by
  cases flag : s.1 with
  | true => simp [tick,flag,known flag]
  | false =>
    simp only [tick,flag,Bool.false_eq_true,ite_false,beq_iff_eq,and_true]
    intro eq
    rw [eq]
    exact eq

def loop (q : Query) (k : Nat) : Frame :=
  (tick (plan q))^[k] (false,Saturation.initial q.1)

theorem loop_valid (q : Query) (k : Nat) :
    ((loop q k).1 = true → advance (plan q) (loop q k).2 = (loop q k).2) ∧
      (loop q k).2 = rounds q k := by
  induction k with
  | zero => simp [loop,rounds]
  | succ k ih =>
    unfold loop rounds at *
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨(tick_valid _ _ ih.1).1, (tick_valid _ _ ih.1).2.trans (congrArg (advance _) ih.2)⟩

def finishBoard (q : Query) : Equations := (loop q ((plan q).1.length+1)).2

theorem finishBoard_eq (q : Query) : finishBoard q = close q := (loop_valid q _).2

def solveReduced (q : Query) : Option Bool :=
  (AffineCoverMultiplicity.run q).orElse (fun _ => AffineCoverPhaseBudget.run q)

private theorem solveReduced_exact {q : Query} {b : Bool} (hit : solveReduced q = some b) :
    b = true ↔ SAT q := by
  cases first : AffineCoverMultiplicity.run q with
  | none => exact AffineCoverPhaseBudget.run_exact (by simpa only [solveReduced,first,Option.orElse_none] using hit)
  | some bit =>
    obtain rfl := Option.some.inj (by simpa only [solveReduced,first,Option.orElse_some] using hit)
    exact AffineCoverMultiplicity.run_exact first

def run (q : Query) : Option Bool := solveReduced (finishBoard q,q.2)

theorem run_exact {q : Query} {b : Bool} (hit : run q = some b) : b = true ↔ SAT q := by
  unfold run at hit
  rw [finishBoard_eq] at hit
  exact (solveReduced_exact hit).trans (exists_congr (rounds_exact q _))

#print axioms report_eq
#print axioms collect_exact
#print axioms loop_valid
#print axioms finishBoard_eq
#print axioms run_exact
#print axioms envelope_mono
#print axioms same_window_idempotent
#print axioms separated_windows_inconsistent
#print axioms envelope_scope
#print axioms advance_bounded
#print axioms advance_models
#print axioms advance_fixed_iff
#print axioms advance_mono
#print axioms rounds_bounded
#print axioms close_fixed
#print axioms close_common
#print axioms close_greatest
#print axioms close_inside
#print axioms schedule_agrees
#print axioms rounds_exact

end CanonicalResidual.PhaseJoin.AffineCoverSlackHull.Closure

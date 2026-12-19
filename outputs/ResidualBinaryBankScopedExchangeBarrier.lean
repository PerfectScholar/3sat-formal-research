import ResidualBinaryBankScopedExchange

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.Barrier

open Cslib.Logic.PL Cslib.Complexity
open AffineRelativeBasis (holds_append)
open SignedPropagationSubstitution (tautology)

set_option maxHeartbeats 1800000
set_option maxRecDepth 12500

private def zeroInputs : XORSAT.System := [⟨[0],false⟩,⟨[1],false⟩]
private def positivePair : CNF Nat := [[(0,true),(1,true)]]
private def smallPool : CNF Nat := BinaryCoreSummary.catalog [0,1]
private abbrev small : Plan := (prepare zeroInputs smallPool,positivePair)

theorem reverse_recovers_previous_gap : Affine.mixedDenied zeroInputs ([],positivePair) = false ∧ refutes small = true := by
  refine ⟨by decide +kernel,?_⟩
  have covered := prepare_covered zeroInputs smallPool
  have stays (v : Nat) (known : (⟨[v],false⟩ : AffineEquation Nat) ∈ zeroInputs)
      (listed : [(v,false)] ∈ smallPool) : [(v,false)] ∈ close small := by
    apply close_saturated covered listed
    intro a sat
    have law := (prepare_holds ..).mp ((holds_append ..).mp sat).1 _ known
    simpa [AffineEquation.Holds,Clause.eval_cons,Clause.eval_nil,Literal.eval] using law
  have u := stays 0 (by decide +kernel) (by decide +kernel)
  have v := stays 1 (by decide +kernel) (by decide +kernel)
  have inconsistent : ¬ (positivePair ++ close small).Satisfiable := by
    rintro ⟨a,yes⟩
    have rows := (CNF.eval_eq_true_iff ..).mp yes
    have f0 := rows [(0,false)] (List.mem_append_right _ u)
    have f1 := rows [(1,false)] (List.mem_append_right _ v)
    have positive := rows [(0,true),(1,true)] (List.mem_append_left _ (by simp [positivePair]))
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval] at f0 f1
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,f0,f1] at positive
  have width : ∀ r ∈ positivePair ++ close small,r.length ≤ 2 := by
    intro r used
    rcases List.mem_append.mp used with base | learned
    · obtain rfl : r = [(0,true),(1,true)] := List.mem_singleton.mp base
      decide
    · exact ((BinaryCoreSummary.catalog_spec _ _).mp ((rounds_bounded small _).subset learned)).1
  apply refutes_of_closed_board covered (by decide +kernel)
  rintro ⟨a,yes⟩
  have void : (⟨[],true⟩ : AffineEquation Nat) ∈ AffineFrameConsequences.hull (positivePair ++ close small) :=
    (AffineFrameConsequences.hull_iff width _).mpr ⟨by decide,by simp,fun x live => (inconsistent ⟨x,live⟩).elim⟩
  have impossible := ((holds_append ..).mp yes).2 _ void
  simp [AffineEquation.Holds,Bool.zero_eq_false] at impossible

private def left : List Nat := [0,1,2]
private def right : List Nat := [3,4,5]
private def odds : XORSAT.System := [⟨left,true⟩,⟨right,true⟩]
private def cross : CNF Nat := left.flatMap fun x => right.map fun y => [(x,false),(y,false)]
private def barrierPool : CNF Nat := BinaryCoreSummary.catalog (left ++ right)
private abbrev straddled : Plan := (prepare odds barrierPool,cross)

private theorem contains_true {ls : List Nat} {a : Nat → Bool} (odd : (⟨ls,true⟩ : AffineEquation Nat).Holds a) :
    ∃ v ∈ ls,a v = true := by
  by_contra! none
  change (ls.map a).sum = true at odd
  have same : ls.map a = ls.map (fun _ => false) := List.map_congr_left fun v hv => Bool.eq_false_iff.mpr (none v hv)
  rw [same] at odd
  have sumZero (xs : List Nat) : (xs.map (fun _ => false)).sum = false := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; rfl
  rw [sumZero] at odd
  contradiction

theorem straddled_unsatisfiable : ¬ ∃ a, odds.Holds a ∧ cross.eval a = true := by
  rintro ⟨a,affine,ordinary⟩
  obtain ⟨u,hu,atu⟩ := contains_true (affine ⟨left,true⟩ (by simp [odds]))
  obtain ⟨v,hv,atv⟩ := contains_true (affine ⟨right,true⟩ (by simp [odds]))
  have forbidden : [(u,false),(v,false)] ∈ cross := List.mem_flatMap.mpr ⟨u,hu,List.mem_map_of_mem hv⟩
  have yes := (CNF.eval_eq_true_iff ..).mp ordinary _ forbidden
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,atu,atv] at yes

private theorem cross_unit (v : Nat) : cross.eval (fun u => u == v) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨x,hx,ys⟩ := List.mem_flatMap.mp used
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ys
  have disjoint : x ≠ y := fun same => by
    subst y
    simp [left,right] at hx hy
    omega
  by_cases atx : x = v
  · have aty : y ≠ v := fun h => disjoint (atx.trans h.symm)
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,atx,beq_eq_false_iff_ne.mpr aty]
  · simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,beq_eq_false_iff_ne.mpr atx]

private theorem hull_universal {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2)
    (zero : f.eval (fun _ => false) = true) (unit : ∀ v, f.eval (fun u => u == v) = true) (a : Nat → Bool) :
    (AffineFrameConsequences.hull f).Holds a := by
  intro e used
  obtain ⟨width,_,holds⟩ := (AffineFrameConsequences.hull_iff thin e).mp used
  rcases e with ⟨vs,b⟩
  rcases vs with _ | ⟨u,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩
  · simpa only [AffineEquation.Holds,List.map_nil] using holds (fun _ => false) zero
  · have h0 := holds _ zero
    have h1 := holds _ (unit u)
    simp [AffineEquation.Holds] at h0 h1
    simp_all
  · have h0 : false = b := by simpa [AffineEquation.Holds,← Bool.zero_eq_false] using holds _ zero
    by_cases equal : u = v
    · subst v b
      cases yes : a u <;> simp [AffineEquation.Holds,yes,Bool.add_eq_xor]
    · have h1 : true = b := by
        simpa [AffineEquation.Holds,beq_eq_false_iff_ne.mpr (Ne.symm equal),Bool.add_eq_xor] using holds _ (unit u)
      rw [← h0] at h1
      contradiction
  · simp at width

private def triples : List (Bool × Bool × Bool) :=
  [(true,false,false),(false,true,false),(false,false,true),(true,true,true)]

private def assignments (xyz uvw : Bool × Bool × Bool) (v : Nat) : Bool :=
  match v with
  | 0 => xyz.1
  | 1 => xyz.2.1
  | 2 => xyz.2.2
  | 3 => uvw.1
  | 4 => uvw.2.1
  | 5 => uvw.2.2
  | _ => false

private theorem table_rows : barrierPool.all (fun q => tautology q ||
    triples.any (fun xyz => triples.any fun uvw => !(q.eval (assignments xyz uvw)))) = true := by
  decide +kernel

private theorem table_models : triples.all (fun xyz => triples.all fun uvw =>
    odds.all (fun e => decide ((e.vars.map (assignments xyz uvw)).sum = e.rhs))) = true := by
  decide +kernel

private theorem odds_only_taut {q : Clause Nat} (used : q ∈ barrierPool)
    (law : ∀ a, odds.Holds a → q.eval a = true) : tautology q = true := by
  cases plain : tautology q
  · have check := List.all_eq_true.mp table_rows q used
    simp only [plain,Bool.false_or] at check
    obtain ⟨xyz,hx,first⟩ := List.any_eq_true.mp check
    obtain ⟨uvw,hy,last⟩ := List.any_eq_true.mp first
    have sat : odds.Holds (assignments xyz uvw) := fun e he => of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp table_models xyz hx) uvw hy) e he)
    simp [law _ sat] at last
  · rfl

theorem all_rounds_taut (n : Nat) : ∀ r ∈ rounds straddled n,tautology r = true := by
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    intro r used
    rw [rounds,Function.iterate_succ_apply'] at used
    obtain ⟨offered,old | law⟩ := (step_characterization (prepare_covered odds barrierPool)).mp used
    · exact ih r old
    · apply odds_only_taut offered
      intro a base
      have holdsKnown (x : Nat → Bool) : (rounds straddled n).eval x = true :=
        (CNF.eval_eq_true_iff ..).mpr fun q hq => (SilentPivot.tautology_iff_eval _).mp (ih q hq) x
      have narrow : ∀ q ∈ cross ++ rounds straddled n,q.length ≤ 2 := by
        intro q hq
        rcases List.mem_append.mp hq with src | derived
        · obtain ⟨u,_,rest⟩ := List.mem_flatMap.mp src
          obtain ⟨v,_,rfl⟩ := List.mem_map.mp rest
          simp
        · exact ((BinaryCoreSummary.catalog_spec _ _).mp ((rounds_bounded straddled n).subset derived)).1
      have every := hull_universal narrow (by simp [CNF.eval_append,holdsKnown,show cross.eval (fun _ => false) = true by decide +kernel])
        (fun v => by simp [CNF.eval_append,holdsKnown,cross_unit]) a
      exact law a ((holds_append ..).mpr ⟨(prepare_holds ..).mpr base,every⟩)

theorem unsatisfiable_exchange_fixed_point : step straddled (close straddled) = close straddled ∧
    ¬ (∃ a, odds.Holds a ∧ cross.eval a = true) ∧ refutes straddled = false := by
  refine ⟨close_fixed _,straddled_unsatisfiable,?_⟩
  apply Bool.eq_false_iff.mpr
  intro yes
  have invalid := all_rounds_taut _ [] (List.contains_iff_mem.mp yes)
  exact Bool.false_ne_true ((SilentPivot.tautology_iff_eval _).mp invalid (fun _ => false))

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.Barrier

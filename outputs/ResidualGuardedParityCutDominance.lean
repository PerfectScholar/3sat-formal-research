import ResidualGuardedParityCut

/-! Suffix dominance is preserved by a stage transition. Closure of the prefix trace can give one state. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut

open Cslib.Logic.PL
open Cofactor (Assignment)

theorem dominates_refl (r : CNF Nat) (s : Finset Nat) (a : Assignment) : Dominates r s a a :=
  fun _ _ _ _ _ h => h

theorem dominates_trans {r : CNF Nat} {s : Finset Nat} {a b c : Assignment}
    (ab : Dominates r s a b) (bc : Dominates r s b c) : Dominates r s a c :=
  fun d hd l hl hv h => ab d hd l hl hv (bc d hd l hl hv h)

def Transition (past future : CNF Nat) (c : Clause Nat) (old next : Assignment) : Prop :=
  ∃ w : Assignment, Agree (shared past (c :: future)) w old ∧
    Agree (shared (past ++ [c]) future) w next ∧ Clause.eval w c = true

theorem trace_transition (past future : CNF Nat) (c : Clause Nat) (a : Assignment) :
    Trace (past ++ [c]) (shared (past ++ [c]) future) a ↔
      ∃ old, Trace past (shared past (c :: future)) old ∧ Transition past future c old a := by
  rw [advance]
  simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true]
  constructor
  · rintro ⟨w,agree,reachable,ok⟩
    exact ⟨w,reachable,w,fun _ _ => rfl,agree,ok⟩
  · rintro ⟨old,⟨m,agreeM,okM⟩,w,agreeW,keep,ok⟩
    exact ⟨w,keep,⟨m,fun v hv => (agreeM v hv).trans (agreeW v hv).symm,okM⟩,ok⟩

theorem dominates_simulates (past future : CNF Nat) (c : Clause Nat)
    {better old next : Assignment}
    (more : Dominates (c :: future) (shared past (c :: future)) better old)
    (step : Transition past future c old next) :
    ∃ nextBetter, Transition past future c better nextBetter ∧
      Dominates future (shared (past ++ [c]) future) nextBetter next := by
  obtain ⟨w,oldAgree,nextAgree,ok⟩ := step
  let s := shared past (c :: future)
  let u := splice s better w
  have fires : Clause.eval u c = true := by
    obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp ok
    refine (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,?_⟩
    by_cases h : l.1 ∈ s
    · simpa only [u,splice,ite_eq_left h] using
        more c List.mem_cons_self l hl h ((oldAgree _ h).symm.trans hit)
    · simpa only [u,splice,ite_eq_right h] using hit
  refine ⟨u,⟨u,fun v hv => by simp [u,splice,show v ∈ s from hv],fun _ _ => rfl,fires⟩,?_⟩
  intro row hr l hl hn hit
  have hitW := (nextAgree _ hn).trans hit
  by_cases h : l.1 ∈ s
  · simpa only [u,splice,ite_eq_left h] using
      more row (List.mem_cons_of_mem _ hr) l hl h ((oldAgree _ h).symm.trans hitW)
  · simpa only [u,splice,ite_eq_right h] using hitW

def preferJoin (polarity a b : Assignment) : Assignment :=
  fun v => if a v = polarity v then a v else b v

private theorem preferJoin_keeps {polarity a b : Assignment} {v : Nat}
    (attain : a v = polarity v ∨ b v = polarity v) : preferJoin polarity a b v = polarity v := by
  rcases attain with left | right
  · simp [preferJoin,left]
  · by_cases left : a v = polarity v <;> simp [preferJoin,left,right]

def JoinClosed (l : CNF Nat) (s : Finset Nat) (polarity : Assignment) : Prop :=
  ∀ a b, Trace l s a → Trace l s b → Trace l s (preferJoin polarity a b)

theorem closed_of_oriented_dual_horn (l : CNF Nat) (s : Finset Nat) (polarity : Assignment)
    (shape : ∀ c ∈ l, ∀ x ∈ c, ∀ y ∈ c,
      x.2 ≠ polarity x.1 → y.2 ≠ polarity y.1 → x.1 = y.1) : JoinClosed l s polarity := by
  rintro a b ⟨u,hu,left⟩ ⟨v,hv,right⟩
  refine ⟨preferJoin polarity u v,fun i hi => by simp only [preferJoin,hu i hi,hv i hi],?_⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨x,hx,yesX⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp left c hc)
  obtain ⟨y,hy,yesY⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp right c hc)
  apply (Clause.eval_eq_true_iff ..).mpr
  by_cases goodX : x.2 = polarity x.1
  · exact ⟨x,hx,(preferJoin_keeps (.inl (yesX.trans goodX))).trans goodX.symm⟩
  by_cases goodY : y.2 = polarity y.1
  · exact ⟨y,hy,(preferJoin_keeps (.inr (yesY.trans goodY))).trans goodY.symm⟩
  have same : x.1 = y.1 := shape c hc x hx y hy goodX goodY
  have oppositeUnique (a b p : Bool) (ha : a ≠ p) (hb : b ≠ p) : a = b := by
    cases a <;> cases b <;> cases p <;> simp_all
  have sameBit : x.2 = y.2 := by
    rw [← same] at goodY
    exact oppositeUnique _ _ _ goodX goodY
  have bad : u x.1 ≠ polarity x.1 := fun h => goodX (yesX.symm.trans h)
  refine ⟨x,hx,?_⟩
  unfold preferJoin
  rw [ite_eq_right bad,same,sameBit]
  exact yesY

theorem accumulates (l : CNF Nat) (s : Finset Nat) (polarity : Assignment)
    (closed : JoinClosed l s polarity) (existsModel : ∃ a, Trace l s a) (names : Finset Nat) :
    ∃ best, Trace l s best ∧
      ∀ v ∈ names, (∃ a, Trace l s a ∧ a v = polarity v) → best v = polarity v := by
  classical
  induction names using Finset.induction_on with
  | empty =>
    obtain ⟨a,ha⟩ := existsModel
    exact ⟨a,ha,by simp⟩
  | @insert v names _ ih =>
    obtain ⟨best,onTrace,preserves⟩ := ih
    by_cases can : ∃ a, Trace l s a ∧ a v = polarity v
    · obtain ⟨a,onTraceA,ha⟩ := can
      exact ⟨preferJoin polarity best a,closed best a onTrace onTraceA,fun i hi hit => by
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact preferJoin_keeps (.inr ha)
        · exact preferJoin_keeps (.inl (preserves i hi hit))⟩
    · refine ⟨best,onTrace,fun i hi hit => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (can hit).elim
      · exact preserves i hi hit

def UnateOn (r : CNF Nat) (s : Finset Nat) (polarity : Assignment) : Prop :=
  ∀ c ∈ r, ∀ l ∈ c, l.1 ∈ s → l.2 = polarity l.1

theorem one_state (l r : CNF Nat) (polarity : Assignment)
    (unate : UnateOn r (shared l r) polarity)
    (closed : JoinClosed l (shared l r) polarity) (existsModel : l.Satisfiable) :
    ∃ best, Trace l (shared l r) best ∧
      (∀ a, Trace l (shared l r) a → Dominates r (shared l r) best a) ∧
      ((l ++ r).Satisfiable ↔ Trace r (shared l r) best) := by
  obtain ⟨a,ok⟩ := existsModel
  obtain ⟨best,reachable,attain⟩ :=
    accumulates l _ polarity closed ⟨a,a,fun _ _ => rfl,ok⟩ (shared l r)
  have dominates (b : Assignment) (hb : Trace l (shared l r) b) : Dominates r (shared l r) best b := by
    intro c hc lit hl hv hit
    have sign := unate c hc lit hl hv
    exact (attain lit.1 hv ⟨b,hb,hit.trans sign⟩).trans sign.symm
  refine ⟨best,reachable,dominates,?_⟩
  rw [cut_join]
  exact ⟨fun ⟨b,hb,rest⟩ => dominates_extend r _ (dominates b hb) rest,
    fun rest => ⟨best,reachable,rest⟩⟩

def fromHits (polarity hits : Assignment) : Assignment :=
  fun v => if hits v then polarity v else !(polarity v)

theorem hit_iff_unit (l : CNF Nat) (s : Finset Nat) (v : Nat) (hv : v ∈ s) (p : Bool) :
    (∃ a, Trace l s a ∧ a v = p) ↔ (l ++ [[(v,p)]]).Satisfiable := by
  have unit (a : Assignment) : CNF.eval a [[(v,p)]] = true ↔ a v = p := by
    simp [CNF.eval_cons,Clause.eval_cons,Literal.eval]
  constructor
  · rintro ⟨a,⟨m,agrees,model⟩,hit⟩
    exact ⟨m,by
      rw [CNF.eval_append,Bool.and_eq_true]
      exact ⟨model,(unit m).mpr ((agrees _ hv).trans hit)⟩⟩
  · rintro ⟨m,ok⟩
    rw [CNF.eval_append,Bool.and_eq_true] at ok
    exact ⟨m,⟨m,fun _ _ => rfl,ok.1⟩,(unit m).mp ok.2⟩

/-- A nonempty, closed trace needs one single-coordinate feasibility answer per boundary name. -/
theorem trace_from_hits (l : CNF Nat) (s : Finset Nat) (polarity hits : Assignment)
    (closed : JoinClosed l s polarity) (existsModel : l.Satisfiable)
    (exactHits : ∀ v ∈ s, hits v = true ↔ ∃ a, Trace l s a ∧ a v = polarity v) :
    Trace l s (fromHits polarity hits) := by
  obtain ⟨a,ok⟩ := existsModel
  obtain ⟨best,reachable,preferred⟩ := accumulates l s polarity closed ⟨a,a,fun _ _ => rfl,ok⟩ s
  obtain ⟨model,agrees,valid⟩ := reachable
  refine ⟨model,fun v hv => (agrees v hv).trans ?_,valid⟩
  cases h : hits v with
  | true => simpa only [fromHits,h,ite_true] using preferred v hv ((exactHits v hv).mp h)
  | false =>
    have differs : best v ≠ polarity v := by
      intro same
      have yes := (exactHits v hv).mpr ⟨best,⟨model,agrees,valid⟩,same⟩
      rw [h] at yes
      contradiction
    cases hB : best v <;> cases hP : polarity v <;> simp_all [fromHits]

theorem sat_from_hits (l r : CNF Nat) (polarity hits : Assignment)
    (unate : UnateOn r (shared l r) polarity)
    (closed : JoinClosed l (shared l r) polarity) (existsModel : l.Satisfiable)
    (exactHits : ∀ v ∈ shared l r, hits v = true ↔
      ∃ a, Trace l (shared l r) a ∧ a v = polarity v) :
    (l ++ r).Satisfiable ↔ Trace r (shared l r) (fromHits polarity hits) := by
  have reachable := trace_from_hits l _ polarity hits closed existsModel exactHits
  have better (a : Assignment) (ha : Trace l (shared l r) a) :
      Dominates r (shared l r) (fromHits polarity hits) a := by
    intro c hc lit hl hv hit
    have sign := unate c hc lit hl hv
    have on := (exactHits _ hv).mpr ⟨a,ha,hit.trans sign⟩
    simpa only [fromHits,on,ite_true] using sign.symm
  rw [cut_join]
  exact ⟨fun ⟨a,ha,ext⟩ => dominates_extend r _ (better a ha) ext,fun ext => ⟨_,reachable,ext⟩⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.trace_transition
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.dominates_simulates
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.closed_of_oriented_dual_horn
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.accumulates
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.one_state
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.hit_iff_unit
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.sat_from_hits

import ResidualCyclicWindowAffineDirectedCapacityRecoverySolver

/-! An affine equation can supply one signed demand even when its ordinary
parity is even. Retain one certified polarity per equation. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn Equations)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxRecDepth 18000
set_option maxHeartbeats 4100000

def equation (r : Clause Nat) : Eqn := ⟨r.map Prod.fst,true + (r.map fun l => !l.2).sum⟩

private theorem parity_eval (r : Clause Nat) (a : Nat → Bool) :
    (r.map (Literal.eval a)).sum = ((r.map Prod.fst).map a).sum + (r.map fun l => !l.2).sum := by
  induction r with
  | nil => rfl
  | cons l tail ih =>
    have read : Literal.eval a l = a l.1 + !l.2 := by
      cases h : a l.1 <;> cases b : l.2 <;> simp [Literal.eval,h,b,Bool.add_eq_xor]
    simp only [List.map_cons,List.sum_cons,read,ih]
    exact add_add_add_comm _ _ _ _

theorem equation_exact (r : Clause Nat) (a : Nat → Bool) :
    (equation r).Holds a ↔ (r.map (Literal.eval a)).sum = true := by
  rw [parity_eval]
  change ((r.map Prod.fst).map a).sum = true + (r.map fun l => !l.2).sum ↔ _
  generalize ((r.map Prod.fst).map a).sum = b
  generalize (r.map fun l => !l.2).sum = c
  cases b <;> cases c <;> decide

def exclusive (o : GuardImplicationTable.Oracle) (r : Clause Nat) : Bool :=
  r.all fun l => r.all fun k => l == k || GuardImplicationTable.precedes o l k.negate

theorem exclusive_iff {f : CNF Nat} (thin : ∀ c ∈ f,c.length ≤ 2) (r : Clause Nat) :
    exclusive (GuardImplicationTable.build f) r = true ↔
      ∀ l ∈ r, ∀ k ∈ r, l ≠ k → ∀ a,f.eval a = true → l.eval a = true → k.eval a = false := by
  simp only [exclusive,List.all_eq_true,Bool.or_eq_true_iff,beq_iff_eq]
  have negRead (k : Literal Nat) (a : Nat → Bool) : Literal.eval a k.negate = true ↔ k.eval a = false := by
    cases h : a k.1 <;> cases b : k.2 <;> simp [Std.Sat.Literal.negate,Literal.eval,h,b]
  constructor
  · intro pairs l hl k hk ne a model on
    have imp := (pairs l hl k hk).resolve_left ne
    exact (negRead k a).mp ((GuardImplicationTable.precedes_exact thin l k.negate).mp imp a model on)
  · intro rule l hl k hk
    by_cases equal : l = k
    · exact .inl equal
    · exact .inr ((GuardImplicationTable.precedes_exact thin l k.negate).mpr
        (fun a model on => (negRead k a).mpr (rule l hl k hk equal a model on)))

private theorem zero_sum (r : Clause Nat) (a : Nat → Bool)
    (off : ∀ l ∈ r, l.eval a = false) : (r.map (Literal.eval a)).sum = false := by
  induction r with
  | nil => rfl
  | cons l tail ih =>
    change l.eval a + (tail.map (Literal.eval a)).sum = false
    rw [off l List.mem_cons_self,ih (fun k hk => off k (List.mem_cons_of_mem _ hk))]
    rfl

private theorem parity_clause {r : Clause Nat} (a : Nat → Bool) (nd : r.Nodup)
    (apart : ∀ l ∈ r, ∀ k ∈ r, l ≠ k → l.eval a = true → k.eval a = false) :
    (r.map (Literal.eval a)).sum = true ↔ r.eval a = true := by
  induction r with
  | nil => rfl
  | cons l tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have sub := ih rest (fun x hx y hy => apart x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    cases h : l.eval a
    · simpa [Clause.eval_cons,h,Bool.add_eq_xor] using sub
    · have tailZero := zero_sum tail a (fun k hk =>
        apart l List.mem_cons_self k (List.mem_cons_of_mem _ hk) (fun same => fresh (same ▸ hk)) h)
      simp [Clause.eval_cons,h,tailZero,Bool.add_eq_xor]

theorem signed_row_exact {f : CNF Nat} (thin : ∀ c ∈ f,c.length ≤ 2) {r : Clause Nat}
    (nd : r.Nodup) (mutex : exclusive (GuardImplicationTable.build f) r = true)
    {a : Nat → Bool} (ha : f.eval a = true) : (equation r).Holds a ↔ r.eval a = true :=
  (equation_exact r a).trans (parity_clause a nd
    (fun l hl k hk apart on => (exclusive_iff thin r).mp mutex l hl k hk apart a ha on))

def variants (vs : List Nat) : CNF Nat :=
  (Cslib.BitString.enumList (min vs.length 3)).map (vs.zip ·)

theorem variants_spec {vs : List Nat} {r : Clause Nat} (small : vs.length ≤ 3) :
    r ∈ variants vs ↔ r.map Prod.fst = vs := by
  simp only [variants,Nat.min_eq_left small,List.mem_map,Cslib.BitString.mem_enumList]
  constructor
  · rintro ⟨bits,len,rfl⟩
    exact List.map_fst_zip len.ge
  · intro support
    use r.map Prod.snd
    constructor
    · simpa only [List.length_map] using congrArg List.length support
    · rw [← support,List.zip_map']
      simp

abbrev Cache := Recovery.Cache

def fits (o : GuardImplicationTable.Oracle) (e : Eqn) (r : Clause Nat) : Bool :=
  (equation r).rhs == e.rhs && exclusive o r

def nominate (p : Cache) (e : Eqn) : Option (Clause Nat) :=
  ((variants e.vars).find? (fits p.1 e)).filter fun _ => AffineWidthTwo.implies (p.2,e)

def candidates (f : CNF Nat) : Equations :=
  (Recovery.bank f.distinctVars).flatMap AffineWidthTwo.alternatives

theorem candidates_spec {f : CNF Nat} {e : Eqn} :
    e ∈ candidates f ↔ e.vars ∈ Recovery.bank f.distinctVars := by
  rw [candidates,List.mem_flatMap]
  constructor
  · rintro ⟨vs,used,hit⟩
    rcases e with ⟨ws,b⟩
    simp only [AffineWidthTwo.alternatives,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with h | h
    · exact (congrArg AffineEquation.vars h) ▸ used
    · exact (congrArg AffineEquation.vars h) ▸ used
  · intro used
    refine ⟨e.vars,used,?_⟩
    rcases e with ⟨vs,b⟩
    cases b <;> simp [AffineWidthTwo.alternatives]

def recover (s : State) : CNF Nat :=
  let p := Recovery.prepare s
  (candidates s.2).filterMap (nominate p)

def Eligible (f : CNF Nat) (e : Eqn) : Prop :=
  e.vars ∈ Recovery.bank f.distinctVars ∧
    ∃ r,(equation r) = e ∧ exclusive (GuardImplicationTable.build f) r = true

theorem nominate_sound {s : State} {e : Eqn} {r : Clause Nat}
    (inScope : e ∈ candidates s.2) (hit : nominate (Recovery.prepare s) e = some r) :
    equation r = e ∧ Eligible s.2 e ∧ ∀ a,s.1.Holds a → e.Holds a := by
  obtain ⟨found,law⟩ := Option.filter_eq_some_iff.mp hit
  have row := List.mem_of_find?_eq_some found
  have shape := (variants_spec (Recovery.bank_spec.mp (candidates_spec.mp inScope)).2.1).mp row
  have tested : fits (Recovery.prepare s).1 e r = true := List.find?_some found
  obtain ⟨balance,mutex⟩ := Bool.and_eq_true_iff.mp tested
  have same : equation r = e := by
    rcases e with ⟨vs,b⟩
    exact congrArg₂ AffineEquation.mk shape (beq_iff_eq.mp balance)
  exact ⟨same,⟨candidates_spec.mp inScope,r,same,mutex⟩,(AffineWidthTwo.implies_exact ..).mp law⟩

theorem recovered {s : State} {e : Eqn} :
    e ∈ (recover s).map equation ↔ Eligible s.2 e ∧ ∀ a,s.1.Holds a → e.Holds a := by
  constructor
  · intro used
    obtain ⟨r,hit,rfl⟩ := List.mem_map.mp used
    obtain ⟨e,inScope,choice⟩ := List.mem_filterMap.mp hit
    obtain ⟨same,eligible,law⟩ := nominate_sound inScope choice
    exact same.symm ▸ ⟨eligible,law⟩
  · rintro ⟨⟨scope,r,same,mutex⟩,law⟩
    have available : r ∈ variants e.vars :=
      (variants_spec (Recovery.bank_spec.mp scope).2.1).mpr (congrArg AffineEquation.vars same)
    have test : fits (GuardImplicationTable.build s.2) e r = true := by simp [fits,same,mutex]
    let p := Recovery.prepare s
    cases found : (variants e.vars).find? (fits p.1 e) with
    | none => exact False.elim ((List.find?_eq_none.mp found) r available test)
    | some row =>
      have hit : nominate (Recovery.prepare s) e = some row :=
        Option.filter_eq_some_iff.mpr ⟨found,(AffineWidthTwo.implies_exact ..).mpr law⟩
      have chosen : row ∈ recover s := List.mem_filterMap.mpr ⟨e,candidates_spec.mpr scope,hit⟩
      rw [← (nominate_sound (candidates_spec.mpr scope) hit).1]
      exact List.mem_map_of_mem chosen

theorem recover_sound {s : State} {a : Nat → Bool} (base : s.1.Holds a) :
    AffineSystem.Holds ((recover s).map equation) a :=
  fun _ used => (recovered.mp used).2 a base

theorem signed_models {s : State} (thin : ∀ c ∈ s.2,c.length ≤ 2) {a : Nat → Bool} (body : s.2.eval a = true) :
    AffineSystem.Holds ((recover s).map equation) a ↔ (recover s).eval a = true := by
  simp only [AffineSystem.Holds,List.forall_mem_map,CNF.eval_eq_true_iff]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro used
  obtain ⟨e,inScope,hit⟩ := List.mem_filterMap.mp used
  have shape := nominate_sound inScope hit
  have nf : (r.map Prod.fst).Nodup := by
    change (equation r).vars.Nodup
    rw [shape.1]
    exact (Recovery.bank_spec.mp shape.2.1.1).2.2.2.nodup
  have ok : fits (Recovery.prepare s).1 e r = true := List.find?_some (Option.filter_eq_some_iff.mp hit).1
  exact signed_row_exact thin nf.of_map (Bool.and_eq_true_iff.mp ok).2 body

def covers (s : State) : Bool := SignedCoverStream.implies ((recover s).map equation,s.1)

theorem covers_exact (s : State) :
    covers s = true ↔ ∃ g : Equations, (∀ e ∈ g,Eligible s.2 e) ∧
      ∀ a,s.1.Holds a ↔ g.Holds a := by
  rw [covers,SignedCoverStream.implies_exact]
  constructor
  · intro reverse
    exact ⟨(recover s).map equation,fun _ h => (recovered.mp h).1,fun _ => ⟨recover_sound,reverse _⟩⟩
  · rintro ⟨g,well,presents⟩ a h
    apply (presents a).mpr
    intro e used
    apply h e
    exact recovered.mpr ⟨well e used,fun a model => (presents a).mp model e used⟩

theorem recover_congr (f : CNF Nat) {g h : Equations} (same : ∀ a,g.Holds a ↔ h.Holds a) :
    recover (g,f) = recover (h,f) := by
  unfold recover
  apply List.filterMap_congr
  intro e _
  have equal : AffineWidthTwo.implies (g,e) = AffineWidthTwo.implies (h,e) := by
    apply Bool.eq_iff_iff.mpr
    rw [AffineWidthTwo.implies_exact,AffineWidthTwo.implies_exact]
    exact ⟨fun law a h => law a ((same a).mpr h),fun law a g => law a ((same a).mp g)⟩
  unfold nominate Recovery.prepare
  dsimp only
  rw [equal]

abbrev Trial := State × CNF Nat

def trial (s : State) : Trial := (s,recover s)

def trialFormula (p : Trial) : CNF Nat := p.1.2 ++ p.2

def trialCovers (p : Trial) : Bool := SignedCoverStream.implies (p.2.map equation,p.1.1)

def certify (p : Trial) (b : Bool) : Option Bool :=
  if b then (if trialCovers p then some true else none) else some false

def check (s : State) : Option Bool :=
  let p := trial s
  (WidePairSupport.Capacity.inspect (trialFormula p)).elim none (certify p)

def decideOn (s : State) : Option Bool :=
  if XORSAT.solve s.1 then check s else some false

theorem relaxation_exact {s : State} {a : Nat → Bool} (thin : ∀ c ∈ s.2,c.length ≤ 2)
    (cover : covers s = true) :
    (trialFormula (trial s)).eval a = true ↔ s.1.Holds a ∧ s.2.eval a = true := by
  change (s.2 ++ recover s).eval a = true ↔ _
  rw [CNF.eval_append,Bool.and_eq_true_iff]
  refine ⟨fun ⟨f,r⟩ => ⟨(SignedCoverStream.implies_exact ..).mp cover a
    ((signed_models thin f).mpr r),f⟩,fun ⟨g,f⟩ => ⟨f,(signed_models thin f).mp (recover_sound g)⟩⟩

theorem check_exact {s : State} {b : Bool} (thin : ∀ r ∈ s.2,r.length ≤ 2) (hit : check s = some b) :
    b = true ↔ Satisfiable s := by
  change (WidePairSupport.Capacity.inspect (trialFormula (trial s))).elim none (certify (trial s)) = some b at hit
  cases known : WidePairSupport.Capacity.inspect (trialFormula (trial s)) with
  | none => simp [known] at hit
  | some verdict =>
    cases verdict
    · have eq : b = false := (Option.some.inj (by simpa [known,certify] using hit)).symm
      subst b
      refine iff_of_false Bool.false_ne_true ?_
      rintro ⟨a,board,body⟩
      have needs := (signed_models thin body).mp (recover_sound board)
      have model : (trialFormula (trial s)).eval a = true := by
        change (s.2 ++ recover s).eval a = true
        simp only [CNF.eval_append,body,needs,Bool.and_self]
      exact Bool.false_ne_true ((WidePairSupport.Capacity.inspect_exact known).mpr ⟨a,model⟩)
    · by_cases cover : covers s = true
      · have eq : b = true := (Option.some.inj (by
          simpa [known,certify,show trialCovers (trial s) = covers s from rfl,cover] using hit)).symm
        subst b
        refine ⟨fun _ => ?_,fun _ => rfl⟩
        obtain ⟨a,model⟩ := (WidePairSupport.Capacity.inspect_exact known).mp rfl
        obtain ⟨board,body⟩ := (relaxation_exact thin cover).mp model
        exact ⟨a,board,body⟩
      · simp [known,certify,show trialCovers (trial s) = covers s from rfl,cover] at hit

theorem decide_on_exact {s : State} {b : Bool} (thin : ∀ r ∈ s.2,r.length ≤ 2)
    (hit : decideOn s = some b) : b = true ↔ Satisfiable s := by
  by_cases live : XORSAT.solve s.1 = true
  · exact check_exact thin (by simpa [decideOn,live] using hit)
  · have eq : b = false := (Option.some.inj (by simpa [decideOn,live] using hit)).symm
    subst b
    exact iff_of_false Bool.false_ne_true (fun ⟨a,board,_⟩ => live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,board⟩))

def decideDenied (s : State) (r : Clause Nat) : Option Bool := decideOn (CapacityBranch.condition s r)

theorem decide_denied_exact {s : State} {r : Clause Nat} {b : Bool}
    (thin : ∀ c ∈ s.2,c.length ≤ 2) (hit : decideDenied s r = some b) :
    b = true ↔ ∃ a,s.1.Holds a ∧ s.2.eval a = true ∧ r.eval a = false :=
  (decide_on_exact (GuardedPrivateEnvelope.assume_width thin r) hit).trans (CapacityBranch.condition_exact s r)

#print axioms signed_row_exact
#print axioms variants_spec
#print axioms recovered
#print axioms covers_exact
#print axioms recover_congr
#print axioms relaxation_exact
#print axioms decide_denied_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed

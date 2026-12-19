import ResidualTwoTerminalFactors
import ResidualHornPairSaturation
import ResidualSemanticSupportFloodClosure

/-! Intersect the four boundary phases of closed floods before quotienting signed port equations. -/
namespace CanonicalResidual.SemanticSupport.SignedFlood

open Cslib.Logic.PL
open TwoTerminal (Allowed Closed Ends Names PhasePossible bits forbidden flood localRows)
open ParityReach (Edge)

abbrev Phase := Bool × Bool
abbrev Profile := Ends × (Names × List Phase)

def certified (k : Nat) (f : CNF Nat) (e : Ends) : List Names :=
  (f.distinctVars.map (flood k f e)).filter fun ns => TwoTerminal.valid k f (e,ns)

def rejects (k : Nat) (f : CNF Nat) (e : Ends) (rs : List Names) (p : Phase) : Bool :=
  rs.any (fun ns => Probe.scan k (TwoTerminal.specification f e ns p.1 p.2))

def packet (k : Nat) (f : CNF Nat) (e : Ends) : Profile :=
  let rs := certified k f e
  (e,(rs.flatten,bits.filter (rejects k f e rs)))

def summary (p : Profile) : CNF Nat := p.2.2.map (forbidden p.1)

def asPlan (p : Profile) : ForcedFlood.Plan := (p.2.1,summary p)

private theorem certified_allowed {k : Nat} {f : CNF Nat} {e : Ends} {ns : Names}
    (seen : ns ∈ certified k f e) : Allowed f k e ns :=
  (TwoTerminal.valid_iff ..).mp (List.mem_filter.mp seen).2

theorem certified_count (k : Nat) (f : CNF Nat) (e : Ends) : (certified k f e).length ≤ f.numVars := by
  simpa only [certified,List.length_map,CNF.length_distinctVars] using
    (List.length_filter_le (l := f.distinctVars.map (flood k f e)) (fun ns => TwoTerminal.valid k f (e,ns)))

theorem pooled_names_bound (k : Nat) (f : CNF Nat) (e : Ends) :
    (certified k f e).flatten.length ≤ k * f.numVars := by
  have bound : ∀ l : List Names, (∀ ns ∈ l, ns.length ≤ k) → l.flatten.length ≤ k * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons r rest ih =>
      intro h
      simpa only [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm] using
        Nat.add_le_add (h r List.mem_cons_self) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
  have each : ∀ ns ∈ certified k f e, ns.length ≤ k :=
    fun _ h => (certified_allowed h).2.2.2.2.2.1
  exact (bound _ each).trans (Nat.mul_le_mul_left k (certified_count k f e))

theorem rejects_iff {k : Nat} {f : CNF Nat} {e : Ends} {rs : List Names}
    (apart : e.1 ≠ e.2) (safe : ∀ ns ∈ rs, Allowed f k e ns) (p : Phase) :
    rejects k f e rs p = false ↔ PhasePossible f e rs.flatten p.1 p.2 := by
  have factor : PhasePossible f e rs.flatten p.1 p.2 ↔ ∀ ns ∈ rs, PhasePossible f e ns p.1 p.2 := by
    simpa using TwoTerminal.phasePossible_flatMap apart rs id
      (fun ns h => (safe ns h).2.2.2.2.2.2)
  rw [factor]
  constructor
  · intro no ns used
    apply (TwoTerminal.phasePossible_iff_scan_fails (safe ns used) _ _).mpr
    exact Bool.eq_false_iff.mpr fun hit => by
      have bad : rejects k f e rs p = true := List.any_eq_true.mpr ⟨ns,used,hit⟩
      simp [no] at bad
  · intro all
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨ns,used,rejected⟩ := List.any_eq_true.mp yes
    have pass := (TwoTerminal.phasePossible_iff_scan_fails (safe ns used) _ _).mp (all ns used)
    rw [pass] at rejected
    contradiction

private theorem forbidden_eval (e : Ends) (p : Phase) (a : Nat → Bool) :
    (forbidden e p).eval a = false ↔ p = (a e.1,a e.2) := by
  obtain ⟨u,v⟩ := p
  cases u <;> cases v <;> cases h₁ : a e.1 <;> cases h₂ : a e.2 <;>
    simp [forbidden,Clause.eval_cons,Literal.eval,h₁,h₂]

private theorem summary_eval {e : Ends} {inside : Names} {kill : Phase → Bool} (a : Nat → Bool) :
    (summary (e,(inside,bits.filter kill))).eval a = true ↔ kill (a e.1,a e.2) = false := by
  have blocked : ∀ p, kill p = true → (forbidden e p) ∈ summary (e,(inside,bits.filter kill)) :=
    fun p h => List.mem_map_of_mem (List.mem_filter.mpr
      ⟨TwoTerminal.bits_complete p.1 p.2,h⟩)
  constructor
  · intro yes
    apply Bool.eq_false_iff.mpr
    intro no
    have bad := (CNF.eval_eq_true_iff ..).mp yes _ (blocked _ no)
    rw [(forbidden_eval ..).mpr rfl] at bad
    contradiction
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    cases ok : (forbidden e p).eval a
    · obtain rfl := (forbidden_eval ..).mp ok
      have no := (List.mem_filter.mp hp).2
      rw [yes] at no
      contradiction
    · rfl

theorem packet_exact {k : Nat} {f : CNF Nat} {e : Ends} (apart : e.1 ≠ e.2) (a : Nat → Bool) :
    let p := packet k f e
    (summary p).eval a = true ↔ ForcedFlood.Extends (localRows f p.2.1) p.2.1 a := by
  let rs := certified k f e
  have supports : ∀ ns ∈ rs, Allowed f k e ns := fun _ => certified_allowed
  have leftOff : e.1 ∉ rs.flatten := fun h => by
    obtain ⟨ns,hn,hit⟩ := List.mem_flatten.mp h
    exact (supports ns hn).2.1 hit
  have rightOff : e.2 ∉ rs.flatten := fun h => by
    obtain ⟨ns,hn,hit⟩ := List.mem_flatten.mp h
    exact (supports ns hn).2.2.1 hit
  have closed : Closed f e rs.flatten := by
    intro r hr l hl
    obtain ⟨seen,m,hm,hit⟩ := TwoTerminal.mem_local.mp hr
    obtain ⟨ns,hns,inNs⟩ := List.mem_flatten.mp hit
    have inside := TwoTerminal.mem_local.mpr ⟨seen,m,hm,inNs⟩
    exact ((supports ns hns).2.2.2.2.2.2 r inside l hl).imp
      (fun h => List.mem_flatten.mpr ⟨ns,hns,h⟩) id
  change (summary (e,(rs.flatten,bits.filter (rejects k f e rs)))).eval a = true ↔ _
  exact (summary_eval a).trans ((rejects_iff apart supports (a e.1,a e.2)).trans
    ((TwoTerminal.specification_with_ports (q := (e,rs.flatten)) apart _ _).symm.trans
      (TwoTerminal.specification_extends apart leftOff rightOff closed a)))

def packets (k : Nat) (f : CNF Nat) : List Profile :=
  ((TwoTerminal.endpointPairs f.distinctVars).filter fun e => e.1 != e.2).map (packet k f)

theorem packets_count (k : Nat) (f : CNF Nat) : (packets k f).length ≤ f.numVars ^ 2 := by
  rw [packets,List.length_map]
  have count : (TwoTerminal.endpointPairs f.distinctVars).length = f.numVars ^ 2 := by
    simp [TwoTerminal.endpointPairs,List.length_flatMap,List.map_const',CNF.length_distinctVars,pow_two]
  exact (List.length_filter_le _ _).trans count.le

theorem packet_mem {k : Nat} {f : CNF Nat} {q : Profile} (used : q ∈ packets k f) :
    ∃ e : Ends, e.1 ∈ f.distinctVars ∧ e.2 ∈ f.distinctVars ∧ e.1 ≠ e.2 ∧ q = packet k f e := by
  obtain ⟨e,hs,rfl⟩ := List.mem_map.mp used
  obtain ⟨seen,apart⟩ := List.mem_filter.mp hs
  obtain ⟨left,hl,found⟩ := List.mem_flatMap.mp seen
  obtain ⟨right,hr,rfl⟩ := List.mem_map.mp found
  exact ⟨(left,right),hl,hr,bne_iff_ne.mp apart,rfl⟩

def planList (k : Nat) (f : CNF Nat) : List ForcedFlood.Plan := (packets k f).map asPlan

theorem planList_exact (k : Nat) (f : CNF Nat) {q : ForcedFlood.Plan} (used : q ∈ planList k f)
    (a : Nat → Bool) : q.2.eval a = true ↔ ForcedFlood.Extends (localRows f q.1) q.1 a := by
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp used
  obtain ⟨e,_,_,apart,rfl⟩ := packet_mem h
  exact packet_exact apart a

def excludesParity (bad : List Phase) (parity : Bool) : Bool :=
  bad.contains (false,parity) && bad.contains (true,!parity)

def edgeFor (p : Profile) : Option Edge :=
  if excludesParity p.2.2 true then some (p.1.1,p.1.2,false)
  else if excludesParity p.2.2 false then some (p.1.1,p.1.2,true)
  else none

theorem edgeFor_endpoints {p : Profile} {e : Edge} (found : edgeFor p = some e) :
    e.1 = p.1.1 ∧ e.2.1 = p.1.2 := by
  unfold edgeFor at found
  split at found
  · obtain rfl := Option.some.inj found
    exact ⟨rfl,rfl⟩
  · split at found
    · obtain rfl := Option.some.inj found
      exact ⟨rfl,rfl⟩
    · contradiction

theorem edgeFor_model {p : Profile} {e : Edge} {a : Nat → Bool} (found : edgeFor p = some e)
    (model : (summary p).eval a = true) : (a e.1 ^^ a e.2.1) = e.2.2 := by
  rcases p with ⟨⟨x,y⟩,ns,kill⟩
  have permits : (a x,a y) ∉ kill := by
    intro bad
    have fail := (CNF.eval_eq_true_iff ..).mp model _
      (List.mem_map_of_mem (f := forbidden (x,y)) bad)
    rw [(forbidden_eval ..).mpr rfl] at fail
    contradiction
  unfold edgeFor at found
  split at found
  · rename_i blocked
    obtain rfl := Option.some.inj found
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp blocked
    have lo : (false,true) ∈ kill := List.contains_iff_mem.mp one
    have hi : (true,false) ∈ kill := List.contains_iff_mem.mp two
    cases hx : a x <;> cases hy : a y <;> simp_all
  · split at found
    · rename_i blocked
      obtain rfl := Option.some.inj found
      obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp blocked
      have lo : (false,false) ∈ kill := List.contains_iff_mem.mp one
      have hi : (true,true) ∈ kill := List.contains_iff_mem.mp two
      cases hx : a x <;> cases hy : a y <;> simp_all
    · contradiction

def edges (k : Nat) (f : CNF Nat) : List Edge := (packets k f).filterMap edgeFor

def framed (k : Nat) (f : CNF Nat) : CNF Nat := ForcedFlood.finish f (planList k f)

theorem framed_exact (k : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (framed k f).eval a = true ↔ ForcedFlood.Extends f
      (ForcedFlood.regions (ForcedFlood.guards (planList k f)).distinctVars (planList k f)).flatten a :=
  ForcedFlood.finish_exact (fun _ => planList_exact k f) a

theorem model_edges {k : Nat} {f : CNF Nat} {a : Nat → Bool} (h : (framed k f).eval a = true)
    {e : Edge} (he : e ∈ edges k f) : (a e.1 ^^ a e.2.1) = e.2.2 := by
  obtain ⟨p,hp,found⟩ := List.mem_filterMap.mp he
  apply edgeFor_model found
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have inPlan : asPlan p ∈ planList k f := List.mem_map_of_mem hp
  have inGuards : r ∈ ForcedFlood.guards (planList k f) :=
    List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨asPlan p,inPlan,hr⟩)
  exact (CNF.eval_eq_true_iff ..).mp h r (List.mem_append_right _ inGuards)

def prepare (k : Nat) (f : CNF Nat) : CNF Nat := HornPair.clean (HornPair.quotientWith (framed k f) (edges k f))

theorem prepare_exact (k : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (prepare k f).eval a = true ↔ ForcedFlood.Extends f
      (ForcedFlood.regions (ForcedFlood.guards (planList k f)).distinctVars (planList k f)).flatten
      (SignedPropagationSubstitution.restore (HornPair.assignmentAt (framed k f) (edges k f)) a) := by
  rw [prepare,HornPair.clean_eval,HornPair.quotientWith_lift]
  exact framed_exact k f _

theorem prepare_sat (k : Nat) (f : CNF Nat) : (prepare k f).Satisfiable ↔ f.Satisfiable := by
  simp only [prepare,CNF.Satisfiable,HornPair.clean_eval]
  apply (HornPair.quotientWith_sat (fun _ model _ used => model_edges model used)).trans
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨w,_,hit⟩ := (framed_exact k f a).mp h
    exact ⟨w,hit⟩
  · rintro ⟨w,hit⟩
    exact ⟨w,(framed_exact k f w).mpr ⟨w,fun _ _ => rfl,hit⟩⟩

private theorem summary_guard {k : Nat} {f : CNF Nat} {p : Profile} (found : p ∈ packets k f)
    {r : Clause Nat} (hr : r ∈ summary p) : r ∈ framed k f :=
  List.mem_append_right _ (List.mem_dedup.mpr (List.mem_flatMap.mpr
    ⟨asPlan p,List.mem_map_of_mem found,hr⟩))

theorem framed_names (k : Nat) (f : CNF Nat) : (framed k f).vars ⊆ f.vars := by
  intro v hv
  obtain ⟨r,hr,b,hLit⟩ := CNF.mem_vars.mp hv
  rcases List.mem_append.mp hr with outside | newRow
  · exact CNF.mem_vars.mpr ⟨r,(TwoTerminal.mem_outside.mp outside).1,b,hLit⟩
  · obtain ⟨q,hq,member⟩ := List.mem_flatMap.mp (List.mem_dedup.mp newRow)
    obtain ⟨p,pUsed,rfl⟩ := List.mem_map.mp hq
    obtain ⟨e,left,right,_,rfl⟩ := packet_mem pUsed
    have inSummary : r ∈ summary (packet k f e) := member
    obtain ⟨phase,_,rfl⟩ := List.mem_map.mp inSummary
    have port : v = e.1 ∨ v = e.2 := by
      simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hLit
      exact hLit.imp And.left And.left
    exact CNF.mem_distinctVars.mp (port.elim (fun eq => eq.symm ▸ left) (fun eq => eq.symm ▸ right))

theorem prepare_width (k : Nat) {f : CNF Nat} {w : Nat} (two : 2 ≤ w)
    (h : ∀ r ∈ f, r.length ≤ w) : ∀ r ∈ prepare k f, r.length ≤ w := by
  apply HornPair.clean_width
  apply HornPair.quotientWith_width
  intro r hr
  rcases List.mem_append.mp hr with outside | newRow
  · exact h r (TwoTerminal.mem_outside.mp outside).1
  · obtain ⟨q,hq,member⟩ := List.mem_flatMap.mp (List.mem_dedup.mp newRow)
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
    have inSummary : r ∈ summary p := member
    obtain ⟨phase,_,rfl⟩ := List.mem_map.mp inSummary
    exact two

theorem prepare_strict {k : Nat} {f : CNF Nat} {e : Edge} (edge : e ∈ edges k f) :
    (prepare k f).numVars < f.numVars := by
  obtain ⟨p,hp,found⟩ := List.mem_filterMap.mp edge
  obtain ⟨left,right⟩ := edgeFor_endpoints found
  have nonempty : p.2.2 ≠ [] := by
    intro empty
    simp [edgeFor,excludesParity,empty] at found
  obtain ⟨phase,hasPhase⟩ := List.exists_mem_of_ne_nil _ nonempty
  have row : forbidden p.1 phase ∈ framed k f := summary_guard hp (List.mem_map_of_mem hasPhase)
  have leftLive : e.1 ∈ (framed k f).vars := by
    rw [left]
    exact CNF.mem_vars.mpr ⟨_,row,!phase.1,by simp [forbidden]⟩
  have rightLive : e.2.1 ∈ (framed k f).vars := by
    rw [right]
    exact CNF.mem_vars.mpr ⟨_,row,!phase.2,by simp [forbidden]⟩
  have apart : e.1 ≠ e.2.1 := by
    obtain ⟨port,_,_,diff,rfl⟩ := packet_mem hp
    simpa [left,right,packet] using diff
  have step := HornPair.quotientWith_strict edge leftLive rightLive apart
  have sub : (framed k f).vars.toFinset ⊆ f.vars.toFinset := fun _ hv =>
    List.mem_toFinset.mpr (framed_names k f (List.mem_toFinset.mp hv))
  have clean : (prepare k f).vars.toFinset ⊆
      (HornPair.quotientWith (framed k f) (edges k f)).vars.toFinset := fun _ hv =>
    List.mem_toFinset.mpr (HornPair.clean_names _ (List.mem_toFinset.mp hv))
  exact ((Finset.card_le_card clean).trans_lt step).trans_le (Finset.card_le_card sub)

end CanonicalResidual.SemanticSupport.SignedFlood

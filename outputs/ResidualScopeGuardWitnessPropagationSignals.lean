import ResidualScopeGuardWitnessPropagationEnvelope

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Signals

open Cslib.Logic.PL Cslib.Complexity
open Envelope (Good head exterior heads lowerRules liveRules)

set_option maxHeartbeats 1200000

abbrev Trace := List Nat × List Nat
abbrev Trial := Nat × (Trace × Trace)
abbrev Catalog := Trace × List Trial
abbrev Term := Option (Literal Nat) × Bool
abbrev Table := List (Nat × Option Term)

def pin (b : Board) (l : Literal Nat) : Board :=
  (b.filter (fun r => !r.1.contains l)).map (fun r => (r.1.filter fun q => q != l.negate,r.2))

def closed (f : CNF Nat) : List Nat := HornSAT.forced f (f.numVars+1)

def trace (b : Board) : Trace := (closed (lowerRules b),closed (heads b))

def trial (b : Board) (v : Nat) : Trial := (v,trace (pin b (v,false)),trace (pin b (v,true)))

def catalog (b : Board) : Catalog := (trace b,(exterior b).distinctVars.map (trial b))

def agrees (t : Trace) (v : Nat) : Bool := t.1.contains v == t.2.contains v

def certified (t : Trial) (v : Nat) : Bool := agrees t.2.1 v && agrees t.2.2 v

def decode (t : Trial) (v : Nat) : Term :=
  let left := t.2.1.1.contains v
  let right := t.2.2.1.contains v
  if left == right then (none,left) else (some (t.1,right),false)

def select (c : Catalog) (v : Nat) : Option Term :=
  if agrees c.1 v then some (none,c.1.1.contains v) else
    (c.2.find? (fun t => certified t v)).map (fun t => decode t v)

def value (t : Term) (a : Nat → Bool) : Bool := t.1.elim t.2 (Literal.eval a)

def denials (b : Board) : Board := b.filter (fun r => !head r)

def wanted (b : Board) : List Nat := CNF.distinctVars ((denials b).map Prod.snd)

def schedule (b : Board) : Table := let c := catalog b; (wanted b).map (fun v => (v,select c v))

def lookup (t : Table) (v : Nat) : Term :=
  (((t.find? (fun row => row.1 == v)).map Prod.snd).getD none).getD (none,false)

def releases (t : Term) : Bool := t.1.isNone && !t.2

def negateTerm (t : Term) : Clause Nat := t.1.elim [] fun l => [l.negate]

def emit (t : Table) (r : Propagation.Record) : CNF Nat :=
  if r.2.any (fun l => releases (lookup t l.1)) then [] else
    [r.1 ++ r.2.flatMap (fun l => negateTerm (lookup t l.1))]

def render (p : Board × Table) : CNF Nat := (denials p.1).flatMap (emit p.2)

def ready (t : Table) : Bool := t.all fun row => row.2.isSome

def finish (p : Board × Table) : Option (CNF Nat) :=
  if ready p.2 then some (render p) else none

def project (b : Board) : Option (CNF Nat) := finish (b,schedule b)

private theorem negate_eval (l : Literal Nat) (a : Nat → Bool) : Literal.eval a l.negate = true ↔ l.eval a = false := by
  rcases l with ⟨v,s⟩
  cases s <;> cases h : a v <;> simp [Literal.eval,Std.Sat.Literal.negate,h]

theorem pin_good {b : Board} (good : Good b) (l : Literal Nat) : Good (pin b l) := by
  intro r hr
  obtain ⟨old,seen,rfl⟩ := List.mem_map.mp hr
  exact good old (List.mem_filter.mp seen).1

theorem pin_live (b : Board) (a : Nat → Bool) (l : Literal Nat) (phase : a l.1 = l.2) :
    liveRules (pin b l) a = liveRules b a := by
  have hit : l.eval a = true := (Literal.eval_eq_true_iff ..).mpr phase
  have off : Literal.eval a l.negate ≠ true := by
    intro contrary
    have fail := (negate_eval l a).mp contrary
    simp [hit] at fail
  have unchanged (c : Clause Nat) : Clause.eval a (c.filter (fun q => q != l.negate)) = c.eval a := by
    apply Bool.eq_iff_iff.mpr
    simp only [Clause.eval_eq_true_iff,List.mem_filter]
    constructor
    · rintro ⟨q,⟨hq,_⟩,sign⟩
      exact ⟨q,hq,sign⟩
    · rintro ⟨q,hq,sign⟩
      have ne : q ≠ l.negate := fun eq => off ((Literal.eval_eq_true_iff ..).mpr
        (show a l.negate.1 = l.negate.2 from eq ▸ sign))
      exact ⟨q,⟨hq,bne_iff_ne.mpr ne⟩,sign⟩
  have consRules (r : Propagation.Record) (rest : Board) : liveRules (r::rest) a =
      if head r && !r.1.eval a then r.2 :: liveRules rest a else liveRules rest a := by
    unfold liveRules
    rw [List.filter_cons]
    split <;> rfl
  induction b with
  | nil => rfl
  | cons r rest ih =>
    by_cases present : l ∈ r.1
    · have full : r.1.eval a = true := (Clause.eval_eq_true_iff ..).mpr ⟨l,present,phase⟩
      have omitted : pin (r::rest) l = pin rest l := by simp [pin,present]
      simp [omitted,consRules,full,ih]
    · have prepend : pin (r::rest) l = ((r.1.filter fun q => q != l.negate),r.2) :: pin rest l := by
        simp [pin,present]
      rw [prepend,consRules,consRules,ih]
      change (if head r && !Clause.eval a (r.1.filter (· != l.negate)) then r.2 :: liveRules rest a else liveRules rest a) = _
      rw [unchanged r.1]

theorem agrees_exact {b : Board} (good : Good b) {v : Nat} (h : agrees (trace b) v = true) (a : Nat → Bool) :
    (trace b).1.contains v = HornSAT.assignment (liveRules b a) v := by
  have lo := Envelope.assignment_mono good (Envelope.live_subset b a) (Envelope.lower_subset b a) v
  have hi := Envelope.assignment_mono good (fun _ z => z) (Envelope.live_subset b a) v
  change (trace b).1.contains v ≤ _ at lo
  change _ ≤ (trace b).2.contains v at hi
  have equal : (trace b).1.contains v = (trace b).2.contains v := beq_iff_eq.mp h
  exact le_antisymm lo (equal ▸ hi)

theorem decode_exact {b : Board} (good : Good b) {x v : Nat} (ready : certified (trial b x) v = true) (a : Nat → Bool) :
    value (decode (trial b x) v) a = HornSAT.assignment (liveRules b a) v := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ready
  have ifFalse (h : a x = false) : (trace (pin b (x,false))).1.contains v = HornSAT.assignment (liveRules b a) v :=
    (agrees_exact (pin_good good _) left a).trans (congrArg (fun f => HornSAT.assignment f v) (pin_live b a (x,false) h))
  have ifTrue (h : a x = true) : (trace (pin b (x,true))).1.contains v = HornSAT.assignment (liveRules b a) v :=
    (agrees_exact (pin_good good _) right a).trans (congrArg (fun f => HornSAT.assignment f v) (pin_live b a (x,true) h))
  let l := (trace (pin b (x,false))).1.contains v
  let r := (trace (pin b (x,true))).1.contains v
  change value (if l == r then (none,l) else (some (x,r),false)) a = _
  cases s : a x
  · rw [← ifFalse s]
    change value (if l == r then (none,l) else (some (x,r),false)) a = l
    cases l <;> cases r <;> simp [value,Literal.eval,s]
  · rw [← ifTrue s]
    change value (if l == r then (none,l) else (some (x,r),false)) a = r
    cases l <;> cases r <;> simp [value,Literal.eval,s]

theorem select_exact {b : Board} (good : Good b) {v : Nat} {t : Term}
    (chosen : select (catalog b) v = some t) (a : Nat → Bool) :
    value t a = HornSAT.assignment (liveRules b a) v := by
  unfold select at chosen
  split at chosen
  · rename_i h
    cases chosen
    exact agrees_exact good h a
  · cases pick : ((catalog b).2.find? (fun t => certified t v)) with
    | none => simp [pick] at chosen
    | some probe =>
      rw [pick] at chosen
      cases chosen
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some pick)
      exact decode_exact good (v := v) (List.find?_some (p := fun t => certified t v) pick) a

theorem select_exterior {b : Board} {v : Nat} {t : Term} {l : Literal Nat}
    (chosen : select (catalog b) v = some t) (named : t.1 = some l) : l.1 ∈ (exterior b).vars := by
  unfold select at chosen
  split at chosen
  · cases chosen
    simp at named
  · cases pick : ((catalog b).2.find? (fun t => certified t v)) with
    | none => simp [pick] at chosen
    | some probe =>
      rw [pick] at chosen
      cases chosen
      obtain ⟨x,found,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some pick)
      unfold decode at named
      dsimp only at named
      split at named
      · simp at named
      · have eq : x = l.1 := congrArg Prod.fst (Option.some.inj named)
        exact eq ▸ CNF.mem_distinctVars.mp found

theorem select_complete (b : Board) (v : Nat) : (select (catalog b) v).isSome = true ↔
    agrees (trace b) v = true ∨ ∃ x ∈ (exterior b).distinctVars, certified (trial b x) v = true := by
  by_cases h : agrees (trace b) v = true
  · simp [select,catalog,h]
  · simp [select,catalog,h,List.find?_isSome]

theorem ready_iff (b : Board) : ready (schedule b) = true ↔ ∀ v ∈ wanted b,
    agrees (trace b) v = true ∨ ∃ x ∈ (exterior b).distinctVars, certified (trial b x) v = true := by
  simp [ready,schedule,List.all_eq_true,select_complete]

theorem trial_count (b : Board) : (catalog b).2.length = (exterior b).numVars := by
  simp [catalog,CNF.length_distinctVars]

private theorem lookup_of_map (ns : List Nat) (f : Nat → Option Term) (v : Nat) (used : v ∈ ns) :
    lookup (ns.map fun u => (u,f u)) v = (f v).getD (none,false) := by
  induction ns with
  | nil => simp at used
  | cons x xs ih =>
    by_cases eq : x = v
    · subst x
      simp [lookup]
    · have tail : v ∈ xs := (List.mem_cons.mp used).resolve_left (Ne.symm eq)
      simpa [lookup,List.find?_cons,eq] using ih tail

private theorem lookup_selected {b : Board} (h : ready (schedule b) = true) {v : Nat} (seen : v ∈ wanted b) :
    ∃ t, select (catalog b) v = some t ∧ lookup (schedule b) v = t := by
  have h' : (select (catalog b) v).isSome = true := List.all_eq_true.mp h _ (List.mem_map_of_mem seen)
  rw [schedule,lookup_of_map _ _ _ seen]
  cases found : select (catalog b) v with
  | none => simp [found] at h'
  | some t => exact ⟨t,rfl,rfl⟩

private theorem schedule_exact {b : Board} (good : Good b) (h : ready (schedule b) = true)
    (a : Nat → Bool) {v : Nat} (seen : v ∈ wanted b) : value (lookup (schedule b) v) a = HornSAT.assignment (liveRules b a) v := by
  obtain ⟨t,selected,eq⟩ := lookup_selected h seen
  rw [eq]
  exact select_exact good selected a

private theorem wanted_name {b : Board} {r : Propagation.Record} (used : r ∈ denials b) {l : Literal Nat} (hl : l ∈ r.2) :
    l.1 ∈ wanted b := by
  obtain ⟨v,s⟩ := l
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r.2,List.mem_map_of_mem used,s,hl⟩)

private theorem headless {r : Propagation.Record} (quiet : head r = false) {l : Literal Nat} (seen : l ∈ r.2) : l.2 = false := by
  cases sign : l.2
  · rfl
  · have contradiction : head r = true := List.any_eq_true.mpr ⟨l,seen,sign⟩
    simp [quiet] at contradiction

private theorem interior_eval {r : Propagation.Record} {u : Nat → Bool} (quiet : head r = false) :
    r.2.eval u = true ↔ ∃ l ∈ r.2, u l.1 = false := by
  simp only [Clause.eval_eq_true_iff]
  exact exists_congr fun l => and_congr_right fun hl => by rw [headless quiet hl]

private theorem emit_eval {b : Board} {r : Propagation.Record} (used : r ∈ denials b)
    (good : Good b) (safe : ready (schedule b) = true) (a : Nat → Bool) :
    (emit (schedule b) r).eval a = true ↔ r.1.eval a = true ∨ r.2.eval (HornSAT.assignment (liveRules b a)) = true := by
  have same (l : Literal Nat) (hl : l ∈ r.2) :
      value (lookup (schedule b) l.1) a = HornSAT.assignment (liveRules b a) l.1 := by
    exact schedule_exact good safe a (wanted_name used hl)
  have quiet : head r = false := by simpa using (List.mem_filter.mp used).2
  rw [interior_eval quiet]
  unfold emit
  split
  · rename_i removed
    obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp removed
    have bit : value (lookup (schedule b) l.1) a = false := by
      cases found : lookup (schedule b) l.1 with
      | mk target flag =>
        cases target with
        | none => simpa [found,releases,value] using hit
        | some t => simp [found,releases] at hit
    exact ⟨fun _ => .inr ⟨l,hl,(same l hl).symm.trans bit⟩,fun _ => rfl⟩
  · rename_i retained
    have app (x y : Clause Nat) : Clause.eval a (x ++ y) = true ↔ x.eval a = true ∨ y.eval a = true := by
      simp only [Clause.eval_eq_true_iff,List.mem_append]
      constructor
      · rintro ⟨l,hl,hit⟩
        exact hl.elim (fun here => .inl ⟨l,here,hit⟩) (fun here => .inr ⟨l,here,hit⟩)
      · rintro (⟨l,hl,hit⟩ | ⟨l,hl,hit⟩)
        · exact ⟨l,.inl hl,hit⟩
        · exact ⟨l,.inr hl,hit⟩
    simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true,app]
    apply or_congr_right
    constructor
    · intro yes
      obtain ⟨u,hu,bit⟩ := (Clause.eval_eq_true_iff ..).mp yes
      obtain ⟨l,hl,carry⟩ := List.mem_flatMap.mp hu
      cases found : lookup (schedule b) l.1 with
      | mk known flag =>
        cases known with
        | none => simp [negateTerm,found] at carry
        | some target =>
          rw [found,negateTerm] at carry
          obtain rfl := List.mem_singleton.mp carry
          have bitValue : target.eval a = false := (negate_eval target a).mp ((Literal.eval_eq_true_iff ..).mpr bit)
          have exactValue : value (lookup (schedule b) l.1) a = false := by simpa [found,value] using bitValue
          exact ⟨l,hl,(same l hl).symm.trans exactValue⟩
    · rintro ⟨l,hl,bit⟩
      have eq := (same l hl).trans bit
      cases result : lookup (schedule b) l.1 with
      | mk target flag =>
        cases target with
        | none =>
          have released : releases (lookup (schedule b) l.1) = true := by simpa [result,releases,value] using eq
          exact (retained (List.any_eq_true.mpr ⟨l,hl,released⟩)).elim
        | some target =>
          apply (Clause.eval_eq_true_iff ..).mpr
          refine ⟨target.negate,List.mem_flatMap.mpr ⟨l,hl,by simp [negateTerm,result]⟩,?_⟩
          exact (Literal.eval_eq_true_iff ..).mp ((negate_eval target a).mpr (by simpa [result,value] using eq))

theorem render_exact {b : Board} (good : Good b) (safe : ready (schedule b) = true) (a : Nat → Bool) :
    (render (b,schedule b)).eval a = true ↔ eval b a = true := by
  rw [Envelope.live_exact good,Envelope.demands_exact]
  have collect : (render (b,schedule b)).eval a = true ↔ ∀ r ∈ denials b, (emit (schedule b) r).eval a = true := by
    rw [render,CNF.eval_flatMap_eq_true_iff]
  rw [collect]
  constructor
  · intro yes r hr quiet bad
    have known : r ∈ denials b := List.mem_filter.mpr ⟨hr,by simp [quiet]⟩
    exact ((emit_eval known good safe a).mp (yes r known)).resolve_right (by simp [bad])
  · intro yes r hr
    obtain ⟨uses,denial⟩ := List.mem_filter.mp hr
    apply (emit_eval hr good safe a).mpr
    cases on : r.2.eval (HornSAT.assignment (liveRules b a))
    · exact .inl (yes r uses (by simpa using denial) on)
    · exact .inr rfl

theorem project_exact {b : Board} {f : CNF Nat} (good : Good b) (made : project b = some f) (a : Nat → Bool) :
    f.eval a = true ↔ eval b a = true := by
  unfold project finish at made
  split at made
  · rename_i hit
    cases made
    exact render_exact good hit a
  · simp at made

theorem source_exact {p : Obligations.Input} {b : Board} {f : CNF Nat} (built : compile p = some b)
    (made : project b = some f) (a : Nat → Bool) : f.eval a = true ↔
      ∃ u : Nat → Bool, (∀ v, v ∉ p.2 → u v = a v) ∧ p.1.eval u = true :=
  (project_exact (Envelope.compile_good built) made a).trans (projection_exact built a)

theorem project_width {b : Board} {f : CNF Nat} (made : project b = some f) {k : Nat}
    (width : ∀ r ∈ b, r.1.length + r.2.length ≤ k) : ∀ c ∈ f, c.length ≤ k := by
  have flat (t : Table) (r : Clause Nat) : (r.flatMap (fun l => negateTerm (lookup t l.1))).length ≤ r.length := by
    induction r with
    | nil => simp
    | cons l ls ih =>
      have one : (negateTerm (lookup t l.1)).length ≤ 1 := by
        cases h : (lookup t l.1).1 <;> simp [negateTerm,h]
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  unfold project finish at made
  split at made
  · cases made
    intro c hc
    obtain ⟨r,hr,seen⟩ := List.mem_flatMap.mp hc
    unfold emit at seen
    split at seen
    · simp at seen
    · obtain rfl := List.mem_singleton.mp seen
      rw [List.length_append]
      exact (Nat.add_le_add_left (flat (schedule b) r.2) _).trans (width r (List.mem_filter.mp hr).1)
  · simp at made

theorem project_exterior {b : Board} {f : CNF Nat} (made : project b = some f) : f.vars ⊆ (exterior b).vars := by
  unfold project finish at made
  split at made
  · rename_i ready
    cases made
    intro v hv
    obtain ⟨r,hr,s,seen⟩ := CNF.mem_vars.mp hv
    obtain ⟨rec,hrec,written⟩ := List.mem_flatMap.mp hr
    unfold emit at written
    split at written
    · simp at written
    · obtain rfl := List.mem_singleton.mp written
      rcases List.mem_append.mp seen with fromExterior | fromInterior
      · exact CNF.mem_vars.mpr ⟨rec.1,List.mem_map_of_mem (List.mem_filter.mp hrec).1,s,fromExterior⟩
      · obtain ⟨l,hl,fromTerm⟩ := List.mem_flatMap.mp fromInterior
        obtain ⟨t,picked,read⟩ := lookup_selected ready (wanted_name hrec hl)
        rw [read,negateTerm] at fromTerm
        cases name : t.1 with
        | none => simp [name] at fromTerm
        | some q =>
          have eq : v = q.1 := congrArg Prod.fst (List.mem_singleton.mp (by simpa [name] using fromTerm : (v,s) ∈ [q.negate]))
          exact eq.symm ▸ select_exterior picked name
  · simp at made

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Signals

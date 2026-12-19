import ResidualConsequenceClosureNative

/-! Exact existential projection of an interior with two boundary names. -/
namespace CanonicalResidual.TwoTerminal

open Cslib.Logic.PL Cslib.Complexity

abbrev Ends := Nat × Nat
abbrev Names := List Nat

def touches (inside : Names) (r : Clause Nat) : Bool :=
  r.any fun l => inside.contains l.1

theorem touches_iff (inside : Names) (r : Clause Nat) :
    touches inside r = true ↔ ∃ l ∈ r, l.1 ∈ inside := by
  simp [touches, List.any_eq_true]

def localRows (f : CNF Nat) (inside : Names) : CNF Nat := f.filter (touches inside)
def outsideRows (f : CNF Nat) (inside : Names) : CNF Nat := f.filter (fun r => !touches inside r)

theorem mem_local {f : CNF Nat} {inside : Names} {r : Clause Nat} :
    r ∈ localRows f inside ↔ r ∈ f ∧ ∃ l ∈ r, l.1 ∈ inside := by
  simp [localRows, touches_iff]

theorem mem_outside {f : CNF Nat} {inside : Names} {r : Clause Nat} :
    r ∈ outsideRows f inside ↔ r ∈ f ∧ ∀ l ∈ r, l.1 ∉ inside := by
  rw [outsideRows, List.mem_filter]
  constructor
  · rintro ⟨present,miss⟩
    refine ⟨present,fun l hl hin => ?_⟩
    simp [(touches_iff inside r).mpr ⟨l,hl,hin⟩] at miss
  · rintro ⟨present,away⟩
    refine ⟨present,?_⟩
    cases hit : touches inside r
    · rfl
    · obtain ⟨l,hl,hin⟩ := (touches_iff inside r).mp hit
      exact (away l hl hin).elim

def Closed (f : CNF Nat) (boundary : Ends) (inside : Names) : Prop :=
  ∀ r ∈ localRows f inside, ∀ l ∈ r,
    l.1 ∈ inside ∨ l.1 = boundary.1 ∨ l.1 = boundary.2

def Allowed (f : CNF Nat) (k : Nat) (boundary : Ends) (inside : Names) : Prop :=
  boundary.1 ≠ boundary.2 ∧ boundary.1 ∉ inside ∧ boundary.2 ∉ inside ∧
    inside ≠ [] ∧ inside ⊆ f.distinctVars ∧ inside.length ≤ k ∧ Closed f boundary inside

def specification (f : CNF Nat) (boundary : Ends) (inside : Names) (a b : Bool) : CNF Nat :=
  ((localRows f inside).restrict boundary.1 a).restrict boundary.2 b

def bits : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

theorem bits_complete (a b : Bool) : (a,b) ∈ bits := by cases a <;> cases b <;> decide

def forbidden (boundary : Ends) (p : Bool × Bool) : Clause Nat :=
  [(boundary.1,!p.1),(boundary.2,!p.2)]

def summarizeWith (reject : CNF Nat → Bool) (f : CNF Nat) (boundary : Ends) (inside : Names) : CNF Nat :=
  (bits.filter fun p => reject (specification f boundary inside p.1 p.2)).map (forbidden boundary)

def summary (k : Nat) (f : CNF Nat) (boundary : Ends) (inside : Names) : CNF Nat :=
  (bits.filter fun p => Probe.scan k (specification f boundary inside p.1 p.2)).map (forbidden boundary)

private theorem member_vars_of_row {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f)
    {l : Literal Nat} (hl : l ∈ r) : l.1 ∈ f.distinctVars :=
  CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)

theorem specification_vars {f : CNF Nat} {boundary : Ends} {inside : Names}
    (closed : Closed f boundary inside) (a b : Bool) :
    (specification f boundary inside a b).distinctVars ⊆ inside := by
  intro v hv
  have used := CNF.mem_distinctVars.mp hv
  have noRight : v ≠ boundary.2 := by
    intro eq
    rw [eq] at used
    exact CNF.notMem_vars_restrict ((localRows f inside).restrict boundary.1 a) boundary.2 b used
  obtain ⟨q,qIn,bit,here⟩ := CNF.mem_vars.mp used
  obtain ⟨row,rowIn,_,rfl⟩ := CNF.mem_restrict.mp qIn
  have before := (List.mem_filter.mp here).1
  have usedFirst := CNF.mem_vars.mpr ⟨row,rowIn,bit,before⟩
  have noLeft : v ≠ boundary.1 := fun eq =>
    CNF.notMem_vars_restrict (localRows f inside) boundary.1 a (eq ▸ usedFirst)
  obtain ⟨orig,origIn,_,rfl⟩ := CNF.mem_restrict.mp rowIn
  exact (closed orig origIn (v,bit) (List.mem_filter.mp before).1).resolve_right fun side =>
    side.elim noLeft noRight

theorem specification_small {f : CNF Nat} {k : Nat} {boundary : Ends} {inside : Names}
    (ok : Allowed f k boundary inside) (a b : Bool) : (specification f boundary inside a b).numVars ≤ k := by
  rw [← CNF.length_distinctVars, ← List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)]
  have includeNames : (specification f boundary inside a b).distinctVars.toFinset ⊆ inside.toFinset :=
    fun _ hv => List.mem_toFinset.mpr (specification_vars ok.2.2.2.2.2.2 a b (List.mem_toFinset.mp hv))
  exact (Finset.card_le_card includeNames).trans ((List.toFinset_card_le _).trans ok.2.2.2.2.2.1)

theorem scan_false_iff_sat {f : CNF Nat} {k : Nat} (fit : f.numVars ≤ k) :
    Probe.scan k f = false ↔ f.Satisfiable := by
  constructor
  · intro declined
    by_contra no
    have trace := (Probe.trace_of_unsat f no).increase fit
    have yes := Probe.trace_scan k f trace
    simp [declined] at yes
  · intro yes
    exact Bool.eq_false_iff.mpr fun rejected => Probe.scan_sound rejected yes

private theorem row_false_iff (border : Ends) (a : Nat → Bool) (p : Bool × Bool) :
    (forbidden border p).eval a = false ↔ p = (a border.1,a border.2) := by
  obtain ⟨x,y⟩ := border
  obtain ⟨u,v⟩ := p
  cases u <;> cases v <;> cases hx : a x <;> cases hy : a y <;>
    simp [forbidden,Clause.eval_cons,Literal.eval,hx,hy]

theorem summarizeWith_eval (reject : CNF Nat → Bool) (f : CNF Nat) (border : Ends) (inside : Names)
    (a : Nat → Bool) : (summarizeWith reject f border inside).eval a = true ↔
      reject (specification f border inside (a border.1) (a border.2)) = false := by
  constructor
  · intro has
    apply Bool.eq_false_iff.mpr
    intro rejected
    have bad : forbidden border (a border.1,a border.2) ∈ summarizeWith reject f border inside :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨bits_complete _ _,rejected⟩)
    have impossible := (CNF.eval_eq_true_iff ..).mp has _ bad
    rw [(row_false_iff ..).mpr rfl] at impossible
    contradiction
  · intro declined
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨p,seen,rfl⟩ := List.mem_map.mp hr
    cases eval : (forbidden border p).eval a
    · obtain rfl := (row_false_iff ..).mp eval
      have found := (List.mem_filter.mp seen).2
      rw [declined] at found
      contradiction
    · rfl

theorem summary_eval (k : Nat) (f : CNF Nat) (border : Ends) (inside : Names) (a : Nat → Bool) :
    (summary k f border inside).eval a = true ↔
      Probe.scan k (specification f border inside (a border.1) (a border.2)) = false :=
  summarizeWith_eval _ f border inside a

private theorem eval_agreement {f : CNF Nat} {a b : Nat → Bool}
    (eq : ∀ r ∈ f, ∀ l ∈ r, a l.1 = b l.1) : f.eval a = f.eval b := by
  apply Bool.eq_iff_iff.mpr
  constructor <;> intro model <;> apply (CNF.eval_eq_true_iff ..).mpr <;> intro r hr
  · obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(eq r hr l hl).symm.trans yes⟩
  · obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(eq r hr l hl).trans yes⟩

theorem specification_extends {f : CNF Nat} {border : Ends} {inside : Names}
    (different : border.1 ≠ border.2) (left : border.1 ∉ inside) (right : border.2 ∉ inside)
    (closed : Closed f border inside) (a : Nat → Bool) :
    (specification f border inside (a border.1) (a border.2)).Satisfiable ↔
      ∃ b : Nat → Bool, (∀ v ∉ inside, b v = a v) ∧ (localRows f inside).eval b = true := by
  constructor
  · rintro ⟨w,model⟩
    unfold specification at model
    rw [CNF.eval_restrict,CNF.eval_restrict] at model
    let u := Function.update (Function.update w border.2 (a border.2)) border.1 (a border.1)
    let b (v : Nat) := if v ∈ inside then u v else a v
    refine ⟨b,fun v away => by simp [b,away],?_⟩
    have agree : ∀ r ∈ localRows f inside, ∀ l ∈ r, b l.1 = u l.1 := by
      intro r hr l hl
      rcases closed r hr l hl with within | onLeft | onRight
      · simp [b,within]
      · simp [b,onLeft,left,u]
      · simp [b,onRight,right,u,Function.update_of_ne different.symm]
    exact (eval_agreement agree).trans model
  · rintro ⟨b,agrees,model⟩
    refine ⟨b,?_⟩
    unfold specification
    rw [CNF.eval_restrict,CNF.eval_restrict,← agrees border.1 left,← agrees border.2 right,
      Function.update_eq_self,Function.update_eq_self]
    exact model

theorem summary_exact {f : CNF Nat} {k : Nat} {border : Ends} {inside : Names}
    (ok : Allowed f k border inside) (a : Nat → Bool) :
    (summary k f border inside).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ∉ inside, b v = a v) ∧ (localRows f inside).eval b = true :=
  (summary_eval _ _ _ _ a).trans ((scan_false_iff_sat (specification_small ok _ _)).trans
    (specification_extends ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.2.2.2 a))

def reduceAt (k : Nat) (f : CNF Nat) (border : Ends) (inside : Names) : CNF Nat :=
  outsideRows f inside ++ summary k f border inside

theorem combine_exact {f g : CNF Nat} {inside : Names} (a : Nat → Bool)
    (summary_iff : g.eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ∉ inside, b v = a v) ∧ (localRows f inside).eval b = true) :
    (outsideRows f inside ++ g : CNF Nat).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ∉ inside, b v = a v) ∧ f.eval b = true := by
  have outsideAgree (b : Nat → Bool) (fix : ∀ v ∉ inside, b v = a v) :
      (outsideRows f inside).eval b = (outsideRows f inside).eval a :=
    eval_agreement (fun r hr l hl => fix _ ((mem_outside.mp hr).2 l hl))
  rw [CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨outside,table⟩
    obtain ⟨b,same,loc⟩ := summary_iff.mp table
    refine ⟨b,same,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    cases hit : touches inside r
    · have present : r ∈ outsideRows f inside := List.mem_filter.mpr ⟨hr,by simp [hit]⟩
      exact (CNF.eval_eq_true_iff ..).mp ((outsideAgree b same).trans outside) r present
    · exact (CNF.eval_eq_true_iff ..).mp loc r (List.mem_filter.mpr ⟨hr,hit⟩)
  · rintro ⟨b,same,model⟩
    refine ⟨?_,summary_iff.mpr ⟨b,same,(CNF.eval_eq_true_iff ..).mpr
      (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (mem_local.mp hr).1)⟩⟩
    rw [← outsideAgree b same]
    exact (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (mem_outside.mp hr).1)

theorem reduceAt_exact {f : CNF Nat} {k : Nat} {border : Ends} {inside : Names}
    (ok : Allowed f k border inside) (a : Nat → Bool) :
    (reduceAt k f border inside).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ∉ inside, b v = a v) ∧ f.eval b = true :=
  combine_exact a (summary_exact ok a)

theorem reduceAt_sat {f : CNF Nat} {k : Nat} {border : Ends} {inside : Names}
    (ok : Allowed f k border inside) : (reduceAt k f border inside).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,holds⟩ := (reduceAt_exact ok a).mp model
    exact ⟨b,holds⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(reduceAt_exact ok a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

theorem summary_row {k : Nat} {f : CNF Nat} {border : Ends} {inside : Names} {r : Clause Nat}
    (seen : r ∈ summary k f border inside) : ∃ p, r = forbidden border p := by
  obtain ⟨p,_,eq⟩ := List.mem_map.mp seen
  exact ⟨p,eq.symm⟩

/- The component search removes the two boundary names from the primal graph.
   It uses the original rows, including tautological or repeated rows. -/
def grow (f : CNF Nat) (border : Ends) (seen : Names) : Names :=
  let neighbours := (localRows f seen).distinctVars
  f.distinctVars.filter fun v =>
    seen.contains v || ((v != border.1 && v != border.2) && neighbours.contains v)

theorem mem_grow {f : CNF Nat} {border : Ends} {seen : Names} {v : Nat} :
    v ∈ grow f border seen ↔ v ∈ f.distinctVars ∧
      (v ∈ seen ∨ ((v ≠ border.1 ∧ v ≠ border.2) ∧ v ∈ (localRows f seen).distinctVars)) := by
  simp [grow]

theorem grow_active (f : CNF Nat) (border : Ends) (seen : Names) : grow f border seen ⊆ f.distinctVars :=
  fun _ h => (mem_grow.mp h).1

theorem grow_keeps {f : CNF Nat} {border : Ends} {seen : Names} (active : seen ⊆ f.distinctVars) :
    seen ⊆ grow f border seen := fun _ h => mem_grow.mpr ⟨active h,Or.inl h⟩

theorem grow_avoids {f : CNF Nat} {border : Ends} {seen : Names}
    (away : ∀ v ∈ seen, v ≠ border.1 ∧ v ≠ border.2) :
    ∀ v ∈ grow f border seen, v ≠ border.1 ∧ v ≠ border.2 := fun v hv =>
  (mem_grow.mp hv).2.elim (away v) And.left

theorem grow_inside {f : CNF Nat} {border : Ends} {seen interior : Names}
    (closed : Closed f border interior) (within : seen ⊆ interior) : grow f border seen ⊆ interior := by
  intro v hv
  rcases (mem_grow.mp hv).2 with old | ⟨⟨left,right⟩,near⟩
  · exact within old
  · obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp near)
    obtain ⟨original,l,lit,hit⟩ := mem_local.mp hr
    have present : r ∈ localRows f interior := mem_local.mpr ⟨original,l,lit,within hit⟩
    exact (closed r present (v,b) hl).resolve_right fun h => h.elim left right

theorem closed_of_grow_subset {f : CNF Nat} {border : Ends} {seen : Names}
    (stable : grow f border seen ⊆ seen) : Closed f border seen := by
  intro r hr l hl
  by_cases left : l.1 = border.1
  · exact Or.inr (Or.inl left)
  by_cases right : l.1 = border.2
  · exact Or.inr (Or.inr right)
  exact Or.inl (stable (mem_grow.mpr ⟨member_vars_of_row (mem_local.mp hr).1 hl,
    Or.inr ⟨⟨left,right⟩,member_vars_of_row hr hl⟩⟩))

private theorem closed_congr {f : CNF Nat} {border : Ends} {first second : Names}
    (equiv : ∀ v, v ∈ first ↔ v ∈ second) (closed : Closed f border first) : Closed f border second := by
  intro r hr l hl
  obtain ⟨orig,h,hIn,hHit⟩ := mem_local.mp hr
  exact (closed r (mem_local.mpr ⟨orig,h,hIn,(equiv _).mpr hHit⟩) l hl).imp (equiv _).mp id

theorem closed_grow {f : CNF Nat} {border : Ends} {seen : Names}
    (active : seen ⊆ f.distinctVars) (closed : Closed f border seen) : Closed f border (grow f border seen) :=
  closed_congr (fun _ => ⟨fun h => grow_keeps active h,fun h => grow_inside closed (fun _ h => h) h⟩) closed

private theorem closed_iterate {f : CNF Nat} {border : Ends} {seen : Names} (fuel : Nat)
    (active : seen ⊆ f.distinctVars) (closed : Closed f border seen) :
    Closed f border ((grow f border)^[fuel] seen) := by
  induction fuel generalizing seen with
  | zero => exact closed
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    exact ih (grow_active f border seen) (closed_grow active closed)

private theorem lists_toFinset_subset {s t : Names} (h : s ⊆ t) : s.toFinset ⊆ t.toFinset :=
  fun _ hv => List.mem_toFinset.mpr (h (List.mem_toFinset.mp hv))

theorem grow_enough {f : CNF Nat} {border : Ends} {interior : Names}
    (closed : Closed f border interior) (fuel : Nat) (seen : Names) (within : seen ⊆ interior)
    (active : seen ⊆ f.distinctVars) (enough : interior.toFinset.card ≤ fuel + seen.toFinset.card) :
    Closed f border ((grow f border)^[fuel] seen) := by
  induction fuel generalizing seen with
  | zero =>
    apply closed_of_grow_subset
    have bounds := Finset.card_le_card (lists_toFinset_subset (grow_inside closed within))
    have same := Finset.eq_of_subset_of_card_le (lists_toFinset_subset (grow_keeps active))
      (show (grow f border seen).toFinset.card ≤ seen.toFinset.card by omega)
    intro v hv
    exact List.mem_toFinset.mp (same ▸ List.mem_toFinset.mpr hv)
  | succ fuel ih =>
    by_cases already : Closed f border seen
    · exact closed_iterate _ active already
    · have diff : seen.toFinset ≠ (grow f border seen).toFinset := by
        intro same
        apply already
        apply closed_of_grow_subset
        intro v hv
        exact List.mem_toFinset.mp (same.symm ▸ List.mem_toFinset.mpr hv)
      have rises := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨lists_toFinset_subset (grow_keeps active),diff⟩)
      rw [Function.iterate_succ_apply]
      exact ih _ (grow_inside closed within) (grow_active f border seen) (by omega)

def flood (k : Nat) (f : CNF Nat) (border : Ends) (seed : Nat) : Names :=
  (grow f border)^[k] [seed]

theorem flood_spec {k : Nat} {f : CNF Nat} {border : Ends} {seed : Nat}
    (active : seed ∈ f.distinctVars) (away : seed ≠ border.1 ∧ seed ≠ border.2) :
    let found := flood k f border seed
    seed ∈ found ∧ found ⊆ f.distinctVars ∧ (∀ v ∈ found, v ≠ border.1 ∧ v ≠ border.2) ∧ found.Nodup := by
  suffices all : ∀ fuel seen, seed ∈ seen → seen ⊆ f.distinctVars →
      (∀ v ∈ seen, v ≠ border.1 ∧ v ≠ border.2) → seen.Nodup →
      let found := (grow f border)^[fuel] seen
      seed ∈ found ∧ found ⊆ f.distinctVars ∧ (∀ v ∈ found, v ≠ border.1 ∧ v ≠ border.2) ∧ found.Nodup by
    exact all k [seed] (by simp) (by simpa) (by simpa) (by simp)
  intro fuel
  induction fuel with
  | zero => exact fun _ start belongs off unique => ⟨start,belongs,off,unique⟩
  | succ fuel ih =>
    intro seen start belongs off _
    simp only [Function.iterate_succ_apply]
    exact ih _ (grow_keeps belongs start) (grow_active ..) (grow_avoids off)
      ((CNF.nodup_distinctVars f).filter _)

theorem flood_least {k : Nat} {f : CNF Nat} {border : Ends} {seed : Nat} {inside : Names}
    (closed : Closed f border inside) (start : seed ∈ inside) : flood k f border seed ⊆ inside := by
  suffices all : ∀ fuel seen, seen ⊆ inside → (grow f border)^[fuel] seen ⊆ inside by
    exact all k [seed] (by simpa)
  intro fuel
  induction fuel with
  | zero => exact fun _ h => h
  | succ fuel ih =>
    intro seen h
    rw [Function.iterate_succ_apply]
    exact ih _ (grow_inside closed h)

theorem flood_allowed {k : Nat} {f : CNF Nat} {border : Ends} {seed : Nat} {inside : Names}
    (ok : Allowed f k border inside) (start : seed ∈ inside) : Allowed f k border (flood k f border seed) := by
  obtain ⟨diff,left,right,_,active,small,closed⟩ := ok
  have away : seed ≠ border.1 ∧ seed ≠ border.2 :=
    ⟨fun eq => left (eq ▸ start),fun eq => right (eq ▸ start)⟩
  obtain ⟨seedIn,used,off,unique⟩ := flood_spec (k := k) (active start) away
  have insideBound := (List.toFinset_card_le inside).trans small
  have limit : (flood k f border seed).length ≤ k := by
    rw [← List.toFinset_card_of_nodup unique]
    exact (Finset.card_le_card (lists_toFinset_subset (flood_least closed start))).trans insideBound
  refine ⟨diff,fun h => (off _ h).1 rfl,fun h => (off _ h).2 rfl,?_,used,limit,?_⟩
  · exact List.ne_nil_of_mem seedIn
  · exact grow_enough closed k [seed] (by simpa) (by simpa using active start) (by omega)

end CanonicalResidual.TwoTerminal

#print axioms CanonicalResidual.TwoTerminal.summary_exact
#print axioms CanonicalResidual.TwoTerminal.reduceAt_exact
#print axioms CanonicalResidual.TwoTerminal.flood_allowed

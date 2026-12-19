import ResidualSplitPathBinaryDomainCoverage
import ResidualProjectedPinsSharedOracleNative

/-! Decide whether one literal in a shared binary frame can pay every residual clause. -/
namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open TwoTerminal (Names)
open BranchAgreement (Lit)

abbrev Oracle := GuardImplicationTable.Oracle

def base (f : CNF Nat) : CNF Nat := f.filter fun r => decide (r.length ≤ 2)

def falsifiable (o : Oracle) (r : Clause Nat) : Bool :=
  ProjectedPins.Shared.check o (r.map Std.Sat.Literal.negate)

def pending (o : Oracle) (f : CNF Nat) : CNF Nat :=
  f.filter fun r => decide (2 < r.length) && falsifiable o r

def forces (o : Oracle) (l : Lit) (r : Clause Nat) : Bool :=
  r.any (GuardImplicationTable.precedes o l)

def paysAll (o : Oracle) (rs : CNF Nat) (l : Lit) : Bool :=
  ProjectedPins.Shared.check o [l] && rs.all (forces o l)

def choose (o : Oracle) (f rs : CNF Nat) : Option (Clause Nat) :=
  if rs.isEmpty then some [] else
    ((rs.headD [] ++ GuardImplicationTable.vertices f).find? (paysAll o rs)).map fun l => [l]

def plan (f : CNF Nat) : Option (CNF Nat) :=
  let b := base f
  let o := GuardImplicationTable.build b
  if o.1 then none
  else (choose o f (pending o f)).map fun pins => b ++ ProjectedPins.units pins

def hasSubclause (b : CNF Nat) (r : Clause Nat) : Bool :=
  b.any fun q => q.all r.contains

def unmatched (b f : CNF Nat) : CNF Nat :=
  f.filter fun r => decide (2 < r.length) && !hasSubclause b r

def cheapPlan (f : CNF Nat) : Option (CNF Nat) :=
  let b := base f
  let left := unmatched b f
  if left.isEmpty then some b
  else ((left.headD []).find? fun l => left.all (·.contains l)).map fun l => [l] :: b

def unitClash (f : CNF Nat) : Bool :=
  f.any fun r => (r.length == 1) && f.contains [(r.headD (0,false)).negate]

theorem base_width (f : CNF Nat) : ∀ r ∈ base f, r.length ≤ 2 :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

private theorem opposite (a : Nat → Bool) (l : Lit) :
    a l.negate.1 = l.negate.2 ↔ a l.1 ≠ l.2 := by
  rcases l with ⟨v,b⟩
  cases b <;> cases h : a v <;> simp [Std.Sat.Literal.negate,h]

theorem unitClash_unsat {f : CNF Nat} (hit : unitClash f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  obtain ⟨r,hr,check⟩ := List.any_eq_true.mp hit
  have ⟨size,member⟩ := Bool.and_eq_true_iff.mp check
  rcases r with _ | ⟨l,_ | ⟨q,qs⟩⟩
  · cases size
  · have known (m : Lit) (on : [m] ∈ f) : a m.1 = m.2 := by
      obtain ⟨n,hn,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model [m] on)
      rwa [List.mem_singleton.mp hn] at yes
    exact ((opposite a l).mp (known l.negate (List.contains_iff_mem.mp member))) (known l hr)
  · simp at size

theorem check_model {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) (pins : Clause Nat) :
    ProjectedPins.Shared.check (GuardImplicationTable.build f) pins = true ↔
      ∃ a : Nat → Bool, f.eval a = true ∧ ∀ l ∈ pins, a l.1 = l.2 := by
  rw [ProjectedPins.Shared.pairwise_extend width,ProjectedPins.viable_exact width]

theorem falsifiable_exact {f : CNF Nat} (width : ∀ c ∈ f, c.length ≤ 2) (r : Clause Nat) :
    falsifiable (GuardImplicationTable.build f) r = true ↔
      ∃ a, f.eval a = true ∧ r.eval a = false := by
  rw [falsifiable,check_model width]
  apply exists_congr
  intro a
  rw [List.forall_mem_map]
  simp only [opposite,Bool.eq_false_iff]
  rw [show r.eval a ≠ true ↔ ¬ ∃ l ∈ r, a l.1 = l.2 from not_congr (Clause.eval_eq_true_iff ..)]
  simp only [not_exists,not_and]

theorem pending_exact (f : CNF Nat) (r : Clause Nat) :
    r ∈ pending (GuardImplicationTable.build (base f)) f ↔
      r ∈ f ∧ 2 < r.length ∧ ∃ a, (base f).eval a = true ∧ r.eval a = false := by
  simp only [pending,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,falsifiable_exact (base_width f)]

theorem forces_sound {f : CNF Nat} (width : ∀ c ∈ f, c.length ≤ 2) {l : Lit} {r : Clause Nat}
    (check : forces (GuardImplicationTable.build f) l r = true) {a : Nat → Bool}
    (model : f.eval a = true) (selected : a l.1 = l.2) : r.eval a = true := by
  obtain ⟨m,hm,edge⟩ := List.any_eq_true.mp check
  have path := (GuardImplicationTable.precedes_exact width l m).mp edge
  exact (Clause.eval_eq_true_iff ..).mpr ⟨m,hm,beq_iff_eq.mp (path a model (beq_iff_eq.mpr selected))⟩

/-- Once both sides are live separately, implication of the disjunction comes from one literal. -/
theorem forces_exact {f : CNF Nat} (width : ∀ c ∈ f, c.length ≤ 2) {l : Lit} {r : Clause Nat}
    (live : ProjectedPins.Shared.check (GuardImplicationTable.build f) [l] = true)
    (openRow : falsifiable (GuardImplicationTable.build f) r = true) :
    forces (GuardImplicationTable.build f) l r = true ↔
      ∀ a : Nat → Bool, f.eval a = true → a l.1 = l.2 → r.eval a = true := by
  constructor
  · exact fun hit _ model selected => forces_sound width hit model selected
  · intro entails
    by_contra bad
    have prior : ProjectedPins.viable f (r.map Std.Sat.Literal.negate) = true :=
      (ProjectedPins.Shared.pairwise_extend width _).symm.trans openRow
    have noSelf : ProjectedPins.Shared.compatible (GuardImplicationTable.build f) l l = true := by
      have all := (Bool.and_eq_true_iff.mp live).2
      exact List.all_eq_true.mp (List.all_eq_true.mp all l List.mem_cons_self) l List.mem_cons_self
    have joined : ProjectedPins.Shared.extend (GuardImplicationTable.build f) l (r.map Std.Sat.Literal.negate) = true := by
      refine Bool.and_eq_true_iff.mpr ⟨noSelf,List.all_eq_true.mpr ?_⟩
      intro q hq
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hq
      have no : GuardImplicationTable.precedes (GuardImplicationTable.build f) l m = false :=
        Bool.eq_false_of_not_eq_true fun hit => bad (List.any_eq_true.mpr ⟨m,hm,hit⟩)
      change !(GuardImplicationTable.precedes (GuardImplicationTable.build f) l m.negate.negate) = true
      simp [no]
    have valid := (ProjectedPins.Shared.extend_exact width prior).symm.trans joined
    obtain ⟨b,bModel,pins⟩ := (ProjectedPins.viable_exact width _).mp valid
    have yes := entails b bModel (pins l List.mem_cons_self)
    obtain ⟨m,hm,value⟩ := (Clause.eval_eq_true_iff ..).mp yes
    exact ((opposite b m).mp (pins _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm)))) value

private theorem choose_found {o : Oracle} {f rs : CNF Nat} {pins : Clause Nat}
    (hit : choose o f rs = some pins) :
    (rs = [] ∧ pins = []) ∨ ∃ l, pins = [l] ∧ paysAll o rs l = true := by
  cases rs with
  | nil => exact .inl ⟨rfl,by simpa [choose] using hit.symm⟩
  | cons r rs =>
    cases h : ((r ++ GuardImplicationTable.vertices f).find? (paysAll o (r::rs))) with
    | none => simp [choose,h] at hit
    | some l =>
      have equal : [l] = pins := by simpa [choose,h] using hit
      exact .inr ⟨l,equal.symm,List.find?_some h⟩

private theorem planned {f b : CNF Nat} (hit : plan f = some b) :
    ∃ pins : Clause Nat, b = base f ++ ProjectedPins.units pins ∧
      (GuardImplicationTable.build (base f)).1 = false ∧
      ((pending (GuardImplicationTable.build (base f)) f = [] ∧ pins = []) ∨
        ∃ l, pins = [l] ∧ paysAll (GuardImplicationTable.build (base f))
          (pending (GuardImplicationTable.build (base f)) f) l = true) := by
  let o := GuardImplicationTable.build (base f)
  cases dead : o.1 with
  | true => simp [plan,show (GuardImplicationTable.build (base f)).1 = true from dead] at hit
  | false =>
    cases h : choose o f (pending o f) with
    | none => simp [plan,show (GuardImplicationTable.build (base f)).1 = false from dead,o,h] at hit
    | some pins =>
      have body : base f ++ ProjectedPins.units pins = b := by
        simpa only [plan,show (GuardImplicationTable.build (base f)).1 = false from dead,Bool.false_eq_true,
          ite_false,show choose (GuardImplicationTable.build (base f)) f
          (pending (GuardImplicationTable.build (base f)) f) = some pins from h,Option.map_some,Option.some.injEq]
          using hit
      exact ⟨pins,body.symm,rfl,choose_found h⟩

theorem plan_succeeds (f : CNF Nat) (sat : (base f).Satisfiable)
    (cover : let o := GuardImplicationTable.build (base f)
      let rs := pending o f
      rs = [] ∨ ∃ l ∈ rs.headD [] ++ GuardImplicationTable.vertices f, paysAll o rs l = true) :
    ∃ b, plan f = some b := by
  let o := GuardImplicationTable.build (base f)
  let rs := pending o f
  have alive : o.1 = false :=
    Bool.eq_false_of_not_eq_true fun dead => (GuardImplicationTable.conflict_exact (base_width f)).mp dead sat
  have choice : ∃ p, choose o f rs = some p := by
    change rs = [] ∨ ∃ l ∈ rs.headD [] ++ GuardImplicationTable.vertices f, paysAll o rs l = true at cover
    by_cases empty : rs = []
    · exact ⟨[],by rw [empty]; rfl⟩
    · obtain ⟨l,member,pays⟩ := cover.resolve_left empty
      have nonempty : rs.isEmpty = false := by cases h : rs <;> simp_all
      cases search : (rs.headD [] ++ GuardImplicationTable.vertices f).find? (paysAll o rs) with
      | none => exact False.elim ((List.find?_eq_none.mp search l member) pays)
      | some next => exact ⟨[next],by simp only [choose,nonempty,Bool.false_eq_true,ite_false,search,Option.map_some]⟩
  obtain ⟨p,h⟩ := choice
  exact ⟨base f ++ ProjectedPins.units p,by
    change (if o.1 then none else (choose o f rs).map _) = _
    rw [alive,h]
    rfl⟩

theorem plan_binary {f b : CNF Nat} (hit : plan f = some b) : ∀ r ∈ b, r.length ≤ 2 := by
  obtain ⟨pins,rfl,_,_⟩ := planned hit
  intro r hr
  rcases List.mem_append.mp hr with baseRow | pin
  · exact base_width f r baseRow
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp pin
    simp

theorem plan_sat {f b : CNF Nat} (hit : plan f = some b) : b.Satisfiable := by
  obtain ⟨pins,rfl,live,choice⟩ := planned hit
  have sat (p : Clause Nat) (h : ProjectedPins.Shared.check (GuardImplicationTable.build (base f)) p = true) :
      (base f ++ ProjectedPins.units p).Satisfiable := by
    obtain ⟨a,model,fixes⟩ := (check_model (base_width f) p).mp h
    exact ⟨a, by simp [CNF.eval_append,model,(ProjectedPins.units_exact p a).mpr fixes]⟩
  rcases choice with ⟨_,rfl⟩ | ⟨l,rfl,check⟩
  · exact sat [] (by simp [ProjectedPins.Shared.check,live])
  · exact sat [l] (Bool.and_eq_true_iff.mp check).1

theorem plan_lifts {f b : CNF Nat} (hit : plan f = some b) (a : Nat → Bool)
    (model : b.eval a = true) : f.eval a = true := by
  obtain ⟨pins,rfl,_,choice⟩ := planned hit
  have ⟨bModel,fixed⟩ : (base f).eval a = true ∧ ∀ l ∈ pins, a l.1 = l.2 := by
    simpa only [CNF.eval_append,Bool.and_eq_true,ProjectedPins.units_exact] using model
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  by_contra absent
  by_cases small : r.length ≤ 2
  · exact absent ((CNF.eval_eq_true_iff ..).mp bModel r (List.mem_filter.mpr ⟨hr,decide_eq_true small⟩))
  have used := (pending_exact f r).mpr ⟨hr,by omega,a,bModel,by simpa using absent⟩
  rcases choice with ⟨empty,_⟩ | ⟨l,rfl,pays⟩
  · exact List.not_mem_nil (empty ▸ used)
  · have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pays).2 r used
    exact absent (forces_sound (base_width f) check bModel (fixed l List.mem_cons_self))

theorem plan_exact_sat {f b : CNF Nat} (hit : plan f = some b) : f.Satisfiable :=
  let ⟨a,model⟩ := plan_sat hit
  ⟨a,plan_lifts hit a model⟩

private theorem cheap_shape {f b : CNF Nat} (hit : cheapPlan f = some b) :
    (b = base f ∧ unmatched (base f) f = []) ∨
      ∃ l, b = [l] :: base f ∧ (unmatched (base f) f).all (·.contains l) = true := by
  let left := unmatched (base f) f
  change (if left.isEmpty then some (base f)
    else ((left.headD []).find? fun l => left.all (·.contains l)).map fun l => [l] :: base f) = _ at hit
  cases h : left with
  | nil =>
    rw [h] at hit
    exact .inl ⟨(Option.some.inj hit).symm,h⟩
  | cons r rs =>
    rw [h] at hit
    change (r.find? fun l => (r :: rs).all (·.contains l)).map (fun l => [l] :: base f) = _ at hit
    cases got : r.find? (fun l => (r :: rs).all (·.contains l)) with
    | none => rw [got] at hit; cases hit
    | some l =>
      have all := List.find?_some (p := fun l => (r :: rs).all (·.contains l)) got
      rw [got] at hit
      exact .inr ⟨l,(Option.some.inj hit).symm,by rwa [← h] at all⟩

theorem cheap_binary {f b : CNF Nat} (hit : cheapPlan f = some b) : ∀ r ∈ b, r.length ≤ 2 := by
  rcases cheap_shape hit with ⟨rfl,_⟩ | ⟨l,rfl,_⟩
  · exact base_width f
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | old
    · simp
    · exact base_width f r old

theorem cheap_lifts {f b : CNF Nat} (hit : cheapPlan f = some b) (a : Nat → Bool)
    (model : b.eval a = true) : f.eval a = true := by
  have low : (base f).eval a = true := by
    rcases cheap_shape hit with ⟨rfl,_⟩ | ⟨l,rfl,_⟩
    · exact model
    · exact (Bool.and_eq_true_iff.mp model).2
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  by_cases small : r.length ≤ 2
  · exact (CNF.eval_eq_true_iff ..).mp low r (List.mem_filter.mpr ⟨hr,decide_eq_true small⟩)
  cases h : hasSubclause (base f) r with
  | true =>
    obtain ⟨q,hq,sub⟩ := List.any_eq_true.mp h
    obtain ⟨l,hl,paid⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp low q hq)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.contains_iff_mem.mp (List.all_eq_true.mp sub l hl),paid⟩
  | false =>
    have found : r ∈ unmatched (base f) f :=
      List.mem_filter.mpr ⟨hr,by simp [h,show 2 < r.length by omega]⟩
    rcases cheap_shape hit with ⟨_,none⟩ | ⟨l,rfl,shared⟩
    · exact (List.not_mem_nil (none ▸ found)).elim
    · have yes := (CNF.eval_eq_true_iff ..).mp model [l] List.mem_cons_self
      have bit : a l.1 = l.2 := by simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using yes
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.contains_iff_mem.mp (List.all_eq_true.mp shared r found),bit⟩

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover

import ResidualBatchProjection
import ResidualObligationReduction

/-! Test shared boundary phases by projecting the resulting small
components and checking that the surviving rows follow by subsumption. -/
namespace CanonicalResidual.Phase

open Cslib Cslib.Complexity Cslib.Logic.PL Finset

def restrictPlan (f : Key) (plan : Row) : Key :=
  (f.filter fun r => Disjoint r plan).image
    fun r => r.filter fun l => l.1 ∉ Obligation.names plan

theorem mem_restrictPlan {f : Key} {plan : Row} {r : Row} :
    r ∈ restrictPlan f plan ↔ ∃ c ∈ f, Disjoint c plan ∧
      c.filter (fun l => l.1 ∉ Obligation.names plan) = r := by
  simp only [restrictPlan,Finset.mem_image,Finset.mem_filter]
  exact ⟨fun ⟨c,⟨hc,d⟩,eq⟩ => ⟨c,hc,d,eq⟩,fun ⟨c,hc,d,eq⟩ => ⟨c,⟨hc,d⟩,eq⟩⟩

theorem holds_restrictPlan (f : Key) (plan : Row) (a : Nat → Bool)
    (consistent : ¬ Tautological plan) :
    Holds a (restrictPlan f plan) ↔ Holds (Obligation.overwrite plan a) f := by
  constructor
  · intro good c present
    by_cases separate : Disjoint c plan
    · obtain ⟨l,hl,value⟩ := good _ (mem_restrictPlan.mpr ⟨c,present,separate,rfl⟩)
      obtain ⟨inc,away⟩ := Finset.mem_filter.mp hl
      exact ⟨l,inc,by simp [Obligation.overwrite,away,value]⟩
    · have overlap := Finset.not_disjoint_iff.mp separate
      obtain ⟨l,inRow,mark⟩ := overlap
      exact ⟨l,inRow,Obligation.overwrite_lit consistent mark a⟩
  · intro good r present
    obtain ⟨c,hc,separate,rfl⟩ := mem_restrictPlan.mp present
    obtain ⟨l,hl,value⟩ := good c hc
    have away : l.1 ∉ Obligation.names plan := by
      intro used
      obtain ⟨phase,mark⟩ := Obligation.mem_names.mp used
      have same : (Obligation.overwrite plan a) l.1 = phase :=
        Obligation.overwrite_lit consistent mark a
      have eq : (l.1,phase) = l := Prod.ext rfl (same.symm.trans value)
      exact Finset.disjoint_left.mp separate hl (eq ▸ mark)
    exact ⟨l,Finset.mem_filter.mpr ⟨hl,away⟩,by simpa [Obligation.overwrite,away] using value⟩

theorem vars_restrictPlan (f : Key) (plan : Row) :
    vars (restrictPlan f plan) ⊆ vars f \ Obligation.names plan := by
  intro v used
  obtain ⟨r,present,phase,lit⟩ := mem_vars.mp used
  obtain ⟨c,hc,_,rfl⟩ := mem_restrictPlan.mp present
  obtain ⟨hl,away⟩ := Finset.mem_filter.mp lit
  exact Finset.mem_sdiff.mpr ⟨mem_vars.mpr ⟨c,hc,phase,hl⟩,away⟩

def candidate (cap : Nat) (f : Key) (plan : Row) : Key :=
  Separator.compact cap (restrictPlan f plan)

def check (cap : Nat) (f : Key) (plan : Row) : Option Key :=
  let out := candidate cap f plan
  if ¬ Tautological plan ∧ Covers out f ∧ (vars out).card < (vars f).card then some out else none

theorem check_sound {cap : Nat} {f out : Key} {plan : Row}
    (cert : check cap f plan = some out) : (Sat out ↔ Sat f) ∧ (vars out).card < (vars f).card := by
  unfold check at cert
  dsimp only at cert
  split at cert
  · rename_i valid
    obtain rfl := Option.some.inj cert
    refine ⟨?_,valid.2.2⟩
    constructor
    · intro sat
      obtain ⟨a,model⟩ := (Separator.compact_sat _ _).mp sat
      exact ⟨Obligation.overwrite plan a,(holds_restrictPlan f plan a valid.1).mp model⟩
    · rintro ⟨a,model⟩
      exact ⟨a,covers_holds valid.2.1 model⟩
  · contradiction

def literals (f : Key) : List (Literal Nat) :=
  ((vars f).sort (· ≤ ·)).flatMap fun v => [(v,true),(v,false)]

theorem literal_mem {f : Key} {l : Literal Nat} : l ∈ literals f ↔ l.1 ∈ vars f := by
  rcases l with ⟨v,s⟩
  cases s <;> simp [literals,List.mem_flatMap,Finset.mem_sort,Prod.mk.injEq]

private theorem literals_length (f : Key) : (literals f).length = 2 * (vars f).card := by
  simp only [literals,List.length_flatMap]
  change (List.map (fun _ => 2) ((vars f).sort (· ≤ ·))).sum = _
  rw [List.map_const',List.sum_replicate_nat]
  simp [Nat.mul_comm]

def plans (f : Key) : List Row :=
  let signs := literals f
  (signs.map fun l => {l}) ++ signs.flatMap fun l => signs.map fun r => {l,r}

theorem plans_length (f : Key) : (plans f).length = 2 * (vars f).card + (2 * (vars f).card)^2 := by
  simp only [plans,List.length_append,List.length_map,List.length_flatMap]
  rw [List.map_const',List.sum_replicate_nat,literals_length,pow_two]

theorem plans_pair {f : Key} {l r : Literal Nat} (left : l.1 ∈ vars f) (right : r.1 ∈ vars f) :
    ({l,r} : Row) ∈ plans f :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨l,literal_mem.mpr left,List.mem_map.mpr ⟨r,literal_mem.mpr right,rfl⟩⟩)

def first (cap : Nat) (f : Key) : Option Key := (plans f).findSome? (check cap f)

theorem first_sound {cap : Nat} {f out : Key} (found : first cap f = some out) :
    (Sat out ↔ Sat f) ∧ (vars out).card < (vars f).card := by
  obtain ⟨p,_,h⟩ := List.exists_of_findSome?_eq_some found
  exact check_sound h

def run (cap : Nat) : Nat → Key → Key
  | 0, f => f
  | fuel+1, f =>
    match first cap f with
    | none => f
    | some out => run cap fuel out

theorem run_sat (cap fuel : Nat) (f : Key) : Sat (run cap fuel f) ↔ Sat f := by
  induction fuel generalizing f with
  | zero => rfl
  | succ fuel ih =>
    cases found : first cap f with
    | none => simp only [run,found]
    | some out => simpa only [run,found] using (ih out).trans (first_sound found).1

theorem run_fixed (cap fuel : Nat) (f : Key) (enough : (vars f).card ≤ fuel) :
    first cap (run cap fuel f) = none := by
  induction fuel generalizing f with
  | zero =>
    cases found : first cap f with
    | none => exact found
    | some out =>
      have strict := (first_sound found).2
      omega
  | succ fuel ih =>
    cases found : first cap f with
    | none => simp only [run,found]
    | some out =>
      have strict := (first_sound found).2
      simpa only [run,found] using ih out (by omega)

def decideWithPhases (cap : Nat) (rows : CNF Nat) : Bool :=
  (rows.all fun c => decide (c.length ≤ 3)) &&
    let key := encode (Obligation.preprocess rows)
    let h := run cap (vars key).card key
    solveWithElimination (Separator.runCuts cap (vars h).card h)

theorem decideWithPhases_correct (cap : Nat) (rows : CNF Nat) :
    decideWithPhases cap rows = true ↔ rows ∈ ThreeSAT := by
  change decideWithPhases cap rows = true ↔
    (∀ c ∈ rows, c.length ≤ 3) ∧ rows.Satisfiable
  simp only [decideWithPhases,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    solveWithElimination_correct,Separator.runCuts_sat,run_sat,sat_encode,Obligation.preprocess_sat]

end CanonicalResidual.Phase

#print axioms CanonicalResidual.Phase.holds_restrictPlan
#print axioms CanonicalResidual.Phase.check_sound
#print axioms CanonicalResidual.Phase.plans_length
#print axioms CanonicalResidual.Phase.decideWithPhases_correct

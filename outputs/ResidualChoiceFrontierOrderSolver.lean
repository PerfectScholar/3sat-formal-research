import ResidualChoiceFrontierOrderNative
import ResidualChoiceFrontierTablesExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Order

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private def Header (front : Table) (done waiting : Network) : Prop :=
  ∀ v : Nat, v ∈ front.1 ↔ v ∈ live done waiting

private theorem next_header {cap : Nat} {front t : Table} {done waiting : Network}
    (header : Header front done (t::waiting)) :
    Header (reduce cap (front,t,names waiting)) (t::done) waiting := by
  intro v
  have old : v ∈ names (t::done) ↔ v ∈ t.1 ∨ v ∈ names done := by
    simp [names]
  have subset : v ∈ names waiting → v ∈ names (t::waiting) := by
    rintro h
    obtain ⟨u,used,seen⟩ := mem_names.mp h
    exact mem_names.mpr ⟨u,List.mem_cons_of_mem _ used,seen⟩
  change v ∈ kept (front,t,names waiting) ↔ v ∈ live (t::done) waiting
  simp only [mem_kept,mem_scope,header v,mem_live,old]
  tauto

private theorem next_width {cap : Nat} {front t : Table} {done waiting : Network}
    (header : Header front done (t::waiting)) :
    (kept (front,t,names waiting)).length = (live (t::done) waiting).length := by
  have same (v : Nat) := next_header (cap := cap) header v
  exact Nat.le_antisymm
    (((List.nodup_dedup _).filter _).length_le_of_subset (fun v h => (same v).mp h))
    (((List.nodup_dedup _).filter _).length_le_of_subset (fun v h => (same v).mpr h))

private theorem collect_iff {cap : Nat} {front : Table} {done order : Network}
    (header : Header front done order) (size : front.1.length ≤ cap)
    (rank : ∀ t ∈ order,t.1.length ≤ 3) :
    (∃ result, collect cap front order = some result) ↔ Narrow cap done order := by
  induction order generalizing front done with
  | nil => exact ⟨fun _ => .nil _,fun _ => ⟨front,rfl⟩⟩
  | cons t ts ih =>
    let p : Step := (front,t,names ts)
    have width : (scope p).length ≤ cap+3 := by
      change (front.1 ++ t.1).dedup.length ≤ cap+3
      refine (List.dedup_sublist _).length_le.trans ?_
      simpa only [List.length_append] using Nat.add_le_add size (rank t List.mem_cons_self)
    have boundary : (kept p).length = (live (t::done) ts).length := next_width (cap := cap) header
    have check : permits cap p = true ↔ Width cap (t::done,ts) := by
      change (decide ((scope p).length ≤ cap+3) && decide ((kept p).length ≤ cap)) = true ↔ _
      simp [width,boundary]
    rw [collect_cons]
    change (∃ result, (step cap p).bind (fun q => collect cap q ts) = some result) ↔ _
    by_cases good : Width cap (t::done,ts)
    · have ready : (reduce cap p).1.length ≤ cap := by
        change (kept p).length ≤ cap
        rw [boundary]
        exact good
      have remaining := ih (front := reduce cap p) (done := t::done) (next_header header) ready
        (fun u used => rank u (List.mem_cons_of_mem _ used))
      simp only [step,check.mpr good,ite_true,Option.bind_some]
      exact remaining.trans ⟨fun h => .cons good h,fun h => by cases h with | cons _ rest => exact rest⟩
    · simp only [step,ite_eq_right (fun h => good (check.mp h)),Option.bind_none]
      constructor
      · rintro ⟨_,impossible⟩
        contradiction
      · intro h
        cases h with
        | cons fits _ => exact (good fits).elim

def RankThree (ts : Network) : Prop := ∀ t ∈ ts,t.1.length ≤ 3

theorem decidable_order_iff {cap : Nat} {ts : Network} (rank : RankThree ts) :
    (∃ verdict, decideTables cap ts = some verdict) ↔ Narrow cap [] ts := by
  have start : Header unit [] ts := by intro v; simp [unit,live,names]
  refine Iff.trans ?_ (collect_iff (cap := cap) start (Nat.zero_le _) rank)
  constructor
  · rintro ⟨v,hit⟩
    obtain ⟨final,accepted,_⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨final,accepted⟩
  · rintro ⟨final,hit⟩
    exact ⟨eval final (fun _ => none),by simp [decideTables,hit]⟩

def decideWidthOne (ts : Network) : Option Bool := (schedule ts).bind (decideTables 1)

private theorem sat_perm {ts us : Network} (eq : ts.Perm us) : Sat ts ↔ Sat us := by
  constructor <;> rintro ⟨a,good⟩ <;> refine ⟨a,fun t used => good t ?_⟩
  · exact eq.mem_iff.mpr used
  · exact eq.mem_iff.mp used

theorem decideWidthOne_exact {ts : Network} {verdict : Bool} (result : decideWidthOne ts = some verdict) :
    verdict = true ↔ Sat ts := by
  obtain ⟨order,found,checked⟩ := Option.bind_eq_some_iff.mp result
  exact (decideTables_exact checked).trans (sat_perm (schedule_sound found).1)

theorem decideWidthOne_total {ts : Network} (rank : RankThree ts) :
    (∃ verdict, decideWidthOne ts = some verdict) ↔ Feasible 1 ([],ts) := by
  constructor
  · rintro ⟨verdict,found⟩
    obtain ⟨order,arranged,_⟩ := Option.bind_eq_some_iff.mp found
    exact (schedule_iff ts).mp ⟨order,arranged⟩
  · intro feasible
    obtain ⟨order,arranged⟩ := schedule_complete feasible
    have ⟨same,narrow⟩ := schedule_sound arranged
    have rankOrder : RankThree order := fun t used => rank t (same.mem_iff.mp used)
    obtain ⟨b,h⟩ := (decidable_order_iff rankOrder).mpr narrow
    exact ⟨b,by simp [decideWidthOne,arranged,h]⟩

private abbrev EncTable := encPair (encList encNat) (encList (encList (encOption encBool)))
private abbrev EncNetwork := encList EncTable

theorem decideWidthOne_poly : ComputableInPolyTime decideWidthOne EncNetwork (encOption encBool) := by
  have run := (decideTables_poly 1).comp (snd EncNetwork EncNetwork)
  exact (schedule_poly.optionElimWithInput (body := fun _ ts => decideTables 1 ts) (const none) run).of_enc_eq
    (fun ts => by unfold decideWidthOne; cases schedule ts <;> rfl)

namespace Examples

private def pair (x y : Nat) : Table := ([x,y],[[none,none]])

private def pin (x : Nat) (v : Value) : Table := ([x],[[v]])

private def shuffled (last : Value) : Network :=
  [pin 2 none,pair 2 3,pin 1 none,pair 1 2,pin 3 last]

theorem interior_seed_stalls : seed ([],shuffled none) (pin 2 none) = none := by decide +kernel

theorem shuffled_path_decided :
    decideTables 1 (shuffled none) = none ∧ decideWidthOne (shuffled none) = some true ∧
      decideWidthOne (shuffled (some false)) = some false := by decide +kernel

private def fork : Network := [pair 0 1,pair 0 2,pair 0 3,pin 1 none,pin 2 none,pin 3 none]

theorem fork_has_no_width_one_order : ¬ Feasible 1 ([],fork) := by
  intro h
  obtain ⟨order,found⟩ := schedule_complete h
  have failed : schedule fork = none := by decide +kernel
  rw [failed] at found
  contradiction

theorem fork_width_two_suffices :
    decideTables 2 [pin 1 none,pair 0 1,pin 2 none,pair 0 2,pair 0 3,pin 3 none] = some true := by
  decide +kernel

private def goodStart : Table := ([0,1,2],[[none,none,none]])
private def nextTriple : Table := ([1,2,3],[[none,none,none]])
private def wrongStart : Table := pin 3 none
private def branch : State := ([pin 0 none],[wrongStart,goodStart,nextTriple])

theorem width_two_choice_can_stall :
    live branch.1 branch.2 = [0] ∧
    (∀ t ∈ branch.2, passive branch t = false) ∧
    Width 2 (move branch goodStart) ∧ Width 2 (move branch wrongStart) ∧
    Feasible 2 (move branch goodStart) ∧ ¬Feasible 2 (move branch wrongStart) := by
  have initial : live branch.1 branch.2 = [0] := by decide +kernel
  have noPassive : ∀ t ∈ branch.2, passive branch t = false := by
    intro t ht
    change t ∈ [wrongStart,goodStart,nextTriple] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl <;> decide +kernel
  refine ⟨initial,noPassive,by decide +kernel,by decide +kernel,?_,?_⟩
  · exact ⟨[nextTriple,wrongStart],by decide +kernel,
      .cons (by decide +kernel) (.cons (by decide +kernel) (.nil _))⟩
  · rintro ⟨order,perm,valid⟩
    have rest : (move branch wrongStart).2 = [goodStart,nextTriple] := by decide +kernel
    cases order with
    | nil =>
      have length := perm.length_eq
      simp [rest] at length
    | cons t ts =>
      obtain ⟨used,width,_⟩ := start_move perm valid
      rw [rest] at used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · exact (by decide +kernel : ¬Width 2 (move (move branch wrongStart) goodStart)) width
      · exact (by decide +kernel : ¬Width 2 (move (move branch wrongStart) nextTriple)) width

end Examples
end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Order

import AffineConditionalSyndromeUnitMatching
import AffineConditionalSyndromeSharedCutAdmission

namespace BooleanWitnessAlgebra.Conditional.Syndrome.MixedMatching

open Cslib Cslib.BitString CanonicalResidual.SemanticSupport

set_option maxHeartbeats 1900000

def regular (target : Bits) (row : Options) : Bool :=
  row.contains (zeroWord target) && row.all UnitMatching.singletonSupport

def ordinary (q : Instance) : Blocks := q.2.filter (regular q.1)
def exceptional (q : Instance) : Blocks := q.2.filter (fun row => !regular q.1 row)

theorem partition_perm (q : Instance) : (exceptional q ++ ordinary q).Perm q.2 := by
  let test := regular q.1
  change (q.2.filter (fun x => !test x) ++ q.2.filter test).Perm q.2
  induction q.2 with
  | nil => rfl
  | cons row rows ih =>
    cases h : test row with
    | false => simpa [h] using ih.cons row
    | true =>
      simp only [List.filter_cons,h,Bool.not_true,ite_true]
      exact List.perm_middle.trans (ih.cons row)

def remainder (target subtotal : Bits) : Bits :=
  listXor target.length [subtotal,target]

theorem ordinary_shape (q : Instance) (subtotal : Bits) :
    UnitMatching.Shape (remainder q.1 subtotal,ordinary q) := by
  have report (row : Options) (h : row ∈ ordinary q) :
      zeroWord q.1 ∈ row ∧ ∀ w ∈ row, UnitMatching.Lone w := by
    have pass := (List.mem_filter.mp h).2
    simpa only [regular,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,
      UnitMatching.singletonSupport_exact] using pass
  constructor
  · intro row used
    simpa only [zeroWord,remainder,length_listXor] using (report row used).1
  · intro w used
    obtain ⟨row,hr,hw⟩ := List.mem_flatten.mp used
    exact (report row hr).2 w hw

/-- Stop at the boundary with the ordinary blocks still available to the span tests. -/
def collectFrom (cap : Nat) (target : Bits) (ordinary : Blocks) (states : Options) :
    Blocks → Option Options
  | [] => some states
  | row :: rest => (limit cap target states row (rest ++ ordinary)).bind fun next =>
      collectFrom cap target ordinary next rest

def collect (cap : Nat) (target : Bits) (special normal : Blocks) : Option Options :=
  frontierAfter (((cap,target),special ++ normal),special.length)

private theorem collect_iterate (cap : Nat) (target : Bits) (special normal : Blocks)
    (states : Option Options) :
    (((step (cap,target))^[special.length]) (special ++ normal,states)).2 =
      states.bind (fun xs => collectFrom cap target normal xs special) := by
  induction special generalizing states with
  | nil => cases states <;> rfl
  | cons row rest ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    change (((step (cap,target))^[rest.length])
      (rest ++ normal,states.bind (fun old => limit cap target old row (rest ++ normal)))).2 = _
    rw [ih]
    cases states <;> rfl

theorem collect_eq (cap : Nat) (target : Bits) (special normal : Blocks) :
    collect cap target special normal = collectFrom cap target normal [zeroWord target] special :=
  collect_iterate cap target special normal (some [zeroWord target])

theorem collectFrom_exact {cap : Nat} {target : Bits} {normal special : Blocks}
    {states picked : Options} (hit : collectFrom cap target normal states special = some picked) :
    Feasible target picked normal ↔ Feasible target states (special ++ normal) := by
  induction special generalizing states picked with
  | nil =>
    have eq : states = picked := Option.some.inj hit
    simp [eq]
  | cons row rest ih =>
    cases h : limit cap target states row (rest ++ normal) with
    | none => simp [collectFrom,h] at hit
    | some next =>
      have go : collectFrom cap target normal next rest = some picked := by simpa [collectFrom,h] using hit
      have same := (limit_some h).1
      subst next
      exact (ih go).trans (advance_exact ..)

private theorem start_feasible (t : Bits) (bs : Blocks) :
    Feasible t [zeroWord t] bs ↔ RePair.HasSum (t,bs) := by
  unfold Feasible RePair.HasSum
  simp only [List.mem_singleton,exists_eq_left,read_zero,zero_add]
  exact ⟨fun ⟨z,hz,eq⟩ => eq ▸ hz,fun yes => ⟨_,yes,rfl⟩⟩

private theorem match_exists (q : Instance) (states : Options) :
    (states.any (fun s => ChoiceMatching.decideMatch (UnitMatching.menus (remainder q.1 s,ordinary q)))) =
      true ↔ Feasible q.1 states (ordinary q) := by
  simp only [List.any_eq_true,ChoiceMatching.decideMatch_exact,UnitMatching.menus_exact,Feasible]
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  rw [UnitMatching.owners_exact (ordinary_shape q s)]
  unfold RePair.HasSum remainder
  dsimp only
  rw [length_listXor,ofList_listXor_pair]
  constructor
  · intro yes
    refine ⟨_,yes,?_⟩
    rw [← add_assoc,FiberMass.vector_double,zero_add]
  · rintro ⟨z,reachable,done⟩
    have eq : ofList q.1.length s + ofList q.1.length q.1 = z := by
      rw [← done,← add_assoc,FiberMass.vector_double,zero_add]
    exact eq.symm ▸ reachable

def finish (q : Instance) (states : Options) : Bool :=
  states.any fun s => ChoiceMatching.decideMatch (UnitMatching.menus (remainder q.1 s,ordinary q))

def attempt (cap : Nat) (q : Instance) : Option Bool :=
  (collect cap q.1 (exceptional q) (ordinary q)).map (finish q)

theorem attempt_sound {cap : Nat} {q : Instance} {v : Bool}
    (hit : attempt cap q = some v) : v = true ↔ RePair.HasSum q := by
  unfold attempt at hit
  cases computed : collect cap q.1 (exceptional q) (ordinary q) with
  | none => simp [computed] at hit
  | some states =>
    have same : finish q states = v := by simpa [computed] using hit
    have pass := collectFrom_exact ((collect_eq cap q.1 (exceptional q) (ordinary q)).symm.trans computed)
    rw [← same,finish,match_exists,pass,start_feasible]
    unfold RePair.HasSum
    rw [CoordinateComponents.choices_perm (partition_perm q)]

def PrefixBudget (target : Bits) (done special normal : Blocks) (cap : Nat) : Prop :=
  ∀ i ≤ special.length, 2 ^ cutRank (span target.length (done ++ special.take i).flatten)
    (span target.length (special.drop i ++ normal).flatten) ≤ cap

theorem collectFrom_within {cap : Nat} {target : Bits} {done special normal : Blocks} {states : Options}
    (bound : PrefixBudget target done special normal cap)
    (formed : ∀ w ∈ states, ofList target.length w ∈ span target.length done.flatten) :
    ∃ picked, collectFrom cap target normal states special = some picked := by
  induction special generalizing done states with
  | nil => exact ⟨states,rfl⟩
  | cons row rest ih =>
    let next := advance target states row (rest ++ normal)
    have inside := next_in_prefix target done states row (rest ++ normal) formed
    have size : next.length ≤ cap := by
      have b := cut_count (advance_nodup target states row (rest ++ normal)) (fun _ => advance_width)
        (span target.length (done ++ [row]).flatten) (span target.length (rest ++ normal).flatten)
        inside (fun w used => (advance_spec.mp used).2)
      exact b.trans (by simpa using bound 1 (by simp))
    have tail : PrefixBudget target (done ++ [row]) rest normal cap := by
      intro i hi
      have b := bound (i+1) (by simpa using hi)
      simpa [List.take_succ_cons,List.drop_succ_cons,List.append_assoc] using b
    obtain ⟨w,good⟩ := ih tail inside
    have take : limit cap target states row (rest ++ normal) = some next := by simp [limit,next,size]
    exact ⟨w,by simpa [collectFrom,take] using good⟩

theorem attempt_within {cap : Nat} {q : Instance}
    (budget : PrefixBudget q.1 [] (exceptional q) (ordinary q) cap) :
    ∃ v, attempt cap q = some v := by
  obtain ⟨states,got⟩ := collectFrom_within (states := [zeroWord q.1]) budget (by
    intro w used
    obtain rfl := List.mem_singleton.mp used
    rw [read_zero]
    exact (span q.1.length []).zero_mem)
  have table := (collect_eq cap q.1 (exceptional q) (ordinary q)).trans got
  exact ⟨finish q states,by simp [attempt,table]⟩

theorem budget_of_rank {q : Instance} {k cap : Nat}
    (rank : Module.finrank Bool (span q.1.length (exceptional q).flatten) ≤ k)
    (fits : 2 ^ k ≤ cap) : PrefixBudget q.1 [] (exceptional q) (ordinary q) cap := by
  intro i hi
  let m := q.1.length
  let left := span m ((exceptional q).take i).flatten
  let right := span m (((exceptional q).drop i) ++ ordinary q).flatten
  have sub : left ⊓ right ≤ span m (exceptional q).flatten :=
    inf_le_left.trans (span_mono m ((List.take_sublist i (exceptional q)).flatten.subset))
  have bound : cutRank left right ≤ k := by
    rw [cutRank,finrank_submoduleZModIso]
    exact (Submodule.finrank_mono sub).trans rank
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) bound).trans fits

end BooleanWitnessAlgebra.Conditional.Syndrome.MixedMatching

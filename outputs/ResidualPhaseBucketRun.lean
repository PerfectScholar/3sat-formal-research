import ResidualPhaseBucketNative

/-! Charge successful shared-variable steps against the original name alphabet. -/
namespace CanonicalResidual.PhaseJoin.Bucket

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Schedule := Network × List Nat

def advance (k : Nat) (state : Option Network) (v : Nat) : Option Network :=
  state.bind fun net => step k (net,v)

def run (k : Nat) (s : Schedule) : Option Network :=
  s.2.foldl (advance k) (some s.1)

private theorem fold_none (k : Nat) (order : List Nat) :
    order.foldl (advance k) none = none := by
  induction order with
  | nil => rfl
  | cons v rest ih => exact ih

theorem run_cons (k : Nat) (net : Network) (v : Nat) (vs : List Nat) :
    run k (net,v :: vs) = (step k (net,v)).bind fun mid => run k (mid,vs) := by
  cases h : step k (net,v) <;> simp [run,advance,h,fold_none]

theorem run_names {k : Nat} {s : Schedule} {out : Network} (found : run k s = some out)
    {v : Nat} (live : v ∈ names out) : v ∈ names s.1 ∧ v ∉ s.2 := by
  obtain ⟨net,order⟩ := s
  induction order generalizing net with
  | nil =>
    have eq : net = out := Option.some.inj found
    exact ⟨eq.symm ▸ live,List.not_mem_nil⟩
  | cons pivot rest ih =>
    rw [run_cons] at found
    cases cut : step k (net,pivot) with
    | none => simp [cut] at found
    | some mid =>
      obtain ⟨before,off⟩ := ih (net := mid) (by simpa only [cut,Option.bind_some] using found)
      obtain ⟨source,other⟩ := step_names cut before
      exact ⟨source,fun seen => (List.mem_cons.mp seen).elim other off⟩

theorem run_exact {k : Nat} {s : Schedule} {out : Network} (found : run k s = some out)
    (a : Nat → Bool) :
    eval out a = true ↔ ∃ b : Nat → Bool, (∀ v, v ∉ s.2 → b v = a v) ∧ eval s.1 b = true := by
  obtain ⟨net,order⟩ := s
  induction order generalizing net a with
  | nil =>
    have eq : net = out := Option.some.inj found
    subst net
    exact ⟨fun model => ⟨a,fun _ _ => rfl,model⟩,fun ⟨b,same,model⟩ =>
      (eval_congr fun v _ => same v List.not_mem_nil).symm.trans model⟩
  | cons pivot rest ih =>
    rw [run_cons] at found
    cases cut : step k (net,pivot) with
    | none => simp [cut] at found
    | some mid =>
      have tail : run k (mid,rest) = some out := by simpa only [cut,Option.bind_some] using found
      constructor
      · intro model
        obtain ⟨c,agrees,tested⟩ := (ih (net := mid) (a := a) tail).mp model
        obtain ⟨bit,lift⟩ := (step_exact cut c).mp tested
        refine ⟨Function.update c pivot bit,fun v kept => ?_,lift⟩
        rw [Function.update_of_ne fun eq => kept (List.mem_cons.mpr (.inl eq))]
        exact agrees v fun hit => kept (List.mem_cons_of_mem _ hit)
      · rintro ⟨b,agrees,model⟩
        let c := Function.update b pivot (a pivot)
        have restores : Function.update c pivot (b pivot) = b := by
          funext v
          by_cases here : v = pivot
          · simp [here]
          · simp [c, Function.update_of_ne here]
        apply (ih (net := mid) (a := a) tail).mpr
        refine ⟨c,fun v kept => ?_,(step_exact cut c).mpr ⟨b pivot,restores.symm ▸ model⟩⟩
        by_cases here : v = pivot
        · simp [c,here]
        · change Function.update b pivot (a pivot) v = a v
          rw [Function.update_of_ne here]
          exact agrees v (fun seen => (List.mem_cons.mp seen).elim here kept)

def covers (s : Schedule) : Bool := (names s.1).all s.2.contains

def decideOnOrder (k : Nat) (s : Schedule) : Option Bool :=
  if covers s then (run k s).map (fun net => eval net (fun _ => false)) else none

theorem decideOnOrder_exact {k : Nat} {s : Schedule} {answer : Bool} (found : decideOnOrder k s = some answer) :
    answer = true ↔ ∃ a : Nat → Bool, eval s.1 a = true := by
  have checked : covers s = true := by
    by_contra failed
    simp [decideOnOrder,failed] at found
  cases h : run k s with
  | none => simp [decideOnOrder,checked,h] at found
  | some out =>
    have output : eval out (fun _ => false) = answer := by
      simpa only [decideOnOrder,checked,ite_true,h,Option.map_some,Option.some.injEq] using found
    have done : ∀ a, eval out a = eval out (fun _ => false) := fun a =>
      eval_congr fun v hit => by
        obtain ⟨before,removed⟩ := run_names h hit
        exact (removed (List.contains_iff_mem.mp (List.all_eq_true.mp checked v before))).elim
    rw [← output,run_exact h]
    constructor
    · exact fun ⟨b,_,model⟩ => ⟨b,model⟩
    · rintro ⟨a,model⟩
      have valid : eval out a = true := (run_exact h a).mpr ⟨a,fun _ _ => rfl,model⟩
      exact (run_exact h _).mp ((done a).symm.trans valid)

private abbrev encNames := encList encNat
abbrev encSchedule := encPair encNetwork encNames
private abbrev encState := encOption encNetwork

private theorem advance_poly (k : Nat) :
    ComputableInPolyTime (fun p : Option Network × Nat => advance k p.1 p.2)
      (encPair encState encNat) encState := by
  let ctx := encPair encState encNat
  have body := (step_poly k).comp'
    ((snd ctx encNetwork).prod (fst ctx encNetwork).snd')
  have execute := optionElimWithInput (body := fun (p : Option Network × Nat) runtime => step k (runtime,p.2))
    (fst encState encNat) (const none) body
  exact execute.of_enc_eq (fun ⟨state,v⟩ => by cases state <;> rfl)

theorem run_growth_native (k : Nat) :
    ComputableInPolyTime (run k) encSchedule encState ∧
      ∀ s out, run k s = some out →
        (encNetwork out).length ≤ (encNetwork s.1).length + s.2.length * growth k (alphabetSize s.1) := by
  let init := fst encNetwork encNames
  let order := snd encNetwork encNames
  let inv (s : Schedule) (taken : List Nat) (state : Option Network) :=
    ∀ net, state = some net → names net ⊆ names s.1 ∧
      (encNetwork net).length ≤ (encNetwork s.1).length + taken.length * growth k (alphabetSize s.1)
  have base (s : Schedule) : inv s [] (some s.1) := by
    intro net found
    obtain rfl := Option.some.inj found
    exact ⟨fun _ h => h,by simp⟩
  have carry (s : Schedule) (taken : List Nat) (state : Option Network) (v : Nat)
      (known : inv s taken state) : inv s (taken ++ [v]) (advance k state v) := by
    intro net found
    cases state with
    | none => simp [advance] at found
    | some prev =>
      obtain ⟨inScope,before⟩ := known prev rfl
      have cut : step k (prev,v) = some net := found
      refine ⟨fun name seen => inScope (step_names cut seen).1,?_⟩
      have after := (step_growth cut inScope).trans (Nat.add_le_add_right before _)
      simpa only [List.length_append,List.length_singleton,Nat.add_mul,Nat.one_mul,Nat.add_assoc] using after
  have scope := (names_poly.comp init).polyBounded_length
  have visits : PolyBounded (fun s => (encSchedule s).length) (fun s => s.2.length) := by
    simpa only [encUnary_apply,List.length_replicate,Function.comp_apply] using
      ((length_list encNat).comp order).polyBounded_length
  have adds : PolyBounded (fun s => (encSchedule s).length) (fun s => growth k (alphabetSize s.1)) := by
    simpa only [growth_affine,alphabetSize,Function.comp_apply] using
      (((PolyBounded.const (32 * 2^k * k)).mul scope).add (PolyBounded.const (4*2^k*(10*k+1)+5)))
  have bound := (init.polyBounded_length.add (visits.mul adds)).add (PolyBounded.const 1)
  obtain ⟨poly,finished⟩ := foldl_spec (encL := encNames) (step := advance k)
    order ((optionSome encNetwork).comp init) (advance_poly k) inv base
    (fun s taken state v _ kept => carry s taken state v kept) bound (by
      intro s taken state isPrefix known
      cases state with
      | none => simp
      | some net =>
        have before := (known net rfl).2
        have after := (Nat.mul_le_mul_right (growth k (alphabetSize s.1)) isPrefix.length_le)
        simp only [encOption_some,List.length_cons]
        omega)
  exact ⟨poly,fun s out found => (finished s out found).2⟩

theorem decideOnOrder_poly (k : Nat) :
    ComputableInPolyTime (decideOnOrder k) encSchedule (encOption encBool) := by
  let localInput := fst encSchedule encNat
  have coverage : ComputableInPolyTime covers encSchedule encBool :=
    allWithInput (test := fun (s : Schedule) v => s.2.contains v)
      (names_poly.comp (fst encNetwork encNames))
      (contains localInput.snd' (snd encSchedule encNat))
  have model : ComputableInPolyTime (fun net => eval net (fun _ => false)) encNetwork encBool :=
    (eval_poly.comp' (id'.prod (const ([] : List Nat)))).of_enc_eq (fun _ => rfl)
  have done := optionElimWithInput (body := fun (_ : Schedule) net => some (eval net (fun _ => false)))
    (run_growth_native k).1 (const none)
    (((optionSome encBool).comp model).comp (snd encSchedule encNetwork))
  exact (coverage.ite done (const none)).of_enc_eq (fun s => by
    unfold decideOnOrder
    cases run k s <;> rfl)

end CanonicalResidual.PhaseJoin.Bucket

#print axioms CanonicalResidual.PhaseJoin.Bucket.run_exact
#print axioms CanonicalResidual.PhaseJoin.Bucket.decideOnOrder_exact
#print axioms CanonicalResidual.PhaseJoin.Bucket.run_growth_native
#print axioms CanonicalResidual.PhaseJoin.Bucket.decideOnOrder_poly

import ResidualPhaseRectangleRun

/-! Apply bounded pivot projection between splitting rounds without multiplying storage bounds. -/
namespace CanonicalResidual.PhaseJoin.Rectangle

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def excess (net : Network) : Nat := (net.map fun f => (scope f).length - 1).sum

private theorem excess_eq (net : Network) : excess net = weight net - net.length := by
  induction net with
  | nil => rfl
  | cons f rest ih =>
    have fits := length_le_weight rest
    change (scope f).length - 1 + excess rest =
      max 1 (scope f).length + weight rest - (rest.length+1)
    rw [ih]
    omega

private theorem excess_append (a b : Network) : excess (a++b) = excess a + excess b := by
  simp [excess,List.map_append,List.sum_append]

private theorem excess_sublist {a b : Network} (h : a.Sublist b) : excess a ≤ excess b := by
  induction h with
  | slnil => rfl
  | cons f _ ih =>
    change excess _ ≤ (scope f).length-1+excess _
    omega
  | cons_cons f _ ih =>
    change (scope f).length-1+excess _ ≤ (scope f).length-1+excess _
    omega

theorem summary_scope_cap {k : Nat} {q : Bucket.Query} (fits : (Bucket.boundary q).length ≤ k) :
    (scope (Bucket.summary k q)).length ≤ k := by
  have contain : (scope (Bucket.summary k q)).toFinset ⊆ (Bucket.boundary q).toFinset :=
    fun _ h => List.mem_toFinset.mpr (Bucket.summary_names (mem_scope.mp (List.mem_toFinset.mp h)))
  have bound := (Finset.card_le_card contain).trans ((List.toFinset_card_le _).trans fits)
  have unique : (scope (Bucket.summary k q)).Nodup := CNF.nodup_distinctVars _
  rwa [List.toFinset_card_of_nodup unique] at bound

def projectStep (k : Nat) (q : Bucket.Query) : Option Network :=
  (Bucket.step k (normalize q.1,q.2)).map normalize

theorem projectStep_exact {k : Nat} {q : Bucket.Query} {out : Network} (hit : projectStep k q = some out)
    (a : Nat → Bool) : eval out a = true ↔ ∃ bit : Bool, eval q.1 (Function.update a q.2 bit) = true := by
  cases h : Bucket.step k (normalize q.1,q.2) with
  | none => simp [projectStep,h] at hit
  | some mid =>
    have eq : normalize mid = out := by simpa [projectStep,h] using hit
    rw [← eq,normalize_eval,Bucket.step_exact h]
    simp only [normalize_eval]

theorem projectStep_scope {k : Nat} {q : Bucket.Query} {out : Network} (hit : projectStep k q = some out) :
    Bucket.names out ⊆ Bucket.names q.1 := by
  cases h : Bucket.step k (normalize q.1,q.2) with
  | none => simp [projectStep,h] at hit
  | some mid =>
    have eq : normalize mid = out := by simpa [projectStep,h] using hit
    intro v seen
    have midScope := normalize_names mid (eq.symm ▸ seen)
    exact normalize_names q.1 (Bucket.step_names h midScope).1

theorem projectStep_growth {k : Nat} {q : Bucket.Query} {out seed : Network} (hit : projectStep k q = some out)
    (within : Bucket.names q.1 ⊆ Bucket.names seed) :
    resource out ≤ resource q.1 + (Bucket.growth k (Bucket.alphabetSize seed) + 5*k) := by
  cases h : Bucket.step k (normalize q.1,q.2) with
  | none => simp [projectStep,h] at hit
  | some mid =>
    have eq : normalize mid = out := by simpa [projectStep,h] using hit
    have cost := Bucket.step_growth (seed := seed) h (fun _ hv => within (normalize_names q.1 hv))
    change (encNetwork mid).length ≤ (encNetwork (normalize q.1)).length +
      Bucket.growth k (Bucket.alphabetSize seed) at cost
    obtain ⟨fits,midEq⟩ := Bucket.step_spec h
    have retained : excess (Bucket.untouched (normalize q.1,q.2)) ≤ excess (normalize q.1) :=
      excess_sublist List.filter_sublist
    have cap := summary_scope_cap fits
    have nextExcess : excess mid ≤ excess (normalize q.1) + k := by
      rw [midEq,excess_append]
      change excess (Bucket.untouched (normalize q.1,q.2)) +
        ((scope (Bucket.summary k (normalize q.1,q.2))).length-1+0) ≤ _
      omega
    have nextCost : resource mid ≤ resource (normalize q.1) + (Bucket.growth k (Bucket.alphabetSize seed) + 5*k) := by
      unfold resource
      rw [← excess_eq mid,← excess_eq (normalize q.1)]
      omega
    rw [← eq]
    exact (normalize_resource mid).trans (nextCost.trans
      (Nat.add_le_add_right (normalize_resource q.1) _))

theorem projectStep_poly (k : Nat) :
    ComputableInPolyTime (projectStep k) Bucket.encQuery (encOption encNetwork) := by
  let q := (normalize_poly.comp (fst encNetwork encNat)).prod (snd encNetwork encNat)
  have applied := (Bucket.step_poly k).comp q
  have body := ((optionSome encNetwork).comp normalize_poly).comp (snd Bucket.encQuery encNetwork)
  refine (optionElimWithInput (body := fun _ mid => some (normalize mid)) applied (const none) body).of_enc_eq ?_
  intro p
  change (encOption encNetwork) (projectStep k p) =
    (encOption encNetwork) ((Bucket.step k (normalize p.1,p.2)).elim none (fun mid => some (normalize mid)))
  unfold projectStep
  cases Bucket.step k (normalize p.1,p.2) <;> rfl

def chain (k : Nat) : Network → List Nat → Option Network
  | net, [] => some net
  | net, v::vs => (projectStep k (net,v)).bind fun mid => chain k mid vs

theorem chain_growth {k : Nat} {net out : Network} {order : List Nat} (hit : chain k net order = some out) :
    resource out ≤ resource net + order.length*(Bucket.growth k (Bucket.alphabetSize net)+5*k) := by
  suffices bound : ∀ (seed : Network), Bucket.names net ⊆ Bucket.names seed →
      resource out ≤ resource net + order.length*(Bucket.growth k (Bucket.alphabetSize seed)+5*k) by
    exact bound net (fun _ h => h)
  induction order generalizing net with
  | nil =>
    have eq : net = out := Option.some.inj hit
    simp [eq]
  | cons v rest ih =>
    intro seed within
    cases h : projectStep k (net,v) with
    | none => simp [chain,h] at hit
    | some mid =>
      have suffix : chain k mid rest = some out := by simpa [chain,h] using hit
      have later := ih (net := mid) suffix seed (fun _ hh => within (projectStep_scope h hh))
      have first := projectStep_growth h within
      change resource mid ≤ resource net + (Bucket.growth k (Bucket.alphabetSize seed)+5*k) at first
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

private theorem project_append (f : Cofactor.Predicate) (xs ys : List Nat) :
    Cofactor.project f (xs++ys) = Cofactor.project (Cofactor.project f ys) xs := by
  induction xs with
  | nil => rfl
  | cons v rest ih => simp only [List.cons_append,Cofactor.project,ih]

theorem chain_exact {k : Nat} {net out : Network} {order : List Nat} (hit : chain k net order = some out) :
    eval out = Cofactor.project (eval net) order.reverse := by
  induction order generalizing net with
  | nil => exact congrArg eval (Option.some.inj hit).symm
  | cons v rest ih =>
    cases h : projectStep k (net,v) with
    | none => simp [chain,h] at hit
    | some mid =>
      have suffix : chain k mid rest = some out := by simpa [chain,h] using hit
      have eq : eval mid = Cofactor.eliminate (eval net) v := by
        funext a
        apply Bool.eq_iff_iff.mpr
        rw [projectStep_exact h,Cofactor.eliminate_eq]
        simp only [Cofactor.restrict,Bool.exists_bool,Bool.or_eq_true]
        exact or_comm
      rw [ih (net := mid) suffix,eq,List.reverse_cons,project_append]
      rfl

abbrev Schedule := Network × List Nat
abbrev encSchedule := encPair encNetwork encNames
private abbrev encState := encOption encNetwork

private def advance (k : Nat) (s : Option Network) (v : Nat) : Option Network :=
  s.bind fun net => projectStep k (net,v)

private theorem advance_poly (k : Nat) :
    ComputableInPolyTime (fun p : Option Network × Nat => advance k p.1 p.2) (encPair encState encNat) encState := by
  let ctx := encPair encState encNat
  have body := (projectStep_poly k).comp' ((snd ctx encNetwork).prod (fst ctx encNetwork).snd')
  have next := optionElimWithInput (body := fun (p : Option Network × Nat) net => projectStep k (net,p.2))
    (fst encState encNat) (const none) body
  exact next.of_enc_eq (fun ⟨s,v⟩ => by cases s <;> rfl)

private theorem fold_none (k : Nat) (vs : List Nat) : vs.foldl (advance k) none = none := by
  induction vs with
  | nil => rfl
  | cons v rest ih => exact ih

private theorem fold_chain (k : Nat) (net : Network) (vs : List Nat) :
    vs.foldl (advance k) (some net) = chain k net vs := by
  induction vs generalizing net with
  | nil => rfl
  | cons v rest ih =>
    cases h : projectStep k (net,v) <;> simp [chain,advance,h,fold_none,ih]

set_option maxHeartbeats 1000000 in
theorem chain_poly (k : Nat) :
    ComputableInPolyTime (fun s : Schedule => chain k s.1 s.2) encSchedule encState := by
  let init := fst encNetwork encNames
  let order := snd encNetwork encNames
  let increase (net : Network) := Bucket.growth k (Bucket.alphabetSize net) + 5*k
  let inv (s : Schedule) (taken : List Nat) (state : Option Network) := ∀ out, state = some out →
    Bucket.names out ⊆ Bucket.names s.1 ∧ resource out ≤ resource s.1 + taken.length * increase s.1
  have fuelBound : PolyBounded (fun s => (encSchedule s).length) (fun s => fuel s.1) := by
    simpa only [encUnary_apply,List.length_replicate,Function.comp_apply] using (fuel_poly.comp init).polyBounded_length
  have steps : PolyBounded (fun s => (encSchedule s).length) (fun s => s.2.length) := by
    simpa only [encUnary_apply,List.length_replicate,Function.comp_apply] using
      ((length_list encNat).comp order).polyBounded_length
  have cost : PolyBounded (fun s => (encSchedule s).length) (fun s => increase s.1) := by
    have scope := (Bucket.names_poly.comp init).polyBounded_length
    simpa only [increase,Bucket.growth_affine,Bucket.alphabetSize,Function.comp_apply] using
      ((((PolyBounded.const (32 * 2^k * k)).mul scope).add (PolyBounded.const (4*2^k*(10*k+1)+5))).add
        (PolyBounded.const (5*k)))
  have limit := ((init.polyBounded_length.add ((PolyBounded.const 5).mul fuelBound)).add (steps.mul cost)).add
    (PolyBounded.const 1)
  have poly := (foldl_spec (encL := encNames) (step := advance k) order ((optionSome encNetwork).comp init)
    (advance_poly k) inv (by
      intro s out hit
      obtain rfl := Option.some.inj hit
      exact ⟨fun _ h => h,by simp⟩) (by
      intro s taken state v _ known out hit
      cases state with
      | none => simp [advance] at hit
      | some net =>
        obtain ⟨within,before⟩ := known net rfl
        have cut : projectStep k (net,v) = some out := hit
        refine ⟨fun _ seen => within (projectStep_scope cut seen),?_⟩
        have after := (projectStep_growth cut within).trans (Nat.add_le_add_right before _)
        simpa only [List.length_append,List.length_singleton,Nat.add_mul,Nat.one_mul,Nat.add_assoc,increase] using after)
    limit (by
      intro s taken state used known
      cases state with
      | none => simp
      | some net =>
        have size := (known net rfl).2
        have full := Nat.mul_le_mul_right (increase s.1) used.length_le
        have seed := weight_le_fuel s.1
        simp only [encOption_some,List.length_cons]
        unfold resource at size
        omega)).1
  exact poly.of_enc_eq (fun s => congrArg encState (fold_chain k s.1 s.2).symm)

end CanonicalResidual.PhaseJoin.Rectangle

#print axioms CanonicalResidual.PhaseJoin.Rectangle.projectStep_exact
#print axioms CanonicalResidual.PhaseJoin.Rectangle.projectStep_growth
#print axioms CanonicalResidual.PhaseJoin.Rectangle.projectStep_poly
#print axioms CanonicalResidual.PhaseJoin.Rectangle.chain_growth
#print axioms CanonicalResidual.PhaseJoin.Rectangle.chain_exact
#print axioms CanonicalResidual.PhaseJoin.Rectangle.chain_poly

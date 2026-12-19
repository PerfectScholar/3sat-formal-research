import ResidualNAEQuadraticCliqueSymmetricPairNormalizeRead

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair

open DensePairs.SoftLock (sameEnergyCheck same_energy_check_exact)
open DensePairs.SoftLock.PairBand (endpoints)

set_option maxHeartbeats 950000

private def names (p : Key) : List Nat := [p.1,p.2]

private theorem pair_names_separate {ps : List Key} (nd : (endpoints ps).Nodup) {p q : Key}
    (hp : p ∈ ps) (hq : q ∈ ps) (apart : p ≠ q) : (names p).Disjoint (names q) := by
  have relation : ps.Pairwise (fun a b => a = b ∨ (names a).Disjoint (names b)) :=
    (List.nodup_flatMap.mp nd).2.imp Or.inr
  exact (List.Pairwise.forall_of_forall_of_flip (fun _ _ => .inl rfl) relation
    (relation.imp (fun h => h.imp Eq.symm List.Disjoint.symm)) hp hq).resolve_left apart

private theorem pair_names_distinct {ps : List Key} (nd : (endpoints ps).Nodup) {p : Key} (hp : p ∈ ps) : p.1 ≠ p.2 := by
  have localNd : (names p).Nodup := (List.nodup_flatMap.mp nd).1 p hp
  simpa [names] using localNd

private theorem name_list_used {ps : List Key} {p : Key} (hp : p ∈ ps) {x : Nat} (hx : x ∈ names p) : x ∈ endpoints ps :=
  List.mem_flatMap.mpr ⟨p,hp,hx⟩

private theorem uniform_sorted {x y : Nat} (apart : x ≠ y) (w : Int) :
    (uniformRow w (x,y)).1.1 < (uniformRow w (x,y)).1.2 := by
  unfold uniformRow edge
  split <;> dsimp only <;> omega

private theorem singleton_outside {es : List Coupling} {ps : List Key} {x : Nat} (hx : x ∈ singletons es ps) :
    x ∉ endpoints ps := by simpa using (List.mem_filter.mp hx).2

private theorem template_rows_sorted {es : List Coupling} {ps : List Key} (clean : Fixed.Canonical es)
    (nd : (endpoints ps).Nodup) : ∀ r ∈ template es ps, r.1.1 < r.1.2 := by
  intro r hr
  rcases List.mem_append.mp hr with left | right
  · rcases List.mem_append.mp left with left | mix
    · rcases List.mem_append.mp left with lock | blocks
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp lock
        exact uniform_sorted (pair_names_distinct nd hp) _
      · obtain ⟨pq,use,found⟩ := List.mem_flatMap.mp blocks
        have ⟨hp,hq⟩ := pair_members use
        have disjoint := pair_names_separate nd hp hq (pair_distinct (roster_nodup nd) use)
        have off {a b : Nat} (ha : a ∈ names pq.1) (hb : b ∈ names pq.2) : a ≠ b :=
          fun eq => List.disjoint_left.mp disjoint ha (eq ▸ hb)
        simp only [blockRows,List.mem_cons,List.mem_nil_iff,or_false] at found
        rcases found with rfl | rfl | rfl | rfl <;> exact uniform_sorted (off (by simp [names]) (by simp [names])) _
    · obtain ⟨pv,use,found⟩ := List.mem_flatMap.mp mix
      obtain ⟨p,hp,hit⟩ := List.mem_flatMap.mp use
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hit
      have off {x : Nat} (hx : x ∈ names p) : x ≠ v := fun eq => singleton_outside hv (eq ▸ name_list_used hp hx)
      simp only [mixedRows,List.mem_cons,List.mem_nil_iff,or_false] at found
      rcases found with rfl | rfl <;> exact uniform_sorted (off (by simp [names])) _
  · exact (clean.2 r (List.mem_filter.mp right).1).1

private theorem selected_edge_skip {ps : List Key} {x y u v : Nat} (hy : y ∈ endpoints ps) (hx : x ∈ endpoints ps)
    (out : v ∉ endpoints ps) : edge x y ≠ edge u v := by
  intro eq
  rcases (DensePairs.edge_matches x y u v).mp eq with ⟨_,rfl⟩ | ⟨rfl,_⟩
  · exact out hy
  · exact out hx

private theorem mixed_oriented {ps : List Key} {x y u v : Nat} (hx : x ∈ endpoints ps) (out : v ∉ endpoints ps) :
    edge x y = edge u v ↔ x = u ∧ y = v :=
  ⟨fun eq => ((DensePairs.edge_matches x y u v).mp eq).resolve_right (fun wrong => out (wrong.1 ▸ hx)),
    fun same => (DensePairs.edge_matches x y u v).mpr (.inl same)⟩

private theorem sum_mixed_pair {ps : List Key} (nd : (endpoints ps).Nodup) {p q : Key} (hp : p ∈ ps) (hq : q ∈ ps)
    (v : Nat) (out : v ∉ endpoints ps) (x : Nat) (w : Int) :
    summedWeight (mixedRows w q x) (edge p.1 v) = summedWeight (mixedRows w q x) (edge p.2 v) := by
  have ⟨q₁,q₂⟩ := endpoint_used hq
  by_cases same : q = p
  · subst q
    have ne := pair_names_distinct nd hq
    have sideA : edge p.1 x ≠ edge p.2 v := fun eq => ne ((mixed_oriented q₁ out).mp eq).1
    have sideB : edge p.2 x ≠ edge p.1 v := fun eq => ne.symm ((mixed_oriented q₂ out).mp eq).1
    by_cases same : x = v
    · subst x
      simp only [summedWeight,mixedRows,uniformRow,List.filter_cons,beq_self_eq_true,
        beq_eq_false_iff_ne.mpr sideA,beq_eq_false_iff_ne.mpr sideB,Bool.false_eq_true,ite_true,ite_false]
      rfl
    · have a : edge p.1 x ≠ edge p.1 v := fun eq => same ((mixed_oriented q₁ out).mp eq).2
      have b : edge p.2 x ≠ edge p.2 v := fun eq => same ((mixed_oriented q₂ out).mp eq).2
      simp only [summedWeight,mixedRows,uniformRow,List.filter_cons,beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b,
        beq_eq_false_iff_ne.mpr sideA,beq_eq_false_iff_ne.mpr sideB,Bool.false_eq_true,ite_false]
      rfl
  · have separate := pair_names_separate nd hq hp same
    have off {a b : Nat} (ha : a ∈ names q) (hb : b ∈ names p) : a ≠ b :=
      fun eq => List.disjoint_left.mp separate ha (eq ▸ hb)
    have blank {u : Nat} (hu : u ∈ names p) : summedWeight (mixedRows w q x) (edge u v) = 0 := by
      apply summedWeight_absent
      intro r hr eq
      simp only [mixedRows,List.mem_cons,List.mem_nil_iff,or_false] at hr
      rcases hr with rfl | rfl
      · exact off (by simp [names]) hu ((mixed_oriented q₁ out).mp eq).1
      · exact off (by simp [names]) hu ((mixed_oriented q₂ out).mp eq).1
    rw [blank (by simp [names] : p.1 ∈ names p),blank (by simp [names] : p.2 ∈ names p)]

theorem template_mixed_coefficients {es : List Coupling} {ps : List Key} (nd : (endpoints ps).Nodup)
    {p : Key} (hp : p ∈ ps) {v : Nat} (out : v ∉ endpoints ps) :
    summedWeight (template es ps) (edge p.1 v) = summedWeight (template es ps) (edge p.2 v) := by
  let locks := ps.map (fun p => uniformRow (lock es p) p)
  let blocks := (pairs ps).flatMap (fun pq => blockRows (parallel es pq.1 pq.2) (crossed es pq.1 pq.2) pq.1 pq.2)
  let emit := fun pv : Key × Nat => mixedRows (TwoClasses.lookupWeight es pv.1.1 pv.2) pv.1 pv.2
  have noLock (u : Nat) : summedWeight locks (edge u v) = 0 := by
    apply summedWeight_absent
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    have h := endpoint_used hq
    exact selected_edge_skip h.2 h.1 out
  have noBlocks (u : Nat) : summedWeight blocks (edge u v) = 0 := by
    apply summedWeight_absent
    intro r hr
    obtain ⟨pq,seen,used⟩ := List.mem_flatMap.mp hr
    obtain ⟨left,right⟩ := pair_members seen
    obtain ⟨l₁,l₂⟩ := endpoint_used left
    obtain ⟨r₁,r₂⟩ := endpoint_used right
    simp only [blockRows,List.mem_cons,List.mem_nil_iff,or_false] at used
    rcases used with rfl | rfl | rfl | rfl
    · exact selected_edge_skip r₁ l₁ out
    · exact selected_edge_skip r₂ l₁ out
    · exact selected_edge_skip r₁ l₂ out
    · exact selected_edge_skip r₂ l₂ out
  have noSingle {u : Nat} (hu : u ∈ endpoints ps) : summedWeight (singletonRows es ps) (edge u v) = 0 := by
    apply summedWeight_absent
    intro r hr eq
    obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hr).2
    have h₁ : r.1.1 ∉ endpoints ps := by simpa using first
    have h₂ : r.1.2 ∉ endpoints ps := by simpa using second
    have key : edge u v = (r.1.1,r.1.2) := eq.symm
    have split : u = r.1.1 ∨ u = r.1.2 := by
      unfold edge at key
      split at key
      · exact .inl (congrArg Prod.fst key)
      · exact .inr (congrArg Prod.snd key)
    exact split.elim (fun same => h₁ (same ▸ hu)) (fun same => h₂ (same ▸ hu))
  have mixed (xs : List (Key × Nat)) (sub : ∀ pv ∈ xs, pv.1 ∈ ps) :
      summedWeight (xs.flatMap emit) (edge p.1 v) = summedWeight (xs.flatMap emit) (edge p.2 v) := by
    induction xs with
    | nil => rfl
    | cons h tail ih =>
      simp only [List.flatMap_cons,summedWeight_append]
      exact congrArg₂ (· + ·) (sum_mixed_pair nd hp (sub h List.mem_cons_self) v out h.2 _)
        (ih (fun pv seen => sub pv (List.mem_cons_of_mem _ seen)))
  have m := mixed (mixedLinks es ps) (fun pv hit => by
    obtain ⟨q,hq,seen⟩ := List.mem_flatMap.mp hit
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp seen
    exact hq)
  change summedWeight (locks++blocks++(mixedLinks es ps).flatMap emit++singletonRows es ps) (edge p.1 v) =
    summedWeight (locks++blocks++(mixedLinks es ps).flatMap emit++singletonRows es ps) (edge p.2 v)
  simp only [summedWeight_append,noLock,noBlocks,noSingle (endpoint_used hp).1,noSingle (endpoint_used hp).2,zero_add,add_zero]
  exact m

theorem mixed_mismatch_declines {e : Energy} {ps : List Key} (clean : Fixed.Canonical e.2) {p : Key} (hp : p ∈ ps)
    {v : Nat} (outside : v ∉ endpoints ps)
    (unequal : TwoClasses.lookupWeight e.2 p.1 v ≠ TwoClasses.lookupWeight e.2 p.2 v)
    (check : List Coupling → List Key → Bool) : validateWith check e ps = none := by
  unfold validateWith
  split
  next guard =>
    obtain ⟨struct,exactRows⟩ := Bool.and_eq_true_iff.mp guard
    have nd := roster_valid (Bool.and_eq_true_iff.mp struct).1
    have perm := ((same_energy_check_exact clean).mp exactRows).2
    have s₁ : p.1 ≠ v := fun eq => outside (eq ▸ (endpoint_used hp).1)
    have s₂ : p.2 ≠ v := fun eq => outside (eq ▸ (endpoint_used hp).2)
    exfalso
    apply unequal
    rw [lookup_perm perm clean.1 p.1 v,lookup_perm perm clean.1 p.2 v]
    unfold reconstructed
    rw [normalized_lookup (e := (e.1,template e.2 ps)) (template_rows_sorted clean nd) s₁,
      normalized_lookup (e := (e.1,template e.2 ps)) (template_rows_sorted clean nd) s₂]
    exact template_mixed_coefficients nd hp outside
  next => rfl

def hasMixedMismatch (es : List Coupling) (ps : List Key) : Bool :=
  let outside := singletons es ps
  ps.any fun p => outside.any fun v => TwoClasses.lookupWeight es p.1 v != TwoClasses.lookupWeight es p.2 v

private theorem lookup_live_right {es : List Coupling} {u v : Nat} (nonzero : TwoClasses.lookupWeight es u v ≠ 0) :
    v ∈ liveNames es := by
  refine Iteration.live_hit.mpr ⟨_,DensePairs.lookup_present nonzero,?_⟩
  change v = (edge u v).1 ∨ v = (edge u v).2
  unfold edge
  split <;> simp

theorem has_mixed_mismatch_iff (es : List Coupling) (ps : List Key) :
    hasMixedMismatch es ps = true ↔
      ∃ p ∈ ps, ∃ v ∉ endpoints ps, TwoClasses.lookupWeight es p.1 v ≠ TwoClasses.lookupWeight es p.2 v := by
  unfold hasMixedMismatch
  simp only [List.any_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨p,hp,v,hv,nz⟩
    exact ⟨p,hp,v,singleton_outside hv,nz⟩
  · rintro ⟨p,hp,v,out,neq⟩
    have live : v ∈ liveNames es := by
      by_cases left : TwoClasses.lookupWeight es p.1 v = 0
      · exact lookup_live_right (fun right => neq (left.trans right.symm))
      · exact lookup_live_right left
    exact ⟨p,hp,v,List.mem_filter.mpr ⟨live,by simpa using out⟩,neq⟩

def validateWithMixedCheck (check : List Coupling → List Key → Bool) (e : Energy) (ps : List Key) : Option Energy :=
  if rosterCheck ps && !hasMixedMismatch e.2 ps then validateWith check e ps else none

theorem mixed_screen_declines (check : List Coupling → List Key → Bool) {e : Energy} {ps : List Key}
    (clean : Fixed.Canonical e.2) (present : hasMixedMismatch e.2 ps = true) : validateWith check e ps = none := by
  obtain ⟨p,hp,v,out,unequal⟩ := (has_mixed_mismatch_iff e.2 ps).mp present
  exact mixed_mismatch_declines clean hp out unequal check

theorem validate_with_mixed_check_eq (check : List Coupling → List Key → Bool) {e : Energy}
    (clean : Fixed.Canonical e.2) (ps : List Key) : validateWithMixedCheck check e ps = validateWith check e ps := by
  cases roster : rosterCheck ps with
  | false => simp [validateWithMixedCheck,validateWith,roster]
  | true =>
    cases mixed : hasMixedMismatch e.2 ps with
    | false => simp [validateWithMixedCheck,roster,mixed]
    | true => simp [validateWithMixedCheck,roster,mixed,mixed_screen_declines check clean mixed]

#print axioms template_mixed_coefficients
#print axioms mixed_mismatch_declines
#print axioms has_mixed_mismatch_iff
#print axioms validate_with_mixed_check_eq

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair

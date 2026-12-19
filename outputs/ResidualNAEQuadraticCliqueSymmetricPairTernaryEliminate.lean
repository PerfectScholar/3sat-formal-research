import ResidualNAEQuadraticCliqueSymmetricPairTernaryProfile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.TernaryProfile

set_option maxHeartbeats 2500000

abbrev State := Int × List Factor

def touches (p : Nat) (r : Factor) : Bool := r.1.1 == p || r.1.2 == p

def incident (rs : List Factor) (p : Nat) : List Factor := rs.filter (touches p)

def outside (rs : List Factor) (p : Nat) : List Factor := rs.filter (fun r => !(touches p r))

def live (rs : List Factor) : List Nat := (rs.flatMap (fun r => [r.1.1,r.1.2])).eraseDups

def neighbors (on : List Factor) (p : Nat) : List Nat := (live on).filter (fun q => q != p)

def eliminate (s : State) (p : Nat) : Option State :=
  let on := incident s.2 p
  let rest := outside s.2 p
  match neighbors on p with
  | [] => some (s.1 + localMinimum on p p p 0 0,rest)
  | [x] => some (s.1,((x,x),profile on p x x)::rest)
  | [x,y] => some (s.1,((x,y),profile on p x y)::rest)
  | _ => none

def next (s : State) : Option State := (live s.2).findSome? (eliminate s)

def step (s : State) : State := (next s).getD s

def run (s : State) : State := step^[2*s.2.length] s

def minimumValue (s : State) : Option Int :=
  let r := run s
  if r.2.isEmpty then some r.1 else none

def StateCost (s : State) (a : Assignment) : Int := s.1 + total s.2 a

def Within (s : State) (t : Int) : Prop := ∃ a, StateCost s a ≤ t

theorem live_iff {rs : List Factor} {v : Nat} :
    v ∈ live rs ↔ ∃ r ∈ rs, v = r.1.1 ∨ v = r.1.2 := by
  simp [live,List.mem_flatMap]

private theorem total_eq_on {rs : List Factor} {a b : Assignment}
    (agree : ∀ i ∈ live rs, a i = b i) : total rs a = total rs b := by
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  unfold cost
  rw [agree _ (live_iff.mpr ⟨r,hr,.inl rfl⟩),agree _ (live_iff.mpr ⟨r,hr,.inr rfl⟩)]

private theorem sums_split (rs : List Factor) (p : Nat) (a : Assignment) :
    total rs a = total (incident rs p) a + total (outside rs p) a := by
  simpa only [total,incident,outside,List.map_append,List.sum_append] using
    (((List.filter_append_perm (touches p) rs).map (cost a)).sum_eq).symm

private def replace (a : Assignment) (p : Nat) (z : Spin) (i : Nat) : Spin :=
  if i = p then z else a i

private theorem replace_outside (rs : List Factor) (p : Nat) (z : Spin) (a : Assignment) :
    total (outside rs p) (replace a p z) = total (outside rs p) a := by
  apply total_eq_on
  intro i hi
  obtain ⟨r,hr,edge⟩ := live_iff.mp hi
  have avoid := (List.mem_filter.mp hr).2
  have off : i ≠ p := by
    intro same
    subst i
    rcases edge with h | h <;> simp [touches,h] at avoid
  simp [replace,off]

private theorem summary (on : List Factor) (p x y : Nat)
    (cover : ∀ i ∈ live on, i ≠ p → i = x ∨ i = y)
    (a : Assignment) :
    (localMinimum on p x y (a x) (a y) ≤ total on a) ∧
      ∃ z, total on (replace a p z) = localMinimum on p x y (a x) (a y) := by
  have same (z : Spin) : total on (pinned p x y z (a x) (a y)) = total on (replace a p z) := by
    apply total_eq_on
    intro i hi
    by_cases same : i = p
    · simp [pinned,replace,same]
    · rcases cover i hi same with rfl | rfl <;> simp [pinned,replace,same]
      exact fun h => congrArg a h.symm
  have restore : replace a p (a p) = a := by
    funext i
    by_cases h : i = p <;> simp [replace,h]
  have low := minimum_le (fun z => total on (pinned p x y z (a x) (a y))) (a p)
  have ⟨z,h⟩ := minimum_attained (fun z => total on (pinned p x y z (a x) (a y)))
  rw [same,restore] at low
  exact ⟨low,⟨z,(same z).symm.trans h⟩⟩

private theorem summary_exact (s : State) (p x y : Nat)
    (cover : ∀ i ∈ live (incident s.2 p), i ≠ p → i = x ∨ i = y) (t : Int) :
    Within s t ↔ ∃ a : Assignment,
      s.1 + localMinimum (incident s.2 p) p x y (a x) (a y) + total (outside s.2 p) a ≤ t := by
  constructor
  · rintro ⟨a,ha⟩
    have low := (summary (incident s.2 p) p x y cover a).1
    unfold StateCost at ha
    rw [sums_split s.2 p a] at ha
    exact ⟨a,by linarith only [ha,low]⟩
  · rintro ⟨a,ha⟩
    obtain ⟨z,hz⟩ := (summary (incident s.2 p) p x y cover a).2
    refine ⟨replace a p z,?_⟩
    unfold StateCost
    rw [sums_split s.2 p (replace a p z),hz,replace_outside]
    linarith only [ha]

private theorem no_neighbors (rs : List Factor) (p : Nat) (h : neighbors rs p = []) :
    ∀ i ∈ live rs, i ≠ p → False := by
  intro i hi off
  have seen : i ∈ neighbors rs p := List.mem_filter.mpr ⟨hi,by simpa using off⟩
  rwa [h,List.mem_nil_iff] at seen

private theorem pinned_vacant (rs : List Factor) (p : Nat) (u v : Spin) :
    localMinimum rs p p p u v = localMinimum rs p p p 0 0 := by
  unfold localMinimum
  congr 1
  funext z
  congr 1
  funext i
  by_cases h : i = p <;> simp [pinned,h]

theorem eliminate_exact {s r : State} {p : Nat} (found : eliminate s p = some r) (t : Int) :
    Within r t ↔ Within s t := by
  dsimp only [eliminate] at found
  split at found
  next row =>
    cases Option.some.inj found
    have cover : ∀ i ∈ live (incident s.2 p), i ≠ p → i = p ∨ i = p :=
      fun i hi off => (no_neighbors (incident s.2 p) p row i hi off).elim
    rw [summary_exact s p p p cover]
    simp only [Within,StateCost,pinned_vacant]
  next x row =>
    cases Option.some.inj found
    have cover : ∀ i ∈ live (incident s.2 p), i ≠ p → i = x ∨ i = x := by
      intro i hi off
      have seen : i ∈ neighbors (incident s.2 p) p := List.mem_filter.mpr ⟨hi,by simpa using off⟩
      simp [row] at seen
      exact .inl seen
    rw [summary_exact s p x x cover]
    simp only [Within,StateCost,total,List.map_cons,List.sum_cons,cost,profile_exact]
    exact exists_congr (fun a => by rw [add_assoc])
  next x y row =>
    cases Option.some.inj found
    have cover : ∀ i ∈ live (incident s.2 p), i ≠ p → i = x ∨ i = y := by
      intro i hi off
      have seen : i ∈ neighbors (incident s.2 p) p := List.mem_filter.mpr ⟨hi,by simpa using off⟩
      simpa [row] using seen
    rw [summary_exact s p x y cover]
    simp only [Within,StateCost,total,List.map_cons,List.sum_cons,cost,profile_exact]
    exact exists_congr (fun a => by rw [add_assoc])
  next => cases found

theorem next_spec {s r : State} (h : next s = some r) :
    ∃ p ∈ live s.2, eliminate s p = some r := by
  obtain ⟨as,p,bs,eq,step,_⟩ := List.findSome?_eq_some_iff.mp h
  refine ⟨p,?_,step⟩
  rw [eq]
  exact List.mem_append_right _ List.mem_cons_self

theorem run_exact (s : State) (t : Int) : Within (run s) t ↔ Within s t := by
  have aux (n : Nat) : Within (step^[n] s) t ↔ Within s t := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      cases h : next (step^[n] s) with
      | none => simpa only [step,h,Option.getD_none] using ih
      | some r =>
        obtain ⟨p,_,found⟩ := next_spec h
        simpa only [step,h,Option.getD_some] using (eliminate_exact found t).trans ih
  exact aux _

theorem minimum_value_exact {s : State} {m : Int} (hit : minimumValue s = some m) (t : Int) :
    Within s t ↔ m ≤ t := by
  have exactRun := run_exact s t
  dsimp only [minimumValue] at hit
  split at hit
  next empty =>
    have rows : (run s).2 = [] := List.isEmpty_iff.mp empty
    obtain rfl := Option.some.inj hit
    rw [← exactRun]
    constructor
    · rintro ⟨a,ha⟩
      simpa [StateCost,total,rows] using ha
    · intro h
      exact ⟨fun _ => 0,by simpa [StateCost,total,rows] using h⟩
  next => cases hit

#print axioms eliminate_exact
#print axioms run_exact
#print axioms minimum_value_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.TernaryProfile

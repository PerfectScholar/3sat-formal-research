import ResidualUniqueAutarky

/-! Certify a joint partial assignment using neighborhoods of nonnegative clauses. -/
namespace CanonicalResidual.GuardDiscovery

open Cslib.Logic.PL Cslib.Complexity AutarkyWidth

def positive (r : Clause Nat) : Bool := r.any Prod.snd

def spine (f : CNF Nat) : CNF Nat := f.filter positive

def adjacent (f : CNF Nat) (h v : Nat) : Bool :=
  (spine f).any fun r => CommonPivot.touches h r && CommonPivot.touches v r

def neighborhood (f : CNF Nat) (h : Nat) : List Nat :=
  f.distinctVars.filter (adjacent f h)

theorem adjacent_iff (f : CNF Nat) (h v : Nat) :
    adjacent f h v = true ↔ ∃ r ∈ f, positive r = true ∧
      (∃ l ∈ r, l.1 = h) ∧ ∃ l ∈ r, l.1 = v := by
  simp only [adjacent,spine,List.any_eq_true,List.mem_filter,Bool.and_eq_true,CommonPivot.touches_iff]
  constructor
  · rintro ⟨r,⟨hr,pos⟩,a,b⟩
    exact ⟨r,hr,pos,a,b⟩
  · rintro ⟨r,hr,pos,a,b⟩
    exact ⟨r,⟨hr,pos⟩,a,b⟩

theorem neighborhood_iff {f : CNF Nat} {h v : Nat} :
    v ∈ neighborhood f h ↔ adjacent f h v = true := by
  refine ⟨fun used => (List.mem_filter.mp used).2, fun adj => List.mem_filter.mpr ⟨?_,adj⟩⟩
  obtain ⟨r,hr,_,_,⟨⟨u,b⟩,hl,eq⟩⟩ := (adjacent_iff ..).mp adj
  change u = v at eq
  subst u
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,b,hl⟩)

def inside (names : List Nat) (r : Clause Nat) : Bool :=
  r.all fun l => names.contains l.1

theorem inside_iff (names : List Nat) (r : Clause Nat) :
    inside names r = true ↔ ∀ l ∈ r, l.1 ∈ names := by simp [inside,List.all_eq_true]

def closed (f : CNF Nat) (names : List Nat) : Bool :=
  (spine f).all fun r => !UniformAutarky.touches names r || inside names r

theorem closed_iff (f : CNF Nat) (names : List Nat) :
    closed f names = true ↔ ∀ r ∈ f, positive r = true →
      (∃ l ∈ r, l.1 ∈ names) → ∀ l ∈ r, l.1 ∈ names := by
  simp only [closed,spine,List.all_eq_true,List.mem_filter,Bool.or_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,UniformAutarky.touches_iff,inside_iff,List.mem_toFinset]
  classical
  constructor
  · intro h r hr hp hit
    exact (h r ⟨hr,hp⟩).resolve_left (fun no => no hit)
  · intro h r hr
    by_cases hit : ∃ l ∈ r, l.1 ∈ names
    · exact Or.inr (h r hr.1 hr.2 hit)
    · exact Or.inl hit

def localRows (f : CNF Nat) (names : List Nat) : CNF Nat := f.filter (inside names)

def slice (names : List Nat) (r : Clause Nat) : Clause Nat := r.filter fun l => names.contains l.1

def obligations (f : CNF Nat) (names : List Nat) : CNF Nat :=
  (f.map (slice names)).filter fun r => decide (2 ≤ r.length)

/-- A positive occurrence with the offered hub gives the nonhub value. -/
def offer (g : CNF Nat) (h : Nat) (b : Bool) (v : Nat) : Bool :=
  if v = h then b else g.any fun r => CommonPivot.touches h r && CommonPivot.hasSign v true r

abbrev Plan := List Nat × (Nat × Bool)

def test (f : CNF Nat) (p : Plan) : Bool :=
  closed f p.1 && (localRows f p.1 ++ obligations f p.1).eval (offer (localRows f p.1) p.2.1 p.2.2)

def rawPlans (f : CNF Nat) : List Plan :=
  f.distinctVars.flatMap fun h => let b := neighborhood f h; [(b,h,false),(b,h,true)]

def plans (f : CNF Nat) : List Plan := (rawPlans f).filter (test f)

theorem plan_mem {f : CNF Nat} {p : Plan} :
    p ∈ plans f ↔ ∃ h ∈ f.distinctVars, ∃ b : Bool,
      p = (neighborhood f h,h,b) ∧ test f p = true := by
  simp only [plans,List.mem_filter,rawPlans,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨⟨h,hh,rfl | rfl⟩,valid⟩
    · exact ⟨h,hh,false,rfl,valid⟩
    · exact ⟨h,hh,true,rfl,valid⟩
  · rintro ⟨h,hh,b,rfl,good⟩
    exact ⟨⟨h,hh,by cases b <;> simp⟩,good⟩

theorem plan_closed {f : CNF Nat} {p : Plan} (used : p ∈ plans f) : closed f p.1 = true := by
  have h := (List.mem_filter.mp used).2
  simp only [test,Bool.and_eq_true] at h
  exact h.1

theorem plan_model {f : CNF Nat} {p : Plan} (used : p ∈ plans f) :
    (localRows f p.1 ++ obligations f p.1).eval (offer (localRows f p.1) p.2.1 p.2.2) = true := by
  have h := (List.mem_filter.mp used).2
  simp only [test,Bool.and_eq_true] at h
  exact h.2

def pick (f : CNF Nat) (v : Nat) : Option Plan := (plans f).find? fun p => p.1.contains v

theorem pick_sound {f : CNF Nat} {v : Nat} {p : Plan} (found : pick f v = some p) :
    p ∈ plans f ∧ v ∈ p.1 :=
  ⟨List.mem_of_find?_eq_some found,List.contains_iff_mem.mp (List.find?_some
    (p := fun c : Plan => c.1.contains v) found)⟩

theorem pick_exists {f : CNF Nat} {v : Nat} {p : Plan} (hp : p ∈ plans f) (hv : v ∈ p.1) :
    ∃ q, pick f v = some q := by
  cases h : pick f v with
  | some q => exact ⟨q,rfl⟩
  | none =>
    have no := List.find?_eq_none.mp h p hp
    have missing : v ∉ p.1 := by simpa only [List.contains_iff_mem] using no
    exact (missing hv).elim

def value (f : CNF Nat) (v : Nat) : Bool :=
  match pick f v with
  | none => false
  | some p => offer (localRows f p.1) p.2.1 p.2.2 v

def marked (f : CNF Nat) : List Nat := (plans f).flatMap Prod.fst

theorem marked_iff {f : CNF Nat} {v : Nat} :
    v ∈ (marked f).toFinset ↔ ∃ p, pick f v = some p := by
  simp only [List.mem_toFinset,marked,List.mem_flatMap]
  exact ⟨fun ⟨p,used,here⟩ => pick_exists used here,fun ⟨p,h⟩ =>
    ⟨p,(pick_sound h).1,(pick_sound h).2⟩⟩

def pays (f : CNF Nat) (r : Clause Nat) : Bool :=
  r.any fun l => (marked f).contains l.1 && (value f l.1 == l.2)

def safe (f : CNF Nat) : Bool := f.all fun r => !UniformAutarky.touches (marked f) r || pays f r

theorem safe_iff (f : CNF Nat) : safe f = true ↔ Autarky f (marked f).toFinset (value f) := by
  simp only [safe,pays,Autarky,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,UniformAutarky.touches_iff,List.any_eq_true,Bool.and_eq_true,
    List.contains_iff_mem,List.mem_toFinset,beq_iff_eq]
  classical
  exact forall_congr' fun r => imp_congr_right fun _ => by rw [or_iff_not_imp_left,not_not]

def step (f : CNF Nat) : CNF Nat :=
  if safe f then UniformAutarky.erase (marked f) f else f

theorem step_sublist (f : CNF Nat) : (step f).Sublist f := by
  unfold step
  split
  · exact UniformAutarky.erase_sublist _ _
  · exact List.Sublist.refl _

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  unfold step
  split
  · exact UniformAutarky.erase_prescribed_sat ((safe_iff f).mp (by assumption))
  · rfl

def tryGuard (f : CNF Nat) : Option Bool :=
  if BinaryLookahead.widthTest f then AutarkyProfile.tryUnique (step f) else some false

theorem tryGuard_sound {f : CNF Nat} {b : Bool} (found : tryGuard f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  have width : BinaryLookahead.widthTest f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
    simp [BinaryLookahead.widthTest,List.all_eq_true]
  unfold tryGuard at found
  split at found
  · have wf := width.mp (by assumption)
    have ws : ∀ r ∈ step f, r.length ≤ 3 := fun r hr => wf r ((step_sublist f).subset hr)
    exact (AutarkyProfile.tryUnique_sound found).trans
      ((and_iff_right ws).trans ((step_sat f).trans (and_iff_right wf).symm))
  · have bad : ¬ (∀ r ∈ f, r.length ≤ 3) := fun h => (by assumption : ¬BinaryLookahead.widthTest f = true) (width.mpr h)
    have b0 : false = b := Option.some.inj found
    simp [← b0,ThreeSAT,bad]

end CanonicalResidual.GuardDiscovery

#print axioms CanonicalResidual.GuardDiscovery.step_sat
#print axioms CanonicalResidual.GuardDiscovery.tryGuard_sound

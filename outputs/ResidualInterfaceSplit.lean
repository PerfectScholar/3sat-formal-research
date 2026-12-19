import ResidualBatchSeparators

/-! Split a formula when directed local witness certificates jointly discharge all crossings. -/
namespace CanonicalResidual.InterfaceSplit

open Finset Cslib Cslib.Complexity Cslib.Logic.PL

def localKey (f : Key) (L : Finset Nat) : Key := f.filter fun r => Obligation.names r ⊆ L

theorem local_vars (f : Key) (L : Finset Nat) : vars (localKey f L) ⊆ L := by
  intro v hv
  obtain ⟨r,hr,s,hl⟩ := mem_vars.mp hv
  exact (Finset.mem_filter.mp hr).2 (Obligation.mem_names.mpr ⟨s,hl⟩)

theorem plan_vars (f : Key) : Obligation.names (SignedPlan.plan f) ⊆ vars f := by
  intro v live
  obtain ⟨s,hs⟩ := Obligation.mem_names.mp live
  obtain ⟨t,p,known,where_⟩ := SignedPlan.mem_plan.mp hs
  have wire := (SignedPlan.edge_spec.mp known).2
  rcases where_ with first | last
  · exact (show v = p.1 from congrArg Prod.fst first).symm ▸ wire.2.1
  · exact (show v = p.2 from congrArg Prod.fst last).symm ▸ wire.2.2.1

theorem checked_witness {cap : Nat} {f out : Key} {p : Row}
    (pass : Phase.check cap f p = some out) (sat : Sat out) :
    ∃ a, Holds a f ∧ ∀ l ∈ p, a l.1 = l.2 := by
  unfold Phase.check at pass
  dsimp only at pass
  split at pass
  · rename_i valid
    obtain rfl := Option.some.inj pass
    obtain ⟨a,model⟩ := (Separator.compact_sat _ _).mp sat
    exact ⟨Obligation.overwrite p a,(Phase.holds_restrictPlan _ _ _ valid.1).mp model,
      fun _ used => Obligation.overwrite_lit valid.1 used a⟩
  · contradiction

theorem out_vars {cap : Nat} {f out : Key} {p : Row} (pass : Phase.check cap f p = some out) :
    vars out ⊆ vars f := by
  unfold Phase.check at pass
  dsimp only at pass
  split at pass
  · obtain rfl := Option.some.inj pass
    exact (BatchSeparators.active_mono (Separator.compact_subset _ _)).trans
      ((Phase.vars_restrictPlan _ _).trans Finset.sdiff_subset)
  · contradiction

def CrossCovered (f : Key) (L : Finset Nat) (p q : Row) : Prop :=
  ∀ r ∈ f \ (localKey f L ∪ localKey f (vars f \ L)), ¬ Disjoint r (p ∪ q)

instance (f : Key) (L : Finset Nat) (p q : Row) : Decidable (CrossCovered f L p q) := by
  unfold CrossCovered
  infer_instance

theorem split_witness {f g h : Key} {L : Finset Nat} {p q : Row} {cap : Nat}
    (first : Phase.check cap (localKey f L) p = some g)
    (last : Phase.check cap (localKey f (vars f \ L)) q = some h)
    (pInside : Obligation.names p ⊆ L) (qInside : Obligation.names q ⊆ vars f \ L)
    (cover : CrossCovered f L p q) : Sat f ↔ Sat g ∧ Sat h := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨(Phase.check_sound first).1.mpr ⟨a,fun r hr => model r (Finset.mem_filter.mp hr).1⟩,
      (Phase.check_sound last).1.mpr ⟨a,fun r hr => model r (Finset.mem_filter.mp hr).1⟩⟩
  · rintro ⟨satG,satH⟩
    obtain ⟨a,holdsA,agreesA⟩ := checked_witness first satG
    obtain ⟨b,holdsB,agreesB⟩ := checked_witness last satH
    refine ⟨fun v => if v ∈ L then a v else b v,?_⟩
    intro r hr
    by_cases left : r ∈ localKey f L
    · obtain ⟨l,hl,eq⟩ := holdsA r left
      have here := (Finset.mem_filter.mp left).2 (Obligation.mem_names.mpr ⟨l.2,hl⟩)
      exact ⟨l,hl,by simpa [here] using eq⟩
    by_cases right : r ∈ localKey f (vars f \ L)
    · obtain ⟨l,hl,eq⟩ := holdsB r right
      have here := (Finset.mem_filter.mp right).2 (Obligation.mem_names.mpr ⟨l.2,hl⟩)
      exact ⟨l,hl,by simpa [(Finset.mem_sdiff.mp here).2] using eq⟩
    have cross : r ∈ f \ (localKey f L ∪ localKey f (vars f \ L)) :=
      Finset.mem_sdiff.mpr ⟨hr,fun joined => (Finset.mem_union.mp joined).elim left right⟩
    obtain ⟨l,hl,hits⟩ := Finset.not_disjoint_iff.mp (cover r cross)
    rcases Finset.mem_union.mp hits with mark | mark
    · have here := pInside (Obligation.mem_names.mpr ⟨l.2,mark⟩)
      exact ⟨l,hl,by simpa [here] using agreesA l mark⟩
    · have here := qInside (Obligation.mem_names.mpr ⟨l.2,mark⟩)
      exact ⟨l,hl,by simpa [(Finset.mem_sdiff.mp here).2] using agreesB l mark⟩

def cone (f : Key) (a b : Nat) (s : Bool) : Finset Nat :=
  insert a (insert b ((vars f).filter fun v => Phase.busRow a b v s ∈ f))

def seeds (f : Key) : List (Bool × (Nat × Nat)) :=
  let names := (vars f).sort (· ≤ ·)
  [false,true].flatMap fun s => names.flatMap fun a => names.map fun b => (s,a,b)

theorem seed_count (f : Key) : (seeds f).length = 2*(vars f).card^2 := by
  simp [seeds,List.length_flatMap,List.map_const',pow_two,two_mul]

def trialWith (marks : Key → Row) (cap : Nat) (f : Key) (L : Finset Nat) : Option (Key × Key) :=
  let g := localKey f L
  let h := localKey f (vars f \ L)
  let p := marks g
  let q := marks h
  if CrossCovered f L p q then
    (Phase.check cap g p).bind fun yes => (Phase.check cap h q).map fun no => (yes,no)
  else none

def trial := trialWith SignedPlan.plan

theorem trialWith_of_certificates {marks : Key → Row} {cap : Nat} {f g h : Key} {L : Finset Nat}
    (cover : CrossCovered f L (marks (localKey f L)) (marks (localKey f (vars f \ L))))
    (first : Phase.check cap (localKey f L) (marks (localKey f L)) = some g)
    (last : Phase.check cap (localKey f (vars f \ L)) (marks (localKey f (vars f \ L))) = some h) :
    trialWith marks cap f L = some (g,h) := by simp [trialWith,cover,first,last]

theorem trial_of_certificates {cap : Nat} {f g h : Key} {L : Finset Nat}
    (cover : CrossCovered f L (SignedPlan.plan (localKey f L)) (SignedPlan.plan (localKey f (vars f \ L))))
    (first : Phase.check cap (localKey f L) (SignedPlan.plan (localKey f L)) = some g)
    (last : Phase.check cap (localKey f (vars f \ L)) (SignedPlan.plan (localKey f (vars f \ L))) = some h) :
    trial cap f L = some (g,h) := trialWith_of_certificates cover first last

theorem trialWith_certs {marks : Key → Row} {cap : Nat} {f g h : Key} {L : Finset Nat}
    (accepted : trialWith marks cap f L = some (g,h)) :
    let F := localKey f L
    let G := localKey f (vars f \ L)
    CrossCovered f L (marks F) (marks G) ∧
      Phase.check cap F (marks F) = some g ∧ Phase.check cap G (marks G) = some h := by
  unfold trialWith at accepted
  dsimp only at accepted ⊢
  split at accepted
  · rename_i cover
    cases first : Phase.check cap (localKey f L) (marks (localKey f L)) with
    | none => simp [first] at accepted
    | some g' =>
      cases last : Phase.check cap (localKey f (vars f \ L)) (marks (localKey f (vars f \ L))) with
      | none => simp [first,last] at accepted
      | some h' =>
        simp only [first,last,Option.bind_some,Option.map_some,Option.some.injEq,Prod.mk.injEq] at accepted
        obtain ⟨rfl,rfl⟩ := accepted
        exact ⟨cover,rfl,rfl⟩
  · contradiction

theorem trial_certs {cap : Nat} {f g h : Key} {L : Finset Nat} (accepted : trial cap f L = some (g,h)) :
    let F := localKey f L
    let G := localKey f (vars f \ L)
    CrossCovered f L (SignedPlan.plan F) (SignedPlan.plan G) ∧
      Phase.check cap F (SignedPlan.plan F) = some g ∧ Phase.check cap G (SignedPlan.plan G) = some h :=
  trialWith_certs accepted

theorem split_decreases {cap : Nat} {f g h : Key} {p q : Row} {L : Finset Nat}
    (first : Phase.check cap (localKey f L) p = some g)
    (last : Phase.check cap (localKey f (vars f \ L)) q = some h) :
    (vars g).card + (vars h).card + 2 ≤ (vars f).card := by
  have lSub := local_vars f L
  have rSub := local_vars f (vars f \ L)
  have apart : Disjoint (vars (localKey f L)) (vars (localKey f (vars f \ L))) :=
    Finset.disjoint_left.mpr fun v left right => (Finset.mem_sdiff.mp (rSub right)).2 (lSub left)
  have both : vars (localKey f L) ∪ vars (localKey f (vars f \ L)) ⊆ vars f :=
    Finset.union_subset (BatchSeparators.active_mono (Finset.filter_subset _ _))
      (BatchSeparators.active_mono (Finset.filter_subset _ _))
  have sum := Finset.card_le_card both
  rw [Finset.card_union_of_disjoint apart] at sum
  have x := (Phase.check_sound first).2
  have y := (Phase.check_sound last).2
  omega

theorem trialWith_sound {marks : Key → Row} {cap : Nat} {f g h : Key} {L : Finset Nat}
    (names : ∀ key, Obligation.names (marks key) ⊆ vars key) (found : trialWith marks cap f L = some (g,h)) :
    (Sat f ↔ Sat g ∧ Sat h) ∧ (vars g).card + (vars h).card + 2 ≤ (vars f).card := by
  obtain ⟨covered,first,last⟩ := trialWith_certs found
  exact ⟨split_witness first last ((names _).trans (local_vars _ _)) ((names _).trans (local_vars _ _)) covered,
    split_decreases first last⟩

theorem trial_sound {cap : Nat} {f g h : Key} {L : Finset Nat} (found : trial cap f L = some (g,h)) :
    (Sat f ↔ Sat g ∧ Sat h) ∧ (vars g).card + (vars h).card + 2 ≤ (vars f).card :=
  trialWith_sound plan_vars found

def chooseWith (marks : Key → Row) (cap : Nat) (f : Key) : Option (Key × Key) :=
  (seeds f).findSome? fun (s,a,b) => trialWith marks cap f (cone f a b s)

def choose := chooseWith SignedPlan.plan

theorem chooseWith_sound {marks : Key → Row} {cap : Nat} {f g h : Key}
    (names : ∀ key, Obligation.names (marks key) ⊆ vars key) (found : chooseWith marks cap f = some (g,h)) :
    (Sat f ↔ Sat g ∧ Sat h) ∧ (vars g).card + (vars h).card + 2 ≤ (vars f).card := by
  obtain ⟨⟨s,a,b⟩,_,ok⟩ := List.exists_of_findSome?_eq_some found
  exact trialWith_sound names ok

theorem choose_sound {cap : Nat} {f g h : Key} (found : choose cap f = some (g,h)) :
    (Sat f ↔ Sat g ∧ Sat h) ∧ (vars g).card + (vars h).card + 2 ≤ (vars f).card := by
  exact chooseWith_sound plan_vars found

theorem chooseWith_exists {marks : Key → Row} {cap : Nat} {f g h : Key} {a b : Nat} {s : Bool}
    (first : a ∈ vars f) (last : b ∈ vars f) (ok : trialWith marks cap f (cone f a b s) = some (g,h)) :
    (chooseWith marks cap f).isSome := by
  cases found : chooseWith marks cap f with
  | some _ => rfl
  | none =>
    have listed : (s,a,b) ∈ seeds f := List.mem_flatMap.mpr ⟨s,by cases s <;> decide,
      List.mem_flatMap.mpr ⟨a,(Finset.mem_sort _).mpr first,List.mem_map.mpr ⟨b,(Finset.mem_sort _).mpr last,rfl⟩⟩⟩
    have fail := List.findSome?_eq_none_iff.mp found (s,a,b) listed
    change trialWith marks cap f (cone f a b s) = none at fail
    rw [ok] at fail
    contradiction

theorem choose_exists {cap : Nat} {f g h : Key} {a b : Nat} {s : Bool}
    (first : a ∈ vars f) (last : b ∈ vars f) (ok : trial cap f (cone f a b s) = some (g,h)) :
    (choose cap f).isSome := chooseWith_exists first last ok

end CanonicalResidual.InterfaceSplit

#print axioms CanonicalResidual.InterfaceSplit.split_witness
#print axioms CanonicalResidual.InterfaceSplit.choose_sound

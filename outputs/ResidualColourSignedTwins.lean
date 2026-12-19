import ResidualColourPairSignedLayeredLower

/-! Copy a representative colour only when both signed neighbourhoods agree. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.SignedTwin

open Erase (Pattern inspect erase)
open PairBoundary (Hue allows)

abbrev Boundary := Graph × List Edge

def readBoundary (p : Pattern) : Boundary := (erase p,table p)

def equality (b : Boundary) : Graph := (b.1.1,b.2)

def same (b : Boundary) (a c : Nat) : Bool :=
  b.1.1.all fun x =>
    (adjacent b.1 a x == adjacent b.1 c x) &&
    (adjacent (equality b) a x == adjacent (equality b) c x)

def matchName (b : Boundary) (x : Nat) : Option Nat :=
  b.1.1.find? fun v => same b v x

def rep (b : Boundary) (x : Nat) : Nat :=
  if b.1.1.contains x then (matchName b x).getD x else x

def retained (b : Boundary) (x : Nat) : Bool := rep b x == x

def moved (g : Graph) (b : Boundary) : Bool := g.1.any fun x => !retained b x

def quotient (g : Graph) (b : Boundary) : Graph :=
  (g.1.filter (retained b),g.2.map fun e => (rep b e.1,rep b e.2))

def book (p : Pattern) : List Edge :=
  let b := readBoundary p
  p.1.1.map fun x => (x,rep b x)

def lookup (rows : List Edge) (x : Nat) : Nat := TileKeys.lookup x rows x

def stableName (rows : List Edge) (x : Nat) : Bool := lookup rows x == x

def emit (q : Graph × List Edge) : Graph :=
  (q.1.1.filter (stableName q.2),q.1.2.map fun e => (lookup q.2 e.1,lookup q.2 e.2))

def finish (q : Graph × List Edge) : Option Graph :=
  if q.1.1.any (fun x => !stableName q.2 x) then some (PairQuotient.normalize (emit q)) else none

def choose (p : Pattern) : Option Graph := finish (p.1,book p)

def attempt (q : Graph × Nat) : Option Graph :=
  let p := inspect q
  if shape p then choose p else none

def scan (g : Graph) : Option Graph := g.1.findSome? fun seed => attempt (g,seed)

def step (g : Graph) : Graph := (scan g).getD g

def run (g : Graph) : Graph := step^[g.1.length] (PairQuotient.normalize g)

abbrev Stage := Bool × Graph

def advance (s : Stage) : Stage :=
  if s.1 then s else
    match scan s.2 with
    | none => (true,s.2)
    | some g => (false,g)

def execute (g : Graph) : Graph := (advance^[g.1.length] (false,PairQuotient.normalize g)).2

theorem same_exact (b : Boundary) (a c : Nat) :
    same b a c = true ↔ ∀ x ∈ b.1.1,adjacent b.1 a x = adjacent b.1 c x ∧
      adjacent (equality b) a x = adjacent (equality b) c x := by
  simp [same,List.all_eq_true,beq_iff_eq]

theorem same_self (b : Boundary) (x : Nat) : same b x x = true :=
  (same_exact ..).mpr fun _ _ => ⟨rfl,rfl⟩

private theorem same_irrelevant {b : Boundary} {x y : Nat} (matched : same b x y = true) (a : Nat) :
    same b a x = same b a y := by
  apply Bool.eq_iff_iff.mpr
  rw [same_exact,same_exact]
  have shared := (same_exact ..).mp matched
  exact ⟨fun h v live => ⟨(h v live).1.trans (shared v live).1,(h v live).2.trans (shared v live).2⟩,
    fun h v live => ⟨(h v live).1.trans (shared v live).1.symm,(h v live).2.trans (shared v live).2.symm⟩⟩

theorem match_exists {b : Boundary} {x : Nat} (used : x ∈ b.1.1) :
    ∃ y,matchName b x = some y := by
  cases h : matchName b x with
  | some y => exact ⟨y,rfl⟩
  | none =>
    have absent := List.find?_eq_none.mp h x used
    exact (absent (same_self b x)).elim

theorem rep_inside {b : Boundary} {x : Nat} (used : x ∈ b.1.1) : rep b x = (matchName b x).getD x := by
  rw [rep,ite_eq_left (List.contains_iff_mem.mpr used)]

theorem rep_outside {b : Boundary} {x : Nat} (absent : x ∉ b.1.1) : rep b x = x := by
  rw [rep,ite_eq_right (fun yes => absent (List.contains_iff_mem.mp yes))]

theorem lookup_agrees (p : Pattern) (x : Nat) : lookup (book p) x = rep (readBoundary p) x := by
  by_cases live : x ∈ p.1.1
  · exact TileKeys.lookup_map x _ live
  · have outside : x ∉ (erase p).1 := fun yes => live (Erase.erase_mem.mp yes).1
    have empty : (book p).find? (fun r => r.1 == x) = none := by
      apply List.find?_eq_none.mpr
      intro r used equal
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
      exact live (beq_iff_eq.mp equal ▸ hv)
    rw [rep_outside (b := readBoundary p) outside]
    simp [lookup,TileKeys.lookup,empty]

theorem choose_eq (p : Pattern) :
    choose p = if moved p.1 (readBoundary p) then some (PairQuotient.normalize (quotient p.1 (readBoundary p))) else none := by
  have sameFilter : stableName (book p) = retained (readBoundary p) :=
    funext fun x => by simp only [stableName,retained,lookup_agrees]
  simp only [choose,finish,emit,sameFilter,lookup_agrees,moved,quotient]; rfl

theorem rep_valid {b : Boundary} {x : Nat} (used : x ∈ b.1.1) :
    rep b x ∈ b.1.1 ∧ same b (rep b x) x = true := by
  obtain ⟨a,found⟩ := match_exists used
  rw [rep_inside used,found]
  have test : same b a x = true := List.find?_some (p := fun v => same b v x) found
  exact ⟨List.mem_of_find?_eq_some found,test⟩

theorem rep_fixed (b : Boundary) (x : Nat) : rep b (rep b x) = rep b x := by
  by_cases inside : x ∈ b.1.1
  · have ⟨live,sameSig⟩ := rep_valid inside
    have agree : (fun v => same b v (rep b x)) = (fun v => same b v x) := funext (same_irrelevant sameSig)
    have findEq : matchName b (rep b x) = matchName b x := by unfold matchName; rw [agree]
    calc
      rep b (rep b x) = (matchName b (rep b x)).getD (rep b x) := rep_inside live
      _ = rep b x := by
        obtain ⟨y,found⟩ := match_exists inside
        rw [findEq,rep_inside inside,found]
        rfl
  · exact congrArg (rep b) (rep_outside inside)

theorem rep_odd {b : Boundary} {u v : Nat} (hu : u ∈ b.1.1) (hv : v ∈ b.1.1) :
    adjacent b.1 (rep b u) (rep b v) = adjacent b.1 u v := by
  have left := (same_exact ..).mp (rep_valid hu).2
  have right := (same_exact ..).mp (rep_valid hv).2
  calc
    adjacent b.1 (rep b u) (rep b v) = adjacent b.1 u (rep b v) := (left _ (rep_valid hv).1).1
    _ = adjacent b.1 (rep b v) u := adjacent_symm _ _ _
    _ = adjacent b.1 v u := (right _ hu).1
    _ = adjacent b.1 u v := adjacent_symm _ _ _

theorem rep_even {b : Boundary} {u v : Nat} (hu : u ∈ b.1.1) (hv : v ∈ b.1.1) :
    adjacent (equality b) (rep b u) (rep b v) = adjacent (equality b) u v := by
  have left := (same_exact ..).mp (rep_valid hu).2
  have right := (same_exact ..).mp (rep_valid hv).2
  calc
    adjacent (equality b) (rep b u) (rep b v) = adjacent (equality b) u (rep b v) := (left _ (rep_valid hv).1).2
    _ = adjacent (equality b) (rep b v) u := adjacent_symm _ _ _
    _ = adjacent (equality b) v u := (right _ hu).2
    _ = adjacent (equality b) u v := adjacent_symm _ _ _

private theorem supported_recolour {p : Pattern} {f : Nat → Hue} {h : Hue}
    (proper : Proper (erase p) f) (works : ∀ e ∈ table p,allows f e h) :
    Proper (erase p) (f ∘ rep (readBoundary p)) ∧ ∀ e ∈ table p,allows (f ∘ rep (readBoundary p)) e h := by
  let b := readBoundary p
  constructor
  · intro u hu v hv lnk
    exact proper _ (rep_valid (b := b) hu).1 _ (rep_valid (b := b) hv).1 ((rep_odd (b := b) hu hv).trans lnk)
  · intro e used
    obtain ⟨u,v⟩ := table_names used
    have orig : adjacent (equality b) e.1 e.2 = true := adjacent_iff.mpr (.inl used)
    have new := (rep_even (b := b) u v).trans orig
    rcases adjacent_iff.mp new with forward | back
    · exact works (rep b e.1,rep b e.2) forward
    · rcases works (rep b e.2,rep b e.1) back with equal | first | second
      · exact .inl equal.symm
      · exact .inr (.inr first)
      · exact .inr (.inl second)

private theorem rep_live {g : Graph} {b : Boundary} (part : b.1.1 ⊆ g.1) {x : Nat} (used : x ∈ g.1) :
    rep b x ∈ (quotient g b).1 := by
  have inG : rep b x ∈ g.1 := by
    by_cases inside : x ∈ b.1.1
    · exact part (rep_valid inside).1
    · simpa [rep,inside] using used
  exact List.mem_filter.mpr ⟨inG,beq_iff_eq.mpr (rep_fixed b x)⟩

private theorem quotient_lifts {g : Graph} {b : Boundary} (sub : b.1.1 ⊆ g.1) :
    Colourable (quotient g b) 3 → Colourable g 3 := by
  rintro ⟨f,good⟩
  refine ⟨f ∘ rep b,fun x hx y hy adj => good _ (rep_live sub hx) _ (rep_live sub hy) ?_⟩
  exact adjacent_iff.mpr ((adjacent_iff.mp adj).imp List.mem_map_of_mem List.mem_map_of_mem)

private theorem quotient_recovers {g : Graph} {b : Boundary} (scopeOk : PairQuotient.ScopedEdges g)
    {f : Nat → Hue} (proper : Proper g f) (stable : ∀ x ∈ g.1, f (rep b x) = f x) :
    Proper (quotient g b) f := by
  have forward (x y : Nat) (used : (x,y) ∈ (quotient g b).2) : f x ≠ f y := by
    obtain ⟨e,he,encoded⟩ := List.mem_map.mp used
    obtain ⟨a,bLive⟩ := scopeOk e he
    obtain ⟨hx,hy⟩ := Prod.mk.inj encoded
    rw [← hx,← hy,stable _ a,stable _ bLive]
    exact proper _ a _ bLive (adjacent_iff.mpr (.inl he))
  intro x _ y _ edge
  rcases adjacent_iff.mp edge with before | after
  · exact forward x y before
  · exact (forward y x after).symm

theorem quotient_exact {g : Graph} {seed : Nat} (live : seed ∈ g.1)
    (scopeOk : PairQuotient.ScopedEdges g) (good : shape (inspect (g,seed)) = true) :
    Colourable (quotient g (readBoundary (inspect (g,seed)))) 3 ↔ Colourable g 3 := by
  let p := inspect (g,seed)
  let b := readBoundary p
  constructor
  · exact quotient_lifts fun _ hv => (Erase.erase_mem.mp hv).1
  · rintro ⟨f,proper⟩
    obtain ⟨outside,h,works⟩ := (models_exact live good f).mp ⟨f,proper,fun _ _ => rfl⟩
    obtain ⟨fit,ok⟩ := supported_recolour outside works
    obtain ⟨after,well,agree⟩ := (models_exact live good (f ∘ rep b)).mpr ⟨fit,h,ok⟩
    refine ⟨after,quotient_recovers scopeOk well ?_⟩
    intro x _
    by_cases there : x ∈ (erase p).1
    · rw [agree _ (rep_valid (b := b) there).1,agree _ there]
      exact congrArg f (rep_fixed b x)
    · exact congrArg after (rep_outside there)

theorem attempt_exact {g out : Graph} {seed : Nat} (live : seed ∈ g.1)
    (scopeOk : PairQuotient.ScopedEdges g) (found : attempt (g,seed) = some out) :
    Colourable out 3 ↔ Colourable g 3 := by
  change (if shape (inspect (g,seed)) then choose (inspect (g,seed)) else none) = some out at found
  split at found
  · rename_i good
    rw [choose_eq] at found
    split at found
    · obtain rfl := Option.some.inj found
      exact (PairQuotient.normalize_exact ..).trans (quotient_exact live scopeOk good)
    · contradiction
  · contradiction

theorem attempt_progress {g out : Graph} {seed : Nat} (found : attempt (g,seed) = some out) :
    PairQuotient.ScopedEdges out ∧ out.1.Sublist g.1 ∧ out.1.length < g.1.length ∧
      out.2.Sublist (PairQuotient.pool out.1) := by
  change (if shape (inspect (g,seed)) then choose (inspect (g,seed)) else none) = some out at found
  split at found
  · rw [choose_eq] at found
    split at found
    · rename_i good
      obtain rfl := Option.some.inj found
      obtain ⟨v,used,gone⟩ := List.any_eq_true.mp good
      refine ⟨PairQuotient.normalize_scoped _,List.filter_sublist,?_,PairQuotient.normalize_edges _⟩
      exact List.length_filter_lt_length_iff_exists.mpr ⟨v,used,by simpa using gone⟩
    · contradiction
  · contradiction

theorem scan_exact {g out : Graph} (scopeOk : PairQuotient.ScopedEdges g) (found : scan g = some out) :
    Colourable out 3 ↔ Colourable g 3 := by
  obtain ⟨_,live,test⟩ := List.exists_of_findSome?_eq_some found
  exact attempt_exact live scopeOk test

theorem scan_progress {g out : Graph} (found : scan g = some out) :
    PairQuotient.ScopedEdges out ∧ out.1.Sublist g.1 ∧ out.1.length < g.1.length ∧
      out.2.Sublist (PairQuotient.pool out.1) := by
  obtain ⟨_,_,test⟩ := List.exists_of_findSome?_eq_some found
  exact attempt_progress test

theorem step_scoped {g : Graph} (scopeOk : PairQuotient.ScopedEdges g) : PairQuotient.ScopedEdges (step g) := by
  unfold step
  cases hit : scan g with
  | none => exact scopeOk
  | some h => exact (scan_progress hit).1

theorem step_exact {g : Graph} (scopeOk : PairQuotient.ScopedEdges g) : Colourable (step g) 3 ↔ Colourable g 3 := by
  unfold step
  cases hit : scan g with
  | none => rfl
  | some _ => exact scan_exact scopeOk hit

def Within (g r : Graph) : Prop := r.1.Sublist g.1 ∧ r.2.Sublist (PairQuotient.pool g.1)

theorem initial_within (g : Graph) : Within g (PairQuotient.normalize g) :=
  ⟨List.Sublist.refl _,PairQuotient.normalize_edges _⟩

theorem step_within {g r : Graph} (old : Within g r) : Within g (step r) := by
  unfold step
  cases hit : scan r with
  | none => exact old
  | some next =>
    have data := scan_progress hit
    have names := data.2.1.trans old.1
    exact ⟨names,data.2.2.2.trans (PairQuotient.pool_sublist names)⟩

theorem advance_within {g : Graph} {s : Stage} (old : Within g s.2) : Within g (advance s).2 := by
  by_cases stopped : s.1 = true
  · simpa [advance,stopped] using old
  · have next := step_within old
    cases h : scan s.2 <;> simpa [advance,stopped,step,h] using next

private theorem advance_represents (s : Stage) (stopped : s.1 = true → step s.2 = s.2) :
    (advance s).2 = step s.2 ∧ ((advance s).1 = true → step (advance s).2 = (advance s).2) := by
  by_cases ready : s.1 = true
  · simp [advance,ready,stopped ready]
  · cases h : scan s.2 <;> simp [advance,ready,step,h]

theorem execute_eq (g : Graph) : execute g = run g := by
  have tracks (i : Nat) :
      let s := advance^[i] (false,PairQuotient.normalize g)
      s.2 = step^[i] (PairQuotient.normalize g) ∧ (s.1 = true → step s.2 = s.2) := by
    induction i with
    | zero => simp
    | succ i ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      have v := advance_represents _ ih.2
      exact ⟨v.1.trans (congrArg step ih.1),v.2⟩
  exact (tracks g.1.length).1

theorem scan_none_of_fixed {g : Graph} (stable : step g = g) : scan g = none := by
  cases hit : scan g with
  | none => rfl
  | some next =>
    have size := (scan_progress hit).2.2.1
    have real : step g = next := by simp [step,hit]
    rw [← real,stable] at size
    exact (Nat.lt_irrefl _ size).elim

private theorem stable_after (g : Graph) (n : Nat) (room : g.1.length ≤ n) :
    step (step^[n] g) = step^[n] g := by
  induction n generalizing g with
  | zero =>
    change step g = g
    cases h : scan g with
    | none => simp [step,h]
    | some x =>
      have smaller := (scan_progress h).2.2.1
      omega
  | succ n ih =>
    by_cases stopped : step g = g
    · rwa [Function.iterate_fixed stopped]
    · rw [Function.iterate_succ_apply]
      apply ih
      cases h : scan g with
      | none => exact (stopped (by simp [step,h])).elim
      | some out =>
        have smaller := (scan_progress h).2.2.1
        change ((scan g).getD g).1.length ≤ n
        simpa [h] using (show out.1.length ≤ n from by omega)

theorem run_fixed (g : Graph) : scan (run g) = none :=
  scan_none_of_fixed (stable_after (PairQuotient.normalize g) g.1.length le_rfl)

theorem iterate_exact (g : Graph) (n : Nat) :
    PairQuotient.ScopedEdges (step^[n] (PairQuotient.normalize g)) ∧
      (Colourable (step^[n] (PairQuotient.normalize g)) 3 ↔ Colourable g 3) := by
  induction n with
  | zero => exact ⟨PairQuotient.normalize_scoped _,PairQuotient.normalize_exact ..⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨step_scoped ih.1,(step_exact ih.1).trans ih.2⟩

theorem run_exact (g : Graph) : Colourable (run g) 3 ↔ Colourable g 3 :=
  (iterate_exact g g.1.length).2

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.SignedTwin

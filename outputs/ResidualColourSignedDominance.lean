import ResidualColourSignedTwinsNative

/-! Replace each boundary vertex by a maximal vertex that absorbs its signed constraints. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.SignedDominance

open Erase (Pattern inspect erase)
open PairBoundary (Hue allows)
open SignedTwin (Boundary readBoundary equality)

def closedEven (b : Boundary) (x y : Nat) : Bool := (x == y) || adjacent (equality b) x y

def properEven (b : Boundary) (x y : Nat) : Bool := (x != y) && adjacent (equality b) x y

def covers (b : Boundary) (a c : Nat) : Bool :=
  b.1.1.contains a && b.1.1.contains c && b.1.1.all fun v =>
    (!adjacent b.1 c v || adjacent b.1 a v) &&
    (!properEven b c v || closedEven b a v)

def maximal (b : Boundary) (a : Nat) : Bool :=
  b.1.1.all fun v => !covers b v a || covers b a v

def roots (b : Boundary) : List Nat := b.1.1.filter (maximal b)

def firstAbove (b : Boundary) (ps : List Nat) (x : Nat) : Option Nat :=
  ps.find? fun v => covers b v x

def repWith (b : Boundary) (ps : List Nat) (x : Nat) : Nat :=
  if b.1.1.contains x then (firstAbove b ps x).getD x else x

def rep (b : Boundary) (x : Nat) : Nat := repWith b (roots b) x

def book (p : Pattern) : List Edge :=
  let b := readBoundary p
  let ps := roots b
  p.1.1.map fun x => (x,repWith b ps x)

def retained (b : Boundary) (x : Nat) : Bool := rep b x == x

def moved (g : Graph) (b : Boundary) : Bool := g.1.any fun x => !retained b x

def quotient (g : Graph) (b : Boundary) : Graph :=
  (g.1.filter (retained b),g.2.map fun e => (rep b e.1,rep b e.2))

def choose (p : Pattern) : Option Graph := SignedTwin.finish (p.1,book p)

def attempt (q : Graph × Nat) : Option Graph :=
  let p := inspect q
  if shape p then choose p else none

def scan (g : Graph) : Option Graph := g.1.findSome? fun v => attempt (g,v)

def step (g : Graph) : Graph := (scan g).getD g

def run (g : Graph) : Graph := step^[g.1.length] (PairQuotient.normalize g)

abbrev Stage := SignedTwin.Stage

def advance (s : Stage) : Stage :=
  if s.1 then s else
    match scan s.2 with
    | none => (true,s.2)
    | some g => (false,g)

def execute (g : Graph) : Graph := (advance^[g.1.length] (false,PairQuotient.normalize g)).2

theorem closed_even_symm (b : Boundary) (x y : Nat) : closedEven b x y = closedEven b y x := by
  simp [closedEven,BEq.comm,adjacent_symm]

theorem proper_even_exact (b : Boundary) (x y : Nat) :
    properEven b x y = true ↔ x ≠ y ∧ adjacent (equality b) x y = true := by simp [properEven]

theorem covers_exact (b : Boundary) (a c : Nat) :
    covers b a c = true ↔ a ∈ b.1.1 ∧ c ∈ b.1.1 ∧ ∀ v ∈ b.1.1,
      (adjacent b.1 c v = true → adjacent b.1 a v = true) ∧
      (properEven b c v = true → closedEven b a v = true) := by
  simp [covers,List.all_eq_true,imp_iff_not_or,and_assoc]

theorem covers_refl {b : Boundary} {x : Nat} (live : x ∈ b.1.1) : covers b x x = true :=
  (covers_exact ..).mpr ⟨live,live,fun _ _ => ⟨id,fun edge =>
    Bool.or_eq_true_iff.mpr (.inr ((proper_even_exact ..).mp edge).2)⟩⟩

theorem covers_of_same {b : Boundary} {a x : Nat} (aLive : a ∈ b.1.1) (xLive : x ∈ b.1.1)
    (same : SignedTwin.same b a x = true) : covers b a x = true := by
  have data := (SignedTwin.same_exact ..).mp same
  exact (covers_exact ..).mpr ⟨aLive,xLive,fun v live =>
    ⟨fun edge => (data v live).1.trans edge,fun edge => Bool.or_eq_true_iff.mpr
      (.inr ((data v live).2.trans ((proper_even_exact ..).mp edge).2))⟩⟩

theorem covers_trans {b : Boundary} {a c x : Nat} (ab : covers b a c = true)
    (bc : covers b c x = true) : covers b a x = true := by
  apply (covers_exact ..).mpr
  obtain ⟨aLive,_,first⟩ := (covers_exact ..).mp ab
  obtain ⟨_,xLive,second⟩ := (covers_exact ..).mp bc
  refine ⟨aLive,xLive,?_⟩
  intro v live
  refine ⟨(first v live).1 ∘ (second v live).1,?_⟩
  intro edge
  by_cases coincide : c = v
  · subst v
    obtain ⟨notSelf,toC⟩ := (proper_even_exact ..).mp edge
    by_cases same : a = x
    · subst a
      exact Bool.or_eq_true_iff.mpr (.inr toC)
    · have cToX : properEven b c x = true := (proper_even_exact ..).mpr
        ⟨notSelf.symm,(adjacent_symm ..).trans toC⟩
      have aToX := (first x xLive).2 cToX
      have relevant : adjacent (equality b) a x = true :=
        (Bool.or_eq_true_iff.mp aToX).resolve_left (fun h => same (beq_iff_eq.mp h))
      have xToA : properEven b x a = true := (proper_even_exact ..).mpr
        ⟨fun h => same h.symm,(adjacent_symm ..).trans relevant⟩
      exact (closed_even_symm ..).trans ((second a aLive).2 xToA)
  · have cToV := (second v live).2 edge
    have actual : adjacent (equality b) c v = true :=
      (Bool.or_eq_true_iff.mp cToV).resolve_left (fun h => coincide (beq_iff_eq.mp h))
    exact (first v live).2 ((proper_even_exact ..).mpr ⟨coincide,actual⟩)

theorem maximal_exact (b : Boundary) (x : Nat) :
    maximal b x = true ↔ ∀ y ∈ b.1.1,covers b y x = true → covers b x y = true := by
  simp [maximal,List.all_eq_true,imp_iff_not_or]

private theorem raises_to_maximal (b : Boundary) (xs : List Nat) (x : Nat) (live : x ∈ b.1.1) :
    ∃ a, (a ∈ xs ∨ a = x) ∧ covers b a x = true ∧
      ∀ y ∈ xs,covers b y a = true → covers b a y = true := by
  induction xs with
  | nil => exact ⟨x,.inr rfl,covers_refl live,by simp⟩
  | cons v tail ih =>
    obtain ⟨a,whereA,above,maximal⟩ := ih
    by_cases dominates : covers b v a = true
    · by_cases reverse : covers b a v = true
      · refine ⟨a,whereA.imp (List.mem_cons_of_mem _) id,above,?_⟩
        intro y hy h
        rcases List.mem_cons.mp hy with rfl | later
        · exact reverse
        · exact maximal _ later h
      · refine ⟨v,.inl List.mem_cons_self,covers_trans dominates above,?_⟩
        intro y hy h
        rcases List.mem_cons.mp hy with rfl | later
        · exact covers_refl ((covers_exact ..).mp dominates).1
        · have back := maximal y later (covers_trans h dominates)
          exact (reverse (covers_trans back h)).elim
    · refine ⟨a,whereA.imp (List.mem_cons_of_mem _) id,above,?_⟩
      intro y hy h
      rcases List.mem_cons.mp hy with rfl | later
      · exact (dominates h).elim
      · exact maximal _ later h

theorem root_above {b : Boundary} {x : Nat} (used : x ∈ b.1.1) :
    ∃ a ∈ roots b,covers b a x = true := by
  obtain ⟨a,live,yes,maximum⟩ := raises_to_maximal b b.1.1 x used
  exact ⟨a,List.mem_filter.mpr ⟨live.elim id (fun same => same.symm ▸ used),
    (maximal_exact ..).mpr maximum⟩,yes⟩

theorem first_fixed {b : Boundary} {ps : List Nat} {x r : Nat}
    (found : firstAbove b ps x = some r) :
    firstAbove b ps r = some r := by
  have toX : covers b r x = true := List.find?_some (p := fun v => covers b v x) found
  induction ps with
  | nil => contradiction
  | cons a tail ih =>
    by_cases direct : covers b a x = true
    · have h : some a = some r := by simpa [firstAbove,List.find?_cons,direct] using found
      obtain rfl := Option.some.inj h
      simp [firstAbove,covers_refl ((covers_exact ..).mp direct).1]
    · have other : covers b a r ≠ true := fun h => direct (covers_trans h toX)
      have later : firstAbove b tail x = some r := by simpa [firstAbove,List.find?_cons,direct] using found
      simpa [firstAbove,List.find?_cons,other] using ih later

theorem first_exists {b : Boundary} {x : Nat} (used : x ∈ b.1.1) :
    ∃ a,firstAbove b (roots b) x = some a := by
  obtain ⟨a,live,test⟩ := root_above used
  cases h : firstAbove b (roots b) x with
  | some a => exact ⟨a,rfl⟩
  | none => exact ((List.find?_eq_none.mp h a live) test).elim

theorem rep_inside {b : Boundary} {x : Nat} (used : x ∈ b.1.1) :
    rep b x = (firstAbove b (roots b) x).getD x := by
  rw [rep,repWith,ite_eq_left (List.contains_iff_mem.mpr used)]

theorem rep_outside {b : Boundary} {x : Nat} (absent : x ∉ b.1.1) : rep b x = x := by
  rw [rep,repWith,ite_eq_right (fun h => absent (List.contains_iff_mem.mp h))]

theorem rep_valid {b : Boundary} {x : Nat} (used : x ∈ b.1.1) :
    rep b x ∈ roots b ∧ covers b (rep b x) x = true := by
  obtain ⟨a,hit⟩ := first_exists used
  rw [rep_inside used,hit]
  have coversX : covers b a x = true := List.find?_some (p := fun v => covers b v x) hit
  exact ⟨List.mem_of_find?_eq_some hit,coversX⟩

theorem rep_fixed (b : Boundary) (x : Nat) : rep b (rep b x) = rep b x := by
  by_cases live : x ∈ b.1.1
  · obtain ⟨a,hit⟩ := first_exists live
    have name : rep b x = a := by rw [rep_inside live,hit]; rfl
    have present : a ∈ b.1.1 := (List.mem_filter.mp (List.mem_of_find?_eq_some hit)).1
    rw [name,rep_inside present,first_fixed hit]
    rfl
  · exact congrArg (rep b) (rep_outside live)

theorem retained_incomparable {b : Boundary} {a c : Nat} (aLive : a ∈ b.1.1) (cLive : c ∈ b.1.1)
    (keepA : rep b a = a) (keepC : rep b c = c) (cover : covers b a c = true) : a = c := by
  have root := (rep_valid cLive).1
  rw [keepC] at root
  have back := (maximal_exact ..).mp (List.mem_filter.mp root).2 a aLive cover
  have sameTests : (fun v => covers b v a) = (fun v => covers b v c) := by
    funext v
    exact Bool.eq_iff_iff.mpr ⟨fun h => covers_trans h cover,fun h => covers_trans h back⟩
  have sameFind : firstAbove b (roots b) a = firstAbove b (roots b) c := by
    unfold firstAbove
    rw [sameTests]
  obtain ⟨r,found⟩ := first_exists cLive
  calc
    a = rep b a := keepA.symm
    _ = r := by rw [rep_inside aLive,sameFind,found]; rfl
    _ = rep b c := by rw [rep_inside cLive,found]; rfl
    _ = c := keepC

theorem rep_odd {b : Boundary} {u v : Nat} (uLive : u ∈ b.1.1) (vLive : v ∈ b.1.1)
    (edge : adjacent b.1 u v = true) : adjacent b.1 (rep b u) (rep b v) = true := by
  obtain ⟨uRoot,coverU⟩ := rep_valid uLive
  obtain ⟨_,coverV⟩ := rep_valid vLive
  have left := (((covers_exact ..).mp coverU).2.2 v vLive).1 edge
  have right := (((covers_exact ..).mp coverV).2.2 _ (List.mem_filter.mp uRoot).1).1
    ((adjacent_symm ..).trans left)
  exact (adjacent_symm ..).trans right

theorem rep_even {b : Boundary} {u v : Nat} (uLive : u ∈ b.1.1) (vLive : v ∈ b.1.1)
    (edge : closedEven b u v = true) : closedEven b (rep b u) (rep b v) = true := by
  obtain ⟨uRoot,coverU⟩ := rep_valid uLive
  obtain ⟨_,coverV⟩ := rep_valid vLive
  rcases Bool.or_eq_true_iff.mp edge with equal | original
  · obtain rfl := beq_iff_eq.mp equal
    simp [closedEven]
  · by_cases copied : rep b u = v
    · have still : rep b v = rep b u := by rw [← copied,rep_fixed]
      simp [closedEven,still]
    · by_cases apart : u = v
      · subst v
        simp [closedEven]
      · have left := (((covers_exact ..).mp coverU).2.2 v vLive).2
          ((proper_even_exact ..).mpr ⟨apart,original⟩)
        have relevant : adjacent (equality b) (rep b u) v = true :=
          (Bool.or_eq_true_iff.mp left).resolve_left (fun h => copied (beq_iff_eq.mp h))
        have right := (((covers_exact ..).mp coverV).2.2 _ (List.mem_filter.mp uRoot).1).2
          ((proper_even_exact ..).mpr ⟨fun h => copied h.symm,(adjacent_symm ..).trans relevant⟩)
        exact (closed_even_symm ..).trans right

theorem lookup_agrees (p : Pattern) (x : Nat) : SignedTwin.lookup (book p) x = rep (readBoundary p) x := by
  by_cases live : x ∈ p.1.1
  · exact TileKeys.lookup_map x _ live
  · have notExterior : x ∉ (erase p).1 := fun yes => live (Erase.erase_mem.mp yes).1
    have empty : (book p).find? (fun r => r.1 == x) = none := by
      apply List.find?_eq_none.mpr
      intro r used equal
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
      exact live (beq_iff_eq.mp equal ▸ hv)
    rw [rep_outside (b := readBoundary p) notExterior]
    simp [SignedTwin.lookup,TileKeys.lookup,empty]

theorem choose_eq (p : Pattern) :
    choose p = if moved p.1 (readBoundary p) then some (PairQuotient.normalize (quotient p.1 (readBoundary p))) else none := by
  have sameFilter : SignedTwin.stableName (book p) = retained (readBoundary p) :=
    funext fun x => by simp only [SignedTwin.stableName,retained,lookup_agrees]
  simp only [choose,SignedTwin.finish,SignedTwin.emit,sameFilter,lookup_agrees,moved,quotient]; rfl

private theorem valid_recolour {p : Pattern} {f : Nat → Hue} {h : Hue}
    (proper : Proper (erase p) f) (works : ∀ e ∈ table p, allows f e h) :
    Proper (erase p) (f ∘ rep (readBoundary p)) ∧ ∀ e ∈ table p,allows (f ∘ rep (readBoundary p)) e h := by
  let b := readBoundary p
  constructor
  · intro u hu v hv link
    exact proper _ (List.mem_filter.mp (rep_valid (b := b) hu).1).1
      _ (List.mem_filter.mp (rep_valid (b := b) hv).1).1 (rep_odd (b := b) hu hv link)
  · intro e stored
    obtain ⟨u,v⟩ := table_names stored
    have orig : closedEven b e.1 e.2 = true :=
      Bool.or_eq_true_iff.mpr (.inr (adjacent_iff.mpr (.inl stored)))
    rcases Bool.or_eq_true_iff.mp (rep_even (b := b) u v orig) with sameName | signedEdge
    · exact .inl (congrArg f (beq_iff_eq.mp sameName))
    · rcases adjacent_iff.mp signedEdge with forward | reversed
      · exact works (rep b e.1,rep b e.2) forward
      · rcases works (rep b e.2,rep b e.1) reversed with same | first | last
        · exact .inl same.symm
        · exact .inr (.inr first)
        · exact .inr (.inl last)

private theorem rep_live {g : Graph} {b : Boundary} (part : b.1.1 ⊆ g.1) {x : Nat} (used : x ∈ g.1) :
    rep b x ∈ (quotient g b).1 := by
  have inG : rep b x ∈ g.1 := by
    by_cases inside : x ∈ b.1.1
    · exact part (List.mem_filter.mp (rep_valid inside).1).1
    · rwa [rep_outside inside]
  exact List.mem_filter.mpr ⟨inG,beq_iff_eq.mpr (rep_fixed b x)⟩

theorem quotient_exact {g : Graph} {seed : Nat} (live : seed ∈ g.1)
    (scopeOk : PairQuotient.ScopedEdges g) (good : shape (inspect (g,seed)) = true) :
    Colourable (quotient g (readBoundary (inspect (g,seed)))) 3 ↔ Colourable g 3 := by
  let p := inspect (g,seed)
  let b := readBoundary p
  constructor
  · rintro ⟨f,proper⟩
    have subset : b.1.1 ⊆ g.1 := fun _ hv => (Erase.erase_mem.mp hv).1
    refine ⟨f ∘ rep b,fun x hx y hy openEdge => proper _ (rep_live subset hx) _ (rep_live subset hy) ?_⟩
    exact adjacent_iff.mpr ((adjacent_iff.mp openEdge).imp List.mem_map_of_mem List.mem_map_of_mem)
  · rintro ⟨f,proper⟩
    obtain ⟨outside,h,works⟩ := (models_exact live good f).mp ⟨f,proper,fun _ _ => rfl⟩
    obtain ⟨paint,supports⟩ := valid_recolour outside works
    obtain ⟨after,well,agree⟩ := (models_exact live good (f ∘ rep b)).mpr ⟨paint,h,supports⟩
    have stays (x : Nat) : after (rep b x) = after x := by
      by_cases there : x ∈ (erase p).1
      · rw [agree _ (List.mem_filter.mp (rep_valid (b := b) there).1).1,agree _ there]
        exact congrArg f (rep_fixed b x)
      · exact congrArg after (rep_outside there)
    have direct (u v : Nat) (used : (u,v) ∈ (quotient g b).2) : after u ≠ after v := by
      obtain ⟨e,he,same⟩ := List.mem_map.mp used
      obtain ⟨a,c⟩ := scopeOk e he
      obtain ⟨left,right⟩ := Prod.mk.inj same
      rw [← left,← right,stays,stays]
      exact well _ a _ c (adjacent_iff.mpr (.inl he))
    refine ⟨after,fun u _ v _ adjacentFound => ?_⟩
    rcases adjacent_iff.mp adjacentFound with forward | back
    · exact direct u v forward
    · exact (direct v u back).symm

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
    · rename_i someMoved
      obtain rfl := Option.some.inj found
      obtain ⟨v,used,gone⟩ := List.any_eq_true.mp someMoved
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

theorem step_within {g r : Graph} (old : SignedTwin.Within g r) : SignedTwin.Within g (step r) := by
  unfold step
  cases hit : scan r with
  | none => exact old
  | some next =>
    have data := scan_progress hit
    have names := data.2.1.trans old.1
    exact ⟨names,data.2.2.2.trans (PairQuotient.pool_sublist names)⟩

theorem advance_within {g : Graph} {s : Stage} (old : SignedTwin.Within g s.2) : SignedTwin.Within g (advance s).2 := by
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

theorem run_fixed (g : Graph) : scan (run g) = none := by
  have stable : step (run g) = run g := stable_after (PairQuotient.normalize g) g.1.length le_rfl
  cases hit : scan (run g) with
  | none => rfl
  | some next =>
    have size := (scan_progress hit).2.2.1
    have real : step (run g) = next := by simp [step,hit]
    rw [← real,stable] at size
    exact (Nat.lt_irrefl _ size).elim

theorem scan_exhausts {g : Graph} (fixed : scan g = none) {seed : Nat} (live : seed ∈ g.1)
    (width : shape (inspect (g,seed)) = true) {u v : Nat}
    (hu : u ∈ (erase (inspect (g,seed))).1) (hv : v ∈ (erase (inspect (g,seed))).1)
    (coversV : covers (readBoundary (inspect (g,seed))) u v = true) : u = v := by
  let p := inspect (g,seed)
  let b := readBoundary p
  have no : attempt (g,seed) = none := List.findSome?_eq_none_iff.mp fixed seed live
  change (if shape p then choose p else none) = none at no
  rw [width,ite_eq_left rfl,choose_eq] at no
  have unchanging : moved p.1 b = false := by simpa using no
  have still : moved p.1 b ≠ true := fun yes => Bool.false_ne_true (unchanging.symm.trans yes)
  have keep (x : Nat) (hx : x ∈ (erase p).1) : rep b x = x := by
    by_contra different
    exact still (List.any_eq_true.mpr ⟨x,(Erase.erase_mem.mp hx).1,by simp [retained,different]⟩)
  exact retained_incomparable hu hv (keep u hu) (keep v hv) coversV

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

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.SignedDominance

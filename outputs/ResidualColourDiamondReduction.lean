import ResidualColourSquareParityNative

/-! Eliminate a private two-vertex region that forces its two boundary vertices to agree. -/
namespace CanonicalResidual.ColourApexFold.DiamondReduction

open Cslib.Logic.PL PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

abbrev Block := Edge × Edge
abbrev Scoped := PairQuotient.ScopedEdges

set_option maxHeartbeats 1100000

def outside (w : Edge) (x : Nat) : Bool := x != w.1 && x != w.2

theorem outside_iff {w : Edge} {x : Nat} :
    outside w x = true ↔ x ≠ w.1 ∧ x ≠ w.2 := by
  simp only [outside,Bool.and_eq_true_iff,bne_iff_ne]

def trim (g : Graph) (w : Edge) : Graph :=
  (g.1.filter (outside w),g.2.filter fun e => outside w e.1 && outside w e.2)

def reduce (g : Graph) (b : Block) : Graph :=
  PairQuotient.normalize (PairQuotient.identify (trim g b.2) b.1)

theorem trim_adjacent {g : Graph} {w : Edge} {x y : Nat}
    (hx : outside w x = true) (hy : outside w y = true) :
    adjacent (trim g w) x y = adjacent g x y := by
  apply Bool.eq_iff_iff.mpr
  simp only [adjacent_iff,trim,List.mem_filter,hx,hy,Bool.and_self,and_true]

theorem trim_scoped {g : Graph} (scope : Scoped g) (w : Edge) : Scoped (trim g w) := by
  intro e used
  obtain ⟨old,keep⟩ := List.mem_filter.mp used
  have both := Bool.and_eq_true_iff.mp keep
  exact ⟨List.mem_filter.mpr ⟨(scope e old).1,both.1⟩,List.mem_filter.mpr ⟨(scope e old).2,both.2⟩⟩

def only (ends : Edge) (mate x : Nat) : Bool := (x == ends.1 || x == ends.2) || x == mate

def privateTo (g : Graph) (ends : Edge) (wing mate : Nat) : Bool :=
  (shadows g wing).all (only ends mate)

structure Admissible (g : Graph) (ends wings : Edge) : Prop where
  rootUsed : ends.1 ∈ g.1
  copyUsed : ends.2 ∈ g.1
  firstUsed : wings.1 ∈ g.1
  secondUsed : wings.2 ∈ g.1
  differentEnds : ends.1 ≠ ends.2
  differentWings : wings.1 ≠ wings.2
  rootOutside : outside wings ends.1 = true
  copyOutside : outside wings ends.2 = true
  rootFirst : adjacent g ends.1 wings.1 = true
  copyFirst : adjacent g ends.2 wings.1 = true
  rootSecond : adjacent g ends.1 wings.2 = true
  copySecond : adjacent g ends.2 wings.2 = true
  between : adjacent g wings.1 wings.2 = true
  firstPrivate : privateTo g ends wings.1 wings.2 = true
  secondPrivate : privateTo g ends wings.2 wings.1 = true

def checked (g : Graph) (b : Block) : Bool :=
  let (e,w) := b
  (g.1.contains e.1 && g.1.contains e.2 && g.1.contains w.1 && g.1.contains w.2) &&
  (e.1 != e.2 && w.1 != w.2 && outside w e.1 && outside w e.2) &&
  (adjacent g e.1 w.1 && adjacent g e.2 w.1 && adjacent g e.1 w.2 && adjacent g e.2 w.2 &&
    adjacent g w.1 w.2) &&
  (privateTo g e w.1 w.2 && privateTo g e w.2 w.1)

theorem checked_exact {g : Graph} {e w : Edge} : checked g (e,w) = true ↔ Admissible g e w := by
  simp only [checked,Bool.and_eq_true_iff,List.contains_iff_mem,bne_iff_ne]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hu,hv⟩,hp⟩,hq⟩,⟨⟨⟨uv,pq⟩,up⟩,vp⟩⟩,
      ⟨⟨⟨⟨uP,vP⟩,uQ⟩,vQ⟩,pQ⟩⟩,privP,privQ⟩
    exact ⟨hu,hv,hp,hq,uv,pq,up,vp,uP,vP,uQ,vQ,pQ,privP,privQ⟩
  · rintro ⟨hu,hv,hp,hq,uv,pq,up,vp,uP,vP,uQ,vQ,pQ,privP,privQ⟩
    exact ⟨⟨⟨⟨⟨⟨hu,hv⟩,hp⟩,hq⟩,⟨⟨⟨uv,pq⟩,up⟩,vp⟩⟩,
      ⟨⟨⟨⟨uP,vP⟩,uQ⟩,vQ⟩,pQ⟩⟩,privP,privQ⟩

private theorem allowed {g : Graph} {e : Edge} {p q x : Nat}
    (cert : privateTo g e p q = true) (used : x ∈ g.1) (link : adjacent g p x = true) :
    x = e.1 ∨ x = e.2 ∨ x = q := by
  have test := List.all_eq_true.mp cert x (mem_shadows.mpr ⟨used,link⟩)
  simp only [only,Bool.or_eq_true_iff,beq_iff_eq] at test
  exact test.elim (fun h => h.imp id Or.inl) (fun h => Or.inr (Or.inr h))

private theorem same_colour {a b c d : Fin 3}
    (ac : a ≠ c) (bc : b ≠ c) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) : a = b := by
  revert ac bc ad bd cd
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private theorem spare_colours (a : Fin 3) : ∃ b c : Fin 3,b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  fin_cases a
  · exact ⟨1,2,by decide⟩
  · exact ⟨0,2,by decide⟩
  · exact ⟨0,1,by decide⟩

theorem boundary_exact {g : Graph} {e w : Edge} (cert : Admissible g e w) :
    (∃ paint : Nat → Fin 3,Proper (trim g w) paint ∧ paint e.1 = paint e.2) ↔ Colourable g 3 := by
  constructor
  · rintro ⟨paint,proper,agree⟩
    obtain ⟨p,q,hp,hq,hpq⟩ := spare_colours (paint e.1)
    let extended (x : Nat) := if x = w.1 then p else if x = w.2 then q else paint x
    have atFirst : extended w.1 = p := by simp [extended]
    have atSecond : extended w.2 = q := by simp [extended,cert.differentWings.symm]
    have unchanged {x : Nat} (kept : outside w x = true) : extended x = paint x := by
      obtain ⟨h1,h2⟩ := outside_iff.mp kept
      simp [extended,h1,h2]
    have firstLink {x : Nat} (used : x ∈ g.1) (edge : adjacent g w.1 x = true) :
        extended w.1 ≠ extended x := by
      rw [atFirst]
      rcases allowed cert.firstPrivate used edge with eq | eq | eq
      · rw [eq,unchanged cert.rootOutside]; exact hp
      · rw [eq,unchanged cert.copyOutside,← agree]; exact hp
      · rw [eq,atSecond]; exact hpq
    have secondLink {x : Nat} (used : x ∈ g.1) (edge : adjacent g w.2 x = true) :
        extended w.2 ≠ extended x := by
      rw [atSecond]
      rcases allowed cert.secondPrivate used edge with eq | eq | eq
      · rw [eq,unchanged cert.rootOutside]; exact hq
      · rw [eq,unchanged cert.copyOutside,← agree]; exact hq
      · rw [eq,atFirst]; exact hpq.symm
    refine ⟨extended,fun x hx y hy edge => ?_⟩
    by_cases xFirst : x = w.1
    · subst x; exact firstLink hy edge
    by_cases xSecond : x = w.2
    · subst x; exact secondLink hy edge
    by_cases yFirst : y = w.1
    · subst y; exact (firstLink hx ((adjacent_symm g _ _).trans edge)).symm
    by_cases ySecond : y = w.2
    · subst y; exact (secondLink hx ((adjacent_symm g _ _).trans edge)).symm
    have keepX := outside_iff.mpr ⟨xFirst,xSecond⟩
    have keepY := outside_iff.mpr ⟨yFirst,ySecond⟩
    rw [unchanged keepX,unchanged keepY]
    exact proper x (List.mem_filter.mpr ⟨hx,keepX⟩) y (List.mem_filter.mpr ⟨hy,keepY⟩)
      ((trim_adjacent keepX keepY).trans edge)
  · rintro ⟨paint,proper⟩
    refine ⟨paint,?_,same_colour (proper _ cert.rootUsed _ cert.firstUsed cert.rootFirst)
      (proper _ cert.copyUsed _ cert.firstUsed cert.copyFirst)
      (proper _ cert.rootUsed _ cert.secondUsed cert.rootSecond)
      (proper _ cert.copyUsed _ cert.secondUsed cert.copySecond)
      (proper _ cert.firstUsed _ cert.secondUsed cert.between)⟩
    intro x hx y hy edge
    obtain ⟨xOld,xKeep⟩ := List.mem_filter.mp hx
    obtain ⟨yOld,yKeep⟩ := List.mem_filter.mp hy
    exact proper x xOld y yOld ((trim_adjacent xKeep yKeep).symm.trans edge)

theorem reduce_exact {g : Graph} {e w : Edge} (scope : Scoped g) (cert : Admissible g e w) :
    Colourable (reduce g (e,w)) 3 ↔ Colourable g 3 := by
  have kept : e.1 ∈ (trim g w).1 := List.mem_filter.mpr ⟨cert.rootUsed,cert.rootOutside⟩
  exact (PairQuotient.normalize_exact _ 3).trans
    ((PairQuotient.identify_exact (trim_scoped scope w) kept cert.differentEnds 3).trans (boundary_exact cert))

def neighborsOutside (g : Graph) (w : Edge) : List Nat :=
  (shadows g w.1).filter (outside w)

def endpoints (ns : List Nat) : Edge :=
  let x := ns.getD 0 0
  let y := ns.getD 1 0
  (min x y,max x y)

def inspect (g : Graph) (w : Edge) : Option Block :=
  let ns := neighborsOutside g w
  let b := (endpoints ns,w)
  if ns.length == 2 && checked g b then some b else none

def choice (g : Graph) : Option Block := g.2.findSome? (inspect g)

def step (g : Graph) : Graph := ((choice g).map (reduce g)).getD g

theorem inspect_sound {g : Graph} {w : Edge} {b : Block} (found : inspect g w = some b) :
    Admissible g b.1 b.2 := by
  dsimp only [inspect] at found
  split at found
  · rename_i test
    obtain rfl := Option.some.inj found.symm
    exact checked_exact.mp (Bool.and_eq_true_iff.mp test).2
  · contradiction

theorem choice_sound {g : Graph} {b : Block} (found : choice g = some b) :
    Admissible g b.1 b.2 := by
  obtain ⟨_,_,hit⟩ := List.exists_of_findSome?_eq_some found
  exact inspect_sound hit

theorem step_exact {g : Graph} (scope : Scoped g) : Colourable (step g) 3 ↔ Colourable g 3 := by
  cases found : choice g with
  | none => simp [step,found]
  | some b =>
    rcases b with ⟨e,w⟩
    simpa only [step,found,Option.map_some,Option.getD_some] using reduce_exact scope (choice_sound found)

theorem reduce_vertices (g : Graph) (b : Block) : (reduce g b).1.Sublist g.1 :=
  (List.filter_sublist (p := fun x => x != b.1.2)).trans (List.filter_sublist (p := outside b.2))

theorem reduce_smaller {g : Graph} {b : Block} (cert : Admissible g b.1 b.2) :
    (reduce g b).1.length < g.1.length := by
  refine Nat.lt_of_not_ge fun bound => ?_
  have eq := (reduce_vertices g b).eq_of_length_le bound
  have used : b.1.2 ∈ (reduce g b).1 := eq.symm ▸ cert.copyUsed
  have h := (List.mem_filter.mp used).2
  simp at h

theorem step_progress (g : Graph) : step g = g ∨ (step g).1.length < g.1.length := by
  cases found : choice g with
  | none => exact .inl (by simp [step,found])
  | some b =>
    exact .inr (by simpa only [step,found,Option.map_some,Option.getD_some] using reduce_smaller (choice_sound found))

def Within (original current : Graph) : Prop :=
  current.1.Sublist original.1 ∧ current.2.Sublist (PairQuotient.pool original.1)

theorem within_initial (g : Graph) : Within g (PairQuotient.normalize g) :=
  ⟨List.Sublist.refl _,PairQuotient.normalize_edges _⟩

theorem step_within {original current : Graph} (prior : Within original current) :
    Within original (step current) := by
  cases found : choice current with
  | none => simpa [step,found] using prior
  | some b =>
    have sub := (reduce_vertices current b).trans prior.1
    have ends := (PairQuotient.normalize_edges (PairQuotient.identify (trim current b.2) b.1)).trans
      (PairQuotient.pool_sublist sub)
    simpa only [step,found,Option.map_some,Option.getD_some] using
      (show Within original (reduce current b) from ⟨sub,ends⟩)

theorem step_scoped {g : Graph} (scope : Scoped g) : Scoped (step g) := by
  cases found : choice g with
  | none => simpa [step,found] using scope
  | some b => simpa only [step,found,Option.map_some,Option.getD_some,reduce] using
      PairQuotient.normalize_scoped (PairQuotient.identify (trim g b.2) b.1)

def run (g : Graph) : Graph := step^[g.1.length] (PairQuotient.normalize g)

theorem iterate_exact (g : Graph) (i : Nat) (scope : Scoped g) :
    Colourable (step^[i] g) 3 ↔ Colourable g 3 := by
  induction i generalizing g with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (step g) (step_scoped scope)).trans (step_exact scope)

theorem run_exact (g : Graph) : Colourable (run g) 3 ↔ Colourable g 3 :=
  (iterate_exact _ _ (PairQuotient.normalize_scoped g)).trans (PairQuotient.normalize_exact g 3)

private theorem fixed_after (n : Nat) (g : Graph) (bound : g.1.length ≤ n) :
    step (step^[n] g) = step^[n] g := by
  induction n generalizing g with
  | zero =>
    rcases step_progress g with stable | down
    · exact stable
    · omega
  | succ n ih =>
    rcases step_progress g with stable | down
    · rw [Function.iterate_fixed stable,stable]
    · rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem run_fixed (g : Graph) : step (run g) = run g := fixed_after _ _ le_rfl

theorem run_exhausts (g : Graph) : choice (run g) = none := by
  cases found : choice (run g) with
  | none => rfl
  | some b =>
    have smaller := reduce_smaller (choice_sound found)
    have fixed := run_fixed g
    simp only [step,found,Option.map_some,Option.getD_some] at fixed
    rw [fixed] at smaller
    exact (Nat.lt_irrefl _ smaller).elim

theorem run_of_round (g final : Graph) {i : Nat} (budget : i ≤ g.1.length)
    (found : step^[i] (PairQuotient.normalize g) = final) (stable : choice final = none) :
    run g = final := by
  have rest : g.1.length = (g.1.length-i)+i := by omega
  have stop : step final = final := by simp [step,stable]
  unfold run
  rw [rest,Function.iterate_add_apply,found,Function.iterate_fixed stop]

def looped (g : Graph) : Bool := g.1.any fun x => adjacent g x x

theorem looped_sound {g : Graph} (bad : looped g = true) : ¬ Colourable g 3 := by
  obtain ⟨x,used,edge⟩ := List.any_eq_true.mp bad
  rintro ⟨paint,fit⟩
  exact fit x used x used edge rfl

def refutes (g : Graph) : Bool := looped g || SquareParity.rejects g

def rejects (g : Graph) : Bool := refutes (run g)

theorem rejects_sound {g : Graph} (bad : rejects g = true) : ¬ Colourable g 3 := by
  intro colour
  have found := (run_exact g).mpr colour
  rcases Bool.or_eq_true_iff.mp bad with loop | parity
  · exact looped_sound loop found
  · exact SquareParity.rejects_sound parity found

def attempt (s : Mixed) : Option Bool :=
  match readGraph s with
  | some g => if rejects g then some false else none
  | none => none

theorem attempt_exact {s : Mixed} {b : Bool} (hit : attempt s = some b) : b = true ↔ Satisfiable s := by
  unfold attempt at hit
  cases found : readGraph s with
  | none => simp [found] at hit
  | some g =>
    cases bad : rejects g
    · simp [found,bad] at hit
    · have no : b = false := by simpa [found,bad] using hit.symm
      subst b
      exact iff_of_false Bool.false_ne_true (fun sat => rejects_sound bad ((read_graph_exact found).mp sat))

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt (Raw.decode f)).orElse fun _ => SquareParity.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at hit
  cases direct : attempt (Raw.decode f) with
  | none =>
    rw [direct,Option.orElse_none] at hit
    exact SquareParity.solve_cnf_exact hit
  | some d =>
    rw [direct,Option.orElse_some,Option.some.injEq] at hit
    subst d
    exact (attempt_exact direct).trans (Raw.decode_sat f)

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (prior : SquareParity.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  rw [solveCNF]
  cases direct : attempt (Raw.decode f) with
  | none => exact prior
  | some a =>
    have agrees : a = true ↔ b = true :=
      ((attempt_exact direct).trans (Raw.decode_sat f)).trans (SquareParity.solve_cnf_exact prior).symm
    exact congrArg some (Bool.eq_iff_iff.mpr agrees)

end CanonicalResidual.ColourApexFold.DiamondReduction

import ResidualAffineCertificate
import CslibFrontier.Logics.Propositional.CNF.Eval

/-! Classify ternary relations expressible by a binary CNF and affine equations on the same names. -/
namespace CanonicalResidual.TernaryMixedRelation

open Cslib.Logic.PL Cslib.Complexity

abbrev Point := Bool × Bool × Bool
abbrev Coordinate := Fin 3
abbrev Relation := Point → Bool
abbrev Equations := AffineSystem Coordinate

def points : List Point :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

def indices : List Coordinate := [0,1,2]

theorem points_complete (p : Point) : p ∈ points := by
  rcases p with ⟨u,v,w⟩
  cases u <;> cases v <;> cases w <;> decide

theorem indices_complete (i : Coordinate) : i ∈ indices := by
  fin_cases i <;> decide

def reads (p : Point) (i : Coordinate) : Bool :=
  if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2

def toggle (p : Point) (i : Coordinate) : Point :=
  if i = 0 then (!p.1,p.2.1,p.2.2) else if i = 1 then (p.1,!p.2.1,p.2.2) else (p.1,p.2.1,!p.2.2)

def parity (p : Point) : Bool := (p.1 ^^ p.2.1) ^^ p.2.2

def combine (p q r : Point) : Point :=
  ((p.1 ^^ q.1) ^^ r.1, (p.2.1 ^^ q.2.1) ^^ r.2.1, (p.2.2 ^^ q.2.2) ^^ r.2.2)

def block (p : Point) (i : Coordinate) : Clause Coordinate :=
  if i = 0 then [(1,!p.2.1),(2,!p.2.2)] else
  if i = 1 then [(0,!p.1),(2,!p.2.2)] else [(0,!p.1),(1,!p.2.1)]

theorem block_width (p : Point) (i : Coordinate) : (block p i).length = 2 := by
  fin_cases i <;> rfl

theorem block_false (p q : Point) (i : Coordinate) :
    (block p i).eval (reads q) = false ↔ q = p ∨ q = toggle p i := by
  revert p q i
  decide +kernel

private theorem agrees_except (p : Point) (i j : Coordinate) (apart : j ≠ i) :
    reads (toggle p i) j = reads p j := by
  revert p i j
  decide +kernel

theorem toggle_parity (p : Point) (i : Coordinate) : parity (toggle p i) = !parity p := by
  revert p i
  decide +kernel

private theorem span_pair (p q : Point) (different : q ≠ p) (same : parity q = parity p) :
    p = combine (toggle p 0) (toggle p 1) q ∨ p = combine (toggle p 0) (toggle p 2) q ∨
      p = combine (toggle p 1) (toggle p 2) q := by
  revert p q
  decide +kernel

theorem affine_combine (es : Equations) {p q r : Point} (hp : es.Holds (reads p))
    (hq : es.Holds (reads q)) (hr : es.Holds (reads r)) : es.Holds (reads (combine p q r)) := by
  intro e he
  have atBit (i : Coordinate) : reads (combine p q r) i = (reads p i + reads q i) + reads r i := by
    fin_cases i <;> rfl
  have rowP := hp e he
  have rowQ := hq e he
  have rowR := hr e he
  change (e.vars.map (reads p)).sum = e.rhs at rowP
  change (e.vars.map (reads q)).sum = e.rhs at rowQ
  change (e.vars.map (reads r)).sum = e.rhs at rowR
  change (e.vars.map (reads (combine p q r))).sum = e.rhs
  rw [funext atBit,List.sum_map_add,List.sum_map_add,rowP,rowQ,rowR]
  cases e.rhs <;> rfl

private theorem unmentioned {r : Clause Coordinate} (short : r.length ≤ 2) :
    ∃ i : Coordinate, ∀ l ∈ r, l.1 ≠ i := by
  rcases r with _ | ⟨⟨v,b⟩,_ | ⟨⟨w,c⟩,tail⟩⟩
  · exact ⟨0,by simp⟩
  · revert v b
    decide +kernel
  · have nil : tail = [] := by simpa using short
    subst tail
    revert v w b c
    decide +kernel

theorem binary_neighbors (f : CNF Coordinate) (width : ∀ r ∈ f, r.length ≤ 2) (p : Point)
    (supports : ∀ i, f.eval (reads (toggle p i)) = true) : f.eval (reads p) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,absent⟩ := unmentioned (width r hr)
  have same : Clause.eval (reads (toggle p i)) r = Clause.eval (reads p) r :=
    Clause.eval_congr fun l hl => agrees_except p i l.1 (absent l hl)
  exact same ▸ (CNF.eval_eq_true_iff ..).mp (supports i) r hr

def pairClosures (t : Relation) : CNF Coordinate :=
  points.flatMap fun p => if t p then [] else
    (indices.filter (fun i => !(t (toggle p i)))).map (block p)

theorem pairClosures_width (t : Relation) : ∀ r ∈ pairClosures t, r.length ≤ 2 := by
  intro r hr
  obtain ⟨p,_,used⟩ := List.mem_flatMap.mp hr
  by_cases live : t p = true
  · simp [live] at used
  · rw [ite_eq_right live] at used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    exact (block_width p i).le

theorem pairClosures_sound (t : Relation) (p : Point) (model : t p = true) :
    (pairClosures t).eval (reads p) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨q,_,used⟩ := List.mem_flatMap.mp hr
  by_cases live : t q = true
  · simp [live] at used
  · rw [ite_eq_right live] at used
    obtain ⟨i,selected,rfl⟩ := List.mem_map.mp used
    have off := (List.mem_filter.mp selected).2
    apply Bool.eq_true_of_not_eq_false
    intro wrong
    rcases (block_false q p i).mp wrong with rfl | isNeighbor
    · exact live model
    · rw [← isNeighbor,model] at off
      contradiction

theorem pairClosures_exact (t : Relation) (p : Point) :
    (pairClosures t).eval (reads p) = true ↔ t p = true ∨ ∀ i, t (toggle p i) = true := by
  constructor
  · intro good
    by_cases yes : t p = true
    · exact Or.inl yes
    · right
      intro i
      by_contra neighbor
      have no : t (toggle p i) = false := Bool.eq_false_iff.mpr neighbor
      have inRows : block p i ∈ pairClosures t := List.mem_flatMap.mpr
        ⟨p,points_complete p,by
          rw [ite_eq_right yes]
          exact List.mem_map_of_mem (List.mem_filter.mpr ⟨indices_complete i,by simp [no]⟩)⟩
      have odd := (CNF.eval_eq_true_iff ..).mp good _ inRows
      rw [(block_false p p i).mpr (Or.inl rfl)] at odd
      contradiction
  · rintro (yes | all)
    · exact pairClosures_sound t p yes
    · exact binary_neighbors _ (pairClosures_width t) p fun i => pairClosures_sound t _ (all i)

def BinaryHole (t : Relation) : Prop := ∃ p, t p = false ∧ ∀ i, t (toggle p i) = true

def ConstantParity (t : Relation) : Prop := ∃ rhs, ∀ p, t p = true → parity p = rhs

def Representable (t : Relation) : Prop := ∃ es : Equations, ∃ g : CNF Coordinate,
  (∀ r ∈ g, r.length ≤ 2) ∧ ∀ p, t p = true ↔ es.Holds (reads p) ∧ g.eval (reads p) = true

def parityRow (rhs : Bool) : AffineEquation Coordinate := ⟨[0,1,2],rhs⟩

theorem parityRow_exact (p : Point) (rhs : Bool) : (parityRow rhs).Holds (reads p) ↔ parity p = rhs := by
  rcases p with ⟨u,v,w⟩
  cases u <;> cases v <;> cases w <;> cases rhs <;> decide

theorem parity_intersection_exact (t : Relation) {rhs : Bool} (valid : ∀ p, t p = true → parity p = rhs)
    (p : Point) : t p = true ↔ parity p = rhs ∧ (pairClosures t).eval (reads p) = true := by
  refine ⟨fun hit => ⟨valid _ hit,pairClosures_sound t _ hit⟩,?_⟩
  rintro ⟨same,frame⟩
  rcases (pairClosures_exact t p).mp frame with already | neighbors
  · exact already
  · have opposite := valid _ (neighbors 0)
    rw [toggle_parity,same] at opposite
    cases rhs <;> contradiction

theorem hole_obstruction (t : Relation) {p q : Point} (missing : t p = false)
    (neighbors : ∀ i, t (toggle p i) = true) (present : t q = true) (same : parity q = parity p) :
    ¬ Representable t := by
  rintro ⟨es,g,width,exact'⟩
  have pins (i : Coordinate) := (exact' _).mp (neighbors i)
  have binary := binary_neighbors g width p fun i => (pins i).2
  have qDifferent : q ≠ p := fun h => Bool.false_ne_true (missing.symm.trans (h ▸ present))
  have odd := ((exact' q).mp present).1
  have affine : es.Holds (reads p) := by
    rcases span_pair p q qDifferent same with h | h | h
    · rw [h]; exact affine_combine es (pins 0).1 (pins 1).1 odd
    · rw [h]; exact affine_combine es (pins 0).1 (pins 2).1 odd
    · rw [h]; exact affine_combine es (pins 1).1 (pins 2).1 odd
  exact Bool.false_ne_true (missing.symm.trans ((exact' p).mpr ⟨affine,binary⟩))

theorem classification (t : Relation) : Representable t ↔ ¬ BinaryHole t ∨ ConstantParity t := by
  constructor
  · intro exact'
    by_cases hole : BinaryHole t
    · right
      obtain ⟨p,missing,neighbors⟩ := hole
      refine ⟨!parity p,fun q present => ?_⟩
      have different : parity q ≠ parity p := fun same => hole_obstruction t missing neighbors present same exact'
      cases hp : parity p <;> cases hq : parity q <;> simp_all
    · exact Or.inl hole
  · rintro (no | ⟨rhs,valid⟩)
    · refine ⟨[],pairClosures t,pairClosures_width t,fun p => ?_⟩
      have noRows : AffineSystem.Holds ([] : Equations) (reads p) := fun _ h => (List.not_mem_nil h).elim
      rw [and_iff_right noRows]
      refine ⟨pairClosures_sound t p,fun a => ?_⟩
      rcases (pairClosures_exact t p).mp a with model | good
      · exact model
      · cases hp : t p
        · exact (no ⟨p,hp,good⟩).elim
        · rfl
    · refine ⟨[parityRow rhs],pairClosures t,pairClosures_width t,fun p => ?_⟩
      simpa only [AffineSystem.Holds,List.forall_mem_singleton,parityRow_exact] using
        parity_intersection_exact t valid p

abbrev Table := List Point

def holeAt (t : Table) (p : Point) : Bool :=
  !(t.contains p) && (indices.all fun i => t.contains (toggle p i))

def hasHole (t : Table) : Bool := points.any (holeAt t)

theorem hasHole_exact (t : Table) : hasHole t = true ↔ BinaryHole t.contains := by
  simp only [hasHole,holeAt,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,BinaryHole]
  exact ⟨fun ⟨p,_,h,all⟩ => ⟨p,h,fun i => all i (indices_complete i)⟩,
    fun ⟨p,h,all⟩ => ⟨p,points_complete p,h,fun i _ => all i⟩⟩

def isParity (t : Table) (rhs : Bool) : Bool := t.all (fun p => parity p == rhs)

theorem isParity_exact (t : Table) (rhs : Bool) : isParity t rhs = true ↔
    ∀ p, t.contains p = true → parity p = rhs := by
  simp only [isParity,List.all_eq_true,List.contains_iff_mem,beq_iff_eq]

def mode (t : Table) : Option (Option Bool) :=
  if hasHole t then
    if isParity t false then some (some false) else if isParity t true then some (some true) else none
  else some none

theorem mode_domain (t : Table) : (mode t).isSome = true ↔ Representable t.contains := by
  rw [classification]
  by_cases h : hasHole t = true
  · have hole := (hasHole_exact t).mp h
    rw [or_iff_right (not_not.mpr hole)]
    by_cases even : isParity t false = true
    · rw [mode,ite_eq_left h,ite_eq_left even]
      exact ⟨fun _ => ⟨false,(isParity_exact t false).mp even⟩,fun _ => rfl⟩
    · by_cases odd : isParity t true = true
      · rw [mode,ite_eq_left h,ite_eq_right even,ite_eq_left odd]
        exact ⟨fun _ => ⟨true,(isParity_exact t true).mp odd⟩,fun _ => rfl⟩
      · simp only [mode,ite_eq_left h,ite_eq_right even,ite_eq_right odd,Option.isSome_none,Bool.false_eq_true,false_iff]
        rintro ⟨rhs,present⟩
        cases rhs
        · exact even ((isParity_exact t _).mpr present)
        · exact odd ((isParity_exact t _).mpr present)
  · have no : ¬ BinaryHole t.contains := fun e => h ((hasHole_exact t).mpr e)
    simp [mode,h,no]

theorem mode_binary {t : Table} (found : mode t = some none) : ¬ BinaryHole t.contains := by
  intro hole
  have h := (hasHole_exact t).mpr hole
  unfold mode at found
  rw [ite_eq_left h] at found
  split at found
  · simp at found
  · split at found <;> contradiction

theorem mode_parity {t : Table} {rhs : Bool} (found : mode t = some (some rhs)) :
    ∀ p, t.contains p = true → parity p = rhs := by
  unfold mode at found
  split at found
  · split at found
    · have same : rhs = false := by simpa using found.symm
      subst rhs
      exact (isParity_exact t false).mp ‹isParity t false = true›
    · split at found
      · have same : rhs = true := by simpa using found.symm
        subst rhs
        exact (isParity_exact t true).mp ‹isParity t true = true›
      · contradiction
  · simp at found

def patches (t : Table) (rhs : Bool) : CNF Coordinate :=
  (points.filter (fun p => parity p == rhs && !t.contains p)).map (fun p => block p 0)

theorem patches_count (t : Table) (rhs : Bool) :
    (patches t rhs).length = (points.filter (fun p => parity p == rhs && !t.contains p)).length :=
  List.length_map _

theorem patches_exact (t : Table) {rhs : Bool} (valid : ∀ p, t.contains p = true → parity p = rhs)
    (p : Point) : t.contains p = true ↔ parity p = rhs ∧ (patches t rhs).eval (reads p) = true := by
  have sameParity (q : Point) (on : parity p = rhs) (matchQ : parity q = rhs)
      (wrong : (block q 0).eval (reads p) = false) : p = q := by
    rcases (block_false q p 0).mp wrong with eq | neighbor
    · exact eq
    · rw [neighbor,toggle_parity,matchQ] at on
      cases rhs <;> contradiction
  constructor
  · intro hit
    refine ⟨valid p hit,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨q,selected,rfl⟩ := List.mem_map.mp hr
    have h := (List.mem_filter.mp selected).2
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
    apply Bool.eq_true_of_not_eq_false
    intro wrong
    have equal := sameParity q (valid p hit) h.1 wrong
    exact Bool.false_ne_true (h.2.symm.trans (equal ▸ hit))
  · rintro ⟨on,good⟩
    by_contra miss
    have pOff : t.contains p = false := Bool.eq_false_iff.mpr miss
    have listed : block p 0 ∈ patches t rhs := List.mem_map.mpr
      ⟨p,List.mem_filter.mpr ⟨points_complete p,by
        simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true']
        exact ⟨on,pOff⟩⟩,rfl⟩
    have done := (CNF.eval_eq_true_iff ..).mp good _ listed
    rw [(block_false p p 0).mpr (Or.inl rfl)] at done
    contradiction

def output (t : Table) : Option Bool → CNF Coordinate
  | none => (pairClosures t.contains).dedup
  | some rhs => patches t rhs

theorem output_width (t : Table) (charge : Option Bool) : ∀ r ∈ output t charge, r.length ≤ 2 := by
  cases charge with
  | none => exact fun r hr => pairClosures_width t.contains r (List.mem_dedup.mp hr)
  | some rhs =>
    intro r hr
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
    exact (block_width p 0).le

theorem output_exact {t : Table} {charge : Option Bool} (found : mode t = some charge) (p : Point) :
    t.contains p = true ↔ (∀ rhs ∈ charge.toList, parity p = rhs) ∧ (output t charge).eval (reads p) = true := by
  cases charge with
  | none =>
    change t.contains p = true ↔ (∀ rhs ∈ ([] : List Bool), parity p = rhs) ∧
      CNF.eval (reads p) ((pairClosures t.contains).dedup) = true
    have unchanged : CNF.eval (reads p) ((pairClosures t.contains).dedup) = true ↔
        (pairClosures t.contains).eval (reads p) = true := by
      simp only [CNF.eval_eq_true_iff,List.mem_dedup]
    rw [and_iff_right (List.forall_mem_nil _),unchanged]
    refine ⟨pairClosures_sound _ p,?_⟩
    intro model
    rcases (pairClosures_exact _ p).mp model with yes | neighbors
    · exact yes
    · cases h : t.contains p
      · exact (mode_binary found ⟨p,h,neighbors⟩).elim
      · rfl
  | some rhs => simpa only [Option.toList_some,List.forall_mem_singleton,output] using patches_exact t (mode_parity found) p

end CanonicalResidual.TernaryMixedRelation

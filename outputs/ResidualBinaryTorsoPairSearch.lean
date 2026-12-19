import ResidualBinaryTorsoActualCoveringPhases

/-! A size-two transversal of the ternary supports can be found by
looking at one row and, for each of its positions, the first missed row. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1650000

def ternary (f : CNF Nat) : CNF Nat := f.filter fun r => decide (r.length = 3)

theorem ternary_mem {f : CNF Nat} {r : Clause Nat} : r ∈ ternary f ↔ r ∈ f ∧ r.length = 3 := by
  simp [ternary]

def uses (x : Nat) (r : Clause Nat) : Bool := r.any fun l => l.1 == x

theorem uses_exact (x : Nat) (r : Clause Nat) :
    uses x r = true ↔ ∃ l ∈ r,l.1 = x := by
  simp [uses,List.any_eq_true]

def hits (p : Ends) (r : Clause Nat) : Bool := uses p.1 r || uses p.2 r

theorem hits_exact (p : Ends) (r : Clause Nat) :
    hits p r = true ↔ Hits p r := by
  simp only [hits,Bool.or_eq_true_iff,uses_exact,Hits]
  constructor
  · rintro (⟨l,used,tag⟩ | ⟨l,used,tag⟩)
    · exact ⟨l,used,.inl tag⟩
    · exact ⟨l,used,.inr tag⟩
  · rintro ⟨l,used,left | right⟩
    · exact .inl ⟨l,used,left⟩
    · exact .inr ⟨l,used,right⟩

def missing (p : CNF Nat × Nat) : Option (Clause Nat) :=
  p.1.find? fun r => !(uses p.2 r)

def extensions (p : CNF Nat × Nat) : List Ends :=
  match missing p with
  | none => [(p.2,p.2)]
  | some row => row.map fun l => (p.2,l.1)

def candidates (rows : CNF Nat) : List Ends :=
  match rows with
  | [] => [(0,0)]
  | first :: _ => first.flatMap fun l => extensions (rows,l.1)

def valid (p : CNF Nat × Ends) : Bool := p.1.all (hits p.2)

def search (f : CNF Nat) : Option Ends :=
  let rows := ternary f
  (candidates rows).find? fun p => valid (rows,p)

def Covers (f : CNF Nat) (p : Ends) : Prop := ∀ r ∈ f,r.length = 3 → Hits p r

theorem valid_iff (rows : CNF Nat) (p : Ends) :
    valid (rows,p) = true ↔ ∀ r ∈ rows,Hits p r := by
  simp [valid,List.all_eq_true,hits_exact]

private theorem extension_suffices (rows : CNF Nat) (x y : Nat)
    (cover : ∀ r ∈ rows,Hits (x,y) r) :
    ∃ p ∈ extensions (rows,x),∀ r ∈ rows,Hits p r := by
  cases found : missing (rows,x) with
  | none =>
    refine ⟨(x,x),by simp [extensions,found],?_⟩
    intro r used
    have notMissing := (List.find?_eq_none.mp found) r used
    have on : uses x r = true := by
      cases h : uses x r <;> simp [h] at notMissing ⊢
    exact (hits_exact (x,x) r).mp (Bool.or_eq_true_iff.mpr (.inl on))
  | some row =>
    have raw : rows.find? (fun r => !uses x r) = some row := found
    have foundRow := List.mem_of_find?_eq_some raw
    have off : (!uses x row) = true := List.find?_some (p := fun r => !uses x r) raw
    obtain ⟨l,used,left | right⟩ := cover row foundRow
    · have on := (uses_exact x row).mpr ⟨l,used,left⟩
      simp [on] at off
    · refine ⟨(x,y),?_,cover⟩
      rw [extensions,found]
      exact List.mem_map.mpr ⟨l,used,by simp [right]⟩

private theorem candidates_contain_cover (rows : CNF Nat) (given : Ends)
    (cover : ∀ r ∈ rows,Hits given r) :
    ∃ p ∈ candidates rows,∀ r ∈ rows,Hits p r := by
  cases rows with
  | nil => exact ⟨(0,0),List.mem_cons_self,fun _ h => (List.not_mem_nil h).elim⟩
  | cons head tail =>
    obtain ⟨l,used,left | right⟩ := cover head List.mem_cons_self
    · have oriented : ∀ r ∈ head :: tail,Hits (l.1,given.2) r := by simpa [left] using cover
      obtain ⟨p,hp,all⟩ := extension_suffices (head :: tail) l.1 given.2 oriented
      exact ⟨p,List.mem_flatMap.mpr ⟨l,used,hp⟩,all⟩
    · have oriented : ∀ r ∈ head :: tail,Hits (l.1,given.1) r := by
        intro r hr
        obtain ⟨m,hm,h | h⟩ := cover r hr
        · exact ⟨m,hm,.inr h⟩
        · exact ⟨m,hm,.inl (h.trans right.symm)⟩
      obtain ⟨p,hp,all⟩ := extension_suffices (head :: tail) l.1 given.1 oriented
      exact ⟨p,List.mem_flatMap.mpr ⟨l,used,hp⟩,all⟩

theorem search_sound {f : CNF Nat} {p : Ends} (out : search f = some p) : Covers f p := by
  have raw : (candidates (ternary f)).find? (fun q => valid (ternary f,q)) = some p := out
  have good := (valid_iff (ternary f) p).mp (List.find?_some (p := fun q => valid (ternary f,q)) raw)
  exact fun r used three => good r (ternary_mem.mpr ⟨used,three⟩)

theorem search_none_iff (f : CNF Nat) : search f = none ↔ ¬ ∃ p,Covers f p := by
  constructor
  · intro missing
    rintro ⟨p,cover⟩
    have yes (r : Clause Nat) (used : r ∈ ternary f) : Hits p r :=
      cover r (ternary_mem.mp used).1 (ternary_mem.mp used).2
    obtain ⟨q,available,good⟩ := candidates_contain_cover (ternary f) p yes
    have off := List.find?_eq_none.mp missing q available
    exact off ((valid_iff _ _).mpr good)
  · intro no
    cases decided : search f with
    | none => rfl
    | some p => exact (no ⟨p,search_sound decided⟩).elim

private theorem extensions_bound {rows : CNF Nat} (narrow : ∀ r ∈ rows,r.length ≤ 3) (x : Nat) :
    (extensions (rows,x)).length ≤ 3 := by
  unfold extensions
  split
  · simp
  · rename_i row out
    simpa using narrow row (List.mem_of_find?_eq_some out)

private theorem flat_bound {rows : CNF Nat} (narrow : ∀ r ∈ rows,r.length ≤ 3) (r : Clause Nat) :
    (r.flatMap (fun l => extensions (rows,l.1))).length ≤ 3*r.length := by
  induction r with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have bound := extensions_bound narrow head.1
    omega

theorem candidate_bound (f : CNF Nat) : (candidates (ternary f)).length ≤ 9 := by
  cases listed : ternary f with
  | nil => rw [candidates]; decide
  | cons head tail =>
    have narrow (r : Clause Nat) (used : r ∈ head :: tail) : r.length ≤ 3 :=
      (ternary_mem.mp (listed.symm ▸ used)).2.le
    have bound := flat_bound narrow head
    have size := narrow head List.mem_cons_self
    change (head.flatMap fun l => extensions (head::tail,l.1)).length ≤ 9
    omega

def attempt (f : CNF Nat) : Option Bool :=
  (TwoTerminal.finishBinary f).orElse <| fun _ =>
    if f.all (fun r => decide (r.length ≤ 3)) then
      (search f).bind (fun p => pairAnswer (prepare f,p))
    else none

theorem attempt_sound {f : CNF Nat} {b : Bool} (out : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold attempt at out
  cases first : TwoTerminal.finishBinary f with
  | some a =>
    have same : a = b := by simpa only [first,Option.orElse_some,Option.some.injEq] using out
    exact same ▸ TwoTerminal.finishBinary_sound first
  | none =>
    rw [first,Option.orElse_none] at out
    split at out
    · cases pair : search f with
      | none => simp only [pair,Option.bind_none,reduceCtorEq] at out
      | some p => exact pair_sound (by simpa only [pair,Option.bind_some] using out)
    · cases out

theorem attempt_of_cover {f : CNF Nat} (width : WidthThree f) (cover : ∃ p,Covers f p) :
    ∃ b : Bool,attempt f = some b := by
  cases first : TwoTerminal.finishBinary f with
  | some a => exact ⟨a,by simp only [attempt,first,Option.orElse_some]⟩
  | none =>
    have ready : f.all (fun r => decide (r.length ≤ 3)) = true :=
      List.all_eq_true.mpr fun r used => decide_eq_true (width r used)
    cases pair : search f with
    | none => exact ((search_none_iff f).mp pair cover).elim
    | some p =>
      obtain ⟨b,hit⟩ := covering_pair_decides width (search_sound pair)
      exact ⟨b,by simp only [attempt,first,Option.orElse_none,ite_eq_left ready,pair,Option.bind_some,hit]⟩

theorem attempt_none_iff {f : CNF Nat} (width : WidthThree f) (wide : ∃ r ∈ f,r.length = 3) :
    attempt f = none ↔ ¬ ∃ p,Covers f p := by
  constructor
  · intro openProblem cover
    obtain ⟨b,hit⟩ := attempt_of_cover width cover
    rw [openProblem] at hit
    cases hit
  · intro absent
    have no : search f = none := (search_none_iff f).mpr absent
    have early : TwoTerminal.finishBinary f = none := by
      obtain ⟨r,used,three⟩ := wide
      unfold TwoTerminal.finishBinary
      change (if f.all (fun x => decide (x.length ≤ 2)) then _ else _) = _
      refine ite_eq_right ?_
      intro good
      have small := of_decide_eq_true (List.all_eq_true.mp good r used)
      omega
    cases h : f.all (fun r => decide (r.length ≤ 3)) <;> simp [attempt,early,h,no]

section Native

open Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev U := encPair N N
private abbrev Us := encList U
private abbrev I := encPair C N
private abbrev V := encPair N R
private abbrev P := encPair C U
private abbrev Q := GuardImplicationTable.encOracle
private abbrev F := encPair C R
private abbrev K := encPair Q (encList N)
private abbrev D := encPair K (encPair C F)
private abbrev O := encOption B

theorem ternary_poly : ComputableInPolyTime ternary C C :=
  filter (beq (length_list L) (const 3))

theorem uses_poly : ComputableInPolyTime (fun p : Nat × Clause Nat => uses p.1 p.2) V B := by
  exact anyWithInput (test := fun (p : Nat × Clause Nat) l => l.1 == p.1) (snd N R)
    (beq (snd V L).fst' (fst V L).fst')

theorem hits_poly : ComputableInPolyTime (fun p : Ends × Clause Nat => hits p.1 p.2) (encPair U R) B := by
  let names := fst U R
  let row := snd U R
  exact bool_or' (uses_poly.comp (names.fst'.prod row)) (uses_poly.comp (names.snd'.prod row))

theorem missing_poly : ComputableInPolyTime missing I (encOption R) := by
  exact findWithInput (test := fun (p : CNF Nat × Nat) r => !(uses p.2 r)) (fst C N)
    (bool_not.comp (uses_poly.comp ((fst I R).snd'.prod (snd I R))))

attribute [local irreducible] missing ComputableInPolyTime encList encPair in
theorem extensions_poly : ComputableInPolyTime extensions I Us := by
  let input := fst I R
  let frame := encPair I R
  have both := (snd C N).prod (snd C N)
  have alone := cons' both (const [])
  have step := mapWithInput (f := fun (p : (CNF Nat × Nat) × Clause Nat) l => (p.1.2,l.1))
    (snd I R) ((fst frame L).fst'.snd'.prod (snd frame L).fst')
  have run := optionElimWithInput (body := fun (p : CNF Nat × Nat) r => r.map fun l => (p.2,l.1))
    missing_poly alone step
  exact run.of_enc_eq (fun p => by unfold extensions; cases missing p <;> rfl)

attribute [local irreducible] extensions ComputableInPolyTime in
theorem candidates_poly : ComputableInPolyTime candidates C Us := by
  have first : ComputableInPolyTime (fun f : CNF Nat => f.headD []) C R :=
    listHeadDWithInput (id' (encIn := encList R)) (const (encOut := R) [])
  have add : ComputableInPolyTime (fun p : CNF Nat × Literal Nat => extensions (p.1,p.2.1))
      (encPair C L) Us := extensions_poly.comp ((fst C L).prod (snd C L).fst')
  have branch := flatMapWithInput (encB := U)
    (f := fun (rows : CNF Nat) (l : Literal Nat) => extensions (rows,l.1)) first add
  have empty := listIsEmpty' R
  exact (empty.ite (const [(0,0)]) branch).of_enc_eq (fun f => by cases f <;> rfl)

theorem valid_poly : ComputableInPolyTime valid P B := by
  exact allWithInput (test := fun (p : CNF Nat × Ends) r => hits p.2 r) (fst C U)
    (hits_poly.comp ((fst P R).snd'.prod (snd P R)))

attribute [local irreducible] valid candidates ternary ComputableInPolyTime encList encPair in
theorem search_poly : ComputableInPolyTime search C (encOption U) := by
  have first := findWithInput (test := fun (rows : CNF Nat) p => valid (rows,p))
    candidates_poly valid_poly
  exact (first.comp ternary_poly).of_enc_eq (fun _ => rfl)

attribute [local irreducible] prepare pairAnswer search TwoTerminal.finishBinary ComputableInPolyTime encList encPair in
theorem attempt_poly : ComputableInPolyTime attempt C O := by
  have run := pair_answer_poly.comp ((prepare_poly.comp (fst C U)).prod (snd C U))
  have hit := optionElimWithInput (body := fun (f : CNF Nat) p => pairAnswer (prepare f,p))
    search_poly (const none) run
  have gate := (computableInPolyTime_all_length_le 3).ite hit (const none)
  have result := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    TwoTerminal.finishBinary_poly gate ((optionSome B).comp (snd C B))
  exact result.of_enc_eq (fun f => by
    unfold attempt
    cases TwoTerminal.finishBinary f with
    | some b => rfl
    | none =>
      by_cases wide : f.all (fun r => decide (r.length ≤ 3)) = true
      · simp only [Option.orElse_none,ite_eq_left wide]
        cases search f <;> rfl
      · simp only [Option.orElse_none,ite_eq_right wide]
        rfl)

end Native

def path (n : Nat) : CNF Nat :=
  (List.range n).flatMap fun i =>
    [[(2*i,true),(2*i+1,true),(2*i+2,true)],[(2*i,false),(2*i+1,false),(2*i+2,false)]]

-- Four edges have a covering pair spanning nonadjacent rows. Five do not.
#eval [4,5].map fun n =>
  let f := path n
  (search f,attempt f,CoveringPhases.Components.solve f)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch

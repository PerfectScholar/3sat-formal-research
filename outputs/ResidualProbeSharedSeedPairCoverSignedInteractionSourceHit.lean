import ResidualProbeSharedSeedPairCoverSignedInteractionBoundaryNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceHit

open Cslib.Logic.PL

abbrev Lit := Literal Nat

def consistent (l r : Lit) : Bool := l.1 != r.1 || l.2 == r.2

def missed (f : CNF Nat) (l : Lit) : CNF Nat := f.filter fun row => !row.contains l

def acceptsRight (ls : CNF Nat) (l r : Lit) : Bool :=
  consistent l r && ls.all (fun row => row.contains r)

def acceptsMissed (ls : CNF Nat) (l : Lit) : Bool :=
  ls.isEmpty || (ls.headD []).any fun r => acceptsRight ls l r

def acceptsLeft (f : CNF Nat) (l : Lit) : Bool := acceptsMissed (missed f l) l

def detects (f : CNF Nat) : Bool := f.isEmpty || (f.headD []).any (acceptsLeft f)

def Hits (f : CNF Nat) (l r : Lit) : Prop :=
  consistent l r = true ∧ ∀ row ∈ f, l ∈ row ∨ r ∈ row

private theorem missed_mem {f : CNF Nat} {l : Lit} {row : Clause Nat} :
    row ∈ missed f l ↔ row ∈ f ∧ l ∉ row := by simp [missed]

theorem accepts_left_iff (f : CNF Nat) (l : Lit) :
    acceptsLeft f l = true ↔ ∃ r, Hits f l r := by
  cases rest : missed f l with
  | nil =>
    have all : ∀ row ∈ f, l ∈ row := by
      intro row seen
      by_contra no
      have bad := (missed_mem (f := f)).mpr ⟨seen,no⟩
      simp [rest] at bad
    exact iff_of_true (by simp [acceptsLeft,acceptsMissed,rest])
      ⟨l,by simp [consistent],fun row hr => .inl (all row hr)⟩
  | cons q qs =>
    constructor
    · intro yes
      change acceptsMissed (missed f l) l = true at yes
      rw [rest] at yes
      have tests : (q.any fun r => acceptsRight (q :: qs) l r) = true := by
        simpa [acceptsMissed] using yes
      obtain ⟨r,_,ready⟩ := List.any_eq_true.mp tests
      have data : consistent l r = true ∧ ∀ row ∈ q :: qs, r ∈ row := by
        simpa [acceptsRight,List.all_eq_true] using ready
      refine ⟨r,data.1,fun row seen => ?_⟩
      by_cases lHit : l ∈ row
      · exact .inl lHit
      · exact .inr (data.2 row (rest ▸ missed_mem.mpr ⟨seen,lHit⟩))
    · rintro ⟨r,consistentRight,formula⟩
      have covers : ∀ row ∈ q :: qs, r ∈ row := by
        intro row used
        have member := missed_mem.mp (rest.symm ▸ used : row ∈ missed f l)
        exact (formula row member.1).resolve_left member.2
      have coversQ : r ∈ q := covers q List.mem_cons_self
      have ready : acceptsRight (q :: qs) l r = true := by
        simpa [acceptsRight,List.all_eq_true] using And.intro consistentRight covers
      have scan := List.any_eq_true.mpr ⟨r,coversQ,ready⟩
      simpa [acceptsLeft,acceptsMissed,rest] using scan

private theorem hits_flip {f : CNF Nat} {l r : Lit} (h : Hits f l r) : Hits f r l := by
  obtain ⟨agree,hit⟩ := h
  refine ⟨?_,fun row use => (hit row use).symm⟩
  have either : l.1 ≠ r.1 ∨ l.2 = r.2 := by simpa [consistent] using agree
  have reverse : r.1 ≠ l.1 ∨ r.2 = l.2 := either.imp Ne.symm Eq.symm
  simpa [consistent] using reverse

theorem detects_exact (f : CNF Nat) : detects f = true ↔ ∃ l r, Hits f l r := by
  cases f with
  | nil =>
    exact iff_of_true (by rfl) ⟨(0,true),(0,true),by simp [Hits,consistent]⟩
  | cons q qs =>
    change (false || q.any (acceptsLeft (q :: qs))) = true ↔ _
    simp only [Bool.false_or,List.any_eq_true]
    constructor
    · rintro ⟨l,_,ready⟩
      obtain ⟨r,h⟩ := (accepts_left_iff (q :: qs) l).mp ready
      exact ⟨l,r,h⟩
    · rintro ⟨l,r,h⟩
      rcases h.2 q List.mem_cons_self with left | right
      · exact ⟨l,left,(accepts_left_iff (q :: qs) l).mpr ⟨r,h⟩⟩
      · exact ⟨r,right,(accepts_left_iff (q :: qs) r).mpr ⟨l,hits_flip h⟩⟩

theorem detects_sound {f : CNF Nat} (yes : detects f = true) : f.Satisfiable := by
  obtain ⟨l,r,ok,hit⟩ := (detects_exact f).mp yes
  let a : Nat → Bool := fun v => if v = l.1 then l.2 else r.2
  have left : a l.1 = l.2 := by simp [a]
  have right : a r.1 = r.2 := by
    by_cases same : r.1 = l.1
    · have sig : l.2 = r.2 := by simpa [consistent,same] using ok
      simp [a,same,sig]
    · simp [a,same]
  refine ⟨a,(CNF.eval_eq_true_iff a f).mpr fun row used => (Clause.eval_eq_true_iff a row).mpr ?_⟩
  exact (hit row used).elim (fun hl => ⟨l,hl,left⟩) (fun hr => ⟨r,hr,right⟩)

def pairChecks (f : CNF Nat) : Nat :=
  ((f.headD []).map fun l => ((missed f l).headD []).length).sum

theorem width_three_checks {f : CNF Nat} (wide : ∀ row ∈ f, row.length ≤ 3) : pairChecks f ≤ 9 := by
  have widthHead (rows : CNF Nat) (included : rows ⊆ f) : (rows.headD []).length ≤ 3 := by
    cases rows with
    | nil => simp
    | cons r ts => exact wide r (included List.mem_cons_self)
  have cost (xs : List Lit) : (xs.map fun l => ((missed f l).headD []).length).sum ≤ 3 * xs.length := by
    induction xs with
    | nil => simp
    | cons l tail ih =>
      have h := widthHead (missed f l) (fun _ used => (missed_mem.mp used).1)
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  exact (cost (f.headD [])).trans (by have h := widthHead f (fun _ x => x); omega)

def fromSAT (cap : Nat) (f : CNF Nat) : Option Bool :=
  if detects f then some true else Boundary.fromSAT cap f

theorem from_sat_exact {cap : Nat} {f : CNF Nat} {b : Bool} (answer : fromSAT cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases test : detects f with
  | false => exact Boundary.from_sat_exact (by simpa [fromSAT,test] using answer)
  | true =>
    have eq : true = b := by simpa [fromSAT,test] using answer
    subst b
    simp [detects_sound test]

theorem preserves_answer {cap : Nat} {f : CNF Nat} {b : Bool}
    (old : Boundary.fromSAT cap f = some b) : fromSAT cap f = some b := by
  cases test : detects f with
  | false => simp [fromSAT,test,old]
  | true =>
    have eq : b = true := (Boundary.from_sat_exact old).mpr (detects_sound test)
    simp [fromSAT,test,eq]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceHit

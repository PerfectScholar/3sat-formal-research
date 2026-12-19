import SharedCofactorChecked

/-! A uniform search for the ordered, guarded shared-tail class. CNFs in this
class may have arbitrary pivot-free rows and an unbounded common tail family.
The implementation receives only a CNF and enumerates its occurring names. -/
namespace CanonicalResidual.Coverage.SharedCofactorFold.Search

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SemanticSupport
open ThreeGroupsOneException (Formula Domain)

abbrev Probe := Formula × Nat
abbrev EP := encPair F encNat
abbrev ER := encPair EP R
abbrev Out := Nat × Formula
abbrev EZ := encPair encNat F

def noPivot (x : Nat) (r : Clause Nat) : Bool := !(r.map Prod.fst).contains x

def hasHead (b : Bool) (x : Nat) (r : Clause Nat) : Bool :=
  r.headD (x,!b) == (x,b)

def keep (s : Probe) : Formula := s.1.filter (noPivot s.2)

def bucket (b : Bool) (s : Probe) : Formula :=
  (s.1.filter (hasHead b s.2)).map List.tail

def recovered (s : Probe) : Parts :=
  let left := (bucket true s).reverse
  let right := (bucket false s).reverse
  ((keep s,left.tail.reverse),(left.headD [],right.headD []))

def proposal (s : Probe) : Request := (s.1,(s.2,recovered s))

def admissible (f : Formula) (x : Nat) : Bool := passes (proposal (f,x))

def pick (f : Formula) : Option Nat := f.vars.find? (admissible f)

def run (f : Formula) : Option Out :=
  (pick f).map (fun x => (x,folded (recovered (f,x))))

/-- Deliberately an ordered structural promise. It is defined without
mentioning success or the search code. -/
def Shape (f : Formula) : Prop :=
  ∃ x p, f = source x p ∧ Clean x p ∧ ∀ r ∈ folded p, r.length ≤ 3

def Target (f : Formula) : Prop := Domain f ∧ Shape f

private theorem keep_poly : ComputableInPolyTime keep EP F := by
  let rr := snd EP R
  have vars := (ComputableInPolyTime.map (fst encNat encBool)).comp rr
  have absent := bool_not.comp (contains vars (fst EP R).snd')
  exact filterWithInput (fst F encNat) absent

private theorem rowHead_poly (b : Bool) :
    ComputableInPolyTime (fun p : Probe × Clause Nat => hasHead b p.1.2 p.2) ER encBool := by
  let left := (fst EP R).snd'
  let missing := left.prod (const (encOut := encBool) (!b))
  let goal := left.prod (const (encOut := encBool) b)
  exact beq (listHeadDWithInput (snd EP R) missing) goal

private theorem bucket_poly (b : Bool) : ComputableInPolyTime (bucket b) EP F :=
  (ComputableInPolyTime.map (listTail L)).comp (filterWithInput (fst F encNat) (rowHead_poly b))

private theorem recovered_poly : ComputableInPolyTime recovered EP E := by
  let left := (listReverse R).comp (bucket_poly true)
  let right := (listReverse R).comp (bucket_poly false)
  have shared := (listReverse R).comp ((listTail R).comp left)
  have first := listHeadDWithInput left (const (encOut := R) [])
  have second := listHeadDWithInput right (const (encOut := R) [])
  exact (keep_poly.prod shared).prod (first.prod second)

theorem proposal_poly : ComputableInPolyTime proposal EP Q :=
  (fst F encNat).prod ((snd F encNat).prod recovered_poly)

theorem pick_poly : ComputableInPolyTime pick F (encOption encNat) :=
  findWithInput (test := admissible) SAT.computableInPolyTime_vars (passes_poly.comp proposal_poly)

/-- The same machine-time proof pays for finding the pivot, extracting the
proposal on failed tests, checking it, and producing the final fold. -/
theorem run_poly : ComputableInPolyTime run F (encOption EZ) := by
  have emit := (snd F encNat).prod (folded_poly.comp recovered_poly)
  exact optionMapWithInput (f := fun (f : Formula) x => (x,folded (recovered (f,x)))) pick_poly emit

private theorem clean_literal {x : Nat} {p : Parts} (h : Clean x p)
    {r : Clause Nat} (rIn : r ∈ namesBefore p) {l : Literal Nat} (site : l ∈ r) : l.1 ≠ x := by
  intro eq
  apply h
  exact eq ▸ CNF.mem_vars.mpr ⟨r,rIn,l.2,site⟩

private theorem keep_row {x : Nat} {r : Clause Nat} (clean : ∀ l ∈ r, l.1 ≠ x) :
    noPivot x r = true := by
  have absent : (r.map Prod.fst).contains x = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨l,seen,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hit)
    exact clean l seen eq
  rw [noPivot,absent]
  rfl

private theorem no_head {b : Bool} {x : Nat} {r : Clause Nat} (clean : ∀ l ∈ r, l.1 ≠ x) :
    hasHead b x r = false := by
  cases r with
  | nil => cases b <;> simp [hasHead]
  | cons l rest =>
    have h := clean l List.mem_cons_self
    apply Bool.eq_false_iff.mpr
    intro e
    have eq : l = (x,b) := beq_iff_eq.mp e
    exact h (congrArg Prod.fst eq)

private theorem keep_guarded (x : Nat) (b : Bool) (s : Formula) :
    (guarded x b s).filter (noPivot x) = [] := by
  induction s with
  | nil => rfl
  | cons r rest ih => simp [guarded,noPivot] at ih ⊢; exact ih

private theorem filter_head_guarded (b c : Bool) (x : Nat) (s : Formula) :
    (guarded x c s).filter (hasHead b x) = if c = b then guarded x c s else [] := by
  induction s with
  | nil => split <;> rfl
  | cons r rest ih =>
    cases b <;> cases c <;> simp_all [guarded,hasHead]

private theorem strip_guarded (b : Bool) (x : Nat) (s : Formula) :
    (guarded x b s).map List.tail = s := by
  induction s with
  | nil => rfl
  | cons r rest ih => simp [guarded] at ih ⊢; exact ih

private theorem keep_view {x : Nat} {p : Parts} (h : Clean x p) :
    keep (source x p,x) = p.1.1 := by
  have base : p.1.1.filter (noPivot x) = p.1.1 := List.filter_eq_self.mpr (fun r hr =>
    keep_row (fun l hl => clean_literal h (List.mem_append_left _ (List.mem_append_left _ hr)) hl))
  simp only [keep,source,List.filter_append,keep_guarded,List.append_nil,base]

private theorem bucket_view {x : Nat} {p : Parts} (h : Clean x p) (b : Bool) :
    bucket b (source x p,x) = p.1.2 ++ [if b then p.2.1 else p.2.2] := by
  have base : p.1.1.filter (hasHead b x) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨seen,hit⟩ := List.mem_filter.mp hr
    have miss := no_head (b := b) (fun l hl =>
      clean_literal h (List.mem_append_left _ (List.mem_append_left _ seen)) hl)
    rw [miss] at hit
    contradiction
  cases b <;> simp [bucket,source,List.filter_append,base,filter_head_guarded,strip_guarded]

theorem recover_exact {x : Nat} {p : Parts} (h : Clean x p) : recovered (source x p,x) = p := by
  simp [recovered,keep_view h,bucket_view h]

private theorem appears (x : Nat) (p : Parts) : x ∈ (source x p).vars :=
  CNF.mem_vars.mpr ⟨(x,true)::p.2.1,List.mem_append_right _ (List.mem_append_left _
    (List.mem_map_of_mem (f := ((x,true)::·)) (List.mem_append_right _ (by simp)))),true,by simp⟩

theorem find_complete {f : Formula} (h : Shape f) : ∃ o, run f = some o := by
  obtain ⟨x,p,rfl,clean,width⟩ := h
  have yes : admissible (source x p) x = true := by
    unfold admissible proposal
    rw [recover_exact clean]
    exact (passes_exact _).mpr ⟨rfl,clean,width⟩
  cases hit : pick (source x p) with
  | some y => simp [run,hit]
  | none =>
    have no := List.find?_eq_none.mp hit x (appears x p)
    simp [yes] at no

theorem joint {f : Formula} {x : Nat} {g : Formula} (hit : run f = some (x,g)) :
    (∀ a, g.eval a = true ↔ ∃ w : Nat → Bool, (∀ v, v ≠ x → w v = a v) ∧ f.eval w = true) ∧
    g.numVars < f.numVars ∧ (encCNF g).length ≤ (encCNF f).length ∧ ∀ r ∈ g, r.length ≤ 3 := by
  cases sel : pick f with
  | none => simp [run,sel] at hit
  | some v =>
    have eq : (v,folded (recovered (f,v))) = (x,g) := by simpa [run,sel] using hit
    rcases Prod.mk.inj eq with ⟨rfl,rfl⟩
    have yes : admissible f v = true := List.find?_some sel
    have accepted : checked (proposal (f,v)) = some (folded (recovered (f,v))) := by
      change (if admissible f v then some (folded (recovered (f,v))) else none) = _
      rw [ite_eq_left yes]
    exact checked_joint accepted

theorem covers_target {f : Formula} (h : Target f) : ∃ o, run f = some o := find_complete h.2

end CanonicalResidual.Coverage.SharedCofactorFold.Search

#print axioms CanonicalResidual.Coverage.SharedCofactorFold.Search.run_poly
#print axioms CanonicalResidual.Coverage.SharedCofactorFold.Search.find_complete
#print axioms CanonicalResidual.Coverage.SharedCofactorFold.Search.joint

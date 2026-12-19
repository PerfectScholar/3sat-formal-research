import ResidualCofactorIndependent
import ResidualAffineCertificateNative
import ResidualTwoTerminalNative

/-! Delete a mixed clause only when the retained-only header proves its retained part. -/
namespace CanonicalResidual.PhaseJoin.Cofactor.Trim

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Query := CNF Nat × List Nat
abbrev encNames := encList encNat
abbrev encQuery := encPair encCNF encNames

def header (q : Query) : CNF Nat := TwoTerminal.outsideRows q.1 q.2

def visible (hidden : List Nat) (r : Clause Nat) : Clause Nat := r.filter fun l => !hidden.contains l.1

def stay (q : Query) (r : Clause Nat) : Bool :=
  !TwoTerminal.touches q.2 r || !AffineCertificate.certifies (header q) (visible q.2 r)

def prune (q : Query) : CNF Nat := q.1.filter (stay q)

theorem header_kept (q : Query) : header q ⊆ prune q := by
  intro r used
  have check := List.mem_filter.mp used
  exact List.mem_filter.mpr ⟨check.1,by simp [stay,check.2]⟩

theorem erase_sound {q : Query} {r : Clause Nat} (erased : stay q r = false)
    {a : Nat → Bool} (headModel : (header q).eval a = true) : r.eval a = true := by
  have trace : AffineCertificate.certifies (header q) (visible q.2 r) = true := by
    cases h : AffineCertificate.certifies (header q) (visible q.2 r) <;> simp_all [stay]
  obtain ⟨l,hl,val⟩ := (Clause.eval_eq_true_iff ..).mp (AffineCertificate.certifies_sound trace headModel)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp hl).1,val⟩

theorem prune_exact (q : Query) (a : Nat → Bool) : (prune q).eval a = q.1.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro model r used
    have headModel := (CNF.eval_eq_true_iff ..).mpr fun g seen => model g (header_kept q seen)
    cases verdict : stay q r
    · exact erase_sound verdict headModel
    · exact model r (List.mem_filter.mpr ⟨used,verdict⟩)
  · intro model r used
    exact model r (List.mem_filter.mp used).1

theorem prune_project (q : Query) (a : Assignment) : project (prune q).eval q.2 a = project q.1.eval q.2 a := by
  have same : (prune q).eval = q.1.eval := funext (prune_exact q)
  rw [same]

private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit
private abbrev encPairRow := encPair encNames encRow
private abbrev encStay := encPair encQuery encRow

theorem header_poly : ComputableInPolyTime header encQuery encCNF := TwoTerminal.outsideRows_poly

theorem touches_poly :
    ComputableInPolyTime (fun p : List Nat × Clause Nat => TwoTerminal.touches p.1 p.2) encPairRow encBool :=
  anyWithInput (snd encNames encRow)
    (contains (fst encPairRow encLit).fst' (snd encPairRow encLit).fst')

theorem visible_poly :
    ComputableInPolyTime (fun p : List Nat × Clause Nat => visible p.1 p.2) encPairRow encRow := by
  have test : ComputableInPolyTime (fun p : (List Nat × Clause Nat) × Literal Nat => !p.1.1.contains p.2.1)
      (encPair encPairRow encLit) encBool :=
    bool_not.comp (contains (fst encPairRow encLit).fst' (snd encPairRow encLit).fst')
  exact filterWithInput (test := fun (p : List Nat × Clause Nat) (l : Literal Nat) => !p.1.contains l.1)
    (snd encNames encRow) test

theorem stay_poly : ComputableInPolyTime (fun p : Query × Clause Nat => stay p.1 p.2) encStay encBool := by
  let q := fst encQuery encRow
  let r := snd encQuery encRow
  let args := q.snd'.prod r
  have cert := AffineCertificate.certifies_poly.comp ((header_poly.comp q).prod (visible_poly.comp args))
  exact bool_or' (bool_not.comp (touches_poly.comp args)) (bool_not.comp cert)

theorem prune_poly : ComputableInPolyTime prune encQuery encCNF :=
  filterWithInput (test := stay) (fst encCNF encNames) stay_poly

theorem prune_size (q : Query) : (encCNF (prune q)).length ≤ (encCNF q.1).length :=
  length_encList_sublist encRow List.filter_sublist

end CanonicalResidual.PhaseJoin.Cofactor.Trim

#print axioms CanonicalResidual.PhaseJoin.Cofactor.Trim.prune_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.Trim.prune_project
#print axioms CanonicalResidual.PhaseJoin.Cofactor.Trim.prune_poly
#print axioms CanonicalResidual.PhaseJoin.Cofactor.Trim.prune_size

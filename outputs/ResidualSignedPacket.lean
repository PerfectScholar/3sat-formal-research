import ResidualComplementaryTripleReadNative
import ResidualPhaseRelativeBorderLearnNative

/-! Complete signed variants can replace a ternary row by their common retained literals. -/
namespace CanonicalResidual.SignedPacket

open Cslib.Logic.PL
open ProjectionWidth
open ComplementaryTriple (sameRow sameRow_eval)

abbrev Lit := Literal Nat
abbrev Row := Clause Nat
abbrev Packet := Row × CNF Nat
abbrev Triple := Lit × Lit × Lit

def four (p x y : Lit) : CNF Nat :=
  [[p,x,y],[p,x,Unate.flip y],[p,Unate.flip x,y],[p,Unate.flip x,Unate.flip y]]

def two (p q x : Lit) : CNF Nat := [[p,q,x],[p,q,Unate.flip x]]

def onePacket (t : Triple) : Packet := ([t.1],four t.1 t.2.1 t.2.2)
def twoPacket (t : Triple) : Packet := ([t.1,t.2.1],two t.1 t.2.1 t.2.2)

def packets (t : Triple) : List Packet :=
  [onePacket t,onePacket (t.2.1,t.1,t.2.2),onePacket (t.2.2,t.1,t.2.1),
    twoPacket t,twoPacket (t.1,t.2.2,t.2.1),twoPacket (t.2.1,t.2.2,t.1)]

def catalog : Row → List Packet
  | [p,q,r] => packets (p,q,r)
  | _ => []

def containsRow (p : CNF Nat × Row) : Bool := p.1.any (sameRow p.2)
def covers (p : CNF Nat × CNF Nat) : Bool := p.2.all fun r => containsRow (p.1,r)

def shorten (p : CNF Nat × Row) : Row :=
  ((catalog p.2).find? (fun q => covers (p.1,q.2))).elim p.2 Prod.fst

def sweep (f : CNF Nat) : CNF Nat := f.map fun r => shorten (f,r)

theorem four_eval (p x y : Lit) (a : Nat → Bool) : (four p x y).eval a = Clause.eval a [p] := by
  cases ep : p.eval a <;> cases ex : x.eval a <;> cases ey : y.eval a <;>
    simp [four,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Unate.eval_flip,ep,ex,ey]

theorem two_eval (p q x : Lit) (a : Nat → Bool) : (two p q x).eval a = Clause.eval a [p,q] := by
  cases ep : p.eval a <;> cases eq : q.eval a <;> cases ex : x.eval a <;>
    simp [two,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Unate.eval_flip,ep,eq,ex]

private theorem catalog_exact {r : Row} {p : Packet} (listed : p ∈ catalog r) :
    p.1 ⊆ r ∧ p.1.length ≤ 2 ∧ p.2.length ≤ 4 ∧ ∀ a : Nat → Bool,p.2.eval a = p.1.eval a := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;> simp [catalog,packets] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals 
    simp only [onePacket,twoPacket,List.length_cons,List.length_nil]
    refine ⟨?_,by decide,by simp [four,two],?_⟩
    · intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht ⊢
      tauto
    · first | exact four_eval _ _ _ | exact two_eval _ _ _

theorem catalog_bound (r : Row) : (catalog r).length ≤ 6 := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;> simp [catalog,packets]

theorem variant_bound {r : Row} {p : Packet} (used : p ∈ catalog r) : p.2.length ≤ 4 :=
  (catalog_exact used).2.2.1

theorem covers_of_subset {f g : CNF Nat} (subset : g ⊆ f) : covers (f,g) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  apply List.any_eq_true.mpr
  have self : sameRow r r = true := by
    simp [sameRow,List.all_eq_true]
  exact ⟨r,subset hr,self⟩

theorem covers_sound {f g : CNF Nat} (accepted : covers (f,g) = true)
    {a : Nat → Bool} (model : f.eval a = true) : g.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨q,inF,same⟩ := List.any_eq_true.mp (List.all_eq_true.mp accepted r hr)
  exact (sameRow_eval same a).trans ((CNF.eval_eq_true_iff ..).mp model q inF)

theorem short_when_matches {f : CNF Nat} {r : Row} {q : Packet} (used : q ∈ catalog r)
    (ready : covers (f,q.2) = true) : (shorten (f,r)).length ≤ 2 := by
  cases selected : (catalog r).find? (fun p => covers (f,p.2)) with
  | none => exact False.elim ((List.find?_eq_none.mp selected) q used ready)
  | some p =>
    have size := (catalog_exact (List.mem_of_find?_eq_some selected)).2.1
    simpa [shorten,selected] using size

theorem shorten_subset (f : CNF Nat) (r : Row) : shorten (f,r) ⊆ r := by
  unfold shorten
  cases selected : (catalog r).find? (fun p => covers (f,p.2)) with
  | none => exact fun _ hr => hr
  | some q => exact (catalog_exact (List.mem_of_find?_eq_some selected)).1

theorem shorten_budget (f : CNF Nat) (r : Row) :
    (shorten (f,r)).length ≤ r.length ∧
      ((shorten (f,r)).length = r.length → shorten (f,r) = r) := by
  cases selected : (catalog r).find? (fun p => covers (f,p.2)) with
  | none => simp [shorten,selected]
  | some q =>
    have used := List.mem_of_find?_eq_some selected
    have wide : r.length = 3 := by
      rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;> simp_all [catalog]
    have small := (catalog_exact used).2.1
    have shrinks : (shorten (f,r)).length ≤ 2 := by simpa only [shorten,selected,Option.elim_some] using small
    exact ⟨by omega,fun h => False.elim (by omega)⟩

private theorem shorten_consequence {f : CNF Nat} {r : Row} (used : r ∈ f)
    {a : Nat → Bool} (model : f.eval a = true) : (shorten (f,r)).eval a = true := by
  unfold shorten
  cases selected : (catalog r).find? (fun p => covers (f,p.2)) with
  | none => exact (CNF.eval_eq_true_iff ..).mp model r used
  | some q =>
    have law := (catalog_exact (List.mem_of_find?_eq_some selected)).2.2.2 a
    have checked := List.find?_some (p := fun p : Packet => covers (f,p.2)) selected
    exact law.symm.trans (covers_sound checked model)

theorem sweep_model (f : CNF Nat) (a : Nat → Bool) : (sweep f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro model r used
    have paid := model (shorten (f,r)) (List.mem_map_of_mem used)
    obtain ⟨l,listed,value⟩ := (Clause.eval_eq_true_iff ..).mp paid
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,shorten_subset f r listed,value⟩
  · intro model q used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    exact shorten_consequence hr ((CNF.eval_eq_true_iff ..).mpr model)

theorem sweep_width {f : CNF Nat}
    (coverage : ∀ r ∈ f, r.length ≤ 2 ∨ ∃ p ∈ catalog r,covers (f,p.2) = true) :
    ∀ s ∈ sweep f,s.length ≤ 2 := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  rcases coverage r hr with small | ⟨q,listed,ready⟩
  · rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
    · simp [shorten,catalog]
    · simp [shorten,catalog]
    · simp [shorten,catalog]
    · simp at small
  · exact short_when_matches listed ready

end CanonicalResidual.SignedPacket

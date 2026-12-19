import ResidualPhasePrimeBasis

namespace CanonicalResidual.ProjectionWidth.OneOpposition

open Cslib.Logic.PL Turing.MultiTapeTM
open BinarySubstitution (encCNF)
open PrimeBasis (Aligned deny deny_literal deny_holds deny_minimal_false deny_repair charges_map)

abbrev Faces := Key × Key

def branch (p : Faces) (b : Bool) : Key := if b then p.2 else p.1
def basis (p : Faces) (b : Bool) : Key := minimal (branch p b)
def demand (p : Faces) : Key := basis p false ∪ basis p true
def side (p : Faces) (r : Row) : Bool := decide (r ∉ basis p false)
def covered (p : Faces) (b : Bool) (r : Row) : Prop := ∃ s ∈ basis p b, s ⊆ r

instance (p : Faces) (b : Bool) (r : Row) : Decidable (covered p b r) := by
  unfold covered
  infer_instance

def tagged (p : Faces) (x : Nat) (r : Row) : Row :=
  if covered p (!(side p r)) r then r else insert (x,!(side p r)) r

noncomputable def reconstruct (p : Faces) (x : Nat) : CNF Nat := (demand p).toList.map fun r => (tagged p x r).toList

def Model (p : Faces) (x : Nat) (a : Nat → Bool) : Prop := Holds a (branch p (a x))

def Away (f : Key) (x : Nat) : Prop := ∀ r ∈ f, ∀ l ∈ r, l.1 ≠ x

def Stable (p : Faces) (x : Nat) (sign : Nat → Bool) : Prop := ∀ b, Aligned (branch p b) sign ∧ Away (branch p b) x

theorem side_mem {p : Faces} {r : Row} (hr : r ∈ demand p) : r ∈ basis p (side p r) := by
  classical
  by_cases h : r ∈ basis p false
  · simp [side,h]
  · have other := (Finset.mem_union.mp hr).resolve_left h
    simpa [side,h] using other

theorem demand_mem {p : Faces} {b : Bool} {r : Row} (hr : r ∈ basis p b) : r ∈ demand p := by
  cases b
  · exact Finset.mem_union_left _ hr
  · exact Finset.mem_union_right _ hr

private theorem opposite_of_ne {a b : Bool} (different : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem needed_side {p : Faces} {b : Bool} {r : Row} (hr : r ∈ basis p b)
    (need : ¬ covered p (!(side p r)) r) : b = side p r := by
  by_contra different
  apply need
  exact ⟨r,opposite_of_ne different ▸ hr,Finset.Subset.refl r⟩

theorem holds_agree {f : Key} {x : Nat} (away : Away f x) {a b : Nat → Bool}
    (same : ∀ v, v ≠ x → a v = b v) : Holds a f ↔ Holds b f := by
  constructor
  · intro model r hr
    obtain ⟨l,hit,good⟩ := model r hr
    exact ⟨l,hit,(same l.1 (away r hr l hit)).symm.trans good⟩
  · intro model r hr
    obtain ⟨l,hit,good⟩ := model r hr
    exact ⟨l,hit,(same l.1 (away r hr l hit)).trans good⟩

theorem reconstruct_exact (p : Faces) (x : Nat) (a : Nat → Bool) :
    (reconstruct p x).eval a = true ↔ Model p x a := by
  simp only [reconstruct,CNF.eval_map_eq_true_iff,Clause.eval_eq_true_iff,Finset.mem_toList,Model]
  constructor
  · intro good
    apply (holds_minimal a _).mp
    intro r hr
    have picked := good r (demand_mem hr)
    by_cases shared : covered p (!(side p r)) r
    · simpa only [tagged,ite_eq_left shared] using picked
    · obtain ⟨l,seen,value⟩ := picked
      rw [tagged,ite_eq_right shared] at seen
      rcases Finset.mem_insert.mp seen with rfl | inside
      · have impossible := (needed_side hr shared).symm.trans value
        cases h : side p r <;> simp [h] at impossible
      · exact ⟨l,inside,value⟩
  · intro valid r hr
    have belongs := side_mem hr
    by_cases same : a x = side p r
    · rw [same] at valid
      obtain ⟨l,hl,good⟩ := valid r (minimal_subset _ belongs)
      exact ⟨l,by unfold tagged; split <;> simp [hl],good⟩
    · have opposite := opposite_of_ne same
      by_cases shared : covered p (!(side p r)) r
      · have stripped : tagged p x r = r := by simp [tagged,shared]
        obtain ⟨s,hs,sub⟩ := shared
        rw [opposite] at valid
        obtain ⟨l,hl,good⟩ := valid s (minimal_subset _ hs)
        exact ⟨l,by rw [stripped]; exact sub hl,good⟩
      · exact ⟨(x,!(side p r)),by simp [tagged,shared],opposite⟩

private def counter (p : Faces) (x : Nat) (sign : Nat → Bool) (r : Row) : Nat → Bool :=
  Function.update (deny sign r) x (side p r)

private theorem counter_fails {p : Faces} {x : Nat} {sign : Nat → Bool} (stable : Stable p x sign)
    {r : Row} (hr : r ∈ demand p) : ¬ Model p x (counter p x sign r) := by
  intro model
  have b := side_mem hr
  have same (v : Nat) (off : v ≠ x) : counter p x sign r v = deny sign r v := Function.update_of_ne off ..
  have actual : Holds (counter p x sign r) (branch p (side p r)) := by
    simpa only [Model,counter,Function.update_self] using model
  exact deny_minimal_false (stable _).1 b ((holds_agree (stable (side p r)).2 same).mp actual)

private theorem counter_repaired {p : Faces} {x : Nat} {sign : Nat → Bool} (stable : Stable p x sign)
    {r : Row} (hr : r ∈ demand p) {l : Literal Nat} (hl : l ∈ r) :
    Model p x (Function.update (counter p x sign r) l.1 l.2) := by
  have prime := side_mem hr
  have off := (stable _).2 r (minimal_subset _ prime) l hl
  have version := deny_repair (stable _).1 prime hl
  have sameOnOutside (v : Nat) (outside : v ≠ x) :
      Function.update (counter p x sign r) l.1 l.2 v = Function.update (deny sign r) l.1 l.2 v := by
    by_cases atL : v = l.1
    · subst v
      simp
    · simp only [Function.update_of_ne atL,counter,Function.update_of_ne outside]
  have state := (holds_agree (stable (side p r)).2 sameOnOutside).mpr version
  have other : x ≠ l.1 := off.symm
  simpa only [Model,Function.update_of_ne other,counter,Function.update_self] using state

private theorem counter_switches {p : Faces} {x : Nat} {sign : Nat → Bool} (stable : Stable p x sign)
    {r : Row} (needed : ¬ covered p (!(side p r)) r) :
    Model p x (Function.update (counter p x sign r) x (!(side p r))) := by
  have good : Holds (deny sign r) (branch p (!(side p r))) := (holds_minimal _ _).mp
    ((deny_holds (fun t ht => (stable (!(side p r))).1 t (minimal_subset _ ht)) _).mpr
      (fun t ht sub => needed ⟨t,ht,sub⟩))
  have same (v : Nat) (off : v ≠ x) :
      Function.update (counter p x sign r) x (!(side p r)) v = deny sign r v := by
    simp only [counter,Function.update_of_ne off]
  have yes := (holds_agree (stable (!(side p r))).2 same).mpr good
  simpa only [Model,Function.update_self] using yes

theorem obligation_rows {p : Faces} {x : Nat} {sign : Nat → Bool} (stable : Stable p x sign) {g : CNF Nat}
    (exactRep : ∀ a, g.eval a = true ↔ Model p x a) :
    ∃ choose : Row → Clause Nat, (↑(demand p) : Set Row).InjOn choose ∧
      ∀ r ∈ demand p, choose r ∈ g ∧ ∀ l ∈ tagged p x r, l ∈ choose r := by
  classical
  have witness (r : Row) (hr : r ∈ demand p) : ∃ c ∈ g, c.eval (counter p x sign r) = false := by
    have bad : g.eval (counter p x sign r) ≠ true := fun yes => counter_fails stable hr ((exactRep _).mp yes)
    obtain ⟨c,hc⟩ := not_forall.mp (mt (CNF.eval_eq_true_iff (counter p x sign r) g).mpr bad)
    exact ⟨c,(not_imp.mp hc).1,Bool.eq_false_iff.mpr (not_imp.mp hc).2⟩
  let choose (r : Row) : Clause Nat := if hr : r ∈ demand p then (witness r hr).choose else []
  have picked (r : Row) (hr : r ∈ demand p) : choose r ∈ g ∧ (choose r).eval (counter p x sign r) = false := by
    simpa only [choose,dite_eq_left hr] using (witness r hr).choose_spec
  have exterior (r : Row) (hr : r ∈ demand p) (l : Literal Nat) (hl : l ∈ r) : l ∈ choose r := by
    have atModel := (exactRep _).mpr (counter_repaired stable hr hl)
    have needed := BinaryBasis.required_literal (picked r hr).2 ((CNF.eval_eq_true_iff ..).mp atModel _ (picked r hr).1)
      (fun v off => Function.update_of_ne off ..)
    have prime := side_mem hr
    obtain ⟨alignment,away⟩ := stable (side p r)
    have off := away r (minimal_subset _ prime) l hl
    have signed := alignment r (minimal_subset _ prime) l hl
    have equal : (l.1,sign l.1) = l := Prod.ext rfl signed.symm
    have offValue : counter p x sign r l.1 = !l.2 := by
      rw [counter,Function.update_of_ne off,deny,equal,ite_eq_left hl,signed]
    simpa only [offValue,Bool.not_not,Prod.mk.eta] using needed
  have pipe (r s : Row) (hr : r ∈ demand p) (hs : s ∈ demand p) (equal : choose r = choose s) : r ⊆ s := by
    intro l hl
    by_contra absent
    have prime := side_mem hr
    obtain ⟨alignment,away⟩ := stable (side p r)
    have off := away r (minimal_subset _ prime) l hl
    have signed := alignment r (minimal_subset _ prime) l hl
    have now : counter p x sign s l.1 = l.2 := (Function.update_of_ne off ..).trans ((deny_literal signed).mpr absent)
    have good : (choose s).eval (counter p x sign s) = true := (Clause.eval_eq_true_iff ..).mpr
      ⟨l,equal ▸ exterior r hr l hl,now⟩
    exact Bool.false_ne_true ((picked s hs).2.symm.trans good)
  refine ⟨choose,fun r hr s hs eq => Finset.Subset.antisymm (pipe r s hr hs eq) (pipe s r hs hr eq.symm),?_⟩
  intro r hr
  refine ⟨(picked r hr).1,?_⟩
  intro l seen
  by_cases shared : covered p (!(side p r)) r
  · exact exterior r hr l (by simpa only [tagged,ite_eq_left shared] using seen)
  · rw [tagged,ite_eq_right shared] at seen
    rcases Finset.mem_insert.mp seen with rfl | inside
    · have good := (exactRep _).mpr (counter_switches stable shared)
      have carries := BinaryBasis.required_literal (picked r hr).2
        ((CNF.eval_eq_true_iff ..).mp good _ (picked r hr).1) (fun v off => Function.update_of_ne off ..)
      simpa only [counter,Function.update_self] using carries
    · exact exterior r hr l inside

theorem reconstruct_optimum {p : Faces} {x : Nat} {sign : Nat → Bool} (stable : Stable p x sign) {g : CNF Nat}
    (exactRep : ∀ a, g.eval a = true ↔ Model p x a) :
    (reconstruct p x).length ≤ g.length ∧ (encCNF (reconstruct p x)).length ≤ (encCNF g).length ∧
      ∀ r ∈ demand p, ∃ c ∈ g, (tagged p x r).card ≤ c.length := by
  classical
  obtain ⟨choose,inj,tracks⟩ := obligation_rows stable exactRep
  have sub (r : Row) (hr : r ∈ demand p) : (tagged p x r).toList ⊆ choose r :=
    fun l hl => (tracks r hr).2 l (Finset.mem_toList.mp hl)
  let rows := (demand p).toList
  have nodup : (rows.map choose).Nodup :=
    (List.nodup_map_iff_inj_on (Finset.nodup_toList _)).mpr
      (fun r hr s hs => inj (Finset.mem_toList.mp hr) (Finset.mem_toList.mp hs))
  have contained : rows.map choose ⊆ g := by
    intro c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    exact (tracks r (Finset.mem_toList.mp hr)).1
  have fits (r : Row) (hr : r ∈ rows) :
      (BatchBinary.encRow (tagged p x r).toList).length ≤ (BatchBinary.encRow (choose r)).length := by
    obtain ⟨order,same,kept⟩ := List.subperm_iff.mp ((Finset.nodup_toList _).subperm (sub r (Finset.mem_toList.mp hr)))
    exact (length_encList_sublist BatchBinary.encLit kept).trans_eq
      ((same.flatMap_right (Turing.MultiTapeTM.frame ∘ BatchBinary.encLit)).length_eq)
  obtain ⟨order,same,kept⟩ := List.subperm_iff.mp (nodup.subperm contained)
  have count := kept.length_le.trans_eq same.length_eq
  have bill := (length_encList_sublist BatchBinary.encRow kept).trans_eq
    ((same.flatMap_right (Turing.MultiTapeTM.frame ∘ BatchBinary.encRow)).length_eq)
  exact ⟨by simpa only [reconstruct,List.length_map,rows] using count,
    (charges_map rows (fun r => (tagged p x r).toList) choose fits).trans bill,
    fun r hr => ⟨choose r,(tracks r hr).1,by simpa only [Finset.length_toList] using
      (Finset.nodup_toList _).length_le_of_subset (sub r hr)⟩⟩

theorem width_complete {p : Faces} {x : Nat} {sign : Nat → Bool} (stable : Stable p x sign) (k : Nat) :
    (∀ r ∈ demand p, (tagged p x r).card ≤ k) ↔
      ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ k) ∧ ∀ a, g.eval a = true ↔ Model p x a := by
  constructor
  · intro cap
    refine ⟨reconstruct p x,?_,reconstruct_exact p x⟩
    intro r hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    simpa only [Finset.length_toList] using cap b (Finset.mem_toList.mp hb)
  · rintro ⟨g,wide,exactRep⟩ r hr
    obtain ⟨c,hc,size⟩ := (reconstruct_optimum stable exactRep).2.2 r hr
    exact size.trans (wide c hc)

end CanonicalResidual.ProjectionWidth.OneOpposition

#print axioms CanonicalResidual.ProjectionWidth.OneOpposition.reconstruct_exact
#print axioms CanonicalResidual.ProjectionWidth.OneOpposition.reconstruct_optimum
#print axioms CanonicalResidual.ProjectionWidth.OneOpposition.width_complete

import ResidualBinaryInterfaceSaturation

/-! A fully coupled interior cannot hide an untouched ternary clause. -/
namespace CanonicalResidual.BinaryInterface

open Cslib.Logic.PL
open TwoTerminal (localRows mem_local specification bits_complete)

theorem no_interface_of_pair_cooccurrence (f : CNF Nat)
    (pairs : ∀ u ∈ f.vars, ∀ v ∈ f.vars, u ≠ v →
      ∃ r ∈ f, (∃ l ∈ r, l.1 = u) ∧ (∃ l ∈ r, l.1 = v))
    (wide : ∀ x ∈ f.vars, ∀ y ∈ f.vars, x ≠ y →
      ∃ r ∈ f, 3 ≤ r.length ∧ ∀ l ∈ r, l.1 ≠ x ∧ l.1 ≠ y) :
    locate f = none := by
  cases found : locate f with
  | none => rfl
  | some q =>
    obtain ⟨admitted,boundaryLeft,boundaryRight⟩ := locate_spec found
    obtain ⟨layout,binary,_cost⟩ := (accepts_iff f q).mp admitted
    obtain ⟨different,_,_,nonempty,inSource,_,closed⟩ := layout
    obtain ⟨u,inside⟩ := List.exists_mem_of_ne_nil q.2 nonempty
    have uActive : u ∈ f.vars := CNF.mem_distinctVars.mp (inSource inside)
    have covers (v : Nat) (vActive : v ∈ f.vars) (left : v ≠ q.1.1) (right : v ≠ q.1.2) :
        v ∈ q.2 := by
      by_cases same : u = v
      · exact same ▸ inside
      obtain ⟨r,hr,⟨lu,hu,eqU⟩,⟨lv,hv,eqV⟩⟩ := pairs u uActive v vActive same
      have localRow : r ∈ localRows f q.2 := mem_local.mpr ⟨hr,lu,hu,eqU ▸ inside⟩
      have inScope := closed r localRow lv hv
      rw [eqV] at inScope
      exact inScope.resolve_right (fun h => h.elim left right)
    obtain ⟨r,hr,hwidth,avoid⟩ := wide q.1.1 boundaryLeft q.1.2 boundaryRight different
    obtain ⟨l,hl⟩ := List.length_pos_iff_exists_mem.mp (show 0 < r.length by omega)
    have active : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using hl⟩
    have localRow : r ∈ localRows f q.2 :=
      mem_local.mpr ⟨hr,l,hl,covers _ active (avoid l hl).1 (avoid l hl).2⟩
    have stays (g : CNF Nat) (v : Nat) (bit : Bool) (present : r ∈ g)
        (off : ∀ x ∈ r, x.1 ≠ v) : r ∈ g.restrict v bit := by
      have no : (v,bit) ∉ r := fun h => off (v,bit) h rfl
      have same : r.filter (fun x => decide (x ≠ (v,!bit))) = r :=
        List.filter_eq_self.mpr (fun x hx => decide_eq_true (fun eq =>
          off x hx (congrArg Prod.fst eq)))
      exact CNF.mem_restrict.mpr ⟨r,present,no,same⟩
    have inPhase : r ∈ specification f q.1 q.2 false false :=
      stays _ _ _ (stays _ _ _ localRow (fun x hx => (avoid x hx).1))
        (fun x hx => (avoid x hx).2)
    have checked := List.all_eq_true.mp binary _ (bits_complete false false)
    have short := (widthCheck_iff _).mp checked r inPhase
    omega

end CanonicalResidual.BinaryInterface

namespace CanonicalResidual.BinaryInterfaceSaturation

open Cslib.Logic.PL

theorem fixed_of_pair_cooccurrence (f : CNF Nat) (earlier : PivotChainClosure.fixed f)
    (pairs : ∀ u ∈ f.vars, ∀ v ∈ f.vars, u ≠ v →
      ∃ r ∈ f, (∃ l ∈ r, l.1 = u) ∧ (∃ l ∈ r, l.1 = v))
    (wide : ∀ x ∈ f.vars, ∀ y ∈ f.vars, x ≠ y →
      ∃ r ∈ f, 3 ≤ r.length ∧ ∀ l ∈ r, l.1 ≠ x ∧ l.1 ≠ y) : fixed f :=
  ⟨earlier,BinaryInterface.no_interface_of_pair_cooccurrence f pairs wide⟩

end CanonicalResidual.BinaryInterfaceSaturation

#print axioms CanonicalResidual.BinaryInterface.no_interface_of_pair_cooccurrence
#print axioms CanonicalResidual.BinaryInterfaceSaturation.fixed_of_pair_cooccurrence

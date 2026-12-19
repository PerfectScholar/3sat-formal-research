import ResidualWidePairCapacityBare
import ResidualWidePairIndexedStall

/-! For a pure ternary source the closed pair table reifies only
tautologies. Assigning one variable creates no units in either the source
or the compiled copy, so the indexed branch has no second test to perform. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.Bare

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoClauseConsequences (denial)
open TwoWideBinaryClosure.Cached (Lit letters)
open Reification (alphabet ban blocks blocks_mem)
open Reification.Conditioning (inspectBranch replayUnits)
open Reification.Conditioning.UnitIndex (cache inspectWith inspectWith_exact)

set_option maxHeartbeats 1800000

private theorem no_units {f : CNF Nat} (width : ∀ r ∈ f,r.length ≠ 1) : sourceUnits f = [] := by
  have empty : f.filter (fun r => r.length == 1) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r kept
    obtain ⟨hr,one⟩ := List.mem_filter.mp kept
    exact width r hr (beq_iff_eq.mp one)
  simp [sourceUnits,empty]

private theorem cofactor_has_no_unit {f : CNF Nat} (pure : Pure f) (v : Nat) (bit : Bool) :
    ∀ r ∈ f.restrict v bit,r.length ≠ 1 := by
  intro r used
  obtain ⟨row,hr,_,rfl⟩ := CNF.mem_restrict.mp used
  have unique := menus_nodup pure row hr
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp (pure.width row hr)
  by_cases ha : a = (v,!bit) <;> by_cases hb : b = (v,!bit) <;> by_cases hc : c = (v,!bit) <;>
    simp_all

theorem cofactor_unit_free {f : CNF Nat} (pure : Pure f) (v : Nat) (bit : Bool) :
    sourceUnits (f.restrict v bit) = [] := no_units (cofactor_has_no_unit pure v bit)

theorem bans_are_tautologies {f : CNF Nat} (pure : Pure f) {row : Clause Nat}
    (used : row ∈ blocks (alphabet f) (OneRowAbsorption.ready f)) :
    ∃ l : Lit,row = [l,l.negate] := by
  obtain ⟨⟨a,b⟩,left,right,missing,rfl⟩ := blocks_mem.mp used
  have ha : a ∈ letters f := by simpa only [alphabet,wide_eq_self pure] using left
  have hb : b ∈ letters f := by simpa only [alphabet,wide_eq_self pure] using right
  have opp : a = b.negate :=
    (absent_iff_opposite pure ha hb).mp (by simpa only [seed_fixed pure] using missing)
  subst a
  exact ⟨b,by simp [ban]⟩

theorem compiled_cofactor_unit_free {f : CNF Nat} (pure : Pure f) (v : Nat) (bit : Bool) :
    sourceUnits ((Reification.compile f).restrict v bit) = [] := by
  apply no_units
  intro r used
  obtain ⟨row,seen,miss,rfl⟩ := CNF.mem_restrict.mp used
  change row ∈ f ++ blocks (alphabet f) (OneRowAbsorption.ready f) at seen
  rcases List.mem_append.mp seen with original | added
  · exact cofactor_has_no_unit pure v bit _ (CNF.mem_restrict.mpr ⟨row,original,miss,rfl⟩)
  · obtain ⟨⟨name,sign⟩,rfl⟩ := bans_are_tautologies pure added
    by_cases same : name = v
    · subst name
      cases sign <;> cases bit <;> simp [Std.Sat.Literal.negate] at miss
    · simp [Std.Sat.Literal.negate,same]

theorem singleton_inspection_eq_cofactor {f : CNF Nat} (pure : Pure f) (l : Lit) :
    inspectWith (cache f) (f,[l]) = inspect (f.restrict l.1 (!l.2)) := by
  rw [inspectWith_exact]
  have original : ConditionalCapacity.residual f [l] = f.restrict l.1 (!l.2) := by
    simp [ConditionalCapacity.residual,denial,Std.Sat.Literal.negate,CNF.restrictList_cons,
      CNF.restrictList_nil,unitPrep,cofactor_unit_free pure]
  have reified : replayUnits (f,[l]) = f.restrict l.1 (!l.2) := by
    simp [replayUnits,denial,Std.Sat.Literal.negate,CNF.restrictList_cons,CNF.restrictList_nil,
      compiled_cofactor_unit_free pure]
  rw [inspectBranch,original,reified]
  cases inspect (f.restrict l.1 (!l.2)) <;> rfl

theorem finish_unchanged_iff_cofactors {f : CNF Nat} (pure : Pure f) :
    IndexedProbing.Closure.finish f = (true,none,f) ↔
      OppositeWedge f ∧ ∀ l : Lit, l.1 ∈ f.vars → inspect (f.restrict l.1 (!l.2)) = none := by
  rw [IndexedProbing.Closure.finish_stalls_iff,IndexedProbing.Closure.round_stalls_iff,
    inspect_declines_iff_opposite_wedge pure]
  simp only [singleton_inspection_eq_cofactor pure]

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.Bare


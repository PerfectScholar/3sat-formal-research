import ModThreePairMasksContract
import ResidualImplicationSyndromeScaffoldDifferences

/-! If the binary core admits the zero word and every singleton word, it
cannot fix a coordinate or identify two distinct coordinates. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.Contract

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences
  (basis basis_value)

set_option maxHeartbeats 2750000
set_option maxRecDepth 18000

def singletonWord (x i : Nat) : Bool := i == x

def AdmitsSingletons (g : CNF Nat) : Prop :=
  g.eval (fun _ => false) = true ∧ ∀ x,g.eval (singletonWord x) = true

private theorem choose_identity {g : CNF Nat} (thin : ∀ c ∈ g,c.length ≤ 2)
    (models : AdmitsSingletons g) (ns : List Nat) (x : Nat) :
    Backbone.choose ((GuardImplicationTable.build g,ns),x) = (none,(x,true)) := by
  have noPin : (Backbone.choose ((GuardImplicationTable.build g,ns),x)).1 = none := by
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro b got
    have fixed := (Backbone.choose_fixed_exact thin ⟨_,models.1⟩ ns x b).mp got
    cases b
    · simpa [singletonWord] using fixed _ (models.2 x)
    · simpa using fixed _ models.1
  have noAlias : Backbone.representative ((GuardImplicationTable.build g,ns),x) = (x,true) := by
    unfold Backbone.representative
    dsimp only
    cases found : ns.find? (fun y => Backbone.equivalent (GuardImplicationTable.build g) x y) with
    | none => rfl
    | some y =>
      have rel := (Backbone.equivalent_exact thin x y).mp (List.find?_some found)
      rcases rel with same | opposite
      · have xy : y = x := by simpa [singletonWord] using (same _ (models.2 x)).symm
        subst y
        have self : Backbone.related (GuardImplicationTable.build g) x (x,true) = true :=
          (Backbone.related_exact thin x (x,true)).mpr (fun a _ => by simp [Literal.eval])
        simp [self]
      · have impossible := opposite _ models.1
        simp at impossible
  unfold Backbone.choose
  split
  · rename_i high
    simp [Backbone.choose,high] at noPin
  · rename_i high
    split
    · rename_i low
      simp [Backbone.choose,high,low] at noPin
    · rw [noAlias]

theorem singleton_lookup {g : CNF Nat} (thin : ∀ c ∈ g,c.length ≤ 2) (models : AdmitsSingletons g)
    (ns : List Nat) (x : Nat) :
    Backbone.lookup (Backbone.entries (GuardImplicationTable.build g,ns),x) = (none,(x,true)) := by
  unfold Backbone.lookup
  dsimp only
  cases found : (Backbone.entries (GuardImplicationTable.build g,ns)).find? (fun e => e.1 == x) with
  | none => rfl
  | some e =>
    have key := beq_iff_eq.mp (List.find?_some (p := fun e : Nat × Backbone.Datum => e.1 == x) found)
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    change y = x at key
    subst y
    exact choose_identity thin models ns x

private theorem restore_identity {g : CNF Nat} (thin : ∀ c ∈ g,c.length ≤ 2) (models : AdmitsSingletons g)
    (ns : List Nat) (a : Nat → Bool) :
    Backbone.restore (Backbone.entries (GuardImplicationTable.build g,ns)) a = a := by
  funext x
  rw [Backbone.restore,singleton_lookup thin models]
  simp [Literal.eval]

private theorem dot_comm (cs ws : List F) : dot cs ws = dot ws cs := by
  induction cs generalizing ws with
  | nil => cases ws <;> rfl
  | cons c cs ih => cases ws <;> simp [dot,mul_comm,ih]

private theorem dot_zero_seed (cs : List F) (n : Nat) : dot cs (seed n (fun _ => false)) = 0 := by
  have z : seed n (fun _ => false) = List.replicate n 0 := by simp [seed,bit,Function.comp_def]
  rw [z]
  clear z
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih => cases n <;> simp [dot,List.replicate_succ,ih]

private theorem value_singleton {r : Row} {n x : Nat} (width : r.coeffs.length = n) (inside : x < n) :
    value r (seed n (singletonWord x)) = r.coeffs[x]'(width ▸ inside) - r.rhs := by
  have word : seed n (singletonWord x) = (basis n x).coeffs := by
    simp [seed,bit,singletonWord,basis,Function.comp_def]
  have read := basis_value r.coeffs x (width ▸ inside)
  rw [word,value,dot_comm]
  simpa [value,basis,width] using congrArg (fun z : F => z-r.rhs) read

private theorem row_eq_of_singletons {r s : Row} {n : Nat}
    (rLen : r.coeffs.length = n) (sLen : s.coeffs.length = n)
    (same : ∀ a : Nat → Bool,value r (seed n a) = value s (seed n a)) : r = s := by
  have constant := same (fun _ => false)
  simp only [value,dot_zero_seed,zero_sub,neg_inj] at constant
  have coeffs : r.coeffs = s.coeffs := by
    apply List.ext_getElem (rLen.trans sLen.symm)
    intro x xr xs
    have read := same (singletonWord x)
    have fits : x < n := rLen ▸ xr
    rw [value_singleton rLen fits,value_singleton sLen fits,constant] at read
    exact sub_left_inj.mp read
  cases r
  cases s
  exact (Row.mk.injEq ..).mpr ⟨coeffs,constant⟩

theorem reduce_eq_of_singletons {n : Nat} {rows : System} (width : Width n rows)
    (models : AdmitsSingletons (core rows)) : reduce n rows (GuardImplicationTable.build (core rows)) = rows := by
  change rows.map (collapse n (Backbone.entries (GuardImplicationTable.build (core rows),List.range n))) = rows
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro r hr
  change collapse n _ r = r
  apply row_eq_of_singletons (by simp [collapse]) (width r hr)
  intro a
  have eq := collapse_value (GuardImplicationTable.build (core rows)) a (width r hr)
  dsimp only at eq
  rw [restore_identity (core_width rows) models] at eq
  exact eq

theorem verdict_none_of_singletons {n : Nat} {rows : System} (width : Width n rows)
    (models : AdmitsSingletons (core rows)) (wide : rows.all available = false) : verdict n rows = none := by
  have coreSat : (core rows).Satisfiable := ⟨_,models.1⟩
  have clear : (GuardImplicationTable.build (core rows)).1 = false :=
    Bool.eq_false_iff.mpr (fun hit => (GuardImplicationTable.conflict_exact (core_width rows)).mp hit coreSat)
  have raw : PairMasks.verdict rows = none := by simp [PairMasks.verdict,PairMasks.build,wide]
  simp only [verdict,raw,Option.orElse_none,fallback,clear,Bool.false_eq_true,ite_false,
    reduce_eq_of_singletons width models]

end CanonicalResidual.ModThreeDense.PairMasks.Contract

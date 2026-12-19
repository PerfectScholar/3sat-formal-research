import ResidualAffineDenialOrbitSweep
import ResidualAffineCoverSlackPaddingNative

/-! A translation of a CNF denial acts on precisely the clauses incident to its toggled coordinates. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.CNFIncidence

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Denials Query strip)
open AffineCoverSlackHull.Closure.Padding (query)
open AffineClauseVolume (deny opposite)
open AffineClauseLearning (pin)

set_option maxRecDepth 14000
set_option maxHeartbeats 2900000

def normalized (c : Clause Nat) : Equations := (deny c).dedup

private theorem deny_mem {c : Clause Nat} {e : Eqn} :
    e ∈ deny c ↔ ∃ l ∈ c, pin (opposite l) = e :=
  List.mem_map

theorem normalized_mem {c : Clause Nat} {e : Eqn} :
    e ∈ normalized c ↔ ∃ l ∈ c, pin (opposite l) = e :=
  List.mem_dedup.trans deny_mem

private theorem canonical_unit {ns : List Nat} (unique : ns.Nodup) {v : Nat} (there : v ∈ ns)
    (b : Bool) : AffineRows.canonical ns ⟨[v],b⟩ = ⟨[v],b⟩ := by
  have only : (ns.filter (XORSAT.coefficient [v])) = [v] := by
    apply List.perm_singleton.mp
    apply (List.perm_ext_iff_of_nodup (unique.filter _) (List.nodup_singleton _)).mpr
    intro w
    rw [List.mem_filter,AffineRows.coefficient_mem _ (List.nodup_singleton _),List.contains_iff_mem]
    simp only [List.mem_singleton]
    exact ⟨And.right,fun e => ⟨e.symm ▸ there,e⟩⟩
  unfold AffineRows.canonical
  rw [only]

theorem start_query (f : CNF Nat) : (start (query f)).2 = f.map normalized := by
  change (f.map deny).map (AffineRows.normalize (scope (query f))) = _
  rw [List.map_map]
  apply List.map_congr_left
  intro d hd
  let ns := scope (query f)
  have same (r : Eqn) (hr : r ∈ deny d) : AffineRows.canonical ns r = r := by
    obtain ⟨l,_,rfl⟩ := deny_mem.mp hr
    have hv : l.1 ∈ ns := by
      apply XORSAT.mem_labels.mpr
      refine ⟨pin (opposite l),List.mem_append_right _ (List.mem_flatten.mpr ⟨deny d,?_,hr⟩),?_⟩
      · exact List.mem_map_of_mem hd
      · simp [pin,opposite]
    exact canonical_unit (plan_nodup (query f)) hv _
  have mapped : (deny d).map (AffineRows.canonical ns) = deny d := by
    calc
      _ = (deny d).map id := List.map_congr_left (fun r hr => same r hr)
      _ = deny d := List.map_id _
  change AffineRows.normalize ns (deny d) = normalized d
  rw [AffineRows.normalize,mapped]
  unfold normalized AffineRows.trim
  have keep : (deny d).filter AffineRows.nontrivial = deny d := by
    apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨l,_,rfl⟩ := deny_mem.mp he
    simp [pin,AffineRows.nontrivial]
  rw [keep]

def Active (h : Assignment) (d : Equations) : Prop := ∃ e ∈ d, reading h e = true

def footprint (ds : Denials) (h : Assignment) : Set Equations := {d | d ∈ ds ∧ Active h d}

def axis (v : Nat) : Assignment := fun w => decide (w = v)

private theorem reading_pin (h : Assignment) (l : Literal Nat) :
    reading h (pin (opposite l)) = h l.1 := add_zero _

theorem active_normalized (c : Clause Nat) (h : Assignment) :
    Active h (normalized c) ↔ ∃ l ∈ c, h l.1 = true := by
  constructor
  · rintro ⟨e,he,on⟩
    obtain ⟨l,hl,rfl⟩ := normalized_mem.mp he
    exact ⟨l,hl,by simpa only [reading_pin] using on⟩
  · rintro ⟨l,hl,on⟩
    exact ⟨pin (opposite l),normalized_mem.mpr ⟨l,hl,rfl⟩,by simpa only [reading_pin] using on⟩

theorem axis_dominates {f : CNF Nat} {h : Assignment} (hit : (footprint (start (query f)).2 h).Nonempty) :
    ∃ v, (footprint (start (query f)).2 (axis v)).Nonempty ∧
      footprint (start (query f)).2 (axis v) ⊆ footprint (start (query f)).2 h := by
  rw [start_query] at hit ⊢
  obtain ⟨d,hd,active⟩ := hit
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  obtain ⟨l,hl,on⟩ := (active_normalized c h).mp active
  have axisOn : Active (axis l.1) (normalized c) :=
    (active_normalized c (axis l.1)).mpr ⟨l,hl,by simp [axis]⟩
  refine ⟨l.1,⟨_,List.mem_map_of_mem hc,axisOn⟩,?_⟩
  rintro e ⟨he,active⟩
  refine ⟨he,?_⟩
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
  obtain ⟨m,hm,same⟩ := (active_normalized r (axis l.1)).mp active
  have name : m.1 = l.1 := of_decide_eq_true same
  exact (active_normalized r h).mpr ⟨m,hm,name.symm ▸ on⟩

/-- Count removals by distinct normalized denials, as in the operational filter. -/
def unremoved (ds removed : Denials) : Denials := ds.filter fun d => !removed.contains d

def Resists (k : Nat) (ds : Denials) : Prop :=
  ∀ removed : Denials, removed.length ≤ k → ∀ h : Assignment,
    (zeroRows (unremoved ds removed).flatten).Holds h → (footprint ds h).Nonempty → False

theorem resists_of_incidence {f : CNF Nat} {k : Nat}
    (many : ∀ v ∈ f.vars, ∃ witnesses : Finset Equations, k < witnesses.card ∧
      ∀ d ∈ witnesses, ∃ c ∈ f, d = normalized c ∧ ∃ l ∈ c, l.1 = v) :
    Resists k (start (query f)).2 := by
  classical
  rw [start_query]
  intro removed short h quiet hit
  obtain ⟨d,hd,on⟩ := hit
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  obtain ⟨l,hl,hot⟩ := (active_normalized c h).mp on
  have used : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨c,hc,l.2,by cases l; exact hl⟩
  obtain ⟨ws,wide,account⟩ := many l.1 used
  have all : ws ⊆ removed.toFinset := by
    intro e he
    have readings := (zeroRows_exact ..).mp quiet
    obtain ⟨r,hr,rfl,m,hm,name⟩ := account e he
    have active : Active h (normalized r) :=
      (active_normalized r h).mpr ⟨m,hm,name.symm ▸ hot⟩
    by_contra outside
    have keep : normalized r ∈ unremoved (f.map normalized) removed := List.mem_filter.mpr
      ⟨List.mem_map_of_mem hr,by simpa [List.contains_iff_mem] using outside⟩
    obtain ⟨u,hu,pulse⟩ := active
    have off := readings u (List.mem_flatten.mpr ⟨_,keep,hu⟩)
    rw [off] at pulse
    contradiction
  have card := (Finset.card_le_card all).trans (List.toFinset_card_le removed)
  omega

private theorem omit_one (ds : Denials) (d : Equations) :
    unremoved ds [d] = strip ds d := by
  apply List.filter_congr
  intro r _
  by_cases eq : r = d <;> simp [eq]

private theorem omit_two (ds : Denials) (d e : Equations) :
    unremoved ds [d,e] = strip (strip ds d) e := by
  unfold unremoved strip
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  by_cases first : r = d <;> by_cases second : r = e <;> simp [first,second]

private theorem no_pivot {k : Nat} {ds removed : Denials} (stable : Resists k ds)
    (short : removed.length ≤ k) {d : Equations} (used : d ∈ ds) :
    pivot (unremoved ds removed).flatten d = none := by
  apply List.find?_eq_none.mpr
  intro e he on
  obtain ⟨h,quiet,active⟩ := (direction_exact ..).mp on
  exact stable removed short h quiet ⟨d,used,e,he,active⟩

theorem pick_none {k : Nat} {ds : Denials} (wide : 2 ≤ k) (stable : Resists k ds) (ns : List Nat) :
    pick (ns,[]) ds = none := by
  have singles : ds.findSome? (trySingle (ns,[]) ds) = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro d hd
    have absent := no_pivot stable (removed := [d]) (by simp; omega) hd
    rw [omit_one] at absent
    simp only [trySingle,kernel,List.nil_append,absent,Option.isSome_none,Bool.false_eq_true,ite_false]
  have member {ls : Denials} {de : Equations × Equations} (seen : de ∈ AffineCoverMultiplicity.pairs ls) :
      de.1 ∈ ls := by
    induction ls with
    | nil => contradiction
    | cons d ds ih =>
      rw [AffineCoverMultiplicity.pairs_cons,List.mem_append] at seen
      rcases seen with here | later
      · obtain ⟨e,_,rfl⟩ := List.mem_map.mp here
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih later)
  have pairs : (AffineCoverMultiplicity.pairs ds).findSome?
      (fun (d,e) => tryPair (ns,[]) ds d e) = none := by
    apply List.findSome?_eq_none_iff.mpr
    rintro ⟨d,e⟩ seen
    have absent := no_pivot stable (removed := [d,e]) wide (member seen)
    rw [omit_two] at absent
    simp [tryPair,kernel,absent]
  simp only [pick,singles,pairs,Option.orElse_none]

theorem reduced_fixed {f : CNF Nat} {k : Nat} (wide : 2 ≤ k) (stable : Resists k (start (query f)).2) :
    reduced (query f) = ([], f.map normalized) := by
  let q := query f
  have stopped : tick (plan q) (start q) = (true,(start q).2) := by
    have none := pick_none wide stable (scope q)
    change (if (start q).1 then start q else
      match pick (scope q,[]) (start q).2 with
      | Option.none => (true,(start q).2)
      | some ds => (false,ds)) = _
    rw [none]
    rfl
  have loops (j : Nat) : (tick (plan q))^[j+1] (start q) = (true,(start q).2) := by
    induction j with
    | zero => exact stopped
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih]
      rfl
  change ([],((tick (plan q))^[q.2.length+1] (start q)).2) = _
  rw [loops,start_query]

#print axioms start_query
#print axioms active_normalized
#print axioms axis_dominates
#print axioms resists_of_incidence
#print axioms pick_none
#print axioms reduced_fixed

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.CNFIncidence

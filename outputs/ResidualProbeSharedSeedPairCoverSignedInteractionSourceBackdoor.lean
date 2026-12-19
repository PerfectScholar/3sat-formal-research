import ResidualProbeSharedSeedPairCoverSignedInteractionSourceHitNative
import ResidualBinaryTorsoPairSearch

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor

open Cslib.Logic.PL
open Function
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  (ternary ternary_mem)

abbrev Names := List Nat
abbrev Scopes := List Names
abbrev Node := Names × Scopes

def supports (f : CNF Nat) : Scopes := ((ternary f).map (List.map Prod.fst)).dedup

theorem supports_mem {f : CNF Nat} {s : Names} :
    s ∈ supports f ↔ ∃ r ∈ f, r.length = 3 ∧ r.map Prod.fst = s := by
  simp only [supports,List.mem_dedup,List.mem_map,ternary_mem]
  aesop

theorem supports_width (f : CNF Nat) : ∀ s ∈ supports f, s.length ≤ 3 := by
  intro s hs
  obtain ⟨r,_,width,rfl⟩ := supports_mem.mp hs
  simpa using width.le

def Hit (xs r : Names) : Prop := ∃ v ∈ r, v ∈ xs

def Cover (rs : Scopes) (xs : Names) : Prop := ∀ r ∈ rs, Hit xs r

def children (n : Node) : List Node :=
  match n.2 with
  | [] => [n]
  | first :: _ => first.map fun v => (v :: n.1,n.2.filter fun r => !r.contains v)

def advance (ns : List Node) : List Node := ns.flatMap children

def root (rs : Scopes) : List Node := [([],rs)]

def frontier (rs : Scopes) (k : Nat) : List Node := advance^[k] (root rs)

def search (rs : Scopes) (k : Nat) : Option Names :=
  ((frontier rs k).find? fun n => n.2.isEmpty).map Prod.fst

def budget (f : CNF Nat) : Nat := Nat.log 2 (f.length + 1)

def choose (f : CNF Nat) : Option Names := search (supports f) (budget f)

private theorem children_preserve {rs : Scopes} {n m : Node}
    (h : ∀ r ∈ rs, r ∈ n.2 ∨ Hit n.1 r) (moved : m ∈ children n) :
    ∀ r ∈ rs, r ∈ m.2 ∨ Hit m.1 r := by
  cases pending : n.2 with
  | nil =>
    have eq : m = n := by simpa [children,pending] using moved
    rwa [eq]
  | cons r tail =>
    obtain ⟨v,_,eq⟩ := List.mem_map.mp (by simpa [children,pending] using moved)
    subst m
    intro row seen
    rcases h row seen with remaining | ⟨w,hw,old⟩
    · by_cases touches : v ∈ row
      · exact .inr ⟨v,touches,List.mem_cons_self⟩
      · exact .inl (List.mem_filter.mpr ⟨pending ▸ remaining,by simp [touches]⟩)
    · exact .inr ⟨w,hw,List.mem_cons_of_mem _ old⟩

theorem frontier_preserves (rs : Scopes) (k : Nat) :
    ∀ n ∈ frontier rs k, ∀ r ∈ rs, r ∈ n.2 ∨ Hit n.1 r := by
  induction k with
  | zero =>
    intro n hn r hr
    have eq : n = ([],rs) := by simpa [frontier,root] using hn
    exact .inl (eq.symm ▸ hr)
  | succ k ih =>
    intro n hn
    have there : n ∈ (frontier rs k).flatMap children := by
      simpa only [frontier,iterate_succ_apply',advance] using hn
    obtain ⟨parent,one,two⟩ := List.mem_flatMap.mp there
    exact children_preserve (ih parent one) two

def Envelope (rs : Scopes) (k : Nat) (n : Node) : Prop :=
  n.1.length ≤ k ∧ n.1 ⊆ rs.flatten ∧ n.2.Sublist rs

private theorem children_envelope {rs : Scopes} {k : Nat} {n m : Node}
    (small : Envelope rs k n) (moved : m ∈ children n) : Envelope rs (k+1) m := by
  cases pending : n.2 with
  | nil =>
    have eq : m = n := by simpa [children,pending] using moved
    exact eq.symm ▸ ⟨small.1.trans (Nat.le_succ _),small.2⟩
  | cons r tail =>
    obtain ⟨v,inRow,eq⟩ := List.mem_map.mp (by simpa [children,pending] using moved)
    subst m
    have rowIn : r ∈ n.2 := by simp [pending]
    have stored : v ∈ rs.flatten := List.mem_flatten.mpr ⟨r,small.2.2.subset rowIn,inRow⟩
    refine ⟨Nat.succ_le_succ small.1,?_,List.filter_sublist.trans (pending ▸ small.2.2)⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact stored
    · exact small.2.1 old

theorem frontier_envelope (rs : Scopes) (k : Nat) : ∀ n ∈ frontier rs k, Envelope rs k n := by
  induction k with
  | zero => simp [frontier,root,Envelope]
  | succ k ih =>
    intro n hn
    have there : n ∈ (frontier rs k).flatMap children := by
      simpa only [frontier,iterate_succ_apply',advance] using hn
    obtain ⟨parent,one,two⟩ := List.mem_flatMap.mp there
    exact children_envelope (ih parent one) two

private theorem per_layer {rs : Scopes} {k : Nat} {ns : List Node}
    (wide : ∀ s ∈ rs, s.length ≤ 3) (valid : ∀ n ∈ ns, Envelope rs k n) :
    (advance ns).length ≤ 3 * ns.length := by
  induction ns with
  | nil => simp [advance]
  | cons n tail ih =>
    have small := valid n List.mem_cons_self
    have head : (children n).length ≤ 3 := by
      cases h : n.2 with
      | nil => simp [children,h]
      | cons r ts =>
        have inFirst : r ∈ n.2 := by simp [h]
        simpa [children,h] using wide r (small.2.2.subset inFirst)
    have rest := ih fun p hp => valid p (List.mem_cons_of_mem _ hp)
    simp only [advance,List.flatMap_cons,List.length_append,List.length_cons] at ⊢
    change _ + (advance tail).length ≤ _
    omega

theorem frontier_count {rs : Scopes} (wide : ∀ r ∈ rs, r.length ≤ 3) (k : Nat) :
    (frontier rs k).length ≤ 3^k := by
  induction k with
  | zero => simp [frontier,root]
  | succ i ih =>
    have h := per_layer wide (frontier_envelope rs i)
    change (advance ((advance^[i]) (root rs))).length ≤ _ at h
    simpa only [frontier,iterate_succ_apply',pow_succ,Nat.mul_comm] using
      h.trans (Nat.mul_le_mul_left 3 ih)

private theorem complete_from {n : Node} {ns : List Node} (hn : n ∈ ns) (k : Nat) (xs : Names)
    (small : xs.length ≤ k) (hit : Cover n.2 xs) :
    ∃ m ∈ advance^[k] ns, m.2 = [] := by
  induction k generalizing n ns xs with
  | zero =>
    have empty : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases pending : n.2 with
    | nil => exact ⟨n,hn,pending⟩
    | cons r tail =>
      obtain ⟨v,_,hv⟩ := hit r (by simp [pending])
      simp [empty] at hv
  | succ k ih =>
    rw [iterate_succ_apply]
    cases pending : n.2 with
    | nil =>
      have keep : n ∈ advance ns := List.mem_flatMap.mpr ⟨n,hn,by simp [children,pending]⟩
      exact ih keep [] (by simp) (by simp [Cover,pending])
    | cons row tail =>
      obtain ⟨v,inRow,selected⟩ := hit row (by simp [pending])
      let child : Node := (v :: n.1,n.2.filter fun r => !r.contains v)
      have next : child ∈ advance ns := by
        apply List.mem_flatMap.mpr
        refine ⟨n,hn,?_⟩
        simp only [children,pending]
        exact List.mem_map.mpr ⟨v,inRow,by simp [child,pending]⟩
      have len : (xs.erase v).length ≤ k := by
        have drops := List.length_erase_add_one selected
        omega
      have remains : Cover child.2 (xs.erase v) := by
        intro r still
        obtain ⟨hr,none⟩ := List.mem_filter.mp still
        have notThis : v ∉ r := by simpa using none
        obtain ⟨w,hw,hx⟩ := hit r hr
        have ne : w ≠ v := fun e => notThis (e ▸ hw)
        exact ⟨w,hw,(List.mem_erase_of_ne ne).mpr hx⟩
      exact ih next _ len remains

theorem search_sound {rs : Scopes} {k : Nat} {xs : Names} (found : search rs k = some xs) :
    Cover rs xs ∧ xs.length ≤ k := by
  obtain ⟨n,kept,rfl⟩ := Option.map_eq_some_iff.mp found
  have h := List.mem_of_find?_eq_some kept
  have empty : n.2 = [] := List.isEmpty_iff.mp (List.find?_some (p := fun n : Node => n.2.isEmpty) kept)
  refine ⟨?_,(frontier_envelope rs k n h).1⟩
  intro r hr
  exact (frontier_preserves rs k n h r hr).resolve_left (by simp [empty])

theorem search_none_iff (rs : Scopes) (k : Nat) :
    search rs k = none ↔ ¬ ∃ xs, Cover rs xs ∧ xs.length ≤ k := by
  constructor
  · intro none
    rintro ⟨xs,cover,small⟩
    have rootMem : ([],rs) ∈ root rs := by simp [root]
    obtain ⟨n,found,empty⟩ := complete_from rootMem k xs small cover
    cases h : (frontier rs k).find? (fun n => n.2.isEmpty) with
    | none =>
      have off := (List.find?_eq_none.mp h) n found
      simp [empty] at off
    | some n => simp [search,h] at none
  · intro no
    cases h : search rs k with
    | none => rfl
    | some xs => exact (no ⟨xs,search_sound h⟩).elim

theorem budget_power (f : CNF Nat) : 2 ^ budget f ≤ f.length + 1 :=
  Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)

theorem frontier_log_count (f : CNF Nat) {i : Nat} (withinBudget : i ≤ budget f) :
    (frontier (supports f) i).length ≤ (f.length+1)^2 := by
  have first := frontier_count (supports_width f) i
  have two : 2 ^ i ≤ f.length+1 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) withinBudget).trans (budget_power f)
  calc
    _ ≤ 3 ^ i := first
    _ ≤ 4 ^ i := Nat.pow_le_pow_left (by decide) _
    _ = (2 ^ i)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
    _ ≤ _ := Nat.pow_le_pow_left two _

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor

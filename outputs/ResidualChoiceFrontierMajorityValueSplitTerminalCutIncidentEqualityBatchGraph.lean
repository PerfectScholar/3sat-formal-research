import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityConfluence
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch

open SignedSharing (Form)
open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open Merge (Edges Walk Arc)

def learnedAt (f : Form) (p : Nat) : Edges :=
  let localRows := Pivot.incident f p
  let routes := table p localRows
  ((Pivot.names localRows).dedup.filter fun x => p != x && forces routes x).map fun x => (p,x)

def learned (f : Form) : Edges := (Pivot.names f).dedup.flatMap (learnedAt f)

theorem learned_exact {f : Form} {p x : Nat} : (p,x) ∈ learned f ↔
    p ∈ Pivot.names f ∧ x ∈ targets f p ∧ p ≠ x ∧ recognizes f p x = true := by
  simp only [learned,List.mem_flatMap,List.mem_dedup,learnedAt,List.mem_map,List.mem_filter,
    Prod.mk.injEq,Bool.and_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨v,hv,y,⟨loc,different,hit⟩,eq₁,eq₂⟩
    subst v
    subst y
    exact ⟨hv,List.mem_dedup.mpr loc,different,hit⟩
  · rintro ⟨inForm,inLocal,apart,hit⟩
    exact ⟨p,inForm,x,⟨List.mem_dedup.mp inLocal,apart,hit⟩,rfl,rfl⟩

theorem learned_none (f : Form) : learned f = [] ↔ IncidentEquality.first f = none := by
  rw [IncidentEquality.first_none]
  constructor
  · intro empty p hp x hx apart
    apply Bool.eq_false_iff.mpr
    intro yes
    have mem := learned_exact.mpr ⟨hp,hx,apart,yes⟩
    rw [empty] at mem
    exact List.not_mem_nil mem
  · intro none
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨p,x⟩ listed
    obtain ⟨hp,hx,apart,yes⟩ := learned_exact.mp listed
    rw [none p hp x hx apart] at yes
    contradiction

def vertices (es : Edges) : List Nat := (es.flatMap fun e => [e.1,e.2]).dedup

def routes (es : Edges) : GuardImplicationTable.Rows :=
  GuardImplicationTable.collect (GuardImplicationTable.graph (Merge.edgeCNF es))

private theorem direct_implication {es : Edges} {u v : Nat} (arc : Arc es u v) :
    (Merge.edgeCNF es).Implies (u,true) (v,true) := by
  have listed : Merge.edgeClause u v ∈ Merge.edgeCNF es := by
    rcases arc with forward | backward
    · exact List.mem_flatMap.mpr ⟨(u,v),forward,by simp [Merge.edgePair]⟩
    · exact List.mem_flatMap.mpr ⟨(v,u),backward,by simp [Merge.edgePair]⟩
  exact ⟨Merge.edgeClause u v,listed,by simp [Merge.edgeClause,Std.Sat.Literal.negate],
    by simp [Merge.edgeClause],by simp [Merge.edgeClause,Std.Sat.Literal.negate]⟩

theorem route_exact (es : Edges) (u v : Nat) :
    GuardImplicationTable.path (routes es) (u,true) (v,true) = true ↔ Walk es u v := by
  rw [routes,GuardImplicationTable.path_exact]
  constructor
  · intro path
    by_contra notConnected
    have separated : (Merge.pinned es [u] [v]).Satisfiable :=
      (Merge.pinned_no_walk es [u] [v]).mpr (by simpa using notConnected)
    obtain ⟨a,valid⟩ := separated
    obtain ⟨on,off,same⟩ := (Merge.pinned_exact ..).mp valid
    have exactModel : (Merge.edgeCNF es).eval a = true := by
      have noPins := (Merge.pinned_exact es [] [] a).mpr ⟨by simp,by simp,same⟩
      simpa [Merge.pinned] using noPins
    have no : a v = false := off v (by simp)
    have yes : a v = true := CNF.eval_of_reach exactModel path (on u (by simp))
    exact Bool.noConfusion (yes.symm.trans no)
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ arc prior => exact prior.tail (direct_implication arc)

private theorem fold_min_facts (xs : List Nat) (seed : Nat) :
    let v := xs.foldl min seed
    (v = seed ∨ v ∈ xs) ∧ v ≤ seed ∧ ∀ x ∈ xs,v ≤ x := by
  induction xs generalizing seed with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨seen,base,least⟩ := ih (min seed x)
    change (_ = seed ∨ _ ∈ x :: rest) ∧ _ ∧ _
    refine ⟨?_,base.trans (min_le_left _ _),?_⟩
    · rcases seen with eq | mem
      · rcases Nat.le_total seed x with l | r
        · exact Or.inl (eq.trans (min_eq_left l))
        · exact Or.inr (List.mem_cons.mpr (Or.inl (eq.trans (min_eq_right r))))
      · exact Or.inr (List.mem_cons_of_mem _ mem)
    · intro y used
      rcases List.mem_cons.mp used with rfl | h
      · exact base.trans (min_le_right _ _)
      · exact least y h

private theorem walk_target_vertex {es : Edges} {x y : Nat} (path : Walk es x y) (apart : x ≠ y) :
    y ∈ vertices es := by
  have endpoint {a b : Nat} (arc : Arc es a b) : b ∈ vertices es := by
    apply List.mem_dedup.mpr
    rcases arc with h | h
    · exact List.mem_flatMap.mpr ⟨(a,b),h,by simp⟩
    · exact List.mem_flatMap.mpr ⟨(b,a),h,by simp⟩
  cases path with
  | refl => exact (apart rfl).elim
  | tail _ near => exact endpoint near

abbrev ComponentData := List Nat × GuardImplicationTable.Rows

def components (es : Edges) : ComponentData := (vertices es,routes es)

def least (data : ComponentData) (x : Nat) : Nat :=
  (data.1.filter fun y => GuardImplicationTable.path data.2 (x,true) (y,true)).foldl min x

theorem least_vertex (es : Edges) (x : Nat) :
    Walk es x (least (components es) x) ∧ ∀ y, Walk es x y → least (components es) x ≤ y := by
  let ns := (vertices es).filter fun y => GuardImplicationTable.path (routes es) (x,true) (y,true)
  obtain ⟨member,base,small⟩ := fold_min_facts ns x
  constructor
  · rcases member with same | inRow
    · change Walk es x (ns.foldl min x)
      rw [same]
      exact .refl
    · exact (route_exact ..).mp (List.mem_filter.mp inRow).2
  · intro y path
    change ns.foldl min x ≤ y
    by_cases same : x = y
    · simpa only [← same] using base
    · exact small y (List.mem_filter.mpr ⟨walk_target_vertex path same,(route_exact ..).mpr path⟩)

def aliases (es : Edges) : Edges :=
  let data := components es
  data.1.map fun x => (x,least data x)

def lookup (xs : Edges) (x : Nat) : Nat :=
  ((xs.find? fun p => p.1 == x).map Prod.snd).getD x

theorem lookup_aliases (es : Edges) (x : Nat) : lookup (aliases es) x = least (components es) x := by
  cases h : (aliases es).find? (fun p => p.1 == x) with
  | none =>
    have absent : x ∉ vertices es := by
      intro occurs
      have found : (x,least (components es) x) ∈ aliases es := List.mem_map_of_mem occurs
      exact ((List.find?_eq_none.mp h) _ found (by simp)).elim
    have same : x = least (components es) x := by
      by_contra different
      exact absent (walk_target_vertex (walk_reverse (least_vertex es x).1) (fun eq => different eq.symm))
    simp [lookup,h,← same]
  | some p =>
    obtain ⟨y,_,eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    have key : p.1 = x := beq_iff_eq.mp (List.find?_some (p := fun (item : Nat × Nat) => item.1 == x) h)
    have same : y = x := (congrArg Prod.fst eq).trans key
    subst y
    simp [lookup,h,← eq]

def representative (es : Edges) (x : Nat) : Nat := lookup (aliases es) x

theorem representative_walk (es : Edges) (x : Nat) : Walk es x (representative es x) := by
  rw [representative,lookup_aliases]
  exact (least_vertex ..).1

theorem representative_min (es : Edges) {x y : Nat} (path : Walk es x y) : representative es x ≤ y := by
  rw [representative,lookup_aliases]
  exact (least_vertex ..).2 y path

theorem representative_exact (es : Edges) (x y : Nat) :
    representative es x = representative es y ↔ Walk es x y := by
  constructor
  · intro eq
    exact (representative_walk es x).trans (eq ▸ walk_reverse (representative_walk es y))
  · intro path
    exact Nat.le_antisymm (representative_min es (path.trans (representative_walk es y)))
      (representative_min es ((walk_reverse path).trans (representative_walk es x)))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch

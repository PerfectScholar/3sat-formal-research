import ResidualConsequenceNAE
import ResidualNAEClosedDomains

/-! The mixed closure cannot refute the NAE encodings of small-set expanders. -/
namespace CanonicalResidual.NAE

open Cslib.Logic.PL
open LocalRefutation (ClosedAssignment Survives Extends)
open ConsequenceClosure (Compatible ExtendsSmall UniformTernary)

noncomputable def row (edge : Finset Nat) (sign : Bool) : Clause Nat :=
  edge.toList.map fun v => (v,sign)

noncomputable def encode (edges : Hypergraph) : CNF Nat :=
  edges.toList.flatMap fun e => [row e true,row e false]

theorem mem_row {e : Finset Nat} {v : Nat} {b sign : Bool} :
    (v,b) ∈ row e sign ↔ v ∈ e ∧ b = sign := by
  simp only [row,List.mem_map,Finset.mem_toList,Prod.mk.injEq]
  constructor
  · rintro ⟨x,hx,rfl,rfl⟩
    exact ⟨hx,rfl⟩
  · rintro ⟨hv,rfl⟩
    exact ⟨v,hv,rfl,rfl⟩

theorem mem_encode {edges : Hypergraph} {r : Clause Nat} :
    r ∈ encode edges ↔ ∃ e ∈ edges, ∃ b, r = row e b := by
  simp only [encode,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_toList]
  constructor
  · rintro ⟨e,he,yes | no⟩
    · exact ⟨e,he,true,yes⟩
    · exact ⟨e,he,false,no⟩
  · rintro ⟨e,he,b,rfl⟩
    cases b <;> exact ⟨e,he,by simp⟩

theorem eval_row {e : Finset Nat} {b : Bool} {a : Nat → Bool} :
    (row e b).eval a = true ↔ ∃ v ∈ e, a v = b := by
  constructor
  · intro yes
    obtain ⟨⟨v,c⟩,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨hv,rfl⟩ := mem_row.mp hl
    exact ⟨v,hv,value⟩
  · rintro ⟨v,hv,value⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,b),mem_row.mpr ⟨hv,rfl⟩,value⟩

theorem eval_encode {edges : Hypergraph} {a : Nat → Bool} :
    (encode edges).eval a = true ↔ Coloring edges a := by
  constructor
  · intro yes e he
    have on := (CNF.eval_eq_true_iff ..).mp yes _ (mem_encode.mpr ⟨e,he,true,rfl⟩)
    have off := (CNF.eval_eq_true_iff ..).mp yes _ (mem_encode.mpr ⟨e,he,false,rfl⟩)
    obtain ⟨x,hx,ax⟩ := eval_row.mp on
    obtain ⟨y,hy,ay⟩ := eval_row.mp off
    exact ⟨x,hx,y,hy,ax,ay⟩
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨e,he,b,rfl⟩ := mem_encode.mp hr
    obtain ⟨x,hx,y,hy,ax,ay⟩ := model e he
    cases b
    · exact eval_row.mpr ⟨y,hy,ay⟩
    · exact eval_row.mpr ⟨x,hx,ax⟩

theorem uniform_encode (edges : Hypergraph) (size : ThreeUniform edges) :
    UniformTernary (encode edges) := by
  intro r hr
  obtain ⟨e,he,b,rfl⟩ := mem_encode.mp hr
  refine ⟨by simp [row,Finset.length_toList,size e he],?_,b,?_⟩
  · simpa [row,List.map_map,Function.comp_def] using Finset.nodup_toList e
  · rintro ⟨v,c⟩ hl
    exact (mem_row.mp hl).2

private theorem count_outside (e s : Finset Nat) (b : Bool) :
    ((row e b).filter fun l => decide (l.1 ∉ s)).length = (e \ s).card := by
  let sub := e.toList.filter (fun v => decide (v ∉ s))
  have length : sub.toFinset.card = sub.length :=
    List.toFinset_card_of_nodup ((Finset.nodup_toList e).filter _)
  have equality : sub.toFinset = e \ s := by
    ext v
    simp [sub]
  rw [← equality,length]
  simp [row,List.filter_map,Function.comp_def,sub]

private theorem compatible_internal {edges : Hypergraph} {s : Finset Nat} {a : Nat → Bool}
    (safe : Compatible (encode edges) s a) : Coloring (Internal edges s) a := by
  intro e used
  obtain ⟨he,subset⟩ := Finset.mem_filter.mp used
  have proves (b : Bool) : (row e b).eval a = true := safe _ (mem_encode.mpr ⟨e,he,b,rfl⟩)
    (fun ⟨v,bit⟩ hl => subset (mem_row.mp hl).1)
  obtain ⟨x,hx,p⟩ := eval_row.mp (proves true)
  obtain ⟨y,hy,n⟩ := eval_row.mp (proves false)
  exact ⟨x,hx,y,hy,p,n⟩

private theorem closed_assignment {edges : Hypergraph} {domain : Finset Nat} {a : Nat → Bool}
    (closed : Closed edges domain) (model : Coloring (Internal edges domain) a) :
    ClosedAssignment (encode edges) domain a := by
  intro r hr count
  obtain ⟨e,he,b,rfl⟩ := mem_encode.mp hr
  rw [count_outside] at count
  have none := closed e he
  have zero : (e \ domain).card = 0 := by omega
  have subset : e ⊆ domain := by
    intro v hv
    by_contra no
    have positive := Finset.card_pos.mpr ⟨v,Finset.mem_sdiff.mpr ⟨hv,no⟩⟩
    omega
  obtain ⟨x,hx,y,hy,ax,ay⟩ := model e (Finset.mem_filter.mpr ⟨he,subset⟩)
  refine ⟨(fun ⟨v,bit⟩ seen => subset (mem_row.mp seen).1),?_⟩
  cases b
  · exact eval_row.mpr ⟨y,hy,ay⟩
  · exact eval_row.mpr ⟨x,hx,ax⟩

theorem survives_hull {edges : Hypergraph} {limit : Nat} (size : ThreeUniform edges)
    (expand : LargeUnions edges limit)
    (d : Nat) {seed domain : Finset Nat} {a : Nat → Bool} (hull : Hull edges seed domain)
    (model : Coloring (Internal edges domain) a) (spare : seed.card+d ≤ limit) :
    Survives d (encode edges) domain a := by
  induction d generalizing seed domain a with
  | zero => exact closed_assignment hull.closed model
  | succ d ih =>
    refine ⟨closed_assignment hull.closed model,?_⟩
    intro v
    let next := insert v seed
    have bound : next.card+d ≤ limit := by
      have more := Finset.card_insert_le (s := seed) (a := v)
      change (insert v seed).card+d ≤ limit
      omega
    obtain ⟨larger,newHull⟩ := has_hull size expand (show next.card ≤ limit by omega)
    have included : domain ⊆ larger :=
      hull.least larger ((Finset.subset_insert _ _).trans newHull.includes) newHull.closed
    let interior := Internal edges larger
    have small := internal_bound size expand (show next.card ≤ limit by omega) newHull
    have known : ∀ e ∈ interior, e ⊆ domain → Mixed e a := by
      intro e he inside
      exact model e (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,inside⟩)
    have atMost : ∀ e ∈ interior, e ⊆ domain ∨ (e ∩ domain).card ≤ 1 :=
      fun e he => closed_small_intersection size hull.closed (Finset.mem_filter.mp he).1
    obtain ⟨b,stable,holds⟩ := extend_coloring interior domain a (internal_uniform size)
      (internal_expands expand small) known (.inr atMost)
    refine ⟨larger,b,⟨included,stable⟩,newHull.includes (Finset.mem_insert_self _ _),?_⟩
    exact ih newHull holds bound

theorem survives_from_seed {edges : Hypergraph} {limit d : Nat} (size : ThreeUniform edges)
    (expand : LargeUnions edges limit) {seed : Finset Nat} {a : Nat → Bool}
    (enough : seed.card ≤ 3) (spare : seed.card + d ≤ limit)
    (compatible : Coloring (Internal edges seed) a) :
    ∃ domain b, Extends seed a domain b ∧ Survives d (encode edges) domain b := by
  have fits : seed.card ≤ limit := by omega
  obtain ⟨domain,hull⟩ := has_hull size expand fits
  let interior := Internal edges domain
  have small := internal_bound size expand fits hull
  have known : ∀ e ∈ interior, e ⊆ seed → Mixed e a := by
    intro e he sub
    exact compatible e (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,sub⟩)
  obtain ⟨b,agrees,model⟩ := extend_coloring interior seed a (internal_uniform size)
    (internal_expands expand small) known (.inl enough)
  exact ⟨domain,b,⟨hull.includes,agrees⟩,survives_hull size expand d hull model spare⟩

theorem extendsSmall_of_expansion (edges : Hypergraph) (size : ThreeUniform edges)
    (expand : LargeUnions edges 5) : ExtendsSmall (encode edges) := by
  intro seed enough a compatible
  exact survives_from_seed size expand enough (by omega) (compatible_internal compatible)

theorem closure_never_rejects (edges : Hypergraph) (size : ThreeUniform edges)
    (expand : LargeUnions edges 5) : ConsequenceClosure.reject (encode edges) = false :=
  ConsequenceClosure.uniform_reject_false (uniform_encode edges size) (extendsSmall_of_expansion edges size expand)

theorem closure_misses_noncolorable (edges : Hypergraph) (size : ThreeUniform edges)
    (expand : LargeUnions edges 5) (noncolorable : ¬ ∃ a, Coloring edges a) :
    (∀ r ∈ encode edges, r.length = 3) ∧ ¬ (encode edges).Satisfiable ∧
      ConsequenceClosure.reject (encode edges) = false :=
  ⟨(fun r hr => (uniform_encode edges size r hr).1),
    (fun ⟨a,model⟩ => noncolorable ⟨a,eval_encode.mp model⟩),
    closure_never_rejects edges size expand⟩

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.survives_hull
#print axioms CanonicalResidual.NAE.survives_from_seed
#print axioms CanonicalResidual.NAE.closure_never_rejects
#print axioms CanonicalResidual.NAE.closure_misses_noncolorable

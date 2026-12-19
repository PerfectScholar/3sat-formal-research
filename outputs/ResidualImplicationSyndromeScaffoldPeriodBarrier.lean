import ResidualImplicationSyndromeScaffoldPeriodsNative
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction

/-! Period-free binary frames retain the full positive exact-one decision problem. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Barrier

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PhaseJoin.Neighbourhood
open FlipNormalization (xor Stabilizes)

abbrev Triple := Nat × Nat × Nat

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def triple (r : Clause Nat) : Triple :=
  ((r.getD 0 (0,false)).1,(r.getD 1 (0,false)).1,(r.getD 2 (0,false)).1)

def names (t : Triple) : List Nat := [t.1,t.2.1,t.2.2]

def gate (t : Triple) : AffineCertificate.Gate := (t.1,t.2.1,t.2.2,true)

def row (t : Triple) : AffineEquation Nat := AffineCertificate.equation (gate t)

def edge (x y : Nat) : Clause Nat := [(x,false),(y,false)]

def edges (t : Triple) : CNF Nat :=
  [edge t.1 t.2.1,edge t.1 t.2.2,edge t.2.1 t.2.2]

def binaryPart (ts : List Triple) : CNF Nat := ts.flatMap edges

def parityPart (ts : List Triple) : CNF Nat :=
  ts.flatMap fun t => AffineCertificate.rows (gate t)

def render (ts : List Triple) : CNF Nat := parityPart ts ++ binaryPart ts

def raw (f : CNF Nat) : CNF Nat := render (f.map triple)

def Distinct (ts : List Triple) : Prop := ∀ t ∈ ts,(names t).Nodup

@[simp] theorem edge_eval (x y : Nat) (a : Nat → Bool) :
    (edge x y).eval a = (!a x || !a y) := by
  cases hx : a x <;> cases hy : a y <;> simp [edge,Clause.eval_cons,Literal.eval,hx,hy]

theorem edge_scope {t : Triple} {r : Clause Nat} (used : r ∈ edges t) :
    ∃ x y, x ∈ names t ∧ y ∈ names t ∧ r = edge x y := by
  rcases t with ⟨x,y,z⟩
  rcases (show r = edge x y ∨ r = edge x z ∨ r = edge y z by simpa [edges] using used) with h | h | h
  · exact ⟨x,y,by simp [names],by simp [names],h⟩
  · exact ⟨x,z,by simp [names],by simp [names],h⟩
  · exact ⟨y,z,by simp [names],by simp [names],h⟩

theorem edges_shape {ts : List Triple} (distinct : Distinct ts) :
    ∀ r ∈ binaryPart ts, ∃ x y, x ≠ y ∧ r = edge x y := by
  intro r hr
  obtain ⟨⟨x,y,z⟩,ht,used⟩ := List.mem_flatMap.mp hr
  have sep := distinct (x,y,z) ht
  simp [names,List.nodup_cons,not_or] at sep
  rcases (show r = edge x y ∨ r = edge x z ∨ r = edge y z by simpa [edges] using used) with h | h | h
  · exact ⟨x,y,sep.1.1,h⟩
  · exact ⟨x,z,sep.1.2,h⟩
  · exact ⟨y,z,sep.2,h⟩

theorem binary_width (ts : List Triple) : ProjectedPins.Binary (binaryPart ts) := by
  intro r hr
  obtain ⟨t,_,used⟩ := List.mem_flatMap.mp hr
  obtain ⟨x,y,_,_,rfl⟩ := edge_scope used
  exact le_rfl

private theorem parity_width {t : Triple} {r : Clause Nat} (hr : r ∈ AffineCertificate.rows (gate t)) :
    r.length = 3 := by
  rcases t with ⟨x,y,z⟩
  simp [AffineCertificate.rows,gate] at hr
  rcases hr with h | h | h | h <;> rw [h] <;> rfl

theorem render_width (ts : List Triple) : ∀ r ∈ render ts, r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨t,_,used⟩ := List.mem_flatMap.mp h
    exact (parity_width used).le
  · exact (binary_width ts r h).trans (by decide)

private theorem gate_recovers {t : Triple} {r : Clause Nat} (hr : r ∈ AffineCertificate.rows (gate t)) :
    AffineCertificate.gateAt r = gate t := by
  rcases t with ⟨x,y,z⟩
  simp [AffineCertificate.rows,gate] at hr
  rcases hr with h | h | h | h <;> rw [h] <;> rfl

private theorem offered {ts : List Triple} {t : Triple} (ht : t ∈ ts) :
    AffineCertificate.rows (gate t) ⊆ render ts :=
  fun _ hr => List.mem_append_left _ (List.mem_flatMap.mpr ⟨t,ht,hr⟩)

theorem extracted_rows (ts : List Triple) (e : AffineEquation Nat) :
    e ∈ (extract (render ts)).1 ↔ e ∈ ts.map row := by
  have noUnit : (render ts).filter MixedAffine.isUnit = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨t,_,used⟩ := List.mem_flatMap.mp h
      simp [MixedAffine.isUnit,parity_width used]
    · obtain ⟨t,_,used⟩ := List.mem_flatMap.mp h
      obtain ⟨x,y,_,_,rfl⟩ := edge_scope used
      simp [MixedAffine.isUnit,edge]
  change e ∈ MixedAffine.equations (render ts) ↔ _
  rw [MixedAffine.equations,noUnit,List.map_nil,List.append_nil]
  constructor
  · intro present
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp present
    obtain ⟨h,eligible⟩ := List.mem_filter.mp hr
    rcases List.mem_append.mp h with hp | hb
    · obtain ⟨t,ht,used⟩ := List.mem_flatMap.mp hp
      exact List.mem_map.mpr ⟨t,ht,by simp [row,gate_recovers used]⟩
    · obtain ⟨t,_,used⟩ := List.mem_flatMap.mp hb
      obtain ⟨x,y,_,_,rfl⟩ := edge_scope used
      simp [AffineCertificate.eligible,edge] at eligible
  · intro present
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp present
    exact AffineCertificate.offered_of_rows (offered ht)

theorem extracted_model (ts : List Triple) (a : Nat → Bool) :
    (extract (render ts)).1.Holds a ↔ AffineSystem.Holds (ts.map row) a := by
  simp only [AffineSystem.Holds,extracted_rows]

private theorem allTrue_row (t : Triple) : (row t).Holds (fun _ => true) := by
  rcases t with ⟨x,y,z⟩
  rfl

theorem decoded_affine (ts : List Triple) (a : Nat → Bool) :
    (Grounded.prepareCNF (render ts)).1.Holds a ↔ AffineSystem.Holds (ts.map row) a :=
  (AffineRows.normalize_eval _ a).trans (extracted_model ts a)

theorem decoded_binary (ts : List Triple) :
    (Grounded.prepareCNF (render ts)).2 = binaryPart ts := by
  let es := (extract (render ts)).1
  let keep := fun r : Clause Nat => !ConsequenceClosure.affineImplies es r
  change (render ts).filter keep = binaryPart ts
  unfold render
  rw [List.filter_append]
  have parityGone : (parityPart ts).filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨t,ht,used⟩ := List.mem_flatMap.mp hr
    have ens : ConsequenceClosure.affineImplies es r = true := (AffineAbsorption.affineImplies_exact ..).mpr
      fun a model => (CNF.eval_eq_true_iff ..).mp
        ((AffineCertificate.rows_equation a (gate t)).mpr
          (model (row t) ((extracted_rows ts _).mpr (List.mem_map_of_mem ht)))) r used
    simp [keep,ens]
  have binaryKept : (binaryPart ts).filter keep = binaryPart ts := by
    apply List.filter_eq_self.mpr
    intro r hr
    have live : es.Holds (fun _ => true) :=
      (extracted_model ts _).mpr (fun e he => by
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp he
        exact allTrue_row t)
    obtain ⟨t,_,used⟩ := List.mem_flatMap.mp hr
    obtain ⟨x,y,_,_,rfl⟩ := edge_scope used
    have no : ConsequenceClosure.affineImplies es (edge x y) = false := Bool.eq_false_iff.mpr fun h => by
      have impossible := (AffineAbsorption.affineImplies_exact ..).mp h (fun _ => true) live
      simp at impossible
    simp [keep,no]
  rw [parityGone,binaryKept,List.nil_append]

private theorem term_scope (t : Triple) : (row t).vars = names t := by
  rcases t with ⟨x,y,z⟩
  rfl

theorem decoded_labels {ts : List Triple} (distinct : Distinct ts) {t : Triple} (ht : t ∈ ts)
    {v : Nat} (hv : v ∈ names t) : v ∈ XORSAT.labels (Grounded.prepareCNF (render ts)).1 := by
  let es := (extract (render ts)).1
  let old := row t
  have prior : old ∈ es := (extracted_rows ts old).mpr (List.mem_map_of_mem ht)
  have onOld : v ∈ old.vars := by simpa only [old,term_scope] using hv
  have global : v ∈ XORSAT.labels es := XORSAT.mem_labels.mpr ⟨old,prior,onOld⟩
  have noRepeat : old.vars.Nodup := by simpa only [old,term_scope] using distinct t ht
  let latest := AffineRows.canonical (XORSAT.labels es) old
  have onNew : v ∈ latest.vars := List.mem_filter.mpr
    ⟨global,by rw [AffineRows.coefficient_mem _ noRepeat]; exact List.contains_iff_mem.mpr onOld⟩
  have inMap : latest ∈ es.map (AffineRows.canonical (XORSAT.labels es)) := List.mem_map_of_mem prior
  have kept : AffineRows.nontrivial latest = true := by
    have rhs : latest.rhs = true := by rcases t with ⟨x,y,z⟩; rfl
    simp [AffineRows.nontrivial,rhs]
  exact XORSAT.mem_labels.mpr ⟨latest,List.mem_dedup.mpr (List.mem_filter.mpr ⟨inMap,kept⟩),onNew⟩

theorem framed_raw {ts : List Triple} (distinct : Distinct ts) :
    framed (Grounded.prepareCNF (render ts)) = Grounded.prepareCNF (render ts) := by
  let q := Grounded.prepareCNF (render ts)
  have inside : q.2.distinctVars.all (XORSAT.labels q.1).contains = true := by
    apply List.all_eq_true.mpr
    intro v hv
    have used : v ∈ (binaryPart ts).vars := by
      have inVars := CNF.mem_distinctVars.mp hv
      rwa [decoded_binary ts] at inVars
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
    obtain ⟨t,ht,inBlock⟩ := List.mem_flatMap.mp hr
    obtain ⟨x,y,hx,hy,rfl⟩ := edge_scope inBlock
    have same : v = x ∨ v = y := by
      rcases (show (v,b) = (x,false) ∨ (v,b) = (y,false) by simpa [edge] using hb) with h | h
      · exact Or.inl (congrArg Prod.fst h)
      · exact Or.inr (congrArg Prod.fst h)
    apply List.contains_iff_mem.mpr
    rcases same with rfl | rfl
    · exact decoded_labels distinct ht hx
    · exact decoded_labels distinct ht hy
  change framed q = q
  unfold framed
  rw [ite_eq_left inside]

private theorem negative_zero (ts : List Triple) : (binaryPart ts).eval (fun _ => false) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨t,_,used⟩ := List.mem_flatMap.mp hr
  obtain ⟨x,y,_,_,rfl⟩ := edge_scope used
  simp

private theorem negative_singleton {ts : List Triple} (distinct : Distinct ts) (v : Nat) :
    (binaryPart ts).eval (fun u => u == v) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨x,y,hxy,rfl⟩ := edges_shape distinct r hr
  by_cases hx : x = v
  · have hy : y ≠ v := fun eq => hxy (hx.trans eq.symm)
    simp [hx,hy]
  · simp [hx]

theorem edge_freezes {ts : List Triple} (distinct : Distinct ts) {m : Nat → Bool}
    (stable : Stabilizes (fun a => (binaryPart ts).eval a = true) m)
    {x y : Nat} (different : x ≠ y) (present : edge x y ∈ binaryPart ts) :
    m x = false ∧ m y = false := by
  have excludes {a : Nat → Bool} (live : (binaryPart ts).eval a = true) :
      ¬ (a x = true ∧ a y = true) := by
    intro h
    have ok := (CNF.eval_eq_true_iff ..).mp live _ present
    simp [h.1,h.2] at ok
  have base := (stable _).mp (negative_zero ts)
  have live : (binaryPart ts).eval m = true := by
    have eq : xor (fun _ => false) m = m := by funext w; simp [FlipNormalization.xor]
    rwa [eq] at base
  have both : ¬ (m x = true ∧ m y = true) := excludes live
  constructor
  · apply Bool.eq_false_iff.mpr
    intro mx
    have my : m y = false := Bool.eq_false_iff.mpr fun my => both ⟨mx,my⟩
    have moved := (stable _).mp (negative_singleton distinct y)
    exact excludes moved (by simp [FlipNormalization.xor,different,mx,my])
  · apply Bool.eq_false_iff.mpr
    intro my
    have mx : m x = false := Bool.eq_false_iff.mpr fun mx => both ⟨mx,my⟩
    have moved := (stable _).mp (negative_singleton distinct x)
    exact excludes moved (by simp [FlipNormalization.xor,Ne.symm different,mx,my])

theorem vertex_frozen {ts : List Triple} (distinct : Distinct ts) {m : Nat → Bool}
    (stable : Stabilizes (fun a => (binaryPart ts).eval a = true) m)
    {t : Triple} (ht : t ∈ ts) {v : Nat} (hv : v ∈ names t) :
    m v = false := by
  obtain ⟨x,y,z⟩ := t
  have sep := distinct (x,y,z) ht
  simp [names,List.nodup_cons,not_or] at sep
  have xy : edge x y ∈ binaryPart ts := List.mem_flatMap.mpr ⟨_,ht,by simp [edges]⟩
  have xz : edge x z ∈ binaryPart ts := List.mem_flatMap.mpr ⟨_,ht,by simp [edges]⟩
  have bits := edge_freezes distinct stable sep.1.1 xy
  rcases (show v = x ∨ v = y ∨ v = z by simpa [names] using hv) with rfl | rfl | rfl
  · exact bits.1
  · exact bits.2
  · exact (edge_freezes distinct stable sep.1.2 xz).2

theorem affine_unmoved {ts : List Triple} (distinct : Distinct ts)
    {m : Nat → Bool} (stable : Stabilizes (fun a => (binaryPart ts).eval a = true) m)
    (a : Nat → Bool) :
    (Grounded.prepareCNF (render ts)).1.Holds (xor a m) ↔
      (Grounded.prepareCNF (render ts)).1.Holds a := by
  rw [decoded_affine,decoded_affine]
  simp only [AffineSystem.Holds,List.forall_mem_map]
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  unfold AffineEquation.Holds
  have same : (row t).vars.map (xor a m) = (row t).vars.map a := List.map_congr_left fun v hv => by
    simp [FlipNormalization.xor,vertex_frozen distinct stable ht (term_scope t ▸ hv)]
  rw [same]

def Fixed (q : Query) : Prop :=
  ProjectedPins.Binary q.2 ∧ framed q = q ∧
    (∀ a, (reduce q).1.Holds a ↔ q.1.Holds a) ∧
    q.1.Holds (fun _ => true) ∧ q.2.eval (fun _ => false) = true

theorem raw_fixed {ts : List Triple} (distinct : Distinct ts) :
    Fixed (Grounded.prepareCNF (render ts)) := by
  let q := Grounded.prepareCNF (render ts)
  have narrow : ProjectedPins.Binary q.2 := by rw [show q.2 = binaryPart ts from decoded_binary ts]; exact binary_width ts
  have unchanged : framed q = q := framed_raw distinct
  refine ⟨narrow,unchanged,?_,?_,?_⟩
  · intro a
    unfold reduce
    rw [unchanged,quotient_model narrow a]
    constructor
    · rintro ⟨m,stable,fit⟩
      have onGraph : Stabilizes (fun w => (binaryPart ts).eval w = true) m := by
        simpa only [q,decoded_binary] using stable
      exact (affine_unmoved distinct onGraph a).mp fit
    · intro fit
      refine ⟨fun _ => false,FlipNormalization.zeroStabilizes _,?_⟩
      have same : xor a (fun _ => false) = a := by funext v; simp [FlipNormalization.xor]
      rwa [same]
  · apply (decoded_affine ts _).mpr
    intro e he
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp he
    exact allTrue_row t
  · rw [show q.2 = binaryPart ts from decoded_binary ts]
    exact negative_zero ts

/-- Even the unrestricted affine consequences of this ordinary frame are tautologies. -/
theorem binary_affine_trivial {ts : List Triple} (distinct : Distinct ts) (e : AffineEquation Nat)
    (entailed : ∀ a, (binaryPart ts).eval a = true → e.Holds a) (a : Nat → Bool) :
    e.Holds a := by
  let ns := XORSAT.labels [e]
  have scope : e.vars ⊆ ns := fun _ hv => XORSAT.mem_labels.mpr ⟨e,List.mem_singleton_self _,hv⟩
  have rhs : e.rhs = false := by
    have atZero := entailed (fun _ => false) (negative_zero ts)
    have zero : ((e.vars.map (fun _ => false)).sum : Bool) = false := by
      change ((e.vars.map (fun _ => (0 : Bool))).sum : Bool) = 0
      simp
    exact atZero.symm.trans zero
  have bit (v : Nat) : XORSAT.coefficient e.vars v = false := by
    have atUnit := entailed (fun w => w == v) (negative_singleton distinct v)
    have same : (fun w : Nat => w == v) = fun w => Decidable.decide (w = v) := by
      funext w
      by_cases h : w = v <;> simp [h]
    change ((e.vars.map (fun w => w == v)).sum : Bool) = e.rhs at atUnit
    rwa [same,rhs] at atUnit
  apply (AffineRows.canonical_eval e (XORSAT.nodup_labels [e]) scope a).mp
  have empty : ns.filter (XORSAT.coefficient e.vars) = [] :=
    List.filter_eq_nil_iff.mpr fun v _ => by simp [bit v]
  change ((ns.filter (XORSAT.coefficient e.vars)).map a).sum = e.rhs
  simp [empty,rhs,Bool.zero_eq_false]

private theorem reduce_labels {ts : List Triple} (distinct : Distinct ts)
    {t : Triple} (ht : t ∈ ts) {v : Nat} (hv : v ∈ names t) :
    v ∈ XORSAT.labels (reduce (Grounded.prepareCNF (render ts))).1 := by
  let q := Grounded.prepareCNF (render ts)
  have fix := raw_fixed distinct
  have stable := fix.2.2.1
  by_contra absent
  let almost (u : Nat) : Bool := !(u == v)
  have high := (stable (fun _ => true)).mpr fix.2.2.2.1
  have still : (reduce q).1.Holds almost := by
    intro e he
    have same : e.vars.map almost = e.vars.map (fun _ => true) := by
      apply List.map_congr_left
      intro u hu
      have ne : u ≠ v := fun h => absent (h ▸ XORSAT.mem_labels.mpr ⟨e,he,hu⟩)
      simp [almost,ne]
    simpa only [AffineEquation.Holds,same] using high e he
  have target := (decoded_affine ts almost).mp ((stable almost).mp still)
  have clause := target (row t) (List.mem_map_of_mem ht)
  obtain ⟨x,y,z⟩ := t
  have sep := distinct (x,y,z) ht
  simp [names,List.nodup_cons,not_or] at sep
  rcases (show v = x ∨ v = y ∨ v = z by simpa [names] using hv) with rfl | rfl | rfl
  all_goals simp [row,gate,AffineCertificate.equation,AffineEquation.Holds,almost,
    Ne.symm sep.1.1,Ne.symm sep.1.2,Ne.symm sep.2,sep.1.1,sep.1.2,sep.2,Bool.add_eq_xor] at clause

namespace JointHull
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull (board attempt_defined_iff)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection (project project_exact)
end JointHull

theorem joint_declines_after_reduce {ts : List Triple} (distinct : Distinct ts)
    (nonempty : ts ≠ []) : Joint.attempt (reduce (Grounded.prepareCNF (render ts))) = none := by
  let q := Grounded.prepareCNF (render ts)
  let rest := reduce q
  have fix := raw_fixed distinct
  have ordinary : rest.2 = binaryPart ts := by
    change (framed q).2 = binaryPart ts
    rw [framed_raw distinct,decoded_binary]
  have narrow : ProjectedPins.Binary rest.2 := ordinary ▸ binary_width ts
  have affine : rest.1.Holds (fun _ => true) := (fix.2.2.1 _).mpr fix.2.2.2.1
  have hull : (JointHull.board rest).Holds (fun _ => true) := by
    apply (AffineRelativeBasis.holds_append ..).mpr
    refine ⟨affine,fun e he => binary_affine_trivial distinct e (fun a ha => ?_) _⟩
    have hit : (JointHull.project rest).eval a = true :=
      (JointHull.project_exact narrow a).mpr ⟨a,ordinary.symm ▸ ha,fun _ _ => rfl⟩
    exact AffineFrameConsequences.hull_holds
      (fun _ used => (BinaryFrameMonomials.SharedProjection.project_row used).1) hit e he
  have missing : ¬ (Joint.attempt rest).isSome = true := by
    intro decided
    obtain ⟨b,live,agrees⟩ := (JointHull.attempt_defined_iff narrow).mp decided _ hull
    let t := ts.head nonempty
    have ht : t ∈ ts := List.head_mem nonempty
    have ex : edge t.1 t.2.1 ∈ rest.2 := by
      rw [ordinary]
      exact List.mem_flatMap.mpr ⟨t,ht,by simp [edges]⟩
    have hx : b t.1 = true := agrees t.1 (reduce_labels distinct ht (by simp [names]))
    have hy : b t.2.1 = true := agrees t.2.1 (reduce_labels distinct ht (by simp [names]))
    have ok := (CNF.eval_eq_true_iff ..).mp live _ ex
    simp [hx,hy] at ok
  cases result : Joint.attempt rest with
  | none => rfl
  | some b => exact (missing (by simp [result])).elim

private theorem one_local (x y z : Nat) (a : Nat → Bool) :
    ((row (x,y,z)).Holds a ∧ (edges (x,y,z)).eval a = true) ↔
      Clause.evalOne a [(x,true),(y,true),(z,true)] = true := by
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [row,gate,AffineCertificate.equation,AffineEquation.Holds,Bool.add_eq_xor,
      edges,Clause.evalOne,Literal.eval,CNF.eval_cons,hx,hy,hz]

theorem render_model {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3)
    (positive : ∀ r ∈ f, ∀ l ∈ r,l.2 = true) (a : Nat → Bool) :
    (raw f).eval a = true ↔ f.evalOne a = true := by
  have merged :
      (render (f.map triple)).eval a = true ↔
        ∀ t ∈ f.map triple, (row t).Holds a ∧ (edges t).eval a = true := by
    simp only [render,CNF.eval_append,Bool.and_eq_true,parityPart,binaryPart,CNF.eval_flatMap_eq_true_iff,
      AffineCertificate.rows_equation,forall_and,row]
  rw [raw,merged,CNF.evalOne_eq_true_iff]
  simp only [List.forall_mem_map]
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  obtain ⟨⟨x,bx⟩,⟨y,byy⟩,⟨z,bz⟩,rfl⟩ := List.length_eq_three.mp (width r hr)
  have px : bx = true := positive _ hr (x,bx) (by simp)
  have py : byy = true := positive _ hr (y,byy) (by simp)
  have pz : bz = true := positive _ hr (z,bz) (by simp)
  subst bx
  subst byy
  subst bz
  exact one_local x y z a

def image (f : CNF Nat) : CNF Nat := raw (toPositiveOneInExactThreeSATThree f)

theorem image_fixed (f : CNF Nat) : Fixed (Grounded.prepareCNF (image f)) := by
  apply raw_fixed
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  obtain ⟨w,nd⟩ := exactClauses_toPositiveOneInExactThreeSATThree f r hr
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp w
  exact nd

theorem image_exact (f : CNF Nat) : image f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  let src := toPositiveOneInExactThreeSATThree f
  have kept : (image f).Satisfiable ↔ src.OneSatisfiable := exists_congr
    (render_model (fun r hr => (exactClauses_toPositiveOneInExactThreeSATThree f r hr).1)
      ((OneSAT.positiveCheck_iff _).mp (positive_toPositiveOneInExactThreeSATThree f)))
  exact ⟨fun h => (oneSatisfiable_toPositiveOneInExactThreeSATThree_iff f).mp (kept.mp h.2),
    fun h => ⟨render_width (src.map triple),
      kept.mpr ((oneSatisfiable_toPositiveOneInExactThreeSATThree_iff f).mpr h)⟩⟩

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Barrier

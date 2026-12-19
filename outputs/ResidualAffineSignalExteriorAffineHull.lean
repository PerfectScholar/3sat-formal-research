import ResidualAffineSignalExteriorRelative

/-! Build the equations of the affine hull of boundary profiles by projecting
out their Boolean mixing coefficients once. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.AffineHull

open Cslib Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open TwoTerminal (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
  (Phases)

set_option maxRecDepth 6200
set_option maxHeartbeats 2350000

abbrev Payload := Names × Phases

def bit (p : Pins) (v : Nat) : Bool := p.contains (v,true)
def coeffs (ps : Phases) : List Nat := ps.zipIdx.map fun p => label p.2
def active (q : Phases × Nat) : List Nat :=
  (q.1.zipIdx.filter fun p => bit p.1 q.2).map fun p => label p.2

def coordinate (q : Phases × Nat) : AffineEquation Nat := ⟨axis q.2 :: active q,false⟩

def cover (q : Payload) : Equations :=
  ⟨coeffs q.2,true⟩ :: q.1.map fun v => coordinate (q.2,v)

def untag (e : AffineEquation Nat) : AffineEquation Nat := ⟨e.vars.map (· / 2),e.rhs⟩

def equations (q : Payload) : Equations :=
  (AffineRows.project (cover q) (coeffs q.2)).map untag

def selection (ps : Phases) (coefficient : Nat → Bool) : Phases :=
  (ps.zipIdx.filter fun p => coefficient (label p.2)).map Prod.fst

def blend (ps : Phases) (v : Nat) : Bool := (ps.map fun p => bit p v).sum

def odd (ps : Phases) : Bool := (ps.map fun _ => true).sum

def InHull (q : Payload) (a : Nat → Bool) : Prop :=
  ∃ coefficient : Nat → Bool,
    odd (selection q.2 coefficient) = true ∧ ∀ n ∈ q.1,a n = blend (selection q.2 coefficient) n

private theorem tags_disjoint (ps : Phases) (v : Nat) : axis v ∉ coeffs ps := by
  intro used
  obtain ⟨p,_,same⟩ := List.mem_map.mp used
  unfold label axis at same
  omega

private theorem axis_decode (v : Nat) : axis v / 2 = v := by unfold axis; omega

private theorem equation_support {q : Payload} {e : AffineEquation Nat}
    (used : e ∈ AffineRows.project (cover q) (coeffs q.2)) {n : Nat} (seen : n ∈ e.vars) :
    ∃ v ∈ q.1,n = axis v := by
  have present : n ∈ XORSAT.labels (cover q) :=
    (AffineRows.project_board (cover q) (coeffs q.2) e used).subset seen
  have separate : n ∉ coeffs q.2 := fun h =>
    AffineRows.project_omits (cover q) (coeffs q.2) h e used seen
  obtain ⟨parent,hp,near⟩ := XORSAT.mem_labels.mp present
  rcases List.mem_cons.mp hp with rfl | tail
  · exact (separate near).elim
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp tail
  rcases List.mem_cons.mp near with first | suffix
  · exact ⟨v,hv,first⟩
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp suffix
  exact (separate (eq ▸ List.mem_map_of_mem (List.mem_filter.mp hp).1)).elim

theorem equations_scope {q : Payload} {e : AffineEquation Nat} (used : e ∈ equations q) :
    e.vars ⊆ q.1 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  intro n seen
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp seen
  obtain ⟨v,hv,rfl⟩ := equation_support hr hp
  simpa only [axis_decode] using hv

theorem equations_width {q : Payload} {e : AffineEquation Nat} (used : e ∈ equations q) :
    e.vars.length ≤ q.1.length := by
  have scope := equations_scope used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  have unique : r.vars.Nodup :=
    (AffineRows.project_board (cover q) (coeffs q.2) r hr).nodup (XORSAT.nodup_labels _)
  have decoded : (untag r).vars.Nodup := by
    apply List.Nodup.map_on _ unique
    intro x hx y hy same
    obtain ⟨v,_,rfl⟩ := equation_support hr hx
    obtain ⟨w,_,rfl⟩ := equation_support hr hy
    have congruent : v = w := by simpa only [axis_decode] using same
    exact congrArg axis congruent
  exact decoded.length_le_of_subset scope

theorem equations_length (q : Payload) : (equations q).length ≤ q.1.length + 1 := by
  simpa [equations,cover,Nat.add_comm] using (AffineRows.project_length (cover q) (coeffs q.2))

private theorem sum_filter_mask {α : Type} (xs : List α) (f : α → Bool) :
    ((xs.filter f).map fun _ => true).sum = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases h : f x with
    | false =>
      simp only [List.filter_cons,h,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,ih]
      exact (zero_add _).symm
    | true =>
      simp only [List.filter_cons,h,ite_true,List.map_cons,List.sum_cons,ih]

private theorem swap_masks {α : Type} (xs : List α) (p r : α → Bool) :
    ((xs.filter p).map r).sum = ((xs.filter r).map p).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases hp : p x <;> cases hr : r x <;> simp [hp,hr,ih,show (false : Bool) = 0 by rfl]

private theorem add_eq_zero (a b : Bool) : a + b = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem cover_exact (q : Payload) (u : Nat → Bool) :
    (cover q).Holds u ↔
      odd (selection q.2 u) = true ∧ ∀ v ∈ q.1,u (axis v) = blend (selection q.2 u) v := by
  have sumOfSelectors : ((coeffs q.2).map u).sum = odd (selection q.2 u) := by
    simp only [coeffs,List.map_map,selection,odd,Function.comp_def]
    exact (sum_filter_mask _ _).symm
  have sumOfPort (v : Nat) : ((active (q.2,v)).map u).sum = blend (selection q.2 u) v := by
    simp only [active,blend,selection,List.map_map,Function.comp_def]
    exact swap_masks _ _ _
  simp only [cover,AffineSystem.Holds,List.forall_mem_cons,List.forall_mem_map,AffineEquation.Holds,
    sumOfSelectors,coordinate,List.map_cons,List.sum_cons,sumOfPort,add_eq_zero]

theorem equations_exact (q : Payload) (a : Nat → Bool) : (equations q).Holds a ↔ InHull q a := by
  change (∀ e ∈ (AffineRows.project (cover q) (coeffs q.2)).map untag,e.Holds a) ↔ _
  simp only [List.forall_mem_map,untag,AffineEquation.Holds,List.map_map]
  change (AffineRows.project (cover q) (coeffs q.2)).Holds (fun n => a (n/2)) ↔ _
  rw [AffineRows.project_exact,InHull]
  constructor
  · rintro ⟨u,same,rows⟩
    obtain ⟨parity,values⟩ := (cover_exact q u).mp rows
    exact ⟨u,parity,fun v hv => by
      have agrees := same (axis v) (tags_disjoint q.2 v)
      change u (axis v) = a (axis v / 2) at agrees
      rw [axis_decode] at agrees
      exact agrees.symm.trans (values v hv)⟩
  · rintro ⟨coefficient,parity,values⟩
    let u := fun n => if n ∈ coeffs q.2 then coefficient n else a (n/2)
    have useCoefficients : selection q.2 u = selection q.2 coefficient := by
      unfold selection
      congr 1
      apply List.filter_congr
      intro p used
      exact ite_eq_left (List.mem_map_of_mem used)
    refine ⟨u,fun n h => ite_eq_right h,(cover_exact q u).mpr ?_⟩
    rw [useCoefficients]
    refine ⟨parity,fun v hv => ?_⟩
    simpa only [u,ite_eq_right (tags_disjoint q.2 v),axis_decode] using values v hv

private theorem odd_singleton (p : Pins) : odd [p] = true := rfl
private theorem blend_singleton (p : Pins) (v : Nat) : blend [p] v = bit p v := by simp [blend]

theorem contains_positive {q : Payload} {p : Pins} (used : p ∈ q.2) :
    (equations q).Holds (bit p) := by
  obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp used
  have inIndexed : (p,i) ∈ q.2.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr found
  let u := fun n => n == label i
  let chosen := q.2.zipIdx.filter fun x => u (label x.2)
  have unique : chosen.Nodup := by
    have nd := List.nodup_zipIdx_map_snd q.2
    exact (List.Nodup.of_map Prod.snd nd).sublist List.filter_sublist
  have ident (x : Pins × Nat) : x ∈ chosen ↔ x ∈ [(p,i)] := by
    constructor
    · intro hx
      obtain ⟨old,key⟩ := List.mem_filter.mp hx
      have code : label x.2 = label i := beq_iff_eq.mp key
      have index : x.2 = i := by unfold label at code; omega
      have profile := List.mem_zipIdx_iff_getElem?.mp old
      rw [index,found] at profile
      exact List.mem_singleton.mpr (Prod.ext (Option.some.inj profile.symm) index)
    · intro hx
      obtain rfl := List.mem_singleton.mp hx
      exact List.mem_filter.mpr ⟨inIndexed,by simp [u]⟩
  have perm := (List.perm_ext_iff_of_nodup unique (by simp)).mpr ident
  have same : chosen = [(p,i)] := List.perm_singleton.mp perm
  have fill : selection q.2 u = [p] := by
    change chosen.map Prod.fst = [p]
    rw [same]
    rfl
  apply (equations_exact q _).mpr
  exact ⟨u,fill.symm ▸ odd_singleton p,fun v _ => by rw [fill,blend_singleton]⟩

private theorem sum_blend (ps : Phases) (vs : Names) :
    (vs.map (blend ps)).sum = (ps.map fun p => (vs.map (bit p)).sum).sum := by
  induction ps with
  | nil =>
    have zero : ∀ xs : Names,(xs.map fun _ => false).sum = false := by
      intro xs
      induction xs with
      | nil => rfl
      | cons v tail ih =>
        change false + (tail.map fun _ => false).sum = false
        rw [ih]
        rfl
    exact zero vs
  | cons p tail ih =>
    change (vs.map fun v => bit p v + blend tail v).sum =
      (vs.map (bit p)).sum + (tail.map fun p => (vs.map (bit p)).sum).sum
    rw [List.sum_map_add,ih]

private theorem select_origin {ps : Phases} {u : Nat → Bool} : selection ps u ⊆ ps := by
  intro p selected
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp selected
  exact List.fst_mem_of_mem_zipIdx (List.mem_filter.mp hx).1

theorem respects_each_affine {q : Payload} {a : Nat → Bool} (h : (equations q).Holds a)
    {e : AffineEquation Nat} (scope : e.vars ⊆ q.1)
    (valid : ∀ p ∈ q.2,e.Holds (bit p)) : e.Holds a := by
  obtain ⟨u,parity,values⟩ := (equations_exact q a).mp h
  let chosen := selection q.2 u
  unfold AffineEquation.Holds
  rw [List.map_congr_left (fun v hv => values v (scope hv)),sum_blend]
  have rows : (chosen.map fun p => (e.vars.map (bit p)).sum) = chosen.map fun _ => e.rhs :=
    List.map_congr_left fun p hp => valid p (select_origin hp)
  rw [rows]
  cases rhs : e.rhs
  · have zero (xs : Phases) : (xs.map fun _ => false).sum = false := by
      induction xs with
      | nil => rfl
      | cons p tail ih =>
        change false + (tail.map fun _ => false).sum = false
        rw [ih]
        rfl
    exact zero chosen
  · exact parity

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.AffineHull

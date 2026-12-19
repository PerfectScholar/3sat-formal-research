import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStall
import ResidualScopeGuardStarTriangleFreeRecognition

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall

open Cslib.Logic.PL Cslib.Complexity Finset DistinctSupports
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open Padding (Shape)

set_option maxRecDepth 19500
set_option maxHeartbeats 2700000

def home (v : Nat) : Nat := 2 * v

noncomputable def localName (root v : Nat) : Nat :=
  if v = Witness.neutralPort then home root else 2 * (243 * root + v) + 1

noncomputable def copy (root : Nat) : Rows := Witness.neutralBoard.relabel (localName root)

noncomputable def pad (f : Rows) : Rows :=
  f.relabel home ++ f.vars.dedup.flatMap copy

private theorem home_injective : Function.Injective home := by
  intro v w h
  unfold home at h
  omega

private theorem local_injective (s : Nat) : Function.Injective (localName s) := by
  intro u v equal
  by_cases a : u = Witness.neutralPort <;> by_cases b : v = Witness.neutralPort
  · exact a.trans b.symm
  · simp only [localName,a,b,ite_true,ite_false,home] at equal
    omega
  · simp only [localName,a,b,ite_true,ite_false,home] at equal
    omega
  · simp only [localName,a,b,ite_false] at equal
    omega

private theorem copy_shape (v : Nat) : Shape (copy v) :=
  Padding.Shape.relabel (show Shape Witness.neutralBoard from Witness.neutral_shape) (local_injective v)

private theorem name_origin {f : Rows} {name : Nat → Nat} {r : Clause'} {v : Nat}
    (hr : r ∈ f.relabel name) (used : v ∈ support r) :
    ∃ u ∈ f.vars,name u = v := by
  have live : v ∈ (f.relabel name).vars := by
    obtain ⟨l,hl,same⟩ := support_mem.mp used
    exact CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [← same,Prod.mk.eta] using hl⟩
  exact List.mem_map.mp (by rwa [← CNF.vars_relabel])

private theorem base_copy_meet {f : Rows} {u : Nat} {r s : Clause'}
    (hr : r ∈ f.relabel home) (hs : s ∈ copy u) {v : Nat}
    (onR : v ∈ support r) (onS : v ∈ support s) : v = home u := by
  obtain ⟨old,_,a⟩ := name_origin hr onR
  obtain ⟨local_,_,b⟩ := name_origin hs onS
  by_cases port : local_ = Witness.neutralPort
  · simpa only [localName,port,ite_true] using b.symm
  · simp only [localName,port,ite_false] at b
    unfold home at a
    omega

private theorem copies_disjoint {u v : Nat} (apart : u ≠ v) {r s : Clause'}
    (hr : r ∈ copy u) (hs : s ∈ copy v) :
    Disjoint (support r) (support s) := by
  apply Finset.disjoint_left.mpr
  intro x xr xs
  obtain ⟨a,ha,ea⟩ := name_origin hr xr
  obtain ⟨b,hb,eb⟩ := name_origin hs xs
  have aa := Witness.neutral_names_bound ha
  have bb := Witness.neutral_names_bound hb
  by_cases p : a = Witness.neutralPort <;> by_cases q : b = Witness.neutralPort <;>
    simp only [localName,p,q,ite_true,ite_false,home] at ea eb <;> omega

theorem pad_shape {f : Rows} (shape : Shape f) : Shape (pad f) := by
  have build (ns : List Nat) (nd : ns.Nodup) : Shape (f.relabel home ++ ns.flatMap copy) := by
    induction ns with
    | nil => simpa using shape.relabel home_injective
    | cons u rest ih =>
      obtain ⟨outside,distinct⟩ := List.nodup_cons.mp nd
      have glued : Shape ((f.relabel home ++ rest.flatMap copy) ++ copy u) := by
        apply (ih distinct).append (copy_shape u) (home u)
        intro r hr s hs x used
        obtain ⟨xr,xs⟩ := Finset.mem_inter.mp used
        rcases List.mem_append.mp hr with base | other
        · exact base_copy_meet base hs xr xs
        · obtain ⟨v,hv,listed⟩ := List.mem_flatMap.mp other
          have different : v ≠ u := fun eq => outside (eq ▸ hv)
          exact False.elim (Finset.disjoint_left.mp (copies_disjoint different listed hs) xr xs)
      apply glued.subset
      intro row used
      rw [List.flatMap_cons] at used
      rcases List.mem_append.mp used with old | more
      · exact List.mem_append_left _ (List.mem_append_left _ old)
      · rcases List.mem_append.mp more with one | tail
        · exact List.mem_append_right _ one
        · exact List.mem_append_left _ (List.mem_append_right _ tail)
  exact build _ (List.nodup_dedup _)

private theorem copy_has_rows {root v : Nat} (used : v ∈ (copy root).vars) (sign : Bool) :
    ThreeRows (copy root) v sign := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (by simpa only [copy,CNF.vars_relabel] using used :
    v ∈ Witness.neutralBoard.vars.map (localName root))
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,la,lb,lc⟩ := Witness.neutral_three_rows ht sign
  have lit (r : Clause') (atR : (t,sign) ∈ r) :
      (localName root t,sign) ∈ r.relabel (localName root) :=
    List.mem_map.mpr ⟨(t,sign),atR,rfl⟩
  have inj : Function.Injective (Clause.relabel (localName root)) := by
    apply List.map_injective_iff.mpr
    rintro ⟨u,p⟩ ⟨v,q⟩ same
    change (localName root u,p) = (localName root v,q) at same
    have head : localName root u = localName root v := congrArg Prod.fst same
    have sign : p = q := congrArg Prod.snd same
    exact Prod.ext (local_injective _ head) sign
  refine ⟨_,List.mem_map_of_mem ha,_,List.mem_map_of_mem hb,_,List.mem_map_of_mem hc,
    inj.ne ab,inj.ne ac,inj.ne bc,lit a la,lit b lb,lit c lc⟩

theorem pad_balanced (f : Rows) : Balanced (pad f) := by
  intro y live sign
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp live
  have lift (u : Nat) (uLive : u ∈ f.vars) (found : y ∈ (copy u).vars) : ThreeRows (pad f) y sign := by
    obtain ⟨a,ha,c,hc,d,hd,ac,ad,cd,la,lc,ld⟩ := copy_has_rows found sign
    have incl (r : Clause') (inside : r ∈ copy u) : r ∈ pad f :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨u,List.mem_dedup.mpr uLive,inside⟩)
    exact ⟨a,incl _ ha,c,incl _ hc,d,incl _ hd,ac,ad,cd,la,lc,ld⟩
  rcases List.mem_append.mp hr with base | patch
  · obtain ⟨u,hu,rfl⟩ := name_origin base (support_mem.mpr ⟨(y,b),lit,rfl⟩)
    apply lift u hu
    rw [copy,CNF.vars_relabel]
    exact List.mem_map.mpr ⟨Witness.neutralPort,Witness.neutral_port_live,by simp [localName]⟩
  · obtain ⟨u,hu,hc⟩ := List.mem_flatMap.mp patch
    exact lift u (List.mem_dedup.mp hu) (CNF.mem_vars.mpr ⟨r,hc,b,lit⟩)

def repaint (a : Nat → Bool) (v : Nat) : Bool :=
  if v % 2 = 0 then a (v / 2) else a ((v / 2) / 243)

private theorem repaint_home (a : Nat → Bool) (v : Nat) : repaint a (home v) = a v := by
  have first : (2*v) % 2 = 0 := by omega
  have second : (2*v) / 2 = v := by omega
  simp [repaint,home,first,second]

private theorem repaint_copy (a : Nat → Bool) (u v : Nat) (small : v < 243) :
    repaint a (localName u v) = a u := by
  by_cases old : v = Witness.neutralPort
  · simp only [localName,old,ite_true,repaint_home]
  · have odd : (2 * (243 * u + v) + 1) % 2 ≠ 0 := by omega
    have half : (2 * (243 * u + v) + 1) / 2 = 243*u+v := by omega
    have key : (243*u+v) / 243 = u := by omega
    simp only [localName,old,ite_false,repaint,odd,half,key]

theorem pad_exact (f : Rows) : (pad f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    rw [pad,CNF.eval_append,Bool.and_eq_true_iff] at model
    exact ⟨a ∘ home,by simpa only [CNF.eval_relabel] using model.1⟩
  · rintro ⟨a,model⟩
    refine ⟨repaint a,?_⟩
    rw [pad,CNF.eval_append,Bool.and_eq_true_iff]
    constructor
    · simpa only [CNF.eval_relabel,Function.comp_def,repaint_home] using model
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro q hq
      obtain ⟨u,_,hr⟩ := List.mem_flatMap.mp hq
      have all : (copy u).eval (repaint a) = true := by
        rw [copy,CNF.eval_relabel]
        change Witness.neutralBoard.eval (fun v => repaint a (localName u v)) = true
        rw [CNF.eval_congr (τ := fun _ => a u)
          (fun v hv => repaint_copy a u v (Witness.neutral_names_bound hv))]
        exact Witness.neutral_uniform _
      exact (CNF.eval_eq_true_iff ..).mp all q hr

theorem padded_discover_stalls {f : Rows} (shape : Shape f) :
    SignedCover.discover (pad f) = none := discover_stalls (pad_shape shape) (pad_balanced f)

theorem private_row_owned {f : Rows} {root v : Nat} {r : Clause'} {bit : Bool}
    (member : r ∈ pad f) (atV : (v,bit) ∈ r)
    (internal : v ∈ (copy root).vars) (off : v ≠ home root) : r ∈ copy root := by
  obtain ⟨q,hq,b,hb⟩ := CNF.mem_vars.mp internal
  have qr : v ∈ support q := support_mem.mpr ⟨(v,b),hb,rfl⟩
  have rr : v ∈ support r := support_mem.mpr ⟨(v,bit),atV,rfl⟩
  rcases List.mem_append.mp member with base | part
  · exact False.elim (off (base_copy_meet base hq rr qr))
  · obtain ⟨u,hu,inside⟩ := List.mem_flatMap.mp part
    by_cases here : u = root
    · simpa only [here] using inside
    · exact False.elim (Finset.disjoint_left.mp (copies_disjoint here inside hq) rr qr)

theorem copy_has_private {root : Nat} {r : Clause'} (inside : r ∈ copy root) :
    ∃ v ∈ support r,v ≠ home root := by
  by_contra! only
  have small := Padding.singleton_cap (home root) only
  have wide := ((copy_shape root).1.1 r inside).2
  omega

#print axioms private_row_owned
#print axioms copy_has_private
#print axioms pad_shape
#print axioms pad_balanced
#print axioms pad_exact
#print axioms padded_discover_stalls

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall

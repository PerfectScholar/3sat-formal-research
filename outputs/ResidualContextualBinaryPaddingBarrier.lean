import ResidualContextualBinaryPadding
import ResidualContextualBinarySource

namespace CanonicalResidual.ContextualBinaryPivot.Padding

open Cslib.Logic.PL DistinctSupports

private def localOK (i : Fin 7) (a : Fin 7 → Bool) : Bool :=
  template.all fun r => !(r.any fun l => l.1 == i) || r.eval a

private theorem localOK_exact (i : Fin 7) (a : Fin 7 → Bool) :
    localOK i a = true ↔ Local template i a := by
  have touch (r : Clause (Fin 7)) : (r.any fun l => l.1 == i) = true ↔ ∃ l ∈ r, l.1 = i := by
    simp [List.any_eq_true]
  simp only [localOK,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,touch,Local,Incident]
  constructor
  · intro h r hr touched
    exact (h r hr).resolve_left (fun no => no touched)
  · intro h r hr
    by_cases used : ∃ l ∈ r, l.1 = i
    · exact Or.inr (h r hr used)
    · exact Or.inl used

private def vote (i : Fin 7) (flip : Nat) (x : Fin 7) : Bool :=
  let offset := (x.val + 7 - i.val) % 7
  let value := ([1,3,5] : List Nat).contains offset
  if offset == flip then !value else value

private def majority {V : Type} (a b c : V → Bool) (v : V) : Bool :=
  BoundaryStates.majority (a v) (b v) (c v)

private theorem finite_votes : ∀ i : Fin 7,
    localOK i (Function.update (vote i 1) i false) = true ∧
    localOK i (Function.update (vote i 3) i false) = true ∧
    localOK i (Function.update (vote i 4) i true) = true ∧
    localOK i (Function.update (majority (vote i 1) (vote i 3) (vote i 4)) i false) = false ∧
    localOK i (Function.update (majority (vote i 1) (vote i 3) (vote i 4)) i true) = false := by
  decide +kernel

private theorem block_majority_fails (i : Fin 7) :
    ¬ LocalProjection template i (majority (vote i 1) (vote i 3) (vote i 4)) := by
  rintro ⟨b,good⟩
  have hit := (localOK_exact i _).mpr good
  cases b
  · rw [(finite_votes i).2.2.2.1] at hit
    contradiction
  · rw [(finite_votes i).2.2.2.2] at hit
    contradiction

private def paste (v : Nat) (a : Nat → Bool) (t : Fin 7 → Bool) (w : Nat) : Bool :=
  if w / 7 = v then t (Fin.ofNat 7 w) else a (w / 7)

private theorem paste_block (v : Nat) (a : Nat → Bool) (t : Fin 7 → Bool) :
    paste v a t ∘ address v = t := by
  funext i
  simp only [Function.comp_apply,paste,address_div,ite_true,address_mod]

private theorem paste_other {u v : Nat} (away : u ≠ v) (a : Nat → Bool) (t : Fin 7 → Bool) :
    paste v a t (center u) = a u := by
  simp [paste,center,away]

private theorem update_address (a : Nat → Bool) (v : Nat) (i : Fin 7) (b : Bool) :
    Function.update a (address v i) b ∘ address v = Function.update (a ∘ address v) i b := by
  funext j
  change Function.update a (address v i) b (address v j) = Function.update (a ∘ address v) i b j
  by_cases same : j = i
  · subst j
    simp
  · rw [Function.update_of_ne (fun eq => same (address_inj eq).2),Function.update_of_ne same]
    rfl

private theorem paste_model {f : CNF Nat} {v : Nat} {a : Nat → Bool} (spare : Spare f v a)
    {i : Fin 7} {t : Fin 7 → Bool} {b : Bool} (gadgetModel : Local template i (Function.update t i b)) :
    Local (attach f) (address v i) (Function.update (paste v a t) (address v i) b) := by
  let new := Function.update (paste v a t) (address v i) b
  intro r hr incident
  rcases row_cases hr with old | ⟨w,_,added⟩
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp old
    obtain ⟨m,hm,me⟩ := incident
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
    have eq : center n.1 = address v i := me
    obtain ⟨uv,_⟩ := address_inj eq
    obtain ⟨l,hl,away,hit⟩ := spare s hs ⟨n,hn,uv⟩
    rw [Clause.eval_relabel]
    apply (Clause.eval_eq_true_iff ..).mpr
    refine ⟨l,hl,?_⟩
    have neq : center l.1 ≠ address v i := fun eq => away (address_inj eq).1
    have value : new (center l.1) = l.2 := by
      have old : paste v a t (center l.1) = l.2 := (paste_other away a t).trans hit
      simpa only [new,Function.update_of_ne neq] using old
    exact value
  · have used : address v i ∈ support r := support_mem.mpr incident
    obtain ⟨j,eq⟩ := block_origin added used
    have vw := (address_inj eq).1
    subst w
    have composed : new ∘ address v = Function.update t i b := by
      change Function.update (paste v a t) (address v i) b ∘ address v = _
      rw [update_address,paste_block]
    have inBlock : Local (block v) (address v i) new := (local_rel
      (fun _ _ h => (address_inj h).2) template i new).mpr (composed.symm ▸ gadgetModel)
    exact inBlock r added incident

private theorem to_block {f : CNF Nat} {v : Nat} (present : v ∈ f.distinctVars) (i : Fin 7) (a : Nat → Bool) :
    LocalProjection (attach f) (address v i) a → LocalProjection template i (a ∘ address v) := by
  rintro ⟨b,holds⟩
  have localModel : Local (block v) (address v i) (Function.update a (address v i) b) :=
    fun r hr touched => holds r (attached_block present hr) touched
  have out := (local_rel (fun _ _ h => (address_inj h).2) template i _).mp localModel
  rw [update_address] at out
  exact ⟨b,out⟩

theorem attached_majority_failure {f : CNF Nat} {v : Nat} (present : v ∈ f.distinctVars)
    {a : Nat → Bool} (spare : Spare f v a) (i : Fin 7) :
    ∃ x y z : Nat → Bool, LocalProjection (attach f) (address v i) x ∧
      LocalProjection (attach f) (address v i) y ∧ LocalProjection (attach f) (address v i) z ∧
      ¬ LocalProjection (attach f) (address v i) (TerminalCertificate.majorityOf x y z) := by
  let x := paste v a (vote i 1)
  let y := paste v a (vote i 3)
  let z := paste v a (vote i 4)
  have votes := finite_votes i
  refine ⟨x,y,z,⟨false,paste_model spare ((localOK_exact i _).mp votes.1)⟩,
    ⟨false,paste_model spare ((localOK_exact i _).mp votes.2.1)⟩,
    ⟨true,paste_model spare ((localOK_exact i _).mp votes.2.2.1)⟩,?_⟩
  intro passed
  have pulled := to_block present i _ passed
  have same : TerminalCertificate.majorityOf x y z ∘ address v =
      majority (vote i 1) (vote i 3) (vote i 4) := by
    change majority (paste v a (vote i 1) ∘ address v) (paste v a (vote i 3) ∘ address v)
      (paste v a (vote i 4) ∘ address v) = _
    rw [paste_block,paste_block,paste_block]
  rw [same] at pulled
  exact block_majority_fails i pulled

theorem all_pivots_rejected {f : CNF Nat} (shape : DistinctThree f) (spares : SpareAtEachName f)
    {w : Nat} (used : w ∈ (attach f).vars) : summary (attach f,w) = none := by
  obtain ⟨v,hv,i,rfl⟩ := vars_address used
  obtain ⟨a,spare⟩ := spares v
  obtain ⟨x,y,z,hx,hy,hz,bad⟩ := attached_majority_failure hv spare i
  have width : ∀ r ∈ attach f, r.length = 3 := fun r hr => ((attach_distinct shape).1 r hr).1
  cases found : summary (attach f,address v i) with
  | none => rfl
  | some g =>
    have projected (t : Nat → Bool) : g.eval t = true ↔ LocalProjection (attach f) (address v i) t :=
      (JointPhaseHull.checked_exact found t).trans (phases_local_projection width t)
    have model := BinaryCoreSummary.widthTwo_majority g (summary_shape found) x y z
      ((projected x).mpr hx) ((projected y).mpr hy) ((projected z).mpr hz)
    exact (bad ((projected _).mp model)).elim

theorem fixed_pick {f : CNF Nat} (shape : DistinctThree f) (spares : SpareAtEachName f) : pick (attach f) = none := by
  apply List.find?_eq_none.mpr
  intro w hw
  simp [all_pivots_rejected shape spares (CNF.mem_distinctVars.mp hw)]

theorem fixed_close {f : CNF Nat} (shape : DistinctThree f) (spares : SpareAtEachName f) : close (attach f) = attach f := by
  have one : step (attach f) = attach f := by simp [step,fixed_pick shape spares]
  rw [close,Function.iterate_fixed one]

end CanonicalResidual.ContextualBinaryPivot.Padding

#print axioms CanonicalResidual.ContextualBinaryPivot.Padding.attached_majority_failure
#print axioms CanonicalResidual.ContextualBinaryPivot.Padding.fixed_pick

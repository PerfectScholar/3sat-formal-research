import ResidualAffineSignalExteriorSupportCliquePeelRun

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel

open TwoTerminal (Names)
open Triangle (Edges)

set_option maxRecDepth 7300
set_option maxHeartbeats 4400000

def Eligible (es : Edges) (pool : Names) (v : Nat) : Prop :=
  let near := neighbors ((es,pool),v)
  IsClique es near ∨ ∃ u ∈ near,IsClique es (without (near,u))

theorem options_iff (es : Edges) (pool : Names) (v : Nat) :
    (options ((es,pool),v)).isSome = true ↔ Eligible es pool v := by
  let near := neighbors ((es,pool),v)
  change (if allClique (es,near) then some [v::near] else
    (near.find? fun u => allClique (es,without (near,u))).map (fun u => splitAt (((es,pool),v),u))).isSome = true ↔
      IsClique es near ∨ ∃ u ∈ near,IsClique es (without (near,u))
  by_cases complete : allClique (es,near) = true
  · simp [complete,(allClique_exact _).mp complete]
  · have no : ¬ IsClique es near := fun yes => complete ((allClique_exact _).mpr yes)
    simp only [complete,Bool.false_eq_true,ite_false,Option.isSome_map,no,false_or]
    rw [List.isSome_find?]
    simp only [List.any_eq_true,allClique_exact]

theorem eligible_restrict {es : Edges} {v : Nat} {pool small : Names} (sub : small ⊆ pool)
    (yes : Eligible es pool v) : Eligible es small v := by
  let near := neighbors ((es,pool),v)
  let reduced := neighbors ((es,small),v)
  have below : reduced ⊆ near := by
    intro x h
    obtain ⟨seen,related⟩ := List.mem_filter.mp h
    exact List.mem_filter.mpr ⟨sub seen,related⟩
  change IsClique es near ∨ ∃ u ∈ near,IsClique es (without (near,u)) at yes
  change IsClique es reduced ∨ ∃ u ∈ reduced,IsClique es (without (reduced,u))
  rcases yes with easy | ⟨u,_,cut⟩
  · exact .inl (fun x hx y hy => easy x (below hx) y (below hy))
  · by_cases used : u ∈ reduced
    · have carry {x : Nat} (hx : x ∈ without (reduced,u)) : x ∈ without (near,u) := by
        obtain ⟨member,distinct⟩ := mem_without.mp hx
        exact mem_without.mpr ⟨below member,distinct⟩
      exact .inr ⟨u,used,fun x hx y hy => cut x (carry hx) y (carry hy)⟩
    · have carry {x : Nat} (hx : x ∈ reduced) : x ∈ without (near,u) :=
        mem_without.mpr ⟨below hx,fun eq => used (eq ▸ hx)⟩
      exact .inl (fun x hx y hy => cut x (carry hx) y (carry hy))

inductive Peelable (es : Edges) : Names → Prop where
  | empty : Peelable es []
  | peel {ns : Names} {v : Nat} (used : v ∈ ns) (ready : Eligible es ns v)
      (rest : Peelable es (without (ns,v))) : Peelable es ns

theorem peelable_restrict {es : Edges} {pool small : Names} (plan : Peelable es pool) (sub : small ⊆ pool) :
    Peelable es small := by
  induction plan generalizing small with
  | empty =>
    cases small with
    | nil => exact .empty
    | cons x xs => exact (List.not_mem_nil (sub List.mem_cons_self)).elim
  | @peel pool v used ready rest ih =>
    by_cases chosen : v ∈ small
    · exact .peel chosen (eligible_restrict sub ready) (ih (fun x hx =>
        mem_without.mpr ⟨sub (mem_without.mp hx).1,(mem_without.mp hx).2⟩))
    · exact ih (fun x hx => mem_without.mpr ⟨sub hx,fun eq => chosen (eq ▸ hx)⟩)

theorem no_pick_not_peelable {es : Edges} {pool : Names} (some_ : pool ≠ []) (none : pick (es,pool) = .none) :
    ¬ Peelable es pool := by
  intro proof
  cases proof with
  | empty => exact some_ rfl
  | @peel pool v used ready rest =>
    have existsOffer := (options_iff es pool v).mpr ready
    obtain ⟨offers,found⟩ := Option.isSome_iff_exists.mp existsOffer
    have declined := List.findSome?_eq_none_iff.mp none v used
    simp [atPivot,found] at declined

private theorem iterate_sublist (g : Graph) (fuel : Nat) (s : Scan) : ((step g)^[fuel] s).1.Sublist s.1 := by
  induction fuel generalizing s with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (step g s)).trans (step_sublist g s)

theorem greedy_complete {q : Graph × Names} (plan : Peelable q.1.1 q.2) : (decideGraph q).isSome = true := by
  cases result : decideGraph q with
  | some b => rfl
  | none =>
    obtain ⟨nonempty,absent⟩ := undecided_no_pick result
    exact (no_pick_not_peelable nonempty absent (peelable_restrict plan (iterate_sublist q.1 q.2.length (q.2,false)).subset)).elim

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel

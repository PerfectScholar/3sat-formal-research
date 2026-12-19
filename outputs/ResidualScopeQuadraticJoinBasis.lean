import ResidualScopeQuadraticRectangle

/-! Select a source row exactly when its first moments escape the previous prefix. -/
namespace CanonicalResidual.NAE.QuadraticMoments.JoinSample

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table value)
open ScopeConsistency (Names Word)
open ScopeAffineSamples (AffineReads board visible)
open ScopeAffineFeedback (testWord projectFor)

def covered (t : Table) (w : Word) : Bool := testWord (projectFor (board [t]) t) t w

theorem covered_exact (t : Table) (w : Word) : covered t w = true ↔ AffineReads t (value t.1 w) := by
  rw [covered,ScopeAffineFeedback.testWord_exact]
  constructor
  · rintro ⟨m,model,match_⟩
    have atPoint := (ScopeAffineSamples.board_exact [t] (m ∘ visible)).mp ⟨m,model,fun _ => rfl⟩
    exact (ScopeAffineSamples.affineReads_congr (t := t) match_).mp (atPoint t List.mem_cons_self)
  · intro aff
    have all : ∀ u ∈ [t], AffineReads u (value t.1 w) := by
      intro u hu
      obtain rfl := List.mem_singleton.mp hu
      exact aff
    obtain ⟨m,model,match_⟩ := (ScopeAffineSamples.board_exact [t] (value t.1 w)).mpr all
    exact ⟨m,model,fun v _ => match_ v⟩

def basis (ns : Names) (ws : List Word) : List Word :=
  (ws.zipIdx.filter (fun p => !(covered (ns,ws.take p.2) p.1))).map Prod.fst

theorem basis_sublist (ns : Names) (ws : List Word) : (basis ns ws).Sublist ws := by
  unfold basis
  simpa only [List.zipIdx_map_fst] using
    (List.filter_sublist (l := ws.zipIdx)
      (p := fun p => !(covered (ns,ws.take p.2) p.1))).map Prod.fst

theorem basis_row (ns : Names) (ws : List Word) {w : Word} (seen : w ∈ ws) :
    AffineReads (ns,basis ns ws) (value ns w) := by
  have step (i : Nat) : ∀ z, ws[i]? = some z → AffineReads (ns,basis ns ws) (value ns z) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro z point
      cases check : covered (ns,ws.take i) z with
      | false =>
        apply ScopeAffineSamples.row_affine
        apply List.mem_map.mpr
        refine ⟨(z,i),List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr point,?_⟩,rfl⟩
        simp [check]
      | true =>
        apply ScopeAffineSamples.hull_mono (t := (ns,ws.take i)) (u := (ns,basis ns ws)) rfl ?_
          ((covered_exact _ _).mp check)
        intro w hw
        obtain ⟨j,earlier⟩ := List.mem_iff_getElem?.mp hw
        have inside := ((List.getElem?_eq_some_iff.mp earlier).choose).trans_le (List.length_take_le i ws)
        rw [List.getElem?_take_of_lt inside] at earlier
        exact ih j inside w earlier
  obtain ⟨i,present⟩ := List.mem_iff_getElem?.mp seen
  exact step i w present

theorem basis_exact (ns : Names) (ws : List Word) (a : Nat → Bool) :
    AffineReads (ns,basis ns ws) a ↔ AffineReads (ns,ws) a :=
  ⟨ScopeAffineSamples.hull_mono (t := (ns,basis ns ws)) (u := (ns,ws)) rfl
      (fun _ used => ScopeAffineSamples.row_affine ((basis_sublist ns ws).subset used)),
    ScopeAffineSamples.hull_mono (t := (ns,ws)) (u := (ns,basis ns ws)) rfl (fun _ used => basis_row ns ws used)⟩

theorem basis_has_head (ns : Names) (w : Word) (ws : List Word) :
    w ∈ basis ns (w :: ws) := by
  have miss : covered (ns,[]) w = false := by
    apply Bool.eq_false_iff.mpr
    rintro yes
    obtain ⟨_,odd,_⟩ := (covered_exact _ _).mp yes
    simp [ScopeAffineSamples.weight,ScopeAffineSamples.positions] at odd
  apply List.mem_map.mpr
  refine ⟨(w,0),List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr rfl,?_⟩,rfl⟩
  simp [miss]

end CanonicalResidual.NAE.QuadraticMoments.JoinSample

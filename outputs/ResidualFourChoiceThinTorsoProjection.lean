import ResidualFourChoiceThinTorso

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso

open Cslib.Logic.PL
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

private def visible {n : Nat} (ds : Menus n) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (i ∉ inner ds))

private theorem visible_mem {n : Nat} (ds : Menus n) (i : Fin n) :
    i ∈ visible ds ↔ i ∉ inner ds := by simp [visible]

private def bank {n : Nat} (edges : Edges n) (ds : Menus n) (w : Fin n → Choice) : List (Clause Nat) :=
  (visible ds).map (fun i => packet edges ds i (w i))

def patch {n : Nat} (ds : Menus n) (w : Fin n → Choice) (v : Nat → Bool) (i : Fin n) : Choice :=
  if i ∈ inner ds then choiceAt ds i (v i.val) else w i

private theorem bank_extends {n : Nat} {edges : Edges n} {ds : Menus n} {w : Fin n → Choice}
    (outside : ∀ i ∉ inner ds, ∀ j ∉ inner ds, edges i j (w i) (w j) = true)
    (accepts : ProjectedPins.Shared.check (build (frame edges ds)) (bank edges ds w).flatten = true) :
    ∃ u, original edges u ∧ ∀ i ∉ inner ds, u i = w i := by
  obtain ⟨v,model,pins⟩ := (fits_frame edges ds _).mp accepts
  have adjacent (i : Fin n) (away : i ∉ inner ds) (j : Fin n) (inside : j ∈ inner ds) :
      permits edges ds i (w i) j (v j.val) = true := by
    apply (packet_fits edges ds i (w i) v).mp ?_ j inside
    intro l used
    exact pins l (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨i,(visible_mem ds i).mpr away,rfl⟩,used⟩)
  refine ⟨patch ds w v,fun i j => ?_,fun i away => ite_eq_right away⟩
  by_cases atI : i ∈ inner ds <;> by_cases atJ : j ∈ inner ds
  · simpa only [patch,ite_eq_left atI,ite_eq_left atJ] using (frame_eval edges ds v).mp model i atI j atJ
  · simpa only [patch,ite_eq_left atI,ite_eq_right atJ] using (Bool.and_eq_true_iff.mp (adjacent j atJ i atI)).2
  · simpa only [patch,ite_eq_right atI,ite_eq_left atJ] using (Bool.and_eq_true_iff.mp (adjacent i atI j atJ)).1
  · simpa only [patch,ite_eq_right atI,ite_eq_right atJ] using outside i atI j atJ

private theorem original_witness {n : Nat} {edges : Edges n} {u : Fin n → Choice}
    (model : original edges u) :
    ∃ v : Nat → Bool, (frame edges (menus edges)).eval v = true ∧
      ∀ i, fits v (packet edges (menus edges) i (u i)) := by
  classical
  let ds := menus edges
  have find (i : Fin n) (inside : i ∈ inner ds) :
      ∃ b, choiceAt ds i b = u i :=
    choiceAt_covers inside ((menu_contains edges i _).mpr (model i i))
  let v (k : Nat) : Bool := if size : k < n then
    if inside : (⟨k,size⟩ : Fin n) ∈ inner ds then Classical.choose (find ⟨k,size⟩ inside) else false
    else false
  have reads (i : Fin n) (inside : i ∈ inner ds) : choiceAt ds i (v i.val) = u i := by
    simp only [v,dite_eq_left i.isLt,dite_eq_left inside]
    exact Classical.choose_spec (find i inside)
  refine ⟨v,(frame_eval edges ds v).mpr ?_,fun i => (packet_fits edges ds i (u i) v).mpr ?_⟩
  · intro i hi j hj
    rw [reads i hi,reads j hj]
    exact model i j
  · intro j hj
    unfold permits
    rw [reads j hj,Bool.and_eq_true_iff]
    exact ⟨model i j,model j i⟩

def shadow {n : Nat} (ds : Menus n) (u : Fin n → Choice) (i : Fin n) : Choice :=
  if i ∈ inner ds then (false,false) else u i

def base {n : Nat} (edges : Edges n) : CNF Nat := frame edges (menus edges)

abbrev EdgeMatrix (n : Nat) := Vector (Vector (Vector (Vector Bool 4) 4) n) n

def lookup {n : Nat} (m : EdgeMatrix n) (i j : Fin n) (a b : Choice) : Bool :=
  (((m.get i).get j).get (choiceIndex a)).get (choiceIndex b)

def prepare {n : Nat} (edges : Edges n) : Bool × (Unit → EdgeMatrix n) :=
  let ds := menus edges
  let o := build (frame edges ds)
  (ProjectedPins.Shared.check o [],fun () =>
    let endpoints := Vector.ofFn fun i => decide (i ∈ inner ds)
    let cache := Vector.ofFn fun i => Vector.ofFn fun a : Fin 4 =>
      let x := fromIndex a
      if endpoints.get i then (([] : Clause Nat),x == (false,false)) else
        let ps := packet edges ds i x
        (ps,edges i i x x && ProjectedPins.Shared.check o ps)
    Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn fun a : Fin 4 => Vector.ofFn fun b : Fin 4 =>
      let px := (cache.get i).get a
      let py := (cache.get j).get b
      px.2 && py.2 && ((endpoints.get i || endpoints.get j) ||
        (edges i j (fromIndex a) (fromIndex b) && cross o px.1 py.1)))

def projected {n : Nat} (edges : Edges n) : Edges n := lookup ((prepare edges).2 ())

@[local simp] private theorem get_vector {A : Type} {n : Nat} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val]'(i.isLt) = f i
  rw [Vector.getElem_ofFn]

def validChoice {n : Nat} (edges : Edges n) (i : Fin n) (a : Choice) : Prop :=
  if i ∈ inner (menus edges) then a = (false,false)
  else edges i i a a = true ∧
    ProjectedPins.Shared.check (build (base edges)) (packet edges (menus edges) i a) = true

theorem projected_cell {n : Nat} (edges : Edges n) (i j : Fin n) (a b : Choice) :
    projected edges i j a b = true ↔ validChoice edges i a ∧ validChoice edges j b ∧
      ((i ∈ inner (menus edges) ∨ j ∈ inner (menus edges)) ∨
        (edges i j a b = true ∧ cross (build (base edges)) (packet edges (menus edges) i a)
          (packet edges (menus edges) j b) = true)) := by
  by_cases hi : i ∈ inner (menus edges) <;> by_cases hj : j ∈ inner (menus edges) <;>
    simp [projected,prepare,lookup,validChoice,base,hi,hj,fromIndex_inverse,Bool.and_eq_true,and_assoc]

theorem projected_menu_visible {n : Nat} {edges : Edges n} {i : Fin n}
    (away : i ∉ inner (menus edges)) (a : Choice) :
    a ∈ menu (projected edges) i ↔ a ∈ menu edges i ∧
      ProjectedPins.Shared.check (build (base edges)) (packet edges (menus edges) i a) = true := by
  let o := build (base edges)
  let ps := packet edges (menus edges) i a
  have duplicate : ProjectedPins.Shared.check o (ps ++ ps) = ProjectedPins.Shared.check o ps := by
    apply Bool.eq_iff_iff.mpr
    simp only [ProjectedPins.Shared.check,Bool.and_eq_true,List.all_eq_true,List.mem_append,or_self]
  have relation := projected_cell edges i i a a
  simp only [validChoice,away,or_self,false_or] at relation
  have done : projected edges i i a a = true ↔
      edges i i a a = true ∧ ProjectedPins.Shared.check o ps = true := by
    constructor
    · intro accepted
      exact (relation.mp accepted).1
    · intro ⟨old,localOk⟩
      have twice : ProjectedPins.Shared.check o (ps ++ ps) = true := duplicate.trans localOk
      have together := ((check_components ..).mp twice).2.2
      exact relation.mpr ⟨⟨old,localOk⟩,⟨old,localOk⟩,old,together⟩
  simp only [menu,List.mem_filter,mem_choices,true_and]
  exact done

theorem projected_models {n : Nat} {edges : Edges n} {w : Fin n → Choice}
    (live : (prepare edges).1 = true) :
    original (projected edges) w ↔
      (∀ i ∈ inner (menus edges), w i = (false,false)) ∧
        ∃ u, original edges u ∧ ∀ i ∉ inner (menus edges), u i = w i := by
  let ds := menus edges
  let o := build (base edges)
  have baseLive : ProjectedPins.Shared.check o [] = true := live
  constructor
  · intro model
    have outer (i : Fin n) (hi : i ∉ inner ds) (j : Fin n) (hj : j ∉ inner ds) :
        edges i j (w i) (w j) = true ∧
          ProjectedPins.Shared.check o (packet edges ds i (w i) ++ packet edges ds j (w j)) = true := by
      obtain ⟨left,right,h⟩ := (projected_cell ..).mp (model i j)
      have leftOk : ProjectedPins.Shared.check o (packet edges ds i (w i)) = true := by
        exact (show edges i i (w i) (w i) = true ∧ ProjectedPins.Shared.check o (packet edges ds i (w i)) = true
          from by simpa [validChoice,ds,hi,o] using left).2
      have rightOk : ProjectedPins.Shared.check o (packet edges ds j (w j)) = true := by
        exact (show edges j j (w j) (w j) = true ∧ ProjectedPins.Shared.check o (packet edges ds j (w j)) = true
          from by simpa [validChoice,ds,hj,o] using right).2
      have rest : edges i j (w i) (w j) = true ∧ cross o (packet edges ds i (w i)) (packet edges ds j (w j)) = true :=
        by simpa [ds,hi,hj,o] using h
      exact ⟨rest.1,(check_components ..).mpr ⟨leftOk,rightOk,rest.2⟩⟩
    have all : ProjectedPins.Shared.check o (bank edges ds w).flatten = true := by
      apply (check_packets ..).mpr
      refine ⟨baseLive,?_⟩
      intro p hp q hq
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact (outer i ((visible_mem ..).mp hi) j ((visible_mem ..).mp hj)).2
    refine ⟨fun i hi => ?_,bank_extends (fun i hi j hj => (outer i hi j hj).1) all⟩
    simpa [validChoice,hi] using ((projected_cell ..).mp (model i i)).1
  · rintro ⟨fill,u,model,same⟩
    obtain ⟨v,frameModel,checks⟩ := original_witness model
    have permitsOne (i : Fin n) (away : i ∉ inner ds) :
        fits v (packet edges ds i (w i)) := by
      rw [← same i away]
      exact checks i
    have valid (i : Fin n) : validChoice edges i (w i) := by
      by_cases near : i ∈ inner ds
      · simpa [validChoice,ds,near] using fill i near
      · have original : edges i i (w i) (w i) = true := by
          simpa only [same i near] using model i i
        have yes := (fits_frame edges ds _).mpr ⟨v,frameModel,permitsOne i near⟩
        simpa [validChoice,ds,near,base] using And.intro original yes
    intro i j
    apply (projected_cell ..).mpr
    refine ⟨valid i,valid j,?_⟩
    by_cases hi : i ∈ inner ds
    · exact Or.inl (Or.inl hi)
    · by_cases hj : j ∈ inner ds
      · exact Or.inl (Or.inr hj)
      · have both : fits v (packet edges ds i (w i) ++ packet edges ds j (w j)) := by
          intro l selected
          exact (List.mem_append.mp selected).elim (permitsOne i hi l) (permitsOne j hj l)
        have all := (fits_frame edges ds _).mpr ⟨v,frameModel,both⟩
        exact Or.inr ⟨by simpa only [same i hi,same j hj] using model i j,
          ((check_components ..).mp all).2.2⟩

theorem projected_sat {n : Nat} {edges : Edges n} (live : (prepare edges).1 = true) :
    (∃ w, original (projected edges) w) ↔ ∃ w, original edges w := by
  constructor
  · rintro ⟨w,model⟩
    obtain ⟨_,u,valid,_⟩ := (projected_models live).mp model
    exact ⟨u,valid⟩
  · rintro ⟨u,valid⟩
    refine ⟨shadow (menus edges) u,(projected_models live).mpr ⟨?_,u,valid,?_⟩⟩
    · intro i hi
      simp [shadow,hi]
    · intro i hi
      simp [shadow,hi]

theorem frame_rejects {n : Nat} {edges : Edges n} (off : (prepare edges).1 = false) :
    ¬ ∃ w, original edges w := by
  rintro ⟨w,model⟩
  obtain ⟨v,valid,_⟩ := original_witness model
  have yes : (prepare edges).1 = true := (fits_frame edges (menus edges) []).mpr ⟨v,valid,by simp [fits]⟩
  exact Bool.false_ne_true (off.symm.trans yes)

def solveThin {n : Nat} (edges : Edges n) : Option Bool :=
  let pre := prepare edges
  if pre.1 then
    let matrix := pre.2 ()
    solveRecoded (lookup matrix)
  else some false

theorem solveThin_exact {n : Nat} {edges : Edges n} {b : Bool} (answer : solveThin edges = some b) :
    b = true ↔ ∃ w, original edges w := by
  cases ok : (prepare edges).1 with
  | false =>
      have eq : false = b := by simpa [solveThin,ok] using answer
      exact iff_of_false (eq ▸ Bool.false_ne_true) (frame_rejects ok)
  | true =>
      exact (solveRecoded_exact (show solveRecoded (projected edges) = some b from
        by simpa [solveThin,ok,projected] using answer)).trans (projected_sat ok)

def solveAfterTransport {n : Nat} (edges : Edges n) : Option Bool :=
  let reduced := Transport.quotient edges (Transport.discover edges)
  (solveThin reduced).orElse fun _ =>
    (solveRecoded reduced).orElse fun _ => solveRecoded edges

theorem solveAfterTransport_exact {n : Nat} {edges : Edges n} {b : Bool}
    (answer : solveAfterTransport edges = some b) : b = true ↔ ∃ w, original edges w := by
  let q := Transport.quotient edges (Transport.discover edges)
  cases h : solveThin q with
  | some a =>
      have same : some a = some b := by simpa [solveAfterTransport,q,h] using answer
      exact (solveThin_exact (h.trans same)).trans (Transport.quotient_exact edges)
  | none =>
      cases t : solveRecoded q with
      | none => exact solveRecoded_exact (by simpa [solveAfterTransport,q,h,t] using answer)
      | some a =>
          have same : some a = some b := by simpa [solveAfterTransport,q,h,t] using answer
          exact (solveRecoded_exact (t.trans same)).trans (Transport.quotient_exact edges)

theorem solveAfterTransport_split_exact {n : Nat} {edges : Edges n} {b : Bool}
    (answer : solveAfterTransport edges = some b) : b = true ↔ (splitWithEdges edges).Satisfiable :=
  (solveAfterTransport_exact answer).trans (splitWithEdges_exact edges).symm

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso



import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointSearch

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 20000
set_option maxHeartbeats 9200000

inductive Omit where
  | first | second | third | fourth
deriving DecidableEq

def oppositeAt (i : Omit) (b : Phase) : Phase :=
  match i with
  | .first => (!b.1,!b.2.1,!b.2.2)
  | .second => (!b.1,b.2.1,b.2.2)
  | .third => (b.1,!b.2.1,b.2.2)
  | .fourth => (b.1,b.2.1,!b.2.2)

def omission (a b : Phase) : Omit :=
  if (a.1 ^^ b.1) && !(a.2.1 ^^ b.2.1) && !(a.2.2 ^^ b.2.2) then .second
  else if !(a.1 ^^ b.1) && (a.2.1 ^^ b.2.1) && !(a.2.2 ^^ b.2.2) then .third
  else if !(a.1 ^^ b.1) && !(a.2.1 ^^ b.2.1) && (a.2.2 ^^ b.2.2) then .fourth
  else .first

theorem omission_exact {a b : Phase} (opposite : evenPhase a ≠ evenPhase b) :
    oppositeAt (omission a b) a = b := by
  obtain ⟨i,j,k⟩ := a
  obtain ⟨l,m,n⟩ := b
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;> cases n <;>
    simp_all [evenPhase,omission,oppositeAt]

def denyRow (p : Pins) (i : Omit) (b : Phase) : Row :=
  match i with
  | .first => [(p.2.1,b.1),(p.2.2.1,b.2.1),(p.2.2.2,b.2.2)]
  | .second => [(p.1,false),(p.2.2.1,b.2.1),(p.2.2.2,b.2.2)]
  | .third => [(p.1,false),(p.2.1,b.1),(p.2.2.2,b.2.2)]
  | .fourth => [(p.1,false),(p.2.1,b.1),(p.2.2.1,b.2.1)]

theorem deny_exact (p : Pins) (i : Omit) (b : Phase) (a : Nat → Bool) :
    Mix a (denyRow p i b) ↔ phase p a ≠ b ∧ phase p a ≠ oppositeAt i b := by
  obtain ⟨u,v,w⟩ := b
  cases i <;> cases u <;> cases v <;> cases w <;>
    cases h0 : a p.1 <;> cases h1 : a p.2.1 <;> cases h2 : a p.2.2.1 <;> cases h3 : a p.2.2.2 <;>
    simp [Mix,denyRow,phase,oppositeAt,Literal.eval,Clause.eval_cons,h0,h1,h2,h3]

abbrev Edge := Phase × Phase

def missing (relation : List Phase) : List Phase := phases.filter (fun b => !relation.contains b)

theorem mem_missing {relation : List Phase} {b : Phase} :
    b ∈ missing relation ↔ b ∉ relation := by
  simp [missing,mem_phases]

def evenMissing (relation : List Phase) : List Phase := (missing relation).filter evenPhase
def oddMissing (relation : List Phase) : List Phase := (missing relation).filter (fun b => !evenPhase b)

def stars (relation : List Phase) : Option (List Edge) :=
  match evenMissing relation, oddMissing relation with
  | e :: es, o :: os => some ((e,o) :: (es.map fun a => (a,o)) ++ (os.map fun b => (e,b)))
  | _, _ => none

theorem stars_data {relation : List Phase} {edges : List Edge} (built : stars relation = some edges) :
    ∃ e es o os, evenMissing relation = e :: es ∧ oddMissing relation = o :: os ∧
      edges = (e,o) :: (es.map fun a => (a,o)) ++ (os.map fun b => (e,b)) := by
  cases he : evenMissing relation with
  | nil => simp [stars,he] at built
  | cons e es =>
    cases ho : oddMissing relation with
    | nil => simp [stars,he,ho] at built
    | cons o os =>
      have eq : (e,o) :: (es.map fun a => (a,o)) ++ (os.map fun b => (e,b)) = edges := by
        simpa [stars,he,ho] using built
      exact ⟨e,es,o,os,rfl,rfl,eq.symm⟩

theorem stars_exists {relation : List Phase} (he : evenMissing relation ≠ []) (ho : oddMissing relation ≠ []) :
    ∃ edges, stars relation = some edges := by
  cases ev : evenMissing relation with
  | nil => exact (he ev).elim
  | cons e es =>
    cases od : oddMissing relation with
    | nil => exact (ho od).elim
    | cons o os => exact ⟨(e,o) :: (es.map fun a => (a,o)) ++ (os.map fun b => (e,b)),by simp [stars,ev,od]⟩

theorem stars_endpoints {relation : List Phase} {edges : List Edge} (built : stars relation = some edges)
    {r : Edge} (used : r ∈ edges) : r.1 ∈ evenMissing relation ∧ r.2 ∈ oddMissing relation := by
  obtain ⟨e,es,o,os,he,ho,rfl⟩ := stars_data built
  rw [he,ho]
  rcases List.mem_cons.mp used with rfl | rest
  · simp
  · rcases List.mem_append.mp rest with first | second
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp first
      exact ⟨List.mem_cons_of_mem _ ha,by simp⟩
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp second
      exact ⟨by simp,List.mem_cons_of_mem _ hb⟩

theorem stars_cover {relation : List Phase} {edges : List Edge} (built : stars relation = some edges)
    {b : Phase} (out : b ∉ relation) : ∃ r ∈ edges,b = r.1 ∨ b = r.2 := by
  obtain ⟨e,es,o,os,he,ho,rfl⟩ := stars_data built
  cases h : evenPhase b
  · have hb : b ∈ o :: os := ho ▸ List.mem_filter.mpr ⟨mem_missing.mpr out,by simp [h]⟩
    rcases List.mem_cons.mp hb with rfl | seen
    · exact ⟨(e,b),by simp,.inr rfl⟩
    · exact ⟨(e,b),List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem seen)),.inr rfl⟩
  · have hb : b ∈ e :: es := he ▸ List.mem_filter.mpr ⟨mem_missing.mpr out,h⟩
    rcases List.mem_cons.mp hb with rfl | seen
    · exact ⟨(b,o),by simp,.inl rfl⟩
    · exact ⟨(b,o),List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem seen)),.inl rfl⟩

theorem stars_size {relation : List Phase} {edges : List Edge} (built : stars relation = some edges) :
    edges.length ≤ 7 := by
  obtain ⟨e,es,o,os,he,ho,rfl⟩ := stars_data built
  have split : (evenMissing relation).length + (oddMissing relation).length = (missing relation).length :=
    by simpa [List.countP_eq_length_filter,evenMissing,oddMissing] using (List.length_eq_countP_add_countP (l := missing relation) evenPhase).symm
  have bounded : (missing relation).length ≤ 8 := List.length_filter_le _ _
  rw [he,ho] at split
  simp at split ⊢
  omega

def edgeRow (p : Pins) (r : Edge) : Row := denyRow p (omission r.1 r.2) r.1

def renderEdges (p : Pins) (edges : List Edge) : Formula := edges.map (edgeRow p)

theorem render_edges_exact {relation : List Phase} {edges : List Edge} (built : stars relation = some edges)
    (p : Pins) (a : Nat → Bool) :
    (renderEdges p edges).evalNAE a = true ↔ phase p a ∈ relation := by
  have each {e : Edge} (used : e ∈ edges) :
      Mix a (edgeRow p e) ↔ phase p a ≠ e.1 ∧ phase p a ≠ e.2 := by
    obtain ⟨ev,od⟩ := stars_endpoints built used
    have he : evenPhase e.1 = true := (List.mem_filter.mp ev).2
    have ho : evenPhase e.2 = false := by simpa using (List.mem_filter.mp od).2
    rw [edgeRow,deny_exact,omission_exact (by simp [he,ho])]
  rw [models_iff]
  simp only [renderEdges,List.forall_mem_map]
  constructor
  · intro holds
    by_contra gone
    obtain ⟨e,used,bad⟩ := stars_cover built gone
    obtain ⟨avoidLeft,avoidRight⟩ := (each used).mp (holds e used)
    exact bad.elim avoidLeft avoidRight
  · intro yes e used
    obtain ⟨ev,od⟩ := stars_endpoints built used
    exact (each used).mpr
      ⟨fun eq => (mem_missing.mp ((List.mem_filter.mp ev).1)) (eq ▸ yes),
       fun eq => (mem_missing.mp ((List.mem_filter.mp od).1)) (eq ▸ yes)⟩

theorem render_edges_support {p : Pins} {edges : List Edge} {r : Row} (used : r ∈ renderEdges p edges) :
    r.length = 3 ∧ r.map Prod.fst ⊆ pinNames p := by
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
  cases h : omission e.1 e.2 <;> simp [edgeRow,denyRow,pinNames,h,List.cons_subset]

def encode (p : Pins) (relation : List Phase) : Option Board :=
  match decode relation with
  | some rows => some (render p rows,[])
  | none => (stars relation).map (fun edges => ([],renderEdges p edges))

theorem encode_exact {p : Pins} {relation : List Phase} {s : Board} (found : encode p relation = some s)
    (a : Nat → Bool) : Holds s a ↔ phase p a ∈ relation := by
  cases d : decode relation with
  | none =>
    obtain ⟨edges,built,eq⟩ := Option.map_eq_some_iff.mp (by simpa only [encode,d] using found)
    subst s
    simpa [Holds,AffineSystem.Holds] using render_edges_exact built p a
  | some rows =>
    have same : (render p rows,[]) = s := by simpa only [encode,d,Option.some.injEq] using found
    subst s
    exact (by simp [Holds,CNF.evalNAE] : Holds (render p rows,[]) a ↔ (render p rows).Holds a).trans
      ((render_exact p rows a).trans (decode_exact d _))

theorem encode_size {p : Pins} {relation : List Phase} {s : Board} (found : encode p relation = some s) :
    s.1.length ≤ 16 ∧ s.2.length ≤ 7 ∧
      (∀ e ∈ s.1, e.vars.length ≤ 4 ∧ e.vars ⊆ pinNames p) ∧
      ∀ r ∈ s.2, r.length = 3 ∧ r.map Prod.fst ⊆ pinNames p := by
  cases d : decode relation with
  | none =>
    obtain ⟨edges,built,eq⟩ := Option.map_eq_some_iff.mp (by simpa only [encode,d] using found)
    subst s
    exact ⟨by simp,by simpa [renderEdges] using stars_size built,by simp,fun _ h => render_edges_support h⟩
  | some rows =>
    have same : (render p rows,[]) = s := by simpa only [encode,d,Option.some.injEq] using found
    subst s
    exact ⟨by simpa [render] using decode_rows_le d,by simp,fun _ h => render_local h,by simp⟩

theorem encode_complete_of_two_parities (p : Pins) (relation : List Phase)
    (evenOut : evenMissing relation ≠ []) (oddOut : oddMissing relation ≠ []) : ∃ s, encode p relation = some s := by
  cases h : decode relation with
  | none =>
    obtain ⟨edges,eq⟩ := stars_exists evenOut oddOut
    exact ⟨([],renderEdges p edges),by simp [encode,h,eq]⟩
  | some rows => exact ⟨(render p rows,[]),by simp [encode,h]⟩

#print axioms deny_exact
#print axioms stars_cover
#print axioms stars_size
#print axioms render_edges_exact
#print axioms encode_exact
#print axioms encode_size
#print axioms encode_complete_of_two_parities

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed

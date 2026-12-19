import ResidualPhaseBinaryAffineNative
import ResidualPhaseNarrowAffineFixture

namespace CanonicalResidual.ProjectionWidth.BinaryAffine

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def links (first : Nat) : List Nat → CNF Nat
  | [] => []
  | next :: rest => [(first,false),(next,true)] :: links next rest

def endAt (first : Nat) : List Nat → Nat
  | [] => first
  | next :: rest => endAt next rest

theorem links_width (first : Nat) (hops : List Nat) : ∀ r ∈ links first hops, r.length = 2 := by
  induction hops generalizing first with
  | nil => simp [links]
  | cons next rest ih =>
    intro r live
    rcases List.mem_cons.mp live with rfl | tail
    · rfl
    · exact ih next r tail

theorem links_transmit (first : Nat) (hops : List Nat) (a : Nat → Bool)
    (good : (links first hops).eval a = true) (initial : a first = true) : a (endAt first hops) = true := by
  induction hops generalizing first with
  | nil => exact initial
  | cons next rest ih =>
    rw [links,CNF.eval_cons,Bool.and_eq_true] at good
    apply ih next good.2
    simpa [Clause.eval_cons,Literal.eval,initial] using good.1

def beginRow (first : Nat) : Clause Nat := [(0,true),(first,true)]
def finalRow (first : Nat) (hops : List Nat) : Clause Nat := [(endAt first hops,false),(1,true),(2,true)]

def obscured (first : Nat) (hops : List Nat) : CNF Nat :=
  beginRow first :: finalRow first hops :: (links first hops ++ K33Parity.cnf.filter (· != NarrowAffine.replaced))

theorem obscured_width (first : Nat) (hops : List Nat) : ∀ r ∈ obscured first hops, r.length ≤ 3 := by
  intro r live
  rcases List.mem_cons.mp live with rfl | live
  · change 2 ≤ 3
    decide
  rcases List.mem_cons.mp live with rfl | live
  · change 3 ≤ 3
    decide
  rcases List.mem_append.mp live with fromPath | fromOld
  · rw [links_width first hops _ fromPath]
    decide
  · rw [K33Parity.width_three _ (List.mem_filter.mp fromOld).1]

theorem restores_after_any_length (first : Nat) (hops : List Nat) :
    NarrowAffine.replaced ∈ facts (obscured first hops) := by
  let f := obscured first hops
  let p := finalRow first hops
  have pMem : p ∈ f := by simp [f,p,obscured]
  have firstIn : beginRow first ∈ f := by simp [f,obscured]
  have target : NarrowAffine.replaced ⊆ boundary f := by
    intro l hl
    apply ConsequenceClosure.signedNames_mem.mpr
    apply CNF.mem_distinctVars.mpr
    apply CNF.mem_vars.mpr
    simp only [NarrowAffine.replaced,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨beginRow first,firstIn,true,by simp [beginRow]⟩
    · exact ⟨p,pMem,true,by simp [p,finalRow]⟩
    · exact ⟨p,pMem,true,by simp [p,finalRow]⟩
  apply facts_exact.mpr
  refine ⟨by decide,target,p,pMem,fun a base yes => ?_⟩
  cases x : a 0
  · have headIn : beginRow first ∈ binaryCore f := List.mem_filter.mpr ⟨firstIn,rfl⟩
    have headTrue := (CNF.eval_eq_true_iff ..).mp base _ headIn
    have step : a first = true := by simpa [beginRow,Clause.eval_cons,Literal.eval,x] using headTrue
    have allLinks : (links first hops).eval a = true := (CNF.eval_eq_true_iff ..).mpr (fun r hr => by
      have rowIn : r ∈ f := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr))
      have small := links_width first hops r hr
      exact (CNF.eval_eq_true_iff ..).mp base r (List.mem_filter.mpr ⟨rowIn,by simp [small]⟩))
    have last := links_transmit first hops a allLinks step
    simpa [p,finalRow,NarrowAffine.replaced,Clause.eval_cons,Literal.eval,x,last] using yes
  · simp [NarrowAffine.replaced,Clause.eval_cons,Literal.eval,x]

private theorem old_rows_present (first : Nat) (hops : List Nat) :
    K33Parity.cnf ⊆ strengthen (obscured first hops) := by
  intro r live
  by_cases eq : r = NarrowAffine.replaced
  · subst r
    exact List.mem_append_right _ (restores_after_any_length first hops)
  · have keep : r ∈ K33Parity.cnf.filter (· != NarrowAffine.replaced) :=
      List.mem_filter.mpr ⟨live,by simp [eq]⟩
    exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ keep)))

private theorem vertex_rows (g : K33Parity.Vertex) : AffineCertificate.rows g = K33Parity.rows g := by
  obtain ⟨x,y,z,b⟩ := g
  cases b <;> rfl

theorem rejects_after_any_length (first : Nat) (hops : List Nat) : reject (obscured first hops) = true := by
  apply AffineCertificate.reject_of_rows (gs := K33Parity.vertices)
  · intro g used r live
    rw [vertex_rows] at live
    exact old_rows_present first hops (List.mem_flatMap.mpr ⟨g,used,live⟩)
  · rintro ⟨a,ha⟩
    apply K33Parity.unsatisfiable
    refine ⟨a,(CNF.eval_flatMap_eq_true_iff ..).mpr (fun g live => ?_)⟩
    rw [← vertex_rows g]
    exact (AffineCertificate.rows_equation a g).mpr (ha _ (List.mem_map_of_mem live))

def twoHops : CNF Nat := obscured 9 [10,11]

theorem one_round_misses : NarrowAffine.reject twoHops = false := by decide +kernel

theorem strict_affine_fixture : NarrowAffine.reject twoHops = false ∧ refute twoHops = some true :=
  ⟨one_round_misses,by simp [twoHops,refute,rejects_after_any_length]⟩

end CanonicalResidual.ProjectionWidth.BinaryAffine

#print axioms CanonicalResidual.ProjectionWidth.BinaryAffine.restores_after_any_length
#print axioms CanonicalResidual.ProjectionWidth.BinaryAffine.rejects_after_any_length
#print axioms CanonicalResidual.ProjectionWidth.BinaryAffine.strict_affine_fixture

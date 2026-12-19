import ResidualNAEQuadraticParityCoreTriangleEvent
import ResidualNAEQuadraticCliqueNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.NAE.QuadraticStar (edge spin)
open CliqueBalance (pairs pairs_cons pair_square)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

abbrev Vertex := Literal Nat
abbrev Vertices := List Vertex

def signedPin (l q : Vertex) : Pin := (edge l.1 q.1,l.2==q.2)

def cliquePins (ls : Vertices) : List Pin := (pairs ls).map (fun p=>signedPin p.1 p.2)

def tally (a : Nat→Bool) (ls : Vertices) : Int :=
  2*(ls.countP (Literal.eval a):Int)-(ls.length:Int)

def cliqueFloor (n : Nat) : Nat := (n-1)^2/4

theorem signed_bad (a : Nat→Bool) (l q : Vertex) :
    badPin a (signedPin l q)=(l.eval a==q.eval a) := by
  have eq : edgeBit a (edge l.1 q.1)=edgeBit a (l.1,q.1) := by
    unfold edge
    split <;> simp [edgeBit,Bool.xor_comm]
  change (edgeBit a (edge l.1 q.1) != (l.2==q.2))=_
  rw [eq]
  exact Trace.edge_bad a l q

theorem pins_cons (l : Vertex) (ls : Vertices) :
    cliquePins (l::ls)=(ls.map (signedPin l))++cliquePins ls := by
  simp [cliquePins,pairs_cons,List.map_append,List.map_map,Function.comp_def]

theorem pair_length {α : Type} (ls : List α) :
    2*(pairs ls).length+ls.length=ls.length^2 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [pairs_cons,List.length_append,List.length_map,List.length_cons]
    nlinarith only [ih]

private theorem rational_tally (a : Nat→Bool) (ls : Vertices) :
    (ls.map (fun l=>spin (l.eval a))).sum=(tally a ls:ℚ) := by
  induction ls with
  | nil => norm_num [tally]
  | cons l ls ih =>
    rw [List.map_cons,List.sum_cons,ih]
    cases h : l.eval a <;> simp [tally,h,spin] <;> ring

private theorem pair_cost (a : Nat→Bool) (ps : List (Vertex×Vertex)) :
    (2:ℚ)*(Trace.badCount (badPin a) (ps.map (fun p=>signedPin p.1 p.2)):Nat)=
      ps.length+(ps.map (fun p=>spin (p.1.eval a)*spin (p.2.eval a))).sum := by
  induction ps with
  | nil => norm_num [Trace.badCount]
  | cons p ps ih =>
    have eq := signed_bad a p.1 p.2
    unfold Trace.badCount at ih ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,eq]
    cases left : p.1.eval a <;> cases right : p.2.eval a <;>
      simp [left,right,spin] at * <;> linarith

/-- Every signed complete relation has an exact global spin-square identity. -/
theorem clique_square (a : Nat→Bool) (ls : Vertices) :
    (4:Int)*(Trace.badCount (badPin a) (cliquePins ls):Int)+2*(ls.length:Int)=
      (ls.length:Int)^2+(tally a ls)^2 := by
  let f := fun l : Vertex=>spin (l.eval a)
  have sq := pair_square f ls
  have unit (l : Vertex) : (f l)^2=1 := by unfold f; cases l.eval a <;> norm_num [spin]
  have diag : (ls.map (fun l=>(f l)^2)).sum=(ls.length:ℚ) := by simp [unit]
  rw [diag] at sq
  have tall : (ls.map f).sum=(tally a ls:ℚ) := rational_tally a ls
  rw [tall] at sq
  have costRead := pair_cost a (pairs ls)
  change (2:ℚ)*(Trace.badCount (badPin a) (cliquePins ls):Nat)=
    (pairs ls).length+((pairs ls).map (fun p=>f p.1*f p.2)).sum at costRead
  have count : (2:ℚ)*(pairs ls).length+ls.length=(ls.length:ℚ)^2 := by
    exact_mod_cast pair_length ls
  have eq : (4:ℚ)*(Trace.badCount (badPin a) (cliquePins ls):Nat)+2*(ls.length:ℚ)=
      (ls.length:ℚ)^2+(tally a ls:ℚ)^2 := by
    linarith only [sq,costRead,count]
  exact_mod_cast eq

theorem clique_lower (a : Nat→Bool) (ls : Vertices) (live : 0<ls.length) :
    cliqueFloor ls.length≤Trace.badCount (badPin a) (cliquePins ls) := by
  let n := ls.length
  let k := Trace.badCount (badPin a) (cliquePins ls)
  have sq := clique_square a ls
  have nn := sq_nonneg (tally a ls)
  have lower : n^2≤4*k+2*n := by
    have read : (n:Int)^2≤4*(k:Int)+2*(n:Int) := by
      change (4:Int)*(k:Int)+2*(n:Int)=(n:Int)^2+(tally a ls)^2 at sq
      linarith
    exact_mod_cast read
  have pred : (n-1)^2+2*n=n^2+1 := by
    have grow : n-1+1=n := Nat.sub_add_cancel (by omega)
    nlinarith only [grow]
  change (n-1)^2/4≤k
  omega

#print axioms signed_bad
#print axioms clique_square
#print axioms clique_lower

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique

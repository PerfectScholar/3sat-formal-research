import ResidualGuardedParityDelayedSyndromeImage

/-! Affine images of local signatures and their coordinatewise XOR sums. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic

open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open _root_.CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Quotient (code_length)
open Cslib.Logic.PL

abbrev Cover := List Equations

def Represents (C : Cover) (a : Assignment) : Prop := ∃ F ∈ C, F.Holds a

def mapVars (ρ : Nat → Nat) (F : Equations) : Equations := F.map (fun e => ⟨e.vars.map ρ,e.rhs⟩)

theorem mapVars_exact (ρ : Nat → Nat) (F : Equations) (a : Assignment) :
    (mapVars ρ F).Holds a ↔ F.Holds (a ∘ ρ) := by
  simp only [mapVars,AffineSystem.Holds,List.forall_mem_map,AffineEquation.Holds,List.map_map]

def index (v : Nat) : Nat := (Nat.unpair (v/2)).2

@[simp] theorem index_coordinate (i j : Nat) : index (SignatureImage.coordinate i j) = j := by
  have divided : SignatureImage.coordinate i j / 2 = Nat.pair i j := by unfold SignatureImage.coordinate; omega
  rw [index,divided,Nat.unpair_pair]

def project (G : Equations) (ns : List Nat) (F : Equations) : Equations :=
  mapVars index (SignatureImage.image G 0 (ns,[]) F)

theorem project_exact (G : Equations) (ns : List Nat) (F : Equations) (a : Assignment) :
    (project G ns F).Holds a ↔ ∃ b, F.Holds b ∧ ∀ q ∈ G.zipIdx, a q.2 = value ns q.1 b := by
  rw [project,mapVars_exact,SignatureImage.image_exact]
  simp only [Function.comp_apply,index_coordinate]

theorem project_length (G : Equations) (ns : List Nat) (F : Equations) :
    (project G ns F).length ≤ F.length+G.length := by
  simpa only [project,mapVars,List.length_map] using SignatureImage.image_length G 0 (ns,[]) F

theorem project_scoped (G : Equations) (ns : List Nat) (F : Equations) :
    Affine.scope (List.range G.length) (project G ns F) := by
  intro e he v hv
  obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp he
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  have orig : row ∈ SignatureImage.image G 0 (ns,[F]) F := hrow
  have scope := SignatureImage.factor_scoped G 0 (ns,[F])
    (SignatureImage.image G 0 (ns,[F]) F) (List.mem_map_of_mem List.mem_cons_self) row orig w hw
  obtain ⟨j,small,rfl⟩ := SignatureImage.names_exact.mp scope
  rw [index_coordinate]
  exact List.mem_range.mpr small

def localCover (G : Equations) (f : Factor) : Cover := f.2.map (project G f.1)

private theorem indexed_word (G : Equations) (ns : List Nat) (a b : Assignment) :
    (∀ q ∈ G.zipIdx, a q.2 = value ns q.1 b) ↔ Quotient.code G.length a = signature ns G b := by
  constructor
  · intro pointwise
    apply List.ext_getElem
    · simp [code_length,signature]
    · intro i hi hj
      have idx : i < G.length := by simpa only [code_length] using hi
      have use : (G[i],i) ∈ G.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem idx)
      simpa only [Quotient.code,List.getElem_map,List.getElem_range,signature] using pointwise _ use
  · intro same q hq
    have idx := List.snd_lt_of_mem_zipIdx hq
    have bound : q.2 < G.length := by simpa only [Nat.add_zero] using idx
    have whereRow : G[q.2]? = some q.1 := List.mem_zipIdx_iff_getElem?.mp hq
    have read := congrArg (fun s : Bits => s[q.2]?) same
    have range : q.2 < (List.range G.length).length := by simpa only [List.length_range] using bound
    simpa only [Quotient.code,signature,List.getElem?_map,List.getElem?_eq_getElem range,List.getElem_range,
      whereRow,Option.map_some,Option.some.injEq] using read

theorem localCover_exact (G : Equations) (f : Factor) (a : Assignment) :
    Represents (localCover G f) a ↔ Quotient.code G.length a ∈ localTable G f := by
  rw [localTable_exact]
  constructor
  · rintro ⟨F,hF,model⟩
    obtain ⟨K,hK,rfl⟩ := List.mem_map.mp hF
    obtain ⟨b,ok,coordinates⟩ := (project_exact ..).mp model
    exact ⟨b,⟨K,hK,ok⟩,((indexed_word ..).mp coordinates).symm⟩
  · rintro ⟨b,⟨K,hK,sat⟩,same⟩
    exact ⟨_,List.mem_map_of_mem hK,(project_exact ..).mpr ⟨b,sat,(indexed_word ..).mpr same.symm⟩⟩

def left (j : Nat) : Nat := 2*j

def right (j : Nat) : Nat := 2*j+1

def interface (r : Nat) : Equations := (List.range r).map (fun j => ⟨[left j,right j],false⟩)

def lanes (r : Nat) : List Nat := (List.range r).flatMap (fun j => [left j,right j])

def sum (r : Nat) (F H : Equations) : Equations :=
  project (interface r) (lanes r) (mapVars left F ++ mapVars right H)

theorem interface_length (r : Nat) : (interface r).length = r := by simp [interface]

theorem sum_length (r : Nat) (F H : Equations) : (sum r F H).length ≤ F.length+H.length+r := by
  simpa only [sum,mapVars,List.length_append,List.length_map,interface_length] using
    project_length (interface r) (lanes r) (mapVars left F ++ mapVars right H)

theorem sum_scoped (r : Nat) (F H : Equations) : Affine.scope (List.range r) (sum r F H) := by
  simpa only [sum,interface_length] using project_scoped (interface r) (lanes r) (mapVars left F ++ mapVars right H)

private theorem interface_row (r : Nat) (j : Nat) (hj : j < r) :
    (⟨[left j,right j],false⟩,j) ∈ (interface r).zipIdx := by
  apply List.mk_mem_zipIdx_iff_getElem?.mpr
  have range : j < (List.range r).length := by simpa only [List.length_range] using hj
  simp only [interface,List.getElem?_map,List.getElem?_eq_getElem range,List.getElem_range,Option.map_some]

private theorem interface_bits (r : Nat) (j : Nat) (hj : j < r) (w : Assignment) :
    value (lanes r) ⟨[left j,right j],false⟩ w = w (left j)+w (right j) := by
  have both (v : Nat) (hv : v ∈ [left j,right j]) : v ∈ lanes r :=
    List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,hv⟩
  have kept : ([left j,right j] : List Nat).filter ((lanes r).contains ·) = [left j,right j] :=
    List.filter_eq_self.mpr (fun v hv => List.contains_iff_mem.mpr (both v hv))
  simp only [value,restrict,kept,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

theorem sum_exact (r : Nat) (F H : Equations) (a : Assignment) :
    (sum r F H).Holds a ↔ ∃ u v, F.Holds u ∧ H.Holds v ∧ ∀ j < r, a j = u j+v j := by
  rw [sum,project_exact]
  constructor
  · rintro ⟨b,ok,links⟩
    have both : (mapVars left F).Holds b ∧ (mapVars right H).Holds b := by
      simpa only [AffineSystem.Holds,List.forall_mem_append] using ok
    refine ⟨b ∘ left,b ∘ right,(mapVars_exact ..).mp both.1,(mapVars_exact ..).mp both.2,fun j hj => ?_⟩
    exact (links _ (interface_row r j hj)).trans (interface_bits r j hj b)
  · rintro ⟨u,v,hF,hH,links⟩
    let b : Assignment := fun k => if k%2=0 then u (k/2) else v (k/2)
    have first : b ∘ left = u := by
      funext j
      simp only [Function.comp_apply,b,left,show (2*j)%2=0 by omega,ite_true,show 2*j/2=j by omega]
    have second : b ∘ right = v := by
      funext j
      simp only [Function.comp_apply,b,right,ite_eq_right (show ¬ (2*j+1)%2=0 by omega),show (2*j+1)/2=j by omega]
    have ok : (mapVars left F).Holds b ∧ (mapVars right H).Holds b := by
      rw [mapVars_exact,mapVars_exact,first,second]
      exact ⟨hF,hH⟩
    refine ⟨b,by simpa only [AffineSystem.Holds,List.forall_mem_append] using ok,fun q hq => ?_⟩
    have small : q.2 < r := by simpa only [interface_length,Nat.add_zero] using List.snd_lt_of_mem_zipIdx hq
    have whereRow := List.mem_zipIdx_iff_getElem?.mp hq
    have same := List.mem_zipIdx_iff_getElem?.mp (interface_row r q.2 small)
    have row : q.1 = ⟨[left q.2,right q.2],false⟩ := Option.some.inj (whereRow.symm.trans same)
    rw [row,interface_bits r q.2 small b]
    have eqL := congrFun first q.2
    have eqR := congrFun second q.2
    change b (left q.2) = u q.2 at eqL
    change b (right q.2) = v q.2 at eqR
    rw [eqL,eqR]
    exact links _ small

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic.localCover_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic.sum_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic.sum_scoped

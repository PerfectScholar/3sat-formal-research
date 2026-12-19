import ResidualGuardedParityDelayedSyndromeQuotientCover

/-! Project each affine option onto the shared signature, retaining exact existential witnesses. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage

open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open Periods (linear)
open Cslib.Logic.PL Cslib.Complexity

def original (v : Nat) : Nat := 2*v

def coordinate (i j : Nat) : Nat := 2*Nat.pair i j+1

theorem coordinate_inj {i j k l : Nat} (eq : coordinate i j = coordinate k l) : i = k ∧ j = l := by
  have paired : Nat.pair i j = Nat.pair k l := by unfold coordinate at eq; omega
  have same := congrArg Nat.unpair paired
  rw [Nat.unpair_pair,Nat.unpair_pair] at same
  exact Prod.mk.inj same

def names (G : Equations) (i : Nat) : List Nat := (List.range G.length).map (coordinate i)

theorem names_exact {G : Equations} {i k : Nat} : k ∈ names G i ↔ ∃ j < G.length, coordinate i j=k := by
  simp only [names,List.mem_map,List.mem_range]

private theorem names_odd {G : Equations} {i k : Nat} (h : k ∈ names G i) : k % 2 = 1 := by
  obtain ⟨j,_,rfl⟩ := names_exact.mp h
  unfold coordinate
  omega

def rename (e : Eqn) : Eqn := ⟨e.vars.map original,e.rhs⟩

def link (f : Factor) (i : Nat) (q : Eqn × Nat) : Eqn := ⟨coordinate i q.2::(restrict f.1 q.1).map original,false⟩

def graph (G : Equations) (i : Nat) (f : Factor) (F : Equations) : Equations :=
  F.map rename ++ G.zipIdx.map (link f i)

def hidden (G : Equations) (i : Nat) (H : Equations) : List Nat :=
  (XORSAT.labels H).filter (fun v => !(names G i).contains v)

def image (G : Equations) (i : Nat) (f : Factor) (F : Equations) : Equations :=
  let H := graph G i f F
  AffineRows.project H (hidden G i H)

def factor (G : Equations) (i : Nat) (f : Factor) : Factor := (names G i,f.2.map (image G i f))

theorem image_length (G : Equations) (i : Nat) (f : Factor) (F : Equations) :
    (image G i f F).length ≤ F.length+G.length := by
  simpa only [image,graph,List.length_append,List.length_map,List.length_zipIdx] using
    AffineRows.project_length (graph G i f F) (hidden G i (graph G i f F))

private theorem graph_exact (G : Equations) (i : Nat) (f : Factor) (F : Equations) (b : Assignment) :
    (graph G i f F).Holds b ↔ F.Holds (b ∘ original) ∧
      ∀ q ∈ G.zipIdx, b (coordinate i q.2) = value f.1 q.1 (b ∘ original) := by
  simp only [graph,AffineSystem.Holds,List.forall_mem_append,List.forall_mem_map]
  refine and_congr (forall_congr' fun e => forall_congr' fun _ => ?_) (forall_congr' fun q => forall_congr' fun _ => ?_)
  · simp only [rename,AffineEquation.Holds,List.map_map]
  · change b (coordinate i q.2) + ((restrict f.1 q.1).map original |>.map b).sum = false ↔ _
    simp only [List.map_map,value]
    exact (show ∀ x y : Bool, x+y=false ↔ x=y from fun x y => by cases x <;> cases y <;> decide) _ _

theorem image_exact (G : Equations) (i : Nat) (f : Factor) (F : Equations) (w : Assignment) :
    (image G i f F).Holds w ↔ ∃ a, F.Holds a ∧
      ∀ q ∈ G.zipIdx, w (coordinate i q.2) = value f.1 q.1 a := by
  let H := graph G i f F
  let hs := hidden G i H
  change (AffineRows.project H hs).Holds w ↔ _
  rw [AffineRows.project_exact]
  constructor
  · rintro ⟨b,agree,sat⟩
    obtain ⟨ok,links⟩ := (graph_exact G i f F b).mp sat
    refine ⟨b ∘ original,ok,fun q hq => ?_⟩
    have fits : coordinate i q.2 ∈ names G i := names_exact.mpr ⟨_,List.snd_lt_of_mem_zipIdx hq,rfl⟩
    have visible : coordinate i q.2 ∉ hs := by
      intro excluded
      have h := (List.mem_filter.mp excluded).2
      simp only [List.contains_iff_mem.mpr fits,Bool.not_true,Bool.false_eq_true] at h
    rw [← agree _ visible]
    exact links q hq
  · rintro ⟨a,ok,links⟩
    let lifted : Assignment := fun v => if v % 2 = 0 then a (v/2) else w v
    have old : lifted ∘ original = a := by
      funext v
      change (if (2*v)%2=0 then a (2*v/2) else w (2*v)) = a v
      rw [show (2*v)%2=0 by omega,ite_eq_left rfl,show 2*v/2=v by omega]
    have sig (j : Nat) : lifted (coordinate i j) = w (coordinate i j) := by
      unfold lifted coordinate
      rw [ite_eq_right (by omega)]
    have live : H.Holds lifted := by
      apply (graph_exact G i f F lifted).mpr
      rw [old]
      exact ⟨ok,fun q hq => (sig q.2).trans (links q hq)⟩
    let b : Assignment := fun v => if v ∈ hs then lifted v else w v
    refine ⟨b,fun v stayed => ite_eq_right stayed,?_⟩
    intro e he
    have equal : ∀ v ∈ e.vars, b v = lifted v := by
      intro v hv
      by_cases thrown : v ∈ hs
      · exact ite_eq_left thrown
      · have n : v ∈ names G i := by
          by_contra absent
          apply thrown
          exact List.mem_filter.mpr ⟨XORSAT.mem_labels.mpr ⟨e,he,hv⟩,by simp [absent]⟩
        have odd := names_odd n
        simp [b,lifted,thrown,odd]
    unfold AffineEquation.Holds
    rw [List.map_congr_left equal]
    exact live e he

theorem factor_exact (G : Equations) (i : Nat) (f : Factor) (w : Assignment) :
    Local (factor G i f) w ↔ ∃ a, Local f a ∧
      ∀ q ∈ G.zipIdx, w (coordinate i q.2) = value f.1 q.1 a := by
  constructor
  · rintro ⟨H,seen,sat⟩
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp seen
    obtain ⟨a,ok,links⟩ := (image_exact G i f F w).mp sat
    exact ⟨a,⟨F,hF,ok⟩,links⟩
  · rintro ⟨a,⟨F,hF,ok⟩,links⟩
    exact ⟨_,List.mem_map_of_mem hF,(image_exact G i f F w).mpr ⟨a,ok,links⟩⟩

theorem factor_scoped (G : Equations) (i : Nat) (f : Factor) : Scoped (factor G i f) := by
  intro K hk e he v hv
  obtain ⟨F,_,rfl⟩ := List.mem_map.mp hk
  have label : v ∈ XORSAT.labels (graph G i f F) := (AffineRows.project_board _ _ e he).subset hv
  by_contra no
  have thrown : v ∈ hidden G i (graph G i f F) := List.mem_filter.mpr ⟨label,by simp [factor] at no; simp [no]⟩
  exact (AffineRows.project_omits _ _ thrown e he) hv

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage.image_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage.factor_exact

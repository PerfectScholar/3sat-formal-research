import ResidualPhaseRelativeBorderPortChainWireQuotientImage

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.WireContraction

open Cslib.Logic.PL Cslib.Logic.PL.CSP

private def first : Constraint Table Nat := LocalWires.orTable 20 10 11

private def second : Constraint Table Nat := LocalWires.orTable 21 10 11

private def outputFalse : Constraint Table Nat := ⟨⟨1,[[false]]⟩,[20]⟩

private def inputTrue : Constraint Table Nat := ⟨⟨1,[[true]]⟩,[10]⟩

private def safeExample : Tables := [first,second,outputFalse]

private def usedExample : Tables := [first,second,outputFalse,inputTrue]

theorem external_use_blocks_removal :
    privatePair safeExample (10,11)=true ∧ privatePair usedExample (10,11)=false ∧
    residue safeExample=[outputFalse] ∧ residue usedExample=usedExample := by decide

theorem external_use_changes_answer :
    (compact safeExample).Satisfiable Table.sem ∧ ¬(compact usedExample).Satisfiable Table.sem := by
  refine ⟨(compact_exact _).mpr ⟨fun _ => false,by decide⟩,?_⟩
  intro model
  obtain ⟨a,ok⟩ := (compact_exact _).mp model
  have gate : a 20=(a 10 || a 11) :=
    (LocalWires.or_eval ..).mp (List.all_eq_true.mp ok first (by decide))
  have output := (Table.sem_eq_true.mp (List.all_eq_true.mp ok outputFalse (by decide))).2
  have input := (Table.sem_eq_true.mp (List.all_eq_true.mp ok inputTrue (by decide))).2
  have no : a 20=false := by simpa [outputFalse] using output
  have yes : a 10=true := by simpa [inputTrue] using input
  simp [no,yes] at gate

private theorem triple {A : Type} {xs : List A} (len : xs.length=3) : ∃ x y z, xs=[x,y,z] := by
  rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩ <;> simp only [List.length_nil,List.length_cons] at len
  · omega
  · omega
  · omega
  have nil : tail=[] := List.length_eq_zero_iff.mp (by omega)
  exact ⟨x,y,z,congrArg (fun t => x::y::z::t) nil⟩

private theorem omission_view_none {c : Constraint Table Nat} (shape : BlindTriples.IsOmission c) :
    view c=none := by
  obtain ⟨ns,w,scope,_,arity,rfl⟩ := shape
  obtain ⟨x,y,z,rfl⟩ := triple scope
  obtain ⟨a,b,d,rfl⟩ := triple arity
  cases a <;> cases b <;> cases d <;> rfl

theorem omission_fixed {g : Tables} (shapes : ∀ c∈g, BlindTriples.IsOmission c) : compact g=g := by
  have gone (c : Constraint Table Nat) (hc : c∈g) : peel g c=none := by simp [peel,omission_view_none (shapes c hc)]
  have empty : peeled g=[] := List.filterMap_eq_nil_iff.mpr gone
  have noLinks : edges g=[] := by simp [edges,empty]
  have same : residue g=g := List.filter_eq_self.mpr (fun c hc => by simp [gone c hc])
  have names (v : Nat) : representative g v=v := by
    by_contra h
    let a := fun x : Nat => x==v
    have valued := rep_preserves (a := a) (f := g) (by simp [noLinks]) v
    simp [a,h] at valued
  rw [compact,same,show representative g=id by exact funext names]
  unfold CSP.relabel
  refine (List.map_congr_left (g := id) (fun c _ => ?_)).trans (List.map_id _)
  obtain ⟨_,_⟩ := c
  simp [Constraint.relabel]

theorem compact_image_omission {f : CNF Nat} (valid : f.IsExactThreeDistinct) (k : Nat) :
    ∀ c∈compact (LocalWires.encode k f), BlindTriples.IsOmission c := by
  intro c hc
  rw [compact_image valid k] at hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
  obtain ⟨ns,w,len,distinct,arity,form⟩ := BlindTriples.table_shape (valid r hr)
  let ρ := fun v => representative (LocalWires.encode k f) (LocalWires.hub v)
  refine ⟨ns.map ρ,w,by simpa only [List.length_map] using len,
    distinct.map (hub_representatives_injective k f),arity,?_⟩
  have := congrArg (Constraint.relabel ρ) form
  exact this

theorem compact_image_second_pass {f : CNF Nat} (valid : f.IsExactThreeDistinct) (k : Nat) :
    compact (compact (LocalWires.encode k f))=compact (LocalWires.encode k f) :=
  omission_fixed (compact_image_omission valid k)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.WireContraction

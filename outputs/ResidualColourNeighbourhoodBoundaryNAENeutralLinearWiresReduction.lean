import ResidualColourNeighbourhoodBoundaryNAENeutralLinearWiresSite
import ResidualColourNeighbourhoodBoundaryNAEJointFixed

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

def atCell (v k : Nat) : Nat := 16*v+16+k
def primary (v : Nat) : Nat := atCell v 0
def duplicate (v : Nat) : Nat := atCell v 1

theorem atCell_add (v k j : Nat) : atCell v k + j = atCell v (k+j) := by
  unfold atCell
  omega

def header : Site := ⟨0,1,2,3⟩
def forward (v : Nat) : Site := ⟨0,1,primary v,atCell v 2⟩
def backward (v : Nat) : Site := ⟨primary v,duplicate v,1,atCell v 7⟩
def fan (v : Nat) : List Site := [forward v,backward v]
def sites (f : Formula) : List Site := header :: f.distinctVars.flatMap fan
def wired (f : Formula) : Formula := f.relabel primary ++ (sites f).flatMap block

def Placed (s : Site) : Prop := s = header ∨ (∃ v, s = forward v) ∨ ∃ v, s = backward v

theorem primary_injective : Function.Injective primary := by
  intro x y eq
  unfold primary atCell at eq
  omega

theorem sites_cases {f : Formula} {s : Site} (used : s ∈ sites f) :
    s = header ∨ ∃ v ∈ f.distinctVars, s = forward v ∨ s = backward v := by
  rcases List.mem_cons.mp used with eq | tail
  · exact .inl eq
  · obtain ⟨v,live,here⟩ := List.mem_flatMap.mp tail
    exact .inr ⟨v,live,by simpa [fan] using here⟩

theorem sites_placed {f : Formula} {s : Site} (used : s ∈ sites f) : Placed s := by
  rcases sites_cases used with head | ⟨v,_,forwards | backwards⟩
  · exact .inl head
  · exact .inr (.inl ⟨v,forwards⟩)
  · exact .inr (.inr ⟨v,backwards⟩)

theorem block_into {f : Formula} {s : Site} (used : s ∈ sites f) : block s ⊆ wired f :=
  fun _ hit => List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,used,hit⟩)

theorem header_into (f : Formula) : block header ⊆ wired f := block_into List.mem_cons_self

theorem forward_into {f : Formula} {v : Nat} (live : v ∈ f.distinctVars) : block (forward v) ⊆ wired f :=
  block_into (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v,live,by simp [fan]⟩))

theorem backward_into {f : Formula} {v : Nat} (live : v ∈ f.distinctVars) : block (backward v) ⊆ wired f :=
  block_into (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v,live,by simp [fan]⟩))

theorem block_occurrence {s : Site} {r : Row} (used : r ∈ block s) {l : Lit} (hit : l ∈ r) :
    l.1 = s.trigger ∨ ∃ k : Fin 7, l.1 = address s k.val := by
  rcases List.mem_cons.mp used with rfl | bodyRow
  · simp only [gate,List.mem_cons,List.mem_nil_iff,or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact .inr ⟨0,rfl⟩
    · exact .inr ⟨2,by simp [address]⟩
    · exact .inl rfl
  · obtain ⟨q,src,rfl⟩ := List.mem_map.mp bodyRow
    obtain ⟨p,chosen,rfl⟩ := List.mem_map.mp hit
    exact .inr ⟨⟨p.1,template_bounds src chosen⟩,rfl⟩

theorem wired_anchor_active {f : Formula} {h : List Nat} {a : Nat → Bool} (cert : Supported (wired f) h a)
    {v : Nat} (live : v ∈ (wired f).vars) (inside : v ∈ h) : 1 ∈ h := by
  have activate (s : Site) (placed : s ∈ sites f)
      (hit : s.trigger ∈ h ∨ ∃ k : Fin 7, address s k.val ∈ h) : 1 ∈ h := by
    have derives := block_forces (block_into placed) cert hit
    rcases sites_cases placed with rfl | ⟨x,old,rfl | rfl⟩
    · exact derives.2.1
    · exact derives.2.1
    · exact (block_forces (forward_into old) cert (.inl derives.1)).2.1
  rw [wired,vars_append] at live
  rcases List.mem_append.mp live with core | shell
  · rw [JointFixed.variable_relabel] at core
    obtain ⟨x,used,rfl⟩ := List.mem_map.mp core
    exact (block_forces (forward_into (CNF.mem_distinctVars.mpr used)) cert (.inl inside)).2.1
  · obtain ⟨r,listed,b,literal⟩ := CNF.mem_vars.mp shell
    obtain ⟨s,placed,inBlock⟩ := List.mem_flatMap.mp listed
    rcases block_occurrence inBlock literal with hit | ⟨k,hit⟩
    · exact activate s placed (.inl (hit ▸ inside))
    · exact activate s placed (.inr ⟨k,hit ▸ inside⟩)

theorem wired_forces_primary {f : Formula} {h : List Nat} {a : Nat → Bool} (cert : Supported (wired f) h a)
    (anchor : 1 ∈ h) {v : Nat} (live : v ∈ f.vars) : primary v ∈ h ∧ duplicate v ∈ h := by
  have picked := block_forces (backward_into (CNF.mem_distinctVars.mpr live)) cert (.inl anchor)
  exact ⟨picked.1,picked.2.1⟩

def lift (a : Nat → Bool) (n : Nat) : Bool :=
  if n < 16 then decide (3 ≤ n) else
    if n % 16 < 2 then a (n / 16 - 1) else if n % 16 < 7 then true else !(a (n / 16 - 1))

theorem lift_cell (a : Nat → Bool) (v k : Nat) (small : k < 16) :
    lift a (atCell v k) = (if k < 2 then a v else if k < 7 then true else !(a v)) := by
  have large : ¬ atCell v k < 16 := by unfold atCell; omega
  have rem : atCell v k % 16 = k := by unfold atCell; omega
  have div : atCell v k / 16 - 1 = v := by unfold atCell; omega
  simp [lift,large,rem,div]

theorem lift_primary (a : Nat → Bool) (v : Nat) : lift a (primary v) = a v := by
  rw [primary,lift_cell a v 0 (by decide)]
  rfl

private theorem agrees_cell (a : Nat → Bool) (s : Site) (placed : Placed s) :
    ∃ v : Bool, ∀ k < 7, read s (lift a) k = extend v k := by
  rcases placed with rfl | ⟨x,rfl⟩ | ⟨x,rfl⟩
  · refine ⟨false,?_⟩
    intro k small
    interval_cases k <;> rfl
  · refine ⟨false,?_⟩
    intro k small
    interval_cases k <;>
      simp [read,labeling,address,forward,extend,SignedPropagationSubstitution.restore,
        SignedPropagationSubstitution.signedValue,atCell_add,lift_cell] <;> rfl
  · refine ⟨a x,?_⟩
    intro k small
    interval_cases k <;>
      simp [read,labeling,address,backward,primary,duplicate,extend,SignedPropagationSubstitution.restore,
        SignedPropagationSubstitution.signedValue,atCell_add,lift_cell]

theorem lifted_block (a : Nat → Bool) {s : Site} (placed : Placed s) : (block s).evalNAE (lift a) = true := by
  obtain ⟨bit,agrees⟩ := agrees_cell a s placed
  apply block_from_body
  rw [body_eval]
  have exactEval : template.evalNAE (read s (lift a)) = template.evalNAE (extend bit) := by
    apply CNF.evalNAE_congr
    intro k live
    obtain ⟨r,listed,b,inside⟩ := CNF.mem_vars.mp live
    exact agrees k (template_bounds listed inside)
  exact exactEval.trans (extend_exact bit)

theorem lift_models {f : Formula} {a : Nat → Bool} (model : f.evalNAE a = true) : (wired f).evalNAE (lift a) = true := by
  have eq : lift a ∘ primary = a := funext (lift_primary a)
  have main : (f.relabel primary).evalNAE (lift a) = true := by rwa [CNF.evalNAE_relabel,eq]
  apply (models_iff ..).mpr
  intro r used
  rcases List.mem_append.mp used with core | shell
  · exact (models_iff ..).mp main r core
  · obtain ⟨s,placed,inBlock⟩ := List.mem_flatMap.mp shell
    exact (models_iff ..).mp (lifted_block a (sites_placed placed)) r inBlock

theorem wired_pointwise (f : Formula) (a : Nat → Bool) :
    (∃ b : Nat → Bool, b ∘ primary = a ∧ (wired f).evalNAE b = true) ↔ f.evalNAE a = true := by
  constructor
  · rintro ⟨b,eq,model⟩
    have core : (f.relabel primary).evalNAE b = true := (models_iff ..).mpr
      (fun r used => (models_iff ..).mp model r (List.mem_append_left _ used))
    rwa [CNF.evalNAE_relabel,eq] at core
  · intro model
    exact ⟨lift a,funext (lift_primary a),lift_models model⟩

theorem model_support {f : Formula} {a : Nat → Bool} (model : f.evalNAE a = true) : Supported f f.distinctVars a := by
  intro r found
  have listed := (TwoTerminal.mem_local.mp found).1
  have all : RetainedBoundary.interior f.distinctVars r = r := by
    apply List.filter_eq_self.mpr
    intro l used
    exact List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,listed,l.2,used⟩))
  rw [all]
  exact (models_iff ..).mp model r listed

theorem wired_autarky_iff {f : Formula} (shape : f.IsExactThreeDistinct) : HasAutarky (wired f) ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨h,b,⟨x,live,inside⟩,cert⟩
    have anchor := wired_anchor_active cert live inside
    have withPorts {r : Row} (listed : r ∈ f) {l : Lit} (used : l ∈ r) : primary l.1 ∈ h :=
      (wired_forces_primary cert anchor (CNF.mem_vars.mpr ⟨r,listed,l.2,used⟩)).1
    have core : (f.relabel primary).evalNAE b = true := by
      apply (models_iff ..).mpr
      intro r raw
      obtain ⟨src,listed,rfl⟩ := List.mem_map.mp raw
      have nonempty : src ≠ [] := by
        intro zero
        have len := (shape src listed).1
        simp [zero] at len
      obtain ⟨l,used⟩ := List.exists_mem_of_ne_nil _ nonempty
      have inFull : src.relabel primary ∈ wired f := List.mem_append_left _ raw
      have inPart := TwoTerminal.mem_local.mpr ⟨inFull,Prod.map primary id l,List.mem_map_of_mem used,withPorts listed used⟩
      have all : RetainedBoundary.interior h (src.relabel primary) = src.relabel primary := by
        apply List.filter_eq_self.mpr
        intro literal found
        obtain ⟨orig,inSrc,rfl⟩ := List.mem_map.mp found
        exact List.contains_iff_mem.mpr (withPorts listed inSrc)
      simpa only [all] using cert _ inPart
    exact ⟨b ∘ primary,by simpa only [CNF.evalNAE_relabel] using core⟩
  · rintro ⟨a,model⟩
    have live : 0 ∈ (wired f).vars := CNF.mem_vars.mpr
      ⟨gate header,header_into f List.mem_cons_self,true,by simp [gate,header]⟩
    exact ⟨(wired f).distinctVars,lift a,⟨0,live,CNF.mem_distinctVars.mpr live⟩,model_support (lift_models model)⟩

#print axioms wired_anchor_active
#print axioms lifted_block
#print axioms wired_pointwise
#print axioms wired_autarky_iff

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires

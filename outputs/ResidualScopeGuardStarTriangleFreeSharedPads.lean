import ResidualScopeGuardStarTriangleFreeExact

/-! A group of links can share one forced-false port. This file checks the
projection directly against the original occurrence-by-occurrence encoding. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads

open Cslib.Logic.PL
open Padding (Gadget freshName pad)
open LinearEncoding (original)

def baseLink (s : Site) : Clause Nat := [(copy s,false),(original (reads s).1,(reads s).2)]

def sharedPort (g : Gadget) (c : Nat) : Literal Nat := (freshName g c g.port.1,g.port.2)

def sharedLink (g : Gadget) (paint : Site → Nat) (s : Site) : Clause Nat :=
  baseLink s ++ [sharedPort g (paint s)]

def bare (f : CNF Nat) : CNF Nat := f.zipIdx.map core ++ (sites f).map baseLink

def assemble (g : Gadget) (paint : Site → Nat) (f : CNF Nat) (cs : List Nat) : CNF Nat :=
  (f.zipIdx.map core ++ (sites f).map (sharedLink g paint)) ++ cs.flatMap (pad g)

def palette (paint : Site → Nat) (f : CNF Nat) : List Nat := ((sites f).map paint).dedup

def encode (g : Gadget) (paint : Site → Nat) (f : CNF Nat) : CNF Nat :=
  assemble g paint f (palette paint f)

private theorem held_parts (g : Gadget) (paint : Site → Nat) (f : CNF Nat) (cs : List Nat)
    (b : Nat → Bool) :
    (assemble g paint f cs).eval b = true ↔
      (∀ p ∈ f.zipIdx, (core p).eval b = true) ∧
      (∀ s ∈ sites f, (sharedLink g paint s).eval b = true) ∧
      (∀ c ∈ cs,(pad g c).eval b = true) := by
  simp only [assemble,CNF.eval_append,Bool.and_eq_true,CNF.eval_eq_true_iff,
    List.forall_mem_map,List.forall_mem_flatMap,and_assoc]

private theorem bare_parts (f : CNF Nat) (b : Nat → Bool) :
    (bare f).eval b = true ↔
      (∀ p ∈ f.zipIdx,(core p).eval b = true) ∧
      (∀ s ∈ sites f,(baseLink s).eval b = true) := by
  simp only [bare,CNF.eval_append,Bool.and_eq_true,CNF.eval_eq_true_iff,List.forall_mem_map]

private theorem link_eval (g : Gadget) (paint : Site → Nat) (s : Site) (a : Nat → Bool) :
    (sharedLink g paint s).eval a = ((baseLink s).eval a || (sharedPort g (paint s)).eval a) := by
  simp [sharedLink,baseLink,Clause.eval_cons,Bool.or_assoc]

private theorem model_bare {g : Gadget} {paint : Site → Nat} {f : CNF Nat} {cs : List Nat}
    (cover : ∀ s ∈ sites f,paint s ∈ cs) {a : Nat → Bool}
    (model : (assemble g paint f cs).eval a = true) : (bare f).eval a = true := by
  obtain ⟨cores,links,pads⟩ := (held_parts g paint f cs a).mp model
  apply (bare_parts f a).mpr ⟨cores,?_⟩
  intro s hs
  have padModel := pads (paint s) (cover s hs)
  rw [pad,CNF.eval_relabel] at padModel
  have portOff : (sharedPort g (paint s)).eval a = false := g.forced _ padModel
  simpa only [link_eval,portOff,Bool.or_false] using links s hs

private def normalize (g : Gadget) (fill a : Nat → Bool) (n : Nat) : Bool :=
  if n % 4 = 3 then fill ((n/4)%g.bound) else a n

private theorem original_kept (g : Gadget) (fill a : Nat → Bool) :
    normalize g fill a ∘ original = a ∘ original := by
  funext n
  have h : original n % 4 ≠ 3 := by unfold original; omega
  simp [normalize,h]

private theorem copy_kept (g : Gadget) (fill a : Nat → Bool) (s : Site) :
    normalize g fill a (copy s) = a (copy s) := by
  have h : copy s % 4 ≠ 3 := by unfold copy; omega
  simp [normalize,h]

private theorem fresh_fill (g : Gadget) (fill a : Nat → Bool) (c : Nat)
    {v : Nat} (bounded : v < g.bound) :
    normalize g fill a (freshName g c v) = fill v := by
  simp [normalize,Padding.newName_tag,(Padding.freshName_decode g c bounded).2]

private theorem fill_pads (g : Gadget) (paint : Site → Nat) (f : CNF Nat) (cs : List Nat)
    {a : Nat → Bool} (model : (bare f).eval a = true) :
    ∃ b : Nat → Bool,(assemble g paint f cs).eval b = true ∧ b ∘ original = a ∘ original := by
  obtain ⟨fill,fillModel⟩ := g.live
  let b := normalize g fill a
  have same := original_kept g fill a
  refine ⟨b,(held_parts _ _ _ _ _).mpr ⟨?_,?_,?_⟩,?_⟩
  · obtain ⟨cores,_⟩ := (bare_parts f a).mp model
    intro p used
    simpa only [b,core,Clause.eval_cons,Clause.eval_nil,Literal.eval,copy_kept] using cores p used
  · obtain ⟨_,links⟩ := (bare_parts f a).mp model
    intro s used
    have kept := congrFun same (reads s).1
    rw [link_eval]
    have one := links s used
    change b (original (reads s).1) = a (original (reads s).1) at kept
    have both : (baseLink s).eval b = (baseLink s).eval a := by
      simp [baseLink,Clause.eval_cons,Literal.eval,b,copy_kept,show
        normalize g fill a (original (reads s).1) = a (original (reads s).1) from kept]
    simp [both,one]
  · intro c used
    rw [pad,CNF.eval_relabel]
    exact (CNF.eval_congr (fun v hv => fresh_fill g fill a c (g.range v hv))).trans fillModel
  · funext v
    exact congrFun same v

private theorem old_assemble (g : Gadget) (f : CNF Nat) :
    Encoding.encode g f = assemble g key f ((sites f).map key) := by
  simp [Encoding.encode,Encoding.skeleton,Encoding.link,Encoding.guard,assemble,
    sharedLink,baseLink,sharedPort,List.flatMap_map]

theorem projects {f : CNF Nat} (g : Gadget) (paint : Site → Nat)
    (width : ∀ r ∈ f,r.length = 3) (a : Nat → Bool) :
    (∃ b : Nat → Bool,(encode g paint f).eval b = true ∧ b ∘ original = a) ↔ f.eval a = true := by
  constructor
  · rintro ⟨b,model,rfl⟩
    have core := model_bare (paint := paint) (cs := palette paint f)
      (fun s hs => List.mem_dedup.mpr (List.mem_map_of_mem hs)) model
    obtain ⟨c,known,agree⟩ := fill_pads g key f ((sites f).map key) core
    rw [← old_assemble] at known
    rw [← agree]
    exact project_model width known
  · intro model
    obtain ⟨b,known,agree⟩ := (encode_projects g width a).mpr model
    rw [old_assemble] at known
    have core := model_bare (fun _ hs => List.mem_map_of_mem hs) known
    obtain ⟨c,yes,back⟩ := fill_pads g paint f (palette paint f) core
    exact ⟨c,yes,back.trans agree⟩

theorem sat_iff {f : CNF Nat} (g : Gadget) (paint : Site → Nat)
    (width : ∀ r ∈ f,r.length = 3) : (encode g paint f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,yes⟩
    exact ⟨_,(projects g paint width _).mp ⟨b,yes,rfl⟩⟩
  · rintro ⟨a,yes⟩
    obtain ⟨b,model,_⟩ := (projects g paint width a).mpr yes
    exact ⟨b,model⟩

theorem encode_rows (g : Gadget) (paint : Site → Nat) (f : CNF Nat) :
    (encode g paint f).length = 4*f.length + (palette paint f).length*g.formula.length := by
  have sites_length : (sites f).length = 3*f.length := by
    simp [sites,slots,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]
  have each (c : Nat) : (pad g c).length = g.formula.length := List.length_map _
  simp [encode,assemble,List.length_flatMap,each,List.map_const',List.sum_replicate,sites_length]
  omega

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads


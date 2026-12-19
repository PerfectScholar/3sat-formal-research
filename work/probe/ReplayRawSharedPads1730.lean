import ResidualScopeGuardStarTriangleFreeRawRoute

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.WidePairSupport
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks
open CanonicalResidual.PrivateLinkComponents.Projection
open Padding (Gadget freshName pad)

set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

theorem check_extensional (g : Gadget) {f q : CNF Nat} (mem : ∀ r,r ∈ f ↔ r ∈ q) :
    check g f = check g q := by
  have main (r : Clause Nat) : r ∈ body f ↔ r ∈ body q := by
    simp only [body,List.mem_filter,mem]
  have pads (r : Clause Nat) : r ∈ attachments f ↔ r ∈ attachments q := by
    simp only [attachments,List.mem_filter,mem]
  have keys (k : Nat) : k ∈ colours g (body f) ↔ k ∈ colours g (body q) := by
    simp only [colours,List.mem_dedup,List.mem_map,List.mem_filter,List.mem_flatten,main]
  have required (r : Clause Nat) : r ∈ expected g (body f) ↔ r ∈ expected g (body q) := by
    simp only [expected,List.mem_flatMap,keys]
  apply Bool.eq_iff_iff.mpr
  simp only [check_exact,List.subset_def,main,pads,required]

theorem duplicate_reverse_accepted (g : Gadget) (paint : Site → Nat) (f : CNF Nat) :
    check g ((SharedPads.encode g paint f).reverse ++ SharedPads.encode g paint f) = true := by
  have same := check_extensional g (f := (SharedPads.encode g paint f).reverse ++ SharedPads.encode g paint f)
    (q := SharedPads.encode g paint f) (by simp)
  rw [same]
  cases h : check g (SharedPads.encode g paint f)
  · have out := extract_encode g paint f
    simp [extract,h] at out
  · rfl

theorem leaking_private_name_rejected (g : Gadget) (c t : Nat) (lt : t < g.bound) (ne : t ≠ g.port.1)
    (tail : CNF Nat) :
    check g ([(0,true),(freshName g c t,true)] :: tail) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  let row : Clause Nat := [(0,true),(freshName g c t,true)]
  have within : row ∈ body (row::tail) := by simp [body,row,attachment,tagged]
  have fact := (check_exact.mp yes).1 row within (freshName g c t,true) (by simp [row])
  simp [allowed,tagged,isPort,Padding.newName_tag,(Padding.freshName_decode g c lt).2,ne] at fact

theorem missing_attachment_rejected (g : Gadget) :
    check g [[(0,true),(1,true), sharedPort g 0]] = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  let row : Clause Nat := [(0,true),(1,true),sharedPort g 0]
  have within : row ∈ body [row] := by simp [body,row,attachment,tagged]
  have empty : attachments [row] = [] := by simp [attachments,row,attachment,tagged]
  have coloured : 0 ∈ colours g (body [row]) := by
    apply List.mem_dedup.mpr
    refine List.mem_map.mpr ⟨sharedPort g 0,?_ , (Padding.freshName_decode g 0 g.portBound).1⟩
    exact List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨row,within,by simp [row]⟩,
      by simp [tagged,sharedPort,Padding.newName_tag]⟩
  have nonempty : g.formula ≠ [] := by
    intro bad
    have m : g.formula.eval (fun _ => g.port.2) = true := by simp [bad]
    have no := g.forced _ m
    simp [Literal.eval] at no
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil g.formula nonempty
  have emitted : r.relabel (freshName g 0) ∈ pad g 0 := List.mem_map_of_mem hr
  have seen := (check_exact.mp yes).2.1 (List.mem_flatMap.mpr ⟨0,coloured,emitted⟩)
  change _ ∈ attachments [row] at seen
  simp [empty] at seen


private def smallBody (g : Gadget) : Clause Nat := [(0,true),(1,true),sharedPort g 0]

private def small (g : Gadget) : CNF Nat := [smallBody g] ++ pad g 0

private theorem small_shape (g : Gadget) : Padding.Shape (small g) := by
  let port := (sharedPort g 0).1
  have mod : port % 4 = 3 := Padding.newName_tag g 0 g.port.1
  have p0 : 0 ≠ port := by omega
  have p1 : 1 ≠ port := by omega
  have supported : DistinctSupports.support (smallBody g) = {0,1,port} := by
    exact DistinctSupports.support_triple 0 1 port true true g.port.2
  have one : Padding.Shape [smallBody g] := by
    constructor
    · constructor
      · intro r hr
        obtain rfl := List.mem_singleton.mp hr
        exact ⟨rfl,by rw [supported]; simp [Finset.card_insert_of_notMem,p0,p1]⟩
      · intro r hr q hq apart
        exact (apart ((List.mem_singleton.mp hr).trans (List.mem_singleton.mp hq).symm)).elim
    · intro r hr q hq _ _ apart
      exact (apart ((List.mem_singleton.mp hr).trans (List.mem_singleton.mp hq).symm)).elim
  apply one.append (Padding.pad_shape g 0) port
  intro r hr q hq v meet
  obtain rfl := List.mem_singleton.mp hr
  have fromRow := (Finset.mem_inter.mp meet).1
  obtain ⟨u,_,asName⟩ := Padding.pad_names hq (Finset.mem_inter.mp meet).2
  have vt : v % 4 = 3 := by rw [asName]; exact Padding.newName_tag g 0 u
  have byName : v = 0 ∨ v = 1 ∨ v = port := by
    simpa only [supported,Finset.mem_insert,Finset.mem_singleton] using fromRow
  rcases byName with eq | eq | eq
  · omega
  · omega
  · exact eq

private theorem small_extracts (g : Gadget) : extract g (small g) = some [[(0,true),(1,true)]] := by
  have plain0 : tagged (0,true) = false := by decide +kernel
  have plain1 : tagged (1,true) = false := by decide +kernel
  have tag : tagged (sharedPort g 0) = true := by simp [tagged,sharedPort,Padding.newName_tag]
  have port : isPort g (sharedPort g 0) = true := by
    simp [isPort,sharedPort,(Padding.freshName_decode g 0 g.portBound).2]
  have colour : colourOf g (sharedPort g 0) = 0 := (Padding.freshName_decode g 0 g.portBound).1
  have phase : ((sharedPort g 0).2 != g.port.2) = false := by simp [sharedPort]
  have row : attachment (smallBody g) = false := by simp [attachment,smallBody,plain0]
  have allPads (q : Clause Nat) (hq : q ∈ pad g 0) : attachment q = true := by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hq
    apply List.all_eq_true.mpr
    intro l hl
    obtain ⟨⟨v,b⟩,_,rfl⟩ := List.mem_map.mp hl
    simp [tagged,Padding.newName_tag]
  have left : body (small g) = [smallBody g] := by
    have gone : (pad g 0).filter (fun r => !attachment r) = [] :=
      List.filter_eq_nil_iff.mpr (fun r hr => by simp [allPads r hr])
    simp [small,body,row,gone]
  have right : attachments (small g) = pad g 0 := by
    have kept := List.filter_eq_self.mpr allPads
    simp [small,attachments,row,kept]
  have expectedRows : expected g [smallBody g] = pad g 0 := by
    simp [expected,colours,smallBody,plain0,plain1,tag,colour]
  have ok : check g (small g) = true := by
    apply check_exact.mpr
    rw [left,right,expectedRows]
    refine ⟨?_,(fun _ h => h),fun _ h => h⟩
    intro r hr l hl
    obtain rfl := List.mem_singleton.mp hr
    simp only [smallBody,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp [allowed,plain0,plain1,port]
  simp [extract,ok,left,strip,rewriteRow,smallBody,plain0,plain1,tag,phase]

theorem previously_undecided_sat (g : Gadget) (k cap : Nat) :
    IndexedProbing.Closure.decideCNF k cap (FeedbackPadding.pad (small g)) = none ∧
      Raw.decide g k cap (FeedbackPadding.pad (small g)) = some true := by
  have shape := small_shape g
  have known := FeedbackPadding.recognizes_pad shape
  have input : Raw.input (FeedbackPadding.pad (small g)) = small g := by
    simp [Raw.input,known,FeedbackPadding.decode_pad]
  have direct : Saturation.run [[(0,true),(1,true)]] = some true := by decide +kernel
  refine ⟨FeedbackPadding.FrameBoundary.recognized_declines known k cap,?_⟩
  simp [Raw.decide,tryPrivate,input,small_extracts,direct]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Replay


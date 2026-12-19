import ResidualAffineEmptyThreePadding
import ResidualChainMatching

/-! Recover the two tagged encodings from the clauses. The candidate is checked
by round trips before its decision can be applied to the raw formula. -/
namespace CanonicalResidual.AffineEmptyThreeEncoding.Recovery

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure

set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

def slot (r : Clause Nat) (k : Nat) : Literal Nat := r.getD k (0,false)
def unscale (l : Literal Nat) : Literal Nat := (l.1/2,l.2)

theorem unscale_visible (l : Literal Nat) : unscale (visible l) = l := by
  rcases l with ⟨v,b⟩
  have half : (2*v)/2 = v := by omega
  simp [unscale,visible,half]

def leftHit (i : Nat) (r : Clause Nat) : Bool := slot r 2 == (link i,true)
def rightHit (i : Nat) (r : Clause Nat) : Bool :=
  (slot r 0 == (link i,false)) && (slot r 2 == (pad i,true))

def leftPart (f : CNF Nat) (i : Nat) : Clause Nat := (f.find? (leftHit i)).getD []
def rightPart (f : CNF Nat) (i : Nat) : Clause Nat := (f.find? (rightHit i)).getD []

def readEntry (f : CNF Nat) (i : Nat) : Clause Nat :=
  let a := leftPart f i
  let b := rightPart f i
  [unscale (slot a 0),unscale (slot a 1),unscale (slot b 1)]

def readEncoding (f : CNF Nat) : CNF Nat := (List.range (f.length/3)).map (readEntry f)

private theorem link_injective : Function.Injective link := by
  intro i j eq
  dsimp [link] at eq
  omega

private theorem visible_even (l : Literal Nat) : (visible l).1 % 2 = 0 := by dsimp [visible]; omega
private theorem link_odd (i : Nat) : link i % 2 = 1 := by dsimp [link]; omega
private theorem link_ne_pad (i j : Nat) : link i ≠ pad j := by dsimp [link,pad]; omega

private theorem left_in {f : CNF Nat} {r : Clause Nat} {i : Nat} (used : (r,i) ∈ f.zipIdx) :
    left (r,i) ∈ encode f := List.mem_flatMap.mpr ⟨(r,i),used,by simp [packet]⟩

private theorem right_in {f : CNF Nat} {r : Clause Nat} {i : Nat} (used : (r,i) ∈ f.zipIdx) :
    right (r,i) true ∈ encode f := List.mem_flatMap.mpr ⟨(r,i),used,by simp [packet]⟩

private theorem row_at_eq {f : CNF Nat} {r s : Clause Nat} {i : Nat}
    (a : (r,i) ∈ f.zipIdx) (b : (s,i) ∈ f.zipIdx) : r = s :=
  Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp a).symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp b))

private theorem left_unique {f : CNF Nat} {r c : Clause Nat} {i : Nat} (atIndex : (r,i) ∈ f.zipIdx)
    (listed : c ∈ encode f) (hit : leftHit i c = true) : c = left (r,i) := by
  obtain ⟨⟨s,j⟩,indexed,body⟩ := List.mem_flatMap.mp listed
  change c ∈ [left (s,j),right (s,j) true,right (s,j) false] at body
  simp only [List.mem_cons,List.not_mem_nil,or_false] at body
  rcases body with rfl | rfl | rfl
  · have same : link j = link i := by simpa [leftHit,left,slot] using hit
    obtain rfl := link_injective same
    rw [row_at_eq indexed atIndex]
  · have bad : pad j = link i := by simpa [leftHit,right,slot] using hit
    exact (link_ne_pad i j bad.symm).elim
  · simp [leftHit,right,slot] at hit

private theorem right_unique {f : CNF Nat} {r c : Clause Nat} {i : Nat} (atIndex : (r,i) ∈ f.zipIdx)
    (listed : c ∈ encode f) (hit : rightHit i c = true) : c = right (r,i) true := by
  obtain ⟨⟨s,j⟩,indexed,body⟩ := List.mem_flatMap.mp listed
  change c ∈ [left (s,j),right (s,j) true,right (s,j) false] at body
  simp only [List.mem_cons,List.not_mem_nil,or_false] at body
  rcases body with rfl | rfl | rfl
  · have first : (read s 0).1 = link i := by
      have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).1
      exact congrArg Prod.fst eq
    have even := visible_even (s.getD 0 (0,false))
    change (read s 0).1 % 2 = 0 at even
    rw [first,link_odd] at even
    contradiction
  · have same : link j = link i := by
      have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).1
      exact congrArg Prod.fst eq
    obtain rfl := link_injective same
    rw [row_at_eq indexed atIndex]
  · simp [rightHit,right,slot] at hit

private theorem find_unique {l : List (Clause Nat)} {test : Clause Nat → Bool} {c : Clause Nat}
    (used : c ∈ l) (yes : test c = true) (unique : ∀ s ∈ l, test s = true → s = c) : l.find? test = some c := by
  cases found : l.find? test with
  | none => exact ((List.find?_eq_none.mp found c used) yes).elim
  | some s => rw [unique s (List.mem_of_find?_eq_some found) (List.find?_some found)]

theorem readEntry_exact {raw f : CNF Nat} (permutation : raw.Perm (encode f))
    {r : Clause Nat} {i : Nat} (indexed : (r,i) ∈ f.zipIdx) (shape : r.IsExactThreeDistinct) :
    readEntry raw i = r := by
  have leftFound := find_unique (permutation.mem_iff.mpr (left_in indexed))
    (show leftHit i (left (r,i)) = true by simp [leftHit,left,slot])
    (fun _ used => left_unique indexed (permutation.mem_iff.mp used))
  have rightFound := find_unique (permutation.mem_iff.mpr (right_in indexed))
    (show rightHit i (right (r,i) true) = true by simp [rightHit,right,slot])
    (fun _ used => right_unique indexed (permutation.mem_iff.mp used))
  unfold readEntry leftPart rightPart
  rw [leftFound,rightFound]
  obtain ⟨x,y,z,rfl,_⟩ := Clause.isExactThreeDistinct_iff.mp shape
  change [unscale (visible x),unscale (visible y),unscale (visible z)] = [x,y,z]
  simp [unscale_visible]

theorem readEncoding_exact {raw f : CNF Nat} (permutation : raw.Perm (encode f)) (shape : f.IsExactThreeDistinct) :
    readEncoding raw = f := by
  have count : raw.length/3 = f.length := by rw [permutation.length_eq,encode_length]; omega
  unfold readEncoding
  rw [count]
  apply List.ext_getElem
  · simp
  · intro i _ inSource
    simp only [List.getElem_map,List.getElem_range]
    have indexed : (f[i],i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨inSource,rfl⟩)
    exact readEntry_exact permutation indexed (shape _ (List.getElem_mem inSource))

def even (l : Literal Nat) : Bool := l.1 % 2 == 0

private theorem even_visible (l : Literal Nat) : even (visible l) = true := by simp [even,visible_even]
private theorem even_link (i : Nat) (b : Bool) : even (link i,b) = false := by simp [even,link_odd]
private theorem even_pad (i : Nat) (b : Bool) : even (pad i,b) = false := by
  have bit : pad i % 2 = 1 := by dsimp [pad]; omega
  simp [even,bit]

def representative (c : Clause Nat) : Bool :=
  let a := slot c 0
  let b := slot c 1
  even a || (a.2 && (even b || b.2))

def readPadded (c : Clause Nat) : Clause Nat :=
  if even (slot c 0) then c.map unscale
  else if even (slot c 1) then [unscale (slot c 1),unscale (slot c 2)]
  else [unscale (slot c 2)]

def readPadding (f : CNF Nat) : CNF Nat := (f.filter representative).map readPadded

private theorem readFill {p : Entry} (nonempty : p.1 ≠ []) (small : p.1.length ≤ 3) :
    readPadding (Padding.fill p) = [p.1] := by
  rcases p with ⟨r,i⟩
  match r, nonempty, small with
  | [], no, _ => exact (no rfl).elim
  | [a], _, _ =>
    simp [readPadding,Padding.fill,Padding.fork,representative,readPadded,slot,even_link,even_pad,unscale_visible]
  | [a,b], _, _ =>
    simp [readPadding,Padding.fill,Padding.fork,representative,readPadded,slot,even_link,even_visible,unscale_visible]
  | [a,b,c], _, _ =>
    simp [readPadding,Padding.fill,representative,readPadded,slot,even_visible,unscale_visible]
  | a::b::c::d::rs, _, bad => simp only [List.length_cons] at bad; omega

private theorem readPadding_append (a b : CNF Nat) : readPadding (a++b) = readPadding a ++ readPadding b := by
  simp [readPadding,List.filter_append,List.map_append]

theorem readPadding_exact {f : CNF Nat} (shape : Padding.Shape f) : readPadding (Padding.padded f) = f := by
  have packets (ps : List Entry) (valid : ∀ p ∈ ps,p.1 ∈ f) :
      readPadding (ps.flatMap Padding.fill) = ps.map Prod.fst := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      have form := shape p.1 (valid p List.mem_cons_self)
      rw [List.flatMap_cons,readPadding_append,readFill form.1 form.2.1,
        ih (fun k hk => valid k (List.mem_cons_of_mem _ hk)),List.singleton_append,List.map_cons]
  exact (packets f.zipIdx (fun _ => List.fst_mem_of_mem_zipIdx)).trans (by simp)

def sameRows (a b : CNF Nat) : Bool := (a.all b.contains) && (b.all a.contains)

theorem sameRows_exact (a b : CNF Nat) : sameRows a b = true ↔ a ⊆ b ∧ b ⊆ a := by
  simp [sameRows,Bool.and_eq_true,List.all_eq_true,List.subset_def]

private theorem sameRows_sat {a b : CNF Nat} (yes : sameRows a b = true) : a.Satisfiable ↔ b.Satisfiable := by
  obtain ⟨ab,ba⟩ := (sameRows_exact a b).mp yes
  constructor
  · rintro ⟨x,model⟩
    exact ⟨x,(CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (ba hr)⟩
  · rintro ⟨x,model⟩
    exact ⟨x,(CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (ab hr)⟩

def verify (f h g : CNF Nat) : Bool :=
  (EUThreeSAT.syntaxCheck h && sameRows f (encode h)) && sameRows h (Padding.padded g)

def recover (f : CNF Nat) : Option (CNF Nat) :=
  let h := readEncoding f
  let g := readPadding h
  if verify f h g then some g else none

theorem recover_sound {f g : CNF Nat} (found : recover f = some g) : f.Satisfiable ↔ g.Satisfiable := by
  simp only [recover] at found
  split at found
  · rename_i yes
    obtain rfl := (Option.some.inj found).symm
    obtain ⟨front,two⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨shape,one⟩ := Bool.and_eq_true_iff.mp front
    exact (sameRows_sat one).trans ((satisfiable_iff ((EUThreeSAT.syntaxCheck_iff _).mp shape)).trans
      ((sameRows_sat two).trans (Padding.padded_satisfiable _)))
  · contradiction

theorem recover_build {raw f : CNF Nat} (shape : Padding.Shape f) (permutation : raw.Perm (Padding.build f)) :
    recover raw = some f := by
  have hShape := Padding.padded_shape shape
  have matching := readEncoding_exact permutation hShape
  have first : sameRows raw (Padding.build f) = true := (sameRows_exact ..).mpr ⟨permutation.subset,permutation.symm.subset⟩
  have second : sameRows (Padding.padded f) (Padding.padded f) = true :=
    (sameRows_exact ..).mpr ⟨List.Subset.refl _,List.Subset.refl _⟩
  change sameRows raw (encode (Padding.padded f)) = true at first
  simp [recover,matching,readPadding_exact shape,verify,(EUThreeSAT.syntaxCheck_iff _).mpr hShape,first,second]

def rejects (f : CNF Nat) : Bool := (recover f).elim false ChainMatching.reject

def run (f : CNF Nat) : Option Bool := if rejects f then some false else AffineFeedback.run f

theorem rejects_sound {f : CNF Nat} (hit : rejects f = true) : ¬ f.Satisfiable := by
  cases output : recover f with
  | none => simp [rejects,output] at hit
  | some g =>
    have no : ChainMatching.reject g = true := by simpa [rejects,output] using hit
    exact fun yes => ChainMatching.reject_sound no ((recover_sound output).mp yes)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  cases answer : rejects f
  · exact AffineFeedback.run_exact (by simpa [run,answer] using hit)
  · have eq : b = false := by simpa [run,answer] using hit.symm
    simp [eq,rejects_sound answer]

end CanonicalResidual.AffineEmptyThreeEncoding.Recovery

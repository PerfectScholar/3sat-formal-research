import ResidualWideRelativePaletteCore

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.Palette

open Cslib.Logic.PL

def originalKey (i : Nat) : Bool := Decidable.decide (3 ≤ i)

def representative (r : Clause Nat) : Bool := tone r == 3

def unshade (v : Vertex) : Vertex :=
  (v.1-3,(v.2.filter representative).map List.tail)

def retain (e : Endpoint) : Bool := originalKey e.1 && representative e.2

def unpad (s : Board) : Board :=
  ((s.1.filter fun v => originalKey v.1).map unshade,
    (s.2.filter fun pq => retain pq.1 && retain pq.2).map fun pq => (drop pq.1,drop pq.2))

def recover (s : Board) : Option Board :=
  let original := unpad s
  if pad original == s then some original else none

def fromBoard (s : Board) : Option Bool :=
  (Helly.fromBoard s).orElse fun _ => (recover s).bind Helly.fromBoard

private theorem unshade_rows (rs : CompatibilityClosure.Domain) :
    ((rs.flatMap copies).filter representative).map List.tail = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have one : ((copies r).filter representative).map List.tail = [r] := rfl
    simp only [List.flatMap_cons,List.filter_append,List.map_append,one,ih,List.singleton_append]

theorem unpad_vertices (s : Board) : (unpad (pad s)).1 = s.1 := by
  have remove : ((List.finRange 3).map auxiliary).filter (fun v => originalKey v.1) = [] := rfl
  have keep : (s.1.map shade).filter (fun v => originalKey v.1) = s.1.map shade := by
    apply List.filter_eq_self.mpr
    intro v hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    simp [originalKey,shade]
  change ((((List.finRange 3).map auxiliary ++ s.1.map shade).filter (fun v => originalKey v.1)).map
    unshade) = _
  rw [List.filter_append,remove,keep,List.nil_append,List.map_map]
  have point (v : Vertex) : unshade (shade v) = v := by
    simp [unshade,shade,unshade_rows]
  simp [Function.comp_def,point]

private def flag (e : Endpoint) : Endpoint := (e.1+3,paint 3 e.2)

private theorem flag_mem {s : Board} {e : Endpoint} (seen : e ∈ endpoints s.1) :
    flag e ∈ endpoints (pad s).1 := by
  obtain ⟨v,hv,xs⟩ := List.mem_flatMap.mp seen
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp xs
  exact List.mem_flatMap.mpr ⟨shade v,shade_mem hv,List.mem_map_of_mem (shade_row hr 3)⟩

private theorem classify {s : Board} {e : Endpoint} (seen : e ∈ endpoints (pad s).1)
    (far : 3 ≤ e.1) : ∃ p ∈ endpoints s.1,∃ c : Fin 4,e = (p.1+3,paint c p.2) := by
  obtain ⟨v,hv,rs⟩ := List.mem_flatMap.mp seen
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp rs
  rcases shaded_exact.mp hv with ⟨i,rfl⟩ | ⟨u,hu,rfl⟩
  · change 3 ≤ i.val at far
    omega
  · obtain ⟨row,inRows,painted⟩ := List.mem_flatMap.mp hr
    obtain ⟨c,rfl⟩ := copies_exact.mp painted
    exact ⟨(u.1,row),List.mem_flatMap.mpr ⟨u,hu,List.mem_map_of_mem inRows⟩,c,rfl⟩

private theorem flag_inverse {s : Board} {e : Endpoint} (inPool : e ∈ endpoints (pad s).1)
    (tested : retain e = true) : flag (drop e) = e := by
  have both : 3 ≤ e.1 ∧ tone e.2 = 3 := by simpa [retain,originalKey,representative] using tested
  obtain ⟨p,_,c,rfl⟩ := classify inPool both.1
  have color : c = 3 := Fin.ext both.2
  subst c
  rw [drop_paint]
  rfl

private theorem retained_edge {s : Board} {p q : Endpoint} :
    (p,q) ∈ (unpad (pad s)).2 ↔ (flag p,flag q) ∈ (pad s).2 := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,taken,same⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    obtain ⟨entry,kept⟩ := List.mem_filter.mp taken
    obtain ⟨hx,hy,_⟩ := catalog_exact.mp entry
    obtain ⟨cx,cy⟩ := Bool.and_eq_true_iff.mp kept
    simpa only [flag_inverse hx cx,flag_inverse hy cy] using entry
  · intro h
    refine List.mem_map.mpr ⟨(flag p,flag q),List.mem_filter.mpr ⟨h,?_⟩,?_⟩
    · simp [retain,flag,originalKey,representative]
    · simp [flag]

theorem read_allowed {s : Board} {p q : Endpoint} (hp : p ∈ endpoints s.1) (hq : q ∈ endpoints s.1) :
    allowed (unpad (pad s)) p q = allowed s p q := by
  apply Bool.eq_iff_iff.mpr
  have out (x y : Endpoint) (hx : x ∈ endpoints s.1) (hy : y ∈ endpoints s.1) :
      (x,y) ∈ (unpad (pad s)).2 ↔ allowed s x y = true := by
    have xf : ¬ x.1+3 < 3 := by omega
    have yf : ¬ y.1+3 < 3 := by omega
    rw [retained_edge]
    change (flag x,flag y) ∈ catalog s (endpoints (pad s).1) ↔ _
    rw [catalog_exact,and_iff_right (flag_mem hx),and_iff_right (flag_mem hy)]
    simp [flag,compatible,xf,yf]
  rw [allowed_exact,out p q hp hq,out q p hq hp]
  simp [allowed,Bool.and_comm]

theorem repad_unpad (s : Board) : pad (unpad (pad s)) = pad s := by
  let sx := unpad (pad s)
  have layout : shaded sx = shaded s := by simp [sx,shaded,unpad_vertices]
  apply Prod.ext
  · exact layout
  change catalog sx (endpoints (shaded sx)) = catalog s (endpoints (shaded s))
  rw [layout]
  unfold catalog
  apply List.flatMap_congr
  intro p hp
  congr 1
  apply List.filter_congr
  intro q hq
  by_cases touch : Decidable.decide (p.1 < 3) || Decidable.decide (q.1 < 3)
  · simp [compatible,touch]
  · have notNear : ¬p.1 < 3 ∧ ¬q.1 < 3 := by simpa using touch
    obtain ⟨x,hx,c,rfl⟩ := classify hp (Nat.le_of_not_gt notNear.1)
    obtain ⟨y,hy,d,rfl⟩ := classify hq (Nat.le_of_not_gt notNear.2)
    have xf : ¬x.1+3 < 3 := by omega
    have yf : ¬y.1+3 < 3 := by omega
    simp [compatible,xf,yf,read_allowed hx hy,sx]

theorem recover_image (s : Board) : recover (pad s) = some (unpad (pad s)) := by
  simp [recover,repad_unpad]

theorem recover_exact {s out : Board} (hit : recover s = some out) : Model out ↔ Model s := by
  change (if pad (unpad s) == s then some (unpad s) else none) = some out at hit
  split at hit
  · rename_i conforms
    obtain rfl := (Option.some.inj hit).symm
    exact (pad_exact _).symm.trans (Iff.of_eq (congrArg Model (beq_iff_eq.mp conforms)))
  · contradiction

theorem unpad_unique {s : Board} (unique : Unique s) : Unique (unpad s) := by
  intro x hx y hy equal
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
  obtain ⟨beforeV,keyV⟩ := List.mem_filter.mp hv
  obtain ⟨beforeW,keyW⟩ := List.mem_filter.mp hw
  have vSmall : 3 ≤ v.1 := of_decide_eq_true keyV
  have wSmall : 3 ≤ w.1 := of_decide_eq_true keyW
  change v.1-3 = w.1-3 at equal
  exact congrArg unshade (unique v beforeV w beforeW (by omega))

theorem recover_unique {s out : Board} (unique : Unique s) (hit : recover s = some out) : Unique out := by
  change (if pad (unpad s) == s then some (unpad s) else none) = some out at hit
  split at hit
  · obtain rfl := (Option.some.inj hit).symm
    exact unpad_unique unique
  · contradiction

theorem from_board_retains {s : Board} {b : Bool} (before : Helly.fromBoard s = some b) :
    fromBoard s = some b := by simp only [fromBoard,before,Option.orElse_some]

theorem from_board_exact {s : Board} {b : Bool} (unique : Unique s) (hit : fromBoard s = some b) :
    b = true ↔ Model s := by
  cases old : Helly.fromBoard s with
  | some a =>
    have same : a = b := by simpa only [fromBoard,old,Option.orElse_some,Option.some.injEq] using hit
    subst a
    exact Helly.from_board_exact unique old
  | none =>
    have answer : (recover s).bind Helly.fromBoard = some b := by
      simpa only [fromBoard,old,Option.orElse_none] using hit
    obtain ⟨out,found,solved⟩ := Option.bind_eq_some_iff.mp answer
    exact (Helly.from_board_exact (recover_unique unique found) solved).trans (recover_exact found)

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.Palette

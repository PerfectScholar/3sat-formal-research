import ResidualScopeGuardPrivateNative

/-! Clause-local binary exteriors can leave the complete original ternary formula. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardThreeBlock

open Cslib.Logic.PL
open GuardComponents (Query)

def visible (v : Nat) : Nat := 2*v

def lo (i : Nat) : Nat := 4*i+1

def hi (i : Nat) : Nat := 4*i+3

def liftLit (l : Literal Nat) : Literal Nat := (visible l.1,l.2)

def triple (i : Nat) (a b c : Literal Nat) : CNF Nat :=
  [[liftLit a,(lo i,true)],
   [liftLit b,(lo i,false),(hi i,true)],
   [liftLit c,(hi i,false)]]

def block (p : Clause Nat × Nat) : CNF Nat :=
  if p.1.length = 3 then
    triple p.2 (p.1.getD 0 (0,false)) (p.1.getD 1 (0,false)) (p.1.getD 2 (0,false))
  else [p.1.map liftLit]

def pieces (f : CNF Nat) : List (CNF Nat) := f.zipIdx.map block

def encode (f : CNF Nat) : CNF Nat := (pieces f).flatten

def scope (f : CNF Nat) : List Nat := f.distinctVars.map visible

def query (f : CNF Nat) : Query := (encode f,scope f)

private theorem three_rows {c : Clause Nat} (h : c.length = 3) :
    ∃ a b d, c = [a,b,d] := by
  rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,tail⟩⟩⟩ <;> simp_all

private theorem literal_eval (l : Literal Nat) (a : Nat → Bool) :
    Literal.eval a (liftLit l) = Literal.eval (a ∘ visible) l := rfl

private theorem flat_row (r : Clause Nat) (a : Nat → Bool) :
    Clause.eval a (r.map liftLit) = r.eval (a ∘ visible) := by
  induction r with
  | nil => rfl
  | cons l ls ih => simp only [List.map_cons,Clause.eval_cons,literal_eval,ih]

private def path (p q r u v : Bool) : Bool :=
  (p || u) && ((q || !u || v) && (r || !v))

private theorem path_sound (p q r u v : Bool) : path p q r u v = true → (p || q || r) = true := by
  revert p q r u v
  decide

private theorem path_witness (p q r : Bool) : path p q r (!p) (!(p || q)) = (p || q || r) := by
  revert p q r
  decide

private theorem triple_eval (i : Nat) (a b c : Literal Nat) (w : Nat → Bool) :
    (triple i a b c).eval w =
      path (Literal.eval (w ∘ visible) a) (Literal.eval (w ∘ visible) b)
        (Literal.eval (w ∘ visible) c) (w (lo i)) (w (hi i)) := by
  simp [triple,path,CNF.eval_cons,Clause.eval_cons,liftLit,Literal.eval,Bool.or_assoc]

private theorem encode_pieces (f : CNF Nat) : encode f = f.zipIdx.flatMap block := by
  rw [encode,pieces,List.flatMap_def]

theorem model_projects {f : CNF Nat} {w : Nat → Bool} (sat : (encode f).eval w = true) :
    f.eval (w ∘ visible) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp used
  have label : (r,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atI
  have localModel : (block (r,i)).eval w = true := (CNF.eval_eq_true_iff ..).mpr (fun c hc =>
    (CNF.eval_eq_true_iff ..).mp sat _ (by
      rw [encode_pieces]
      exact List.mem_flatMap.mpr ⟨(r,i),label,hc⟩))
  by_cases long : r.length = 3
  · obtain ⟨a,b,c,rfl⟩ := three_rows long
    rw [show block ([a,b,c],i) = triple i a b c from rfl,triple_eval] at localModel
    simpa [Clause.eval_cons,Bool.or_assoc] using path_sound _ _ _ _ _ localModel
  · simpa [block,long,CNF.eval_cons,flat_row] using localModel

private def first (f : CNF Nat) (x : Nat → Bool) (i : Nat) : Bool :=
  Literal.eval (x ∘ visible) ((f.getD i []).getD 0 (0,false))

private def second (f : CNF Nat) (x : Nat → Bool) (i : Nat) : Bool :=
  Literal.eval (x ∘ visible) ((f.getD i []).getD 1 (0,false))

def complete (f : CNF Nat) (x : Nat → Bool) (v : Nat) : Bool :=
  if v % 2 = 0 then x v
  else if v % 4 = 1 then !(first f x (v/4))
  else !(first f x (v/4) || second f x (v/4))

theorem complete_visible (f : CNF Nat) (x : Nat → Bool) (v : Nat) :
    complete f x (visible v) = x (visible v) := by
  have parity : visible v % 2 = 0 := by unfold visible; omega
  simp [complete,parity]

private theorem complete_lo (f : CNF Nat) (x : Nat → Bool) (i : Nat) :
    complete f x (lo i) = !(first f x i) := by
  have mod2 : lo i % 2 ≠ 0 := by unfold lo; omega
  have mod4 : lo i % 4 = 1 := by unfold lo; omega
  have div4 : lo i / 4 = i := by unfold lo; omega
  simp [complete,mod2,mod4,div4]

private theorem complete_hi (f : CNF Nat) (x : Nat → Bool) (i : Nat) :
    complete f x (hi i) = !(first f x i || second f x i) := by
  have mod2 : hi i % 2 ≠ 0 := by unfold hi; omega
  have mod4 : hi i % 4 ≠ 1 := by unfold hi; omega
  have div4 : hi i / 4 = i := by unfold hi; omega
  simp [complete,mod2,mod4,div4]

theorem complete_exact {f : CNF Nat} {x : Nat → Bool} (yes : f.eval (x ∘ visible) = true) :
    (encode f).eval (complete f x) = true := by
  have agrees : complete f x ∘ visible = x ∘ visible := funext (complete_visible f x)
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  rw [encode_pieces] at used
  obtain ⟨⟨r,i⟩,label,row⟩ := List.mem_flatMap.mp used
  have atI := List.mem_zipIdx_iff_getElem?.mp label
  have reads : f.getD i [] = r := by simp [List.getD_eq_getElem?_getD,atI]
  have raw := (CNF.eval_eq_true_iff ..).mp yes r (List.mem_iff_getElem?.mpr ⟨i,atI⟩)
  have localModel : (block (r,i)).eval (complete f x) = true := by
    by_cases long : r.length = 3
    · obtain ⟨a,b,d,rfl⟩ := three_rows long
      have p : first f x i = Literal.eval (x ∘ visible) a := by rw [first,reads]; rfl
      have q : second f x i = Literal.eval (x ∘ visible) b := by rw [second,reads]; rfl
      rw [show block ([a,b,d],i) = triple i a b d from rfl,triple_eval,complete_lo,complete_hi,
        agrees,p,q,path_witness]
      simpa [Clause.eval_cons,Bool.or_assoc] using raw
    · simpa [block,long,CNF.eval_cons,flat_row,agrees] using raw
  exact (CNF.eval_eq_true_iff ..).mp localModel c row

theorem projection_exact (f : CNF Nat) (x : Nat → Bool) :
    (∃ a, (encode f).eval (blend (scope f) x a) = true) ↔ f.eval (x ∘ visible) = true := by
  constructor
  · rintro ⟨a,model⟩
    have yes := model_projects model
    rw [← yes]
    apply CNF.eval_congr
    intro v live
    have seen : visible v ∈ scope f := List.mem_map_of_mem (CNF.mem_distinctVars.mpr live)
    simp [blend,seen]
  · intro yes
    refine ⟨complete f x,?_⟩
    have same : blend (scope f) x (complete f x) = complete f x := by
      funext v
      by_cases used : v ∈ scope f
      · obtain ⟨u,_,rfl⟩ := List.mem_map.mp used
        simp [blend,used,complete_visible]
      · simp [blend,used]
    rw [same]
    exact complete_exact yes

theorem encode_sat (f : CNF Nat) : (encode f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨w,sat⟩
    exact ⟨w ∘ visible,model_projects sat⟩
  · rintro ⟨a,sat⟩
    let x (v : Nat) := a (v/2)
    have eq : x ∘ visible = a := by
      funext v
      have idx : visible v / 2 = v := by unfold visible; omega
      simp [x,idx]
    exact ⟨complete f x,complete_exact (by rwa [eq])⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardThreeBlock

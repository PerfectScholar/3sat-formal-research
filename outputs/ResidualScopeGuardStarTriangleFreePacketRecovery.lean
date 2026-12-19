import ResidualScopeGuardStarTriangleFreeRawRoute

/-! Collapse the private one-way links in the checked raw image. A reconstruction
check guards the fast path, including its literal phases and position order. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet

open Cslib.Logic.PL Cslib.Complexity
open LinearEncoding (Indexed original)

def isCore (r : Clause Nat) : Bool := r.length == 3

def isLink (v : Nat) (r : Clause Nat) : Bool :=
  (r.length == 2) && (r.getD 0 (0,false) == (v,false))

def linkSource (r : Clause Nat) : Literal Nat :=
  let l := r.getD 1 (0,false)
  (l.1 / 2,l.2)

def readCopy (f : CNF Nat) (v : Nat) : Literal Nat :=
  linkSource ((f.find? (isLink v)).getD [])

def candidate (f : CNF Nat) : CNF Nat :=
  (f.filter isCore).map (fun r => r.map fun l => readCopy f l.1)

def unwire (f : CNF Nat) : Option (CNF Nat) :=
  let out := candidate f
  if EUThreeSAT.syntaxCheck out && (bare out == f) then some out else none

private theorem copy_inj {f : CNF Nat} {s t : Site} (hs : s ∈ sites f) (ht : t ∈ sites f)
    (eq : copy s = copy t) : s = t := by
  obtain ⟨sp,sk⟩ := site_mem.mp hs
  obtain ⟨tp,tk⟩ := site_mem.mp ht
  unfold copy key at eq
  exact Prod.ext (LinearEncoding.same_index sp tp (by omega)) (by omega)

private theorem readCopy_bare {f : CNF Nat} {s : Site} (hs : s ∈ sites f) :
    readCopy (bare f) (copy s) = reads s := by
  have mem : baseLink s ∈ bare f := List.mem_append_right _ (List.mem_map_of_mem hs)
  have pass : isLink (copy s) (baseLink s) = true := by simp [isLink,baseLink]
  cases found : (bare f).find? (isLink (copy s)) with
  | none => exact ((List.find?_eq_none.mp found _ mem) pass).elim
  | some r =>
    have h := List.mem_of_find?_eq_some found
    have legal := List.find?_some found
    rcases List.mem_append.mp h with main | link
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp main
      simp [isLink,core] at legal
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp link
      have same : copy t = copy s := by simpa [isLink,baseLink] using legal
      obtain rfl := copy_inj ht hs same
      have half : original (reads t).1 / 2 = (reads t).1 := by unfold original; omega
      simp [readCopy,found,linkSource,baseLink,half]

private theorem cores_bare (f : CNF Nat) :
    (bare f).filter isCore = f.zipIdx.map core := by
  have keep : (f.zipIdx.map core).filter isCore = f.zipIdx.map core := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
    rfl
  have discard : ((sites f).map baseLink).filter isCore = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    simp [isCore,baseLink]
  rw [bare,List.filter_append,keep,discard,List.append_nil]

theorem candidate_bare {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) : candidate (bare f) = f := by
  unfold candidate
  rw [cores_bare,List.map_map]
  conv_rhs => rw [← List.zipIdx_map_fst (l := f) 0]
  apply List.map_congr_left
  intro p used
  have slot (j : Nat) (h : j < 3) : (p,j) ∈ sites f := site_mem.mpr ⟨used,h⟩
  have sz := width p.1 (List.fst_mem_of_mem_zipIdx used)
  have w0 : 0 < p.1.length := by omega
  have w1 : 1 < p.1.length := by omega
  have w2 : 2 < p.1.length := by omega
  simp only [Function.comp_apply,core,List.map_cons,List.map_nil,readCopy_bare (slot 0 (by decide)),
    readCopy_bare (slot 1 (by decide)),readCopy_bare (slot 2 (by decide)),
    reads_get w0,reads_get w1,reads_get w2]
  obtain ⟨a,b,c,eq⟩ := List.length_eq_three.mp sz
  have rebuilt : [p.1.getD 0 (0,false),p.1.getD 1 (0,false),p.1.getD 2 (0,false)] = p.1 := by
    rw [eq]
    rfl
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem w0,
    List.getElem?_eq_getElem w1,List.getElem?_eq_getElem w2,Option.getD_some] using rebuilt

theorem unwire_bare {f : CNF Nat} (shape : f.IsExactThreeDistinct) : unwire (bare f) = some f := by
  simp [unwire,candidate_bare (fun r hr => (shape r hr).1),(EUThreeSAT.syntaxCheck_iff _).mpr shape]

theorem bare_sat {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) : (bare f).Satisfiable ↔ f.Satisfiable := by
  obtain ⟨g⟩ := Padding.gadget_exists
  exact (extract_exact (extract_encode g key f)).trans (SharedPads.sat_iff g key width)

theorem unwire_exact {f out : CNF Nat} (hit : unwire f = some out) :
    out.IsExactThreeDistinct ∧ (out.Satisfiable ↔ f.Satisfiable) := by
  unfold unwire at hit
  dsimp only at hit
  split at hit
  · rename_i yes
    have eq := Option.some.inj hit
    obtain ⟨width,source⟩ := Bool.and_eq_true_iff.mp yes
    have shape := (EUThreeSAT.syntaxCheck_iff _).mp width
    subst out
    exact ⟨shape,(bare_sat (fun r hr => (shape r hr).1)).symm.trans
      (by rw [beq_iff_eq.mp source])⟩
  · simp at hit

def positiveRow (r : Clause Nat) : Bool := r.all Prod.snd

def seeds (f : CNF Nat) : CNF Nat := f.filter positiveRow

def pack (f : CNF Nat) : CNF Nat := f.flatMap EUThreeSAT.clause

def decode (f : CNF Nat) : Option (CNF Nat) :=
  let out := seeds f
  if EUThreeSAT.syntaxCheck out && (pack out == f) then some out else none

private theorem positive_clause {r : Clause Nat} (width : r.length = 3) (pos : positiveRow r = true) :
    (EUThreeSAT.clause r).filter positiveRow = [r] := by
  obtain ⟨⟨x,b⟩,⟨y,c⟩,⟨z,d⟩,rfl⟩ := List.length_eq_three.mp width
  simp [positiveRow] at pos
  obtain ⟨rfl,rfl,rfl⟩ := pos
  simp [EUThreeSAT.clause,Clause.oneThreeEncoding,Std.Sat.Literal.negate,positiveRow]

theorem seeds_pack {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3)
    (pos : ∀ r ∈ f,positiveRow r = true) : seeds (pack f) = f := by
  induction f with
  | nil => rfl
  | cons r tail ih =>
    have head := positive_clause (width r (by simp)) (pos r (by simp))
    have back := ih (fun q h => width q (by simp [h])) (fun q h => pos q (by simp [h]))
    simp only [seeds,pack,List.flatMap_cons,List.filter_append] at back ⊢
    rw [head,back,List.singleton_append]

theorem decode_pack {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (pos : ∀ r ∈ f,positiveRow r = true) : decode (pack f) = some f := by
  simp [decode,seeds_pack (fun r hr => (shape r hr).1) pos,(EUThreeSAT.syntaxCheck_iff _).mpr shape]

theorem pack_models {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) (a : Nat → Bool) :
    (pack f).eval a = true ↔ f.evalOne a = true := by
  rw [pack,CNF.eval_flatMap_eq_true_iff,CNF.evalOne_eq_true_iff]
  exact forall₂_congr fun c hc => by rw [EUThreeSAT.eval_clause a c (width c hc)]

theorem decode_models {f out : CNF Nat} (hit : decode f = some out) (a : Nat → Bool) :
    f.eval a = true ↔ out.evalOne a = true := by
  unfold decode at hit
  dsimp only at hit
  split at hit
  · rename_i yes
    obtain ⟨shape,back⟩ := Bool.and_eq_true_iff.mp yes
    obtain rfl := (Option.some.inj hit).symm
    have same := congrArg (fun q : CNF Nat => q.eval a = true) (beq_iff_eq.mp back).symm
    exact (Iff.of_eq same).trans
      (pack_models (fun r hr => ((EUThreeSAT.syntaxCheck_iff _).mp shape r hr).1) a)
  · simp at hit

theorem decode_boundedSource (f : CNF Nat) :
    decode (boundedSource f) = some (toPositiveOneInExactThreeSATThree f) := by
  have shape := exactClauses_toPositiveOneInExactThreeSATThree f
  have pos := positive_toPositiveOneInExactThreeSATThree f
  have guardOK := (PositiveOneInExactThreeSAT.syntaxCheck_iff _).mpr ⟨shape,pos⟩
  rw [boundedSource,toEUThreeSAT,ite_eq_left guardOK]
  apply decode_pack shape
  exact fun r hr => List.all_eq_true.mpr (fun l hl => (OneSAT.positiveCheck_iff _).mp pos r hr l hl)

def read (f : CNF Nat) : Option (CNF Nat) := (unwire f).bind decode

theorem read_image (f : CNF Nat) :
    read (bare (boundedSource f)) = some (toPositiveOneInExactThreeSATThree f) := by
  simp [read,unwire_bare (boundedSource_shape f),decode_boundedSource]

theorem read_exact {f out : CNF Nat} (hit : read f = some out) :
    out.OneSatisfiable ↔ f.Satisfiable := by
  cases u : unwire f with
  | none => simp [read,u] at hit
  | some src =>
    have check : decode src = some out := by simpa [read,u] using hit
    exact (exists_congr (fun a => (decode_models check a).symm)).trans (unwire_exact u).2

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet


import Harness.Proofs.ToolsFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Layout Harness.Spec.Runtime
open _root_.JobChannel.Harness KernelRamfs
open _root_.JobChannel.Harness.Workspace (Inode Owner Request Attempt Op Edit)

variable {r : KernelRun} {k l j : Nat} {m m' : Ram} {s : Workspace.State}
  {x y : FsNames} {op : KernelOp} {i : Inode} {u : Slot} {e : Edit}
  {req : Request} {ops : List KernelOp} {init : Workspace.Initial}

structure SameFile (m m' : Ram) (u : Slot) : Prop where
  len : size m' u = size m u
  pages : ∀ j < size m u, byte m' u j = byte m u j

theorem SameFile.eq (h : SameFile m m' u) : contents m' u = contents m u := by
  apply List.ext_getElem
  · simp only [contents,List.length_ofFn,h.len]
  intro j _ hj
  simp only [contents,List.getElem_ofFn]
  rw [contents,List.length_ofFn] at hj
  exact h.pages _ hj

structure PageWrite (m m' : Ram) (u : Slot) (pos : Nat) (data : Bytes) : Prop where
  len : size m' u = max (size m u) (pos + data.length)
  before : ∀ j < pos, j < size m u → byte m' u j = byte m u j
  hole : ∀ j < pos, size m u ≤ j → byte m' u j = 0
  stored : ∀ j (hj : j < data.length), byte m' u (pos+j) = data[j]
  after : ∀ j < size m u, pos + data.length ≤ j → byte m' u j = byte m u j

theorem PageWrite.get {pos : Nat} {data : Bytes} (h : PageWrite m m' u pos data) (j : Nat) :
    (contents m' u)[j]? =
      if j < pos then (if size m u ≤ j then some 0 else (contents m u)[j]?)
      else if j < pos + data.length then data[j-pos]? else (contents m u)[j]? := by
  have sz : (contents m u).length = size m u := List.length_ofFn
  have sz' : (contents m' u).length = max (size m u) (pos + data.length) :=
    List.length_ofFn.trans h.len
  split
  · rename_i lt
    rw [List.getElem?_eq_getElem (by omega)]
    split
    · rename_i ge
      simp only [contents,List.getElem_ofFn,h.hole j lt ge]
    · rw [List.getElem?_eq_getElem (by omega)]
      simp only [contents,List.getElem_ofFn]
      exact congrArg some (h.before j lt (by omega))
  · split
    · rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)]
      simp only [contents,List.getElem_ofFn]
      have stored := h.stored (j-pos) (by omega)
      rw [Nat.add_sub_of_le (by omega)] at stored
      exact congrArg some stored
    · by_cases lt : j < size m u
      · rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)]
        simp only [contents,List.getElem_ofFn]
        exact congrArg some (h.after j lt (by omega))
      · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

def StorePages (m m' : Ram) (u : Slot) (i : Inode) : Edit → Prop
  | .keep => SameFile m m' u
  | .clear a => if i = a then size m' u = 0 else SameFile m m' u
  | .patch a pos data => if i = a then PageWrite m m' u pos data else SameFile m m' u

structure PageLog (m m' : Ram) (x y : FsNames) (clock : Nat) (e : Edit) : Prop where
  reused : ∀ i u, y.inode i = some u → inoId m' u < nextId m →
    x.inode i = some u ∧ inoId m' u = inoId m u ∧ StorePages m m' u i e
  new : ∀ i u, y.inode i = some u → nextId m ≤ inoId m' u →
    i = .created clock ∧ size m' u = 0

def Clocked (s : Workspace.State) (x : FsNames) :=
  ∀ n, s.clock ≤ n → s.files (.created n) = [] ∧ x.inode (.created n) = none

theorem PageLog.files (h : PageLog m m' x y s.clock e) (clock : Clocked s x)
    (target : ∀ a pos data, e = .patch a pos data → (x.inode a).isSome) :
    FileDelta m m' x y s e := by
  intro i u id
  by_cases old : inoId m' u < nextId m
  · obtain ⟨pre,same,pages⟩ := h.reused i u id old
    refine .inl ⟨pre,same,?_⟩
    intro j
    cases e with
    | keep => exact congrArg (fun b : Bytes => b[j]?) (SameFile.eq pages)
    | clear a =>
      rw [StorePages] at pages
      by_cases eq : i = a
      · rw [ite_eq_left eq] at pages
        simp [eq,contents,pages]
      · rw [ite_eq_right eq] at pages
        simp [eq,pages.eq]
    | patch a pos data =>
      rw [StorePages] at pages
      by_cases eq : i = a
      · rw [ite_eq_left eq] at pages
        exact (pages.get j).trans (by simp only [eq,ite_true])
      · rw [ite_eq_right eq] at pages
        simp [eq,pages.eq]
  · obtain ⟨rfl,empty⟩ := h.new i u id (by omega)
    obtain ⟨fresh,none⟩ := clock s.clock (Nat.le_refl _)
    refine .inr ⟨rfl,fresh,by omega,empty,?_⟩
    rintro a pos data eq rfl
    have bad := target _ _ _ eq
    rw [none] at bad
    contradiction

theorem PageLog.clock (h : PageLog m m' x y s.clock (Workspace.observe s req).edit)
    (clock : Clocked s x)
    (target : ∀ a pos data, (Workspace.observe s req).edit = .patch a pos data → (x.inode a).isSome) :
    Clocked (Workspace.step s req) y := by
  intro n later
  change s.clock+1 ≤ n at later
  obtain ⟨empty,none⟩ := clock n (by omega)
  constructor
  · change Workspace.applyEdit s.files (Workspace.observe s req).edit (.created n) = []
    cases eq : (Workspace.observe s req).edit with
    | keep => exact empty
    | clear a => simp [Workspace.applyEdit,Workspace.put,empty]
    | patch a pos data =>
      have ne : Inode.created n ≠ a := by
        rintro rfl
        have bad := target _ _ _ eq
        rw [none] at bad
        contradiction
      simp [Workspace.applyEdit,Workspace.put,ne,empty]
  · cases id : y.inode (.created n) with
    | none => rfl
    | some u =>
      by_cases old : inoId m' u < nextId m
      · have clash := (h.reused _ _ id old).1
        rw [none] at clash
        contradiction
      · have eq := (h.new _ _ id (by omega)).1
        cases eq; omega

end JobChannel.HTTPS.Agent.ToolsShared

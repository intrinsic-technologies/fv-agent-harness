import Harness.Proofs.RamfsName

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace RamfsMut
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Channel
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}

open Code
variable {v : View}

variable {slot : Fin 16} {m m' : Ram} {i : Slot}

def Payload (m m' : Ram) (i : Slot) :=
  ident m' i = ident m i ∧ ∀ j < 2048, block m' i j = block m i j

def Entire (m m' : Ram) (i : Slot) :=
  sameArea m m' (node i).toNat ((node i).toNat + 8296)

theorem Agrees.entire (h : Agrees m m') (i : Slot) : Entire m m' i := by
  have := node_val i; have := i.isLt
  exact restrictArea h _ _ (by omega) (by omega)

theorem Entire.payload (h : Entire m m' i) : Payload m m' i := by
  have := node_val i; have := i.isLt
  refine ⟨sameArea.load h _ 64 (by omega) (by omega) (by omega),?_⟩
  intro j hj
  have := bpVal i j hj
  exact sameArea.load h (blockPtr i j) 32 (by omega) (by omega) (by omega)

theorem Payload.trans {x : Ram} (h : Payload m m' i) (a : Payload m' x i) : Payload m x i :=
  ⟨a.1.trans h.1,fun j hj => (a.2 j hj).trans (h.2 j hj)⟩

def Replaced (r : KernelRun) (k : Nat) (root sp : Word) (src : Slot) (m : Ram) :=
  Agrees (r.state k).cpu.external m ∨
  ∃ j, src ≠ j ∧ Removed (r.state k).cpu.external m j ∧
    ∃ a b, k ≤ a ∧ field (r.state a).cpu.external j 28 = 0 ∧
      RamfsInodePutCb r a b root 0x204cd7 (down sp 64) j

def ResolvedPair (r : KernelRun) (k : Nat) (root sp : Word) (i par : Slot) :=
  ∃ a, k ≤ a ∧ Reached r a root 0x204b23 ∧
    memLoad (r.state a).cpu.external (down sp 52) 32 = ix i ∧
    memLoad (r.state a).cpu.external (down sp 48) 32 = ix par

def Renamed (r : KernelRun) (k : Nat) (root sp : Word) (m : Ram) :=
  ∃ i par, ResolvedPair r k root sp i par ∧ Payload (r.state k).cpu.external m i ∧
    (Agrees (r.state k).cpu.external m ∨
      ∃ t, Replaced r k root sp i t ∧ field m i 24 = ix par ∧ nameCopy t m secondName (label i) ∧
        ∀ j, i ≠ j → Entire t m j)

theorem renameEffect {t w : Ram} {par : Slot}
    (srcPair : ResolvedPair r k root sp i par)
    (base : Payload (r.state k).cpu.external m i) (dst : Replaced r k root sp i m)
    (write : t = memStore m (node i + num 24) (ix par))
    (fr : NameFrame t w i) (copy : nameCopy t w secondName (label i)) (eq : Agrees w m') :
    Renamed r k root sp m' := by
  subst t
  have := i.isLt; have := node_val i
  have := field_val i 24 (by decide)
  have payload : Payload m w i := by
    constructor
    · unfold ident
      rw [fr.1.load _ _ (by omega) (by omega) (by omega),awayLoad (by omega) (by omega) (by omega)]
    intro j hj; have := bpVal i j hj
    change memLoad w (blockPtr i j) 32 = memLoad m (blockPtr i j) 32
    rw [fr.2.load _ _ (by omega) (by omega) (by decide),awayLoad (by omega) (by omega) (by omega)]
  refine ⟨i,par,srcPair,(base.trans payload).trans (eq.entire i).payload,.inr ⟨m,dst,?_,?_,?_⟩⟩
  · rw [eq.refs i 24 (by decide)]
    unfold field
    rw [fr.1.load _ _ (by omega) (by omega) (by omega)]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  · have src (j : Nat) (hj : j ≤ 60) :
        memLoad (memStore m (node i + num 24) (ix par)) (secondName + num j) 8 =
        memLoad m (secondName + num j) 8 := by
      have := srcVal j hj; exact awayLoad (by omega) (by omega) (by omega)
    have dst' (j : Nat) (hj : j ≤ 60) :
        memLoad m' (label i + num j) 8 = memLoad w (label i + num j) 8 := by
      have := nameVal i j hj
      exact sameArea.load eq (nameAt i j) 8 (by omega) (by omega) (by decide)
    obtain ⟨n,lim,stop,end',bytes⟩ := copy
    rw [src n lim] at stop
    refine ⟨n,lim,stop,(dst' n lim).trans end',?_⟩
    intro j hj
    rw [dst' j (by omega),←src j (by omega)]; exact bytes j hj
  · intro j ne
    have := j.isLt; have := node_val j
    refine sameArea.trans (sameArea.trans (sameArea.store (x := node i + num 24) (z := ix par) (by omega) (by have := refsApart ne; omega)) ?_)
      (eq.entire j)
    rcases refsApart ne with h|h
    · exact restrictArea fr.2 _ _ (by omega) (by omega)
    exact restrictArea fr.1 _ _ (by omega) (by omega)

theorem renameReject (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x204b0e)
    (ptr : v.g 4 = down sp 56) (saved : frameRename r k sp ret v.ram)
    (r13 : v.g 13 = reg (stage r k) 13)
    (x : Word) (ax : v.g 0 = x) (neg : x.msb = true) :
    Mutation r k root ret sp slot false (Renamed r k root sp) := by
  obtain ⟨u,res,eq⟩ := renameFinish o room low s pc ptr saved (by
      intro j cal ne bad
      rw [callee_saved_mem] at cal
      rcases cal with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | contradiction | exact False.elim (bad (by decide)) | exact r13)
  exact mutDone res (.inl (ax.symm ▸ neg))

theorem renameCommit (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x204d0c)
    (ptr : v.g 4 = down sp 56) (saved : frameRename r k sp ret v.ram)
    (r13 : v.g 13 = reg (stage r k) 13)
    (effect : ∀ t, Agrees v.ram t → (Renamed r k root sp) t) :
    Mutation r k root ret sp slot false (Renamed r k root sp) := by
  have s := s.next o i204d0c pc trivial
  have s := s.castReg 0 (0) (xorLow (v.g 0))
  have s := s.next o i204d0e rfl trivial
  obtain ⟨u,res,eq⟩ := renameFinish o room low s rfl ptr saved (by
      intro j cal ne bad
      rw [callee_saved_mem] at cal
      rcases cal with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | contradiction | exact False.elim (bad (by decide)) | exact r13)
  exact mutDone res (.inr ⟨rfl,effect _ (fun x _ hx => eq x (by omega))⟩)

theorem renameApply (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x204cd7)
    (ptr : v.g 4 = down sp 56) (saved : frameRename r k sp ret v.ram)
    (r13 : v.g 13 = reg (stage r k) 13)
    (i par : Slot) (srcPair : ResolvedPair r k root sp i par)
    (r14 : v.g 14 = num par.val) (r15 : v.g 15 = stride i)
    (base : Payload (r.state k).cpu.external v.ram i) (dst : Replaced r k root sp i v.ram) :
    Mutation r k root ret sp slot false (Renamed r k root sp) := by
  have vr := s.room room
  have s := s.castReg 15 (stride i) r15
  have s := s.castReg 14 (num par.val) r14
  have s := s.next o i204cd7 pc (writeAt s room i 24 4 (by decide))
  let t := memStore v.ram (node i + num 24) (ix par)
  have s := s.castRam t (by
    change memStore v.ram (stride i + 0x222af8) ((num par.val).setWidth 32) = _
    rw [show stride i + 0x222af8 = node i + num 24 from stride_field i 24 (by decide),idx32])
  have s := s.next o i204cde rfl trivial
  obtain ⟨_,w,a,pc,f,copy,st,r13'⟩ :=
    renameCopy (i := i) (m := t) (j := 0) o room 60 rfl (by decide) s rfl (xorLow (v.g 0)) rfl
      ⟨⟨.refl _ _ _,.refl _ _ _⟩,by intro j hj; omega⟩
  have := node_val i; have := i.isLt; have := field_val i 24 (by decide)
  unfold frameRename at saved
  have frame : frameRename r k sp ret w.ram := by
    have sv : frameRename r k sp ret t := saved.fs vr (by simp) (by omega)
    unfold frameRename at sv
    apply sv.move
    intro j hj
    simp only [List.length_cons,List.length_nil] at hj
    have c := room.cell (8*j) (by omega)
    exact f.2.load _ 64 (by have := c.lo; omega) c.hi (by decide)
  exact renameCommit o room low a pc (st.trans ptr) frame (r13'.trans r13)
    (fun _ eq => renameEffect (par := par) srcPair base dst rfl f copy eq)

theorem renamePut (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x204cc4)
    (ptr : v.g 4 = down sp 56) (saved : frameRename r k sp ret v.ram)
    (r13 : v.g 13 = reg (stage r k) 13)
    (same : Agrees (r.state k).cpu.external v.ram) (put : PutABI r root)
    (i par j : Slot) (srcPair : ResolvedPair r k root sp i par)
    (ne : i ≠ j) (r14 : v.g 14 = num par.val) (r15 : v.g 15 = stride i)
    (bx : v.g 3 = num j.val) (r12 : v.g 12 = stride j) :
    Mutation r k root ret sp slot false (Renamed r k root sp) := by
  have vr := s.room room
  have s := s.castReg 12 (stride j) r12
  have s := s.next o i204cc4 pc (writeAt s room j 24 8 (by decide))
  let m1 := memStore v.ram (node j + num 24) (0#64)
  have s := s.castRam m1 (detachNode v.ram j)
  have s := s.next o i204cd0 rfl trivial
  have := node_val j; have := j.isLt; have := field_val j 24 (by decide)
  have := node_val i; have := i.isLt; have := refsApart ne
  unfold frameRename at saved
  have saved := saved.fs vr (by simp) (p := node j + num 24) (b := 0#64) (detachBound j)
  have fr := saved.localStore (s.room room) (d := 64) (b := 0x204cd7#64) (by decide) (by simp)
  have c := s.pushSlot room i204cd2 o rfl 0x204cd7 0x2032e0 56 (by decide) ptr id rfl
  have call := c.caller room 0x2032e0 0x204cd7 64 (by decide) (by decide) rfl rfl
    (memLoad_memStore _ _ (by decide) (by decide) _)
  obtain ⟨u,z⟩ := put _ _ _ j call c.map (c.tables room) (by
    rw [lo,c.model.regs]; change (((v.g 3).setWidth 32).setWidth 64).setWidth 32 = _
    rw [bx,lo_of_setWidth64,idx32])
  have a := c.skip room z.result (by decide) (putArea _ _)
  have keep := c.keepFrame room z.result (by decide) (putArea _ _).low fr (by simp)
  obtain ⟨before,h⟩ := putLinks (m := v.ram) room (by decide) c rfl z
  have intact : Entire v.ram (r.state u).cpu.external i := by
    have st := room.cell 64 (by decide)
    refine sameArea.trans (sameArea.trans (sameArea.store (by omega) (by omega))
      (sameArea.store (x := down sp 64) st.hi (.inr (by have := st.lo; omega)))) (c.sameArea z.result.flow (by omega) ?_)
    intro x lo hi
    rintro (⟨l,_⟩|⟨_,f⟩)
    · omega
    have := putFootprint f; unfold nodeZone at this; omega
  exact renameApply o room low a rfl (z.result.rsp.trans (down_add sp 56 8)) keep
    ((c.pres z.result 13 (by decide)).trans r13) i par srcPair
    ((c.pres z.result 14 (by decide)).trans r14) ((c.pres z.result 15 (by decide)).trans r15)
    ((same.entire i).payload.trans intact.payload)
    (.inr ⟨j,ne,⟨h.1,h.2.trans (same.refs j 32 (by decide))⟩,_,u,c.flow.order,before,z⟩)

theorem renameCheckChildren (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x204c91)
    (ptr : v.g 4 = down sp 56) (saved : frameRename r k sp ret v.ram)
    (r13 : v.g 13 = reg (stage r k) 13)
    (same : Agrees (r.state k).cpu.external v.ram) (put : PutABI r root) (children : ChildrenABI r root)
    (i par j : Slot) (srcPair : ResolvedPair r k root sp i par)
    (ne : i ≠ j) (r14 : v.g 14 = num par.val) (r15 : v.g 15 = stride i)
    (bx : v.g 3 = num j.val) :
    Mutation r k root ret sp slot false (Renamed r k root sp) := by
  have vr := s.room room
  have s := s.castReg 3 (num j.val) bx
  have s := s.next o i204c91 pc trivial
  have s := s.castReg 12 (stride j) rfl
  have s := s.next o i204c98 rfl trivial
  have s := s.next o i204c9d rfl (readAt s room j 16 4 (by decide))
  have s := s.next o i204ca5 rfl trivial
  obtain ⟨s,h⟩ := s.fork o i204caa rfl rfl 0x204cc4 0x204cac true (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact renamePut o room low s pc ptr saved r13 same put i par j srcPair ne r14 r15 rfl rfl
  have s := s.next o i204cac pc trivial
  unfold frameRename at saved
  have fr := saved.localStore vr (d := 64) (b := 0x204cb3#64) (by decide) (by simp)
  have c := s.pushSlot room i204cae o rfl 0x204cb3 0x204900 56 (by decide) ptr id rfl
  have call := c.caller room 0x204900 0x204cb3 64 (by decide) (by decide) rfl rfl
    (memLoad_memStore _ _ (by decide) (by decide) _)
  obtain ⟨u,z⟩ := children _ _ _ call c.map (c.tables room) (by
    rw [lo,c.model.regs]; change ((((num j.val).setWidth 32).setWidth 64).setWidth 32).toNat < _
    rw [lo_of_setWidth64,idx32,ix_val]; exact j.isLt)
  have s := c.skip room z.result (by decide) (by intro _ e; contradiction)
  have keep := c.keepFrame room z.result (by decide) (by intro _ e; contradiction) fr (by simp)
  have a : Agrees (r.state k).cpu.external (r.state u).cpu.external := by
    refine sameArea.trans (sameArea.trans same
      (restrictArea (stackSame (b := 0x204cb3#64) room 64 (by decide) (by decide)) _ _ (by decide) (by decide)))
      (c.sameArea z.result.flow (by decide) ?_)
    intro x lo hi
    rintro (⟨lt,_⟩|bad)
    · omega
    contradiction
  have st := z.result.rsp.trans (down_add sp 56 8)
  have r13' := (c.pres z.result 13 (by decide)).trans r13
  have s := s.next o i204cb3 rfl trivial
  have s := s.next o i204cb5 rfl trivial
  have s := s.next o i204cbc rfl trivial
  obtain ⟨s,h⟩ := s.fork o i204cbe rfl rfl 0x204b0e 0x204cc4 true (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact renameReject o room low s pc st keep r13' 0xffffffffffffffd9 rfl (by decide)
  exact renamePut o room low s pc st keep r13' a put i par j srcPair ne
    ((c.pres z.result 14 (by decide)).trans r14) ((c.pres z.result 15 (by decide)).trans r15)
    (c.pres z.result 3 (by decide)) (c.pres z.result 12 (by decide))

theorem renameFile (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x204c6c)
    (ptr : v.g 4 = down sp 56) (saved : frameRename r k sp ret v.ram)
    (r13 : v.g 13 = reg (stage r k) 13)
    (same : Agrees (r.state k).cpu.external v.ram) (put : PutABI r root) (children : ChildrenABI r root)
    (i par j : Slot) (srcPair : ResolvedPair r k root sp i par)
    (ne : i ≠ j) (r14 : v.g 14 = num par.val) (r15 : v.g 15 = stride i)
    (bx : v.g 3 = num j.val) :
    Mutation r k root ret sp slot false (Renamed r k root sp) := by
  have s := s.castReg 3 (num j.val) bx
  have s := s.next o i204c6c pc trivial
  have s := s.castReg 0 (stride j) rfl
  have s := s.next o i204c73 rfl trivial
  have s := s.next o i204c78 rfl (readAt s room j 16 4 (by decide))
  have s := s.next o i204c7e rfl trivial
  have s := s.next o i204c85 rfl trivial
  obtain ⟨s,h⟩ := s.fork o i204c8b rfl rfl 0x204b0e 0x204c91 false (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact renameReject o room low s pc ptr saved r13 eisdir rfl (by decide)
  exact renameCheckChildren o room low s pc ptr saved r13 same put children i par j srcPair ne r14 r15 rfl

theorem renameExisting (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x204c37)
    (ptr : v.g 4 = down sp 56) (saved : frameRename r k sp ret v.ram)
    (r13 : v.g 13 = reg (stage r k) 13)
    (same : Agrees (r.state k).cpu.external v.ram) (put : PutABI r root) (children : ChildrenABI r root)
    (i par j : Slot) (srcPair : ResolvedPair r k root sp i par)
    (ne : i ≠ j) (r14 : v.g 14 = num par.val) (r15 : v.g 15 = stride i)
    (bx : v.g 3 = num j.val) :
    Mutation r k root ret sp slot false (Renamed r k root sp) := by
  have s := s.castReg 3 (num j.val) bx
  have s := s.next o i204c37 pc trivial
  obtain ⟨s,h⟩ := s.fork o i204c3d rfl rfl 0x204c6c 0x204c3f true (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact renameFile o room low s pc ptr saved r13 same put children i par j srcPair ne r14 r15 rfl
  have s := s.next o i204c3f pc trivial
  have s := s.castReg 0 (stride j) rfl
  have s := s.next o i204c46 rfl trivial
  have s := s.next o i204c4b rfl (readAt s room j 16 4 (by decide))
  have s := s.next o i204c51 rfl trivial
  have s := s.next o i204c58 rfl trivial
  obtain ⟨s,h⟩ := s.fork o i204c5e rfl rfl 0x204b0e 0x204c64 true (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact renameReject o room low s pc ptr saved r13 enotdir rfl (by decide)
  have s := s.next o i204c64 pc trivial
  obtain ⟨s,h⟩ := s.fork o i204c6a rfl rfl 0x204c91 0x204c6c false (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact renameCheckChildren o room low s pc ptr saved r13 same put children i par j srcPair ne r14 r15 rfl
  · exact renameFile o room low s pc ptr saved r13 same put children i par j srcPair ne r14 r15 rfl

theorem renameTarget (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x204c2e)
    (ptr : v.g 4 = down sp 56) (saved : frameRename r k sp ret v.ram)
    (r13 : v.g 13 = reg (stage r k) 13)
    (same : Agrees (r.state k).cpu.external v.ram) (put : PutABI r root) (children : ChildrenABI r root)
    (i par : Slot) (srcPair : ResolvedPair r k root sp i par)
    (r14 : v.g 14 = num par.val) (r15 : v.g 15 = stride i)
    (x : U32) (bx : v.g 3 = x.setWidth 64) (ne : ix i ≠ x)
    (valid : x = 0xffffffff ∨ x.toNat < 256) :
    Mutation r k root ret sp slot false (Renamed r k root sp) := by

  have s := s.castReg 3 (x.setWidth 64) bx
  have s := s.next o i204c2e pc trivial
  have s := s.next o i204c31 rfl rfl
  have p := s.branch (if x = 0xffffffff then 0x204cd7 else 0x204c37) (by
    change (if condHolds 4 (cmpSpec ((x.setWidth 64).setWidth 32) 0xffffffff) then 0x204cd7 else 0x204c37) = _
    simp only [lo_of_setWidth64,condHolds_4,cmpSpec_ZF,beq_iff_eq])
  by_cases miss : x = 0xffffffff
  · exact renameApply o room low s (p.trans (ite_eq_left miss)) ptr saved r13 i par srcPair r14 r15
      (same.entire i).payload (.inl same)
  obtain ⟨j,e⟩ := asSlot (valid.resolve_left miss)
  exact renameExisting o room low s (p.trans (ite_eq_right miss)) ptr saved r13 same put children i par j srcPair
    (fun h => ne ((congrArg ix h).trans e.symm)) r14 r15 ((congrArg (BitVec.setWidth 64) e).trans (ix_ext j))

end RamfsMut
end JobChannel.HTTPS.Agent.Low

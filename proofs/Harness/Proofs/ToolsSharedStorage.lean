import Harness.Proofs.ToolsSharedRead
import Harness.Proofs.RamfsModel
import Harness.Proofs.HybridLeafMath
import Harness.Proofs.PipeJournalWords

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

open Low (Word)
open Low.Transfer (ramReadU64_eq_memLoad)

theorem slotSize (m : Ram) (i : Slot) : size m i = Low.Ramfs.fileSize m i := by
  rw [size,ramReadU64_eq_memLoad]; rfl

theorem generation (m : Ram) (i : Slot) : inoId m i = (Low.Ramfs.generation m i).toNat := by
  rw [inoId,ramReadU64_eq_memLoad]; rfl

theorem slotByte (h : RamfsConcreteInv m) (i : Slot) (j : Nat) :
    byte m i j = Low.Ramfs.ramfsByte m i j := by
  have base : Low.Ramfs.pool m = c6iMetalLayout.ramfsPool.base := by
    rw [← h.layout.1,ramReadU64_eq_memLoad]; rfl
  have number : block m i (j/PAGE_SIZE) = Low.Ramfs.blockNo m i (j/4096) := by
    rw [block,Pipes.bits]; rfl
  simp only [byte,number,Low.Ramfs.ramfsByte,Low.Ramfs.physical,Low.Ramfs.blockAddr,base]
  rfl

theorem slotContents (h : RamfsConcreteInv m) (i : Slot) :
    contents m i = Low.Ramfs.inodeBytes m i := by
  apply List.ext_getElem
  · rw [contents,List.length_ofFn,slotSize,Low.Ramfs.inodeBytes_length]
  intro j _ _
  simp only [contents,Low.Ramfs.inodeBytes,List.getElem_ofFn,slotByte h]

structure ReadCopy (r : KernelRun) (k : Nat) (op : KernelOp) (fd n : Nat)
    (f : Fin 32) (o : Fin 128) (u : Slot) : Prop where
  source : op.source = some u
  number : f.val = fd
  descriptor : FileFd (fsRam r k) op.caller f o
  regular : kind (fsRam r k) o = 1
  object : obj (fsRam r k) o = u.val
  access : flags (fsRam r k) o % 4 ≠ 1
  length : amount r op = Low.Ramfs.readLen (fsRam r k) u (offset (fsRam r k) o) (min n chunkMax)
  range : 0 < amount r op → 2^32 ≤ (r.state op.entry).cpu.GPR[6].toNat ∧
    (r.state op.entry).cpu.GPR[6].toNat + amount r op ≤ 2^32 + 2^26
  pages : Low.Ramfs.ReadPages (fsRam r k) (fsRam r op.finish) u (op.buffer r)
    (offset (fsRam r k) o) 0 (amount r op)

theorem ReadCopy.user {fd n : Nat} {f : Fin 32} {o : Fin 128}
    (inv : RamfsConcreteInv (fsRam r k)) (h : ReadCopy r k op fd n f o u) :
    FileRead r k op fd n f o u := by
  refine ⟨h.source,h.number,h.descriptor,h.regular,h.object,h.access,by rw [slotSize]; exact h.length,?_⟩
  intro j hj
  rw [List.length_ofFn] at hj
  obtain ⟨lo,hi⟩ := h.range (by omega)
  refine ⟨lo,by omega,?_⟩
  rw [List.getElem_ofFn,slotByte inv]
  have atByte := h.pages.byte j hj
  rw [Nat.zero_add] at atByte
  exact atByte

def KernelCopy (r : KernelRun) (k : Nat) (op : KernelOp) :=
  match op.applied with
  | some (.read fd n) => ∃ f o u, ReadCopy r k op fd n f o u
  | some (.exec path _) => ∃ u, op.source = some u ∧ AtPath (fsRam r k) path u
  | _ => op.source = none

theorem KernelCopy.transfer (inv : RamfsConcreteInv (fsRam r k))
    (h : KernelCopy r k op) : TransferAt r k op := by
  unfold KernelCopy at h
  unfold TransferAt
  cases eq : op.applied <;> rw [eq] at h <;> first | exact h | skip
  rename_i act
  cases act <;> try exact h
  obtain ⟨f,o,u,rd⟩ := h
  exact ⟨f,o,u,rd.user inv⟩

structure DiskWrite (m m' : Ram) (u : Slot) (src : Nat → Word) (pos : Nat) (data : Bytes) : Prop where
  inv : Low.Ramfs.RamfsInvariants m
  write : Low.Ramfs.WritePages m m' u src pos data.length
  payload : ∀ j (hj : j < data.length), PhysicalMemory.read m (src j) = some data[j]

variable {src : Nat → Word} {pos : Nat} {data : Bytes}

theorem DiskWrite.patch (pre : RamfsConcreteInv m) (post : RamfsConcreteInv m')
    (h : DiskWrite m m' u src pos data) : PageWrite m m' u pos data := by
  obtain ⟨written,_,_⟩ := h.write.byte_spec h.inv
  simp only [← slotSize,← slotByte pre,← slotByte post] at written
  refine ⟨by rw [slotSize,slotSize]; exact h.write.endPos,?_,?_,?_,?_⟩
  · intro j lt inside
    rw [written j (by omega),ite_eq_left lt,ite_eq_right (by omega)]
  · intro j lt hole
    rw [written j (by omega),ite_eq_left lt,ite_eq_left hole]
  · intro j lt
    rw [written _ (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      Nat.add_sub_cancel_left,ramReadByte,h.payload j lt]
    rfl
  · intro j inside ge
    rw [written j (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem DiskWrite.away {v : Slot} (pre : RamfsConcreteInv m) (post : RamfsConcreteInv m')
    (h : DiskWrite m m' u src pos data) (ne : v ≠ u) : SameFile m m' v := by
  refine ⟨by rw [slotSize,slotSize]; exact h.write.otherSize _ ne,?_⟩
  intro j lt
  rw [slotSize] at lt
  rw [slotByte pre,slotByte post]
  exact (h.write.byte_spec h.inv).2.1 _ ne j (Nat.lt_of_lt_of_le lt (h.inv.size v))

theorem DiskWrite.log (pre : RamfsConcreteInv m) (post : RamfsConcreteInv m')
    (tabs : TableAt m s.table x) (id : x.inode i = some u)
    (same : y.inode = x.inode) (h : DiskWrite m m' u src pos data) :
    PageLog m m' x y s.clock (.patch i pos data) := by
  have gen (v : Slot) : inoId m' v = inoId m v := by rw [generation,generation,h.write.ids]
  refine ⟨?_,?_⟩
  · intro a v name _
    rw [same] at name
    refine ⟨name,gen _,?_⟩
    rw [StorePages]
    split
    · rename_i eq
      subst a
      cases Option.some.inj (id.symm.trans name)
      exact h.patch pre post
    · rename_i ne
      apply h.away pre post
      rintro rfl
      exact ne (tabs.inodeIds _ _ _ name id)
  · intro a v name newer
    rw [same] at name
    rw [gen] at newer
    have lt := (pre.live _ (tabs.metadata _ _ name).1).1
    omega

def DiskChange (r : KernelRun) (k : Nat) (op : KernelOp) (s : Workspace.State)
    (x y : FsNames) : Edit → Prop
  | .patch i pos data => ∃ u, x.inode i = some u ∧ y.inode = x.inode ∧
      DiskWrite (fsRam r k) (fsRam r op.finish) u (op.buffer r) pos data
  | other => PageLog (fsRam r k) (fsRam r op.finish) x y s.clock other

theorem DiskChange.log (rep : RepresentsFs (fsRam r k) s x)
    (inv : RamfsConcreteInv (fsRam r op.finish)) (h : DiskChange r k op s x y e) :
    PageLog (fsRam r k) (fsRam r op.finish) x y s.clock e := by
  cases e <;> try exact h
  obtain ⟨_,id,same,write⟩ := h
  exact write.log rep.inv inv rep.table id same

end JobChannel.HTTPS.Agent.ToolsShared

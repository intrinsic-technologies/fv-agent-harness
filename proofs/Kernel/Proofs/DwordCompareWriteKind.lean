import Kernel.Proofs.DwordCompareWriteLookup
import Kernel.Proofs.DwordCompareWriteFile
import Kernel.Proofs.PrepQuietReadKind

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.Direct.FsRun.Create
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {k : Fin 128}

def count (v : Addr) := min v.toNat 4096

theorem clamp (pc : x.pc = 0x202772) :
    Cert 3 x (fun y => y.pc = 0x202782 ∧ y.regs[3] = bump (count x.regs[1]) ∧
      KeepsRegs [3] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip202772 with []
  slot_step ip202779 with []
  slot_step ip20277e with []
  refine .done ⟨rfl,?_,?_,rfl⟩
  · rw [Vector.getElem_set_self]
    exact SysRead.cmov_min x.regs[1] 4096
  intro j hj free
  have ne : 3 ≠ j := fun e => free (by simp [e])
  simp [ne]

structure Kind (x : View) (k : Fin 128) (y : View) : Prop where
  pc : y.pc = if ofKind x.ram k.val = 1 then 0x2027e1 else 0x202792
  si : y.regs[6].setWidth 32 = ofKind x.ram k.val
  ax : y.regs[0] = ebadf
  keep : KeepsRegs [0,6] x.regs y.regs
  ram : y.ram = x.ram

theorem loadKind (pc : x.pc = 0x202782) (ptr : x.regs[14] = ofileAddr k.val) :
    Cert 4 x (Kind x k) := by
  apply Cert.atPc pc
  slot_step ip202782 with [Direct.RandomRun.load32X,ptr]
  · exact ((row k).sub 4 4 (by decide)).mono fun _ => Workspace.input
  slot_step ip202786 with []
  slot_step ip20278d with []
  refine Cert.jcc ip202790 0x2027e1 0x202792 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,by simp [ofKind],by simp [ebadf],?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_je,beq_iff_eq]
    rfl
  intro j hj free
  simp at free
  simp [Ne.symm free.1,Ne.symm free.2]

theorem testPipe (pc : x.pc = 0x202792) :
    Cert 2 x (Branch x (if x.regs[6].setWidth 32 = 4 then 0x20279b else 0x2028b9)) := by
  apply Cert.atPc pc
  slot_step ip202792 with []
  refine Cert.jcc32 ip202795 0x2028b9 0x20279b (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
  rfl

def dest (v : BitVec 32) : Addr :=
  if v = 1 then 0x2027e1 else if v = 4 then 0x20279b else 0x2028b9

def kindSteps (v : BitVec 32) : Nat := if v = 1 then 4 else 6

theorem classify (pc : x.pc = 0x202782) (ptr : x.regs[14] = ofileAddr k.val) :
    Cert (kindSteps (ofKind x.ram k.val)) x (fun y =>
      y.pc = dest (ofKind x.ram k.val) ∧ y.regs[0] = ebadf ∧
      KeepsRegs [0,6] x.regs y.regs ∧ y.ram = x.ram) := by
  unfold kindSteps dest
  by_cases file : ofKind x.ram k.val = 1
  · rw [ite_eq_left file,ite_eq_left file]
    exact (loadKind pc ptr).weaken fun _ h =>
      ⟨h.pc.trans (ite_eq_left file),h.ax,h.keep,h.ram⟩
  rw [ite_eq_right file,ite_eq_right file]
  refine Cert.bind (m := 2) (loadKind pc ptr) ?_
  intro y h
  refine (testPipe (h.pc.trans (ite_eq_right file))).weaken ?_
  intro z q
  exact ⟨by rw [q.pc,h.si],by rw [q.regs,h.ax],fun j hj f => by rw [q.regs,h.keep j hj f],
    q.ram.trans h.ram⟩

structure Selected (x : View) (k : Fin 128) (y : View) : Prop where
  pc : y.pc = dest (ofKind x.ram k.val)
  ax : y.regs[0] = ebadf
  bx : y.regs[3] = bump (count x.regs[1])
  ptr : y.regs[14] = ofileAddr k.val
  keep : KeepsRegs [0,3,6] x.regs y.regs
  ram : y.ram = x.ram

theorem select (pc : x.pc = 0x202772) (ptr : x.regs[14] = ofileAddr k.val) :
    Cert (3 + kindSteps (ofKind x.ram k.val)) x (Selected x k) := by
  refine Cert.bind (clamp pc) ?_
  rintro y ⟨ip,bx,keep,ram⟩
  have addr := (keep 14 (by decide) (by decide)).trans ptr
  have c := classify (k := k) ip addr
  rw [ram] at c
  refine c.weaken ?_
  rintro z ⟨atDest,ax,regs,mem⟩
  refine ⟨atDest,ax,(regs 3 (by decide) (by decide)).trans bx,
    (regs 14 (by decide) (by decide)).trans addr,?_,mem⟩
  intro j hj free
  exact (regs j hj (by simp at free ⊢; omega)).trans (keep j hj (by simp at free ⊢; omega))

theorem pipeScale (v : BitVec 32) : v.setWidth 64 * 0x1018#64 = delta v.toNat := by
  have e : v.setWidth 64 = bump v.toNat := by rw [bump,BitVec.ofNat_toNat]
  rw [e,scale_pipe]

theorem pipeStart (pc : x.pc = 0x20279b) (ptr : x.regs[14] = ofileAddr k.val) :
    Cert 2 x (fun y => y.pc = 0x2027a6 ∧ y.regs[14] = delta (ofObj x.ram k.val).toNat ∧
      KeepsRegs [0,14] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip20279b with [Direct.RandomRun.load32X,ptr]
  · exact ((row k).sub 8 4 (by decide)).mono fun _ => Workspace.input
  slot_step ip20279f with [pipeScale]
  refine .done ⟨rfl,by simp [ofObj],?_,rfl⟩
  intro j hj free
  simp at free
  simp [Ne.symm free.1,Ne.symm free.2]

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write

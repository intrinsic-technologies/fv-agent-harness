import Kernel.Proofs.FamilyFilesChmodCall
import Kernel.Proofs.FamilyPathsResolveSearch
import Kernel.Proofs.WordCompareOpenMode

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoUid)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

structure ChmodExit (rs : Direct.ProcessRun.Regs) (m : Ram) (r : Addr) (z : View) : Prop where
  pc : z.pc = 0x204347
  sp : z.regs[4] = 0x123fef0
  stride : z.regs[15] = rs[15]
  value : z.regs[0] = r
  ram : z.ram = m

structure ChmodReturn (rs : Direct.ProcessRun.Regs) (m : Ram) (r : Addr) (z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  bx : z.regs[3] = rs[3]
  stride : z.regs[15] = rs[15]
  value : z.regs[0] = r
  ram : z.ram = m

variable {rs : Direct.ProcessRun.Regs} {m : Ram} {y z : View} {r : Addr} {n : Nat} {i : Fin 16}

theorem ChmodExit.finish (h : ChmodExit rs m r z) (saved : memLoad m 0x123ff00 64 = rs[3])
    (ret : memLoad m 0x123ff18 64 = 0x200cae) : Proof 5 z (ChmodReturn rs m r) := by
  have sp := h.sp
  have word : memLoad z.ram 0x123ff18 64 = 0x200cae := h.ram.symm ▸ ret
  have bx : memLoad z.ram 0x123ff00 64 = rs[3] := h.ram.symm ▸ saved
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ ip204347 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip20434b rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip20434c rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip20434e rfl sameMx) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ ip20434f rfl sameMx) 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · exact word
  apply AvoidCert.done
  exact ⟨rfl,by simp,by simpa using bx,by simpa using h.stride,by simpa using h.value,h.ram⟩

theorem chmodTest (pc : y.pc = 0x204342) :
    Proof 2 y (fun z => z.pc = (if y.regs[0] = 0 then 0x204358 else 0x204347) ∧
      z.regs = y.regs ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip204342 rfl sameMx) with []
  refine AvoidCert.jcc (stamp _ _ ip204345 rfl sameMx) 0x204358 0x204347
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store]
  rw [Direct.Form.test_equal]
  simp only [beq_iff_eq]
  rfl

theorem chmodFailed (h : ChmodResolved rs m y) (nz : y.regs[0] ≠ 0) :
    Proof 7 y (ChmodReturn rs y.ram y.regs[0]) := by
  apply AvoidCert.bind (k := 5) (chmodTest h.pc)
  rintro z ⟨pc,regs,ram⟩
  rw [ite_eq_right nz] at pc
  exact ChmodExit.finish ⟨pc,by rw [regs,h.sp],by rw [regs,h.stride],by rw [regs],ram⟩
    h.saved h.ret

structure ChmodInode (rs : Direct.ProcessRun.Regs) (m : Ram) (ino : BitVec 32)
    (z : View) : Prop where
  pc : z.pc = if ino = 0xffffffff then 0x2043a1 else 0x204365
  ax : z.regs[0] = ino.setWidth 64
  bx : z.regs[3] = rs[7]
  sp : z.regs[4] = 0x123fef0
  mode : z.regs[14] = rs[2]
  stride : z.regs[15] = rs[15]
  ram : z.ram = m

theorem chmodIndex (a : BitVec 32) :
    (if condHolds 4 (cmpSpec (a.setWidth 64) 0xffffffff) then (0x2043a1 : Addr) else 0x204365) =
      if a = 0xffffffff then 0x2043a1 else 0x204365 := by
  have iff : a.setWidth 64 = 0xffffffff ↔ a = 0xffffffff := by bv_omega
  simp only [Direct.PrepParams.cmp_je,beq_iff_eq,iff]

theorem chmodInode (h : ChmodResolved rs m y) (ok : y.regs[0] = 0) :
    Proof 6 y (ChmodInode rs y.ram (memLoad y.ram 0x123fefc 32)) := by
  apply AvoidCert.bind (k := 4) (chmodTest h.pc)
  rintro u ⟨pc,regs,ram⟩
  rw [ite_eq_left ok] at pc
  have bp : u.regs[5] = 0x123ff10 := by rw [regs,h.bp]
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip204358 rfl sameMx) with [bp]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ ip20435b rfl sameMx) with []
  slot_avoid_step (stamp _ _ ip204360 rfl sameMx) with []
  refine AvoidCert.jcc (stamp _ _ ip204363 rfl sameMx) 0x2043a1 0x204365
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,?_,?_,?_,?_,?_,ram⟩
  · simp only [StatusFlags.ofRFLAGS_store,ram]
    exact chmodIndex _
  · simp [ram]
  · simp [regs,h.bx]
  · simp [regs,h.sp]
  · simp [regs,h.mode]
  · simp [regs,h.stride]

theorem chmodMissing (h : ChmodInode rs m 0xffffffff y) :
    Proof 2 y (ChmodExit rs m 0xfffffffffffffffe) := by
  have pc : y.pc = 0x2043a1 := h.pc
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip2043a1 rfl sameMx) with []
  refine AvoidCert.jump (stamp _ _ ip2043a8 rfl sameMx) 0x204347 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  exact ⟨rfl,by simpa using h.sp,by simpa using h.stride,by simp,h.ram⟩

structure ChmodOwner (rs : Direct.ProcessRun.Regs) (m : Ram) (i : Fin 16) (n : Nat)
    (z : View) : Prop where
  pc : z.pc = if inoUid m n = memLoad m (fieldAddr i 700) 32 then 0x204381 else 0x204347
  ax : z.regs[0] = 0xffffffffffffffff
  cx : z.regs[1] = BitVec.ofNat 64 (8296*n)
  sp : z.regs[4] = 0x123fef0
  mode : z.regs[14] = rs[2]
  stride : z.regs[15] = rs[15]
  ram : z.ram = m

theorem chmodUid (a b : BitVec 32) :
    (if condHolds 5 (cmpSpec a b) then (0x204347 : Addr)
      else 0x204381) = if a = b then 0x204381 else 0x204347 := by
  rw [Direct.neq_branch]
  by_cases eq : a = b <;> simp [eq]

theorem chmodOwner (h : ChmodInode rs m (BitVec.ofNat 32 n) y) (proc : rs[7] = entryAddr i)
    (hn : n < 256) : Proof 5 y (ChmodOwner rs m i n) := by
  have ne : BitVec.ofNat 32 n ≠ 0xffffffff := by
    intro eq
    have := congrArg BitVec.toNat eq
    simp at this
    omega
  have pc := h.pc
  rw [ite_eq_right ne] at pc
  have bx := h.bx.trans proc
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip204365 rfl sameMx) with
    [h.ax,Direct.Form.mulImm32,Direct.Form.mul_value,Open.Mode.scale hn]
  slot_avoid_step (stamp _ _ ip20436c rfl sameMx) with [Resolve.uidEa]
  · exact ((FsRecovery.Inode.inode hn).sub 20 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ ip204372 rfl sameMx) with []
  slot_avoid_step (stamp _ _ ip204379 rfl sameMx) with
    [bx,Direct.Form.cmpRegMem32,Direct.DwordCompare.regMem,Direct.DwordCompare.loadFlags]
  · exact ProcessRun.proc_input i (off := 700) (n := 4) (by decide)
  refine AvoidCert.jcc (stamp _ _ ip20437f rfl sameMx) 0x204347 0x204381
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp,by simp,by simpa using h.sp,by simpa using h.mode,
    by simpa using h.stride,h.ram⟩
  simp only [StatusFlags.ofRFLAGS_store,h.ram]
  exact chmodUid (inoUid m n) (memLoad m (fieldAddr i 700) 32)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles

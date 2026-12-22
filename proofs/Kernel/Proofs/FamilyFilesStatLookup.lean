import Kernel.Proofs.FamilyFilesStatCall

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoUid)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.NetRun.Pid (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

structure StatExit (rs : Direct.ProcessRun.Regs) (m : Ram) (r : Addr) (z : View) : Prop where
  pc : z.pc = 0x204302
  sp : z.regs[4] = 0x123fed0
  stride : z.regs[15] = rs[15]
  value : z.regs[0] = r
  ram : z.ram = m

structure StatReturn (rs : Direct.ProcessRun.Regs) (m : Ram) (r : Addr) (z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  bx : z.regs[3] = rs[3]
  stride : z.regs[15] = rs[15]
  value : z.regs[0] = r
  ram : z.ram = m

variable {rs : Direct.ProcessRun.Regs} {m : Ram} {y z : View} {r : Addr} {n : Nat} {i : Fin 16}

theorem StatExit.finish (h : StatExit rs m r z) (saved : memLoad m 0x123ff00 64 = rs[3])
    (ret : memLoad m 0x123ff18 64 = 0x200cae) : Framed.Proof 5 z (StatReturn rs m r) := by
  have sp := h.sp
  have word : memLoad z.ram 0x123ff18 64 = 0x200cae := h.ram.symm ▸ ret
  have bx : memLoad z.ram 0x123ff00 64 = rs[3] := h.ram.symm ▸ saved
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ ip204302 rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip204306 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip204307 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip204309 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ ip20430a rfl sameMx rfl) 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · exact word
  apply AvoidCert.done
  exact ⟨rfl,by simp,by simpa using bx,by simpa using h.stride,by simpa using h.value,h.ram⟩

theorem statBranch (af : Bool) (v : Addr) :
    (if condHolds 5 (testSpec af v v) then (0x204302 : Addr) else 0x204287) =
      if v = 0 then 0x204287 else 0x204302 := by
  have test : condHolds 5 (testSpec af v v) = !(v == 0) := ProcessKill.test_nz af v
  simp only [test,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,ite_not]

theorem statTest (pc : y.pc = 0x204282) :
    Framed.Proof 2 y (fun z => z.pc = (if y.regs[0] = 0 then 0x204287 else 0x204302) ∧
      z.regs = y.regs ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip204282 rfl sameMx rfl) with []
  refine AvoidCert.jcc (stamp _ _ ip204285 rfl sameMx rfl) 0x204302 0x204287
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store]
  exact statBranch _ _

theorem statFailed (h : StatResolved rs m y) (nz : y.regs[0] ≠ 0) :
    Framed.Proof 7 y (StatReturn rs y.ram y.regs[0]) := by
  apply AvoidCert.bind (k := 5) (statTest h.pc)
  rintro z ⟨pc,regs,ram⟩
  rw [ite_eq_right nz] at pc
  exact StatExit.finish ⟨pc,by rw [regs,h.sp],by rw [regs,h.stride],by rw [regs],ram⟩
    h.saved h.ret

structure StatInode (rs : Direct.ProcessRun.Regs) (m : Ram) (ino : BitVec 32)
    (z : View) : Prop where
  pc : z.pc = if ino = 0xffffffff then 0x2042da else 0x204294
  ax : z.regs[0] = ino.setWidth 64
  bx : z.regs[3] = rs[2]
  bp : z.regs[5] = 0x123ff10
  sp : z.regs[4] = 0x123fed0
  caller : z.regs[14] = rs[7]
  stride : z.regs[15] = rs[15]
  ram : z.ram = m

theorem statIndex (a : BitVec 32) :
    (if condHolds 4 (cmpSpec (a.setWidth 64) 0xffffffff) then (0x2042da : Addr) else 0x204294) =
      if a = 0xffffffff then 0x2042da else 0x204294 := by
  have iff : a.setWidth 64 = 0xffffffff ↔ a = 0xffffffff := by bv_omega
  simp only [Direct.PrepParams.cmp_je,beq_iff_eq,iff]

theorem statInode (h : StatResolved rs m y) (ok : y.regs[0] = 0) :
    Framed.Proof 6 y (StatInode rs y.ram (memLoad y.ram 0x123fefc 32)) := by
  apply AvoidCert.bind (k := 4) (statTest h.pc)
  rintro u ⟨pc,regs,ram⟩
  rw [ite_eq_left ok] at pc
  have bp : u.regs[5] = 0x123ff10 := by rw [regs,h.bp]
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip204287 rfl sameMx rfl) with [bp]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ ip20428a rfl sameMx rfl) with []
  slot_avoid_step (stamp _ _ ip20428f rfl sameMx rfl) with []
  refine AvoidCert.jcc (stamp _ _ ip204292 rfl sameMx rfl) 0x2042da 0x204294
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_,ram⟩
  · simp only [StatusFlags.ofRFLAGS_store,ram]
    exact statIndex _
  · simp [ram]
  · simp [regs,h.bx]
  · simp [regs,h.bp]
  · simp [regs,h.sp]
  · simp [regs,h.caller]
  · simp [regs,h.stride]

theorem statMissing (h : StatInode rs m 0xffffffff y) :
    Framed.Proof 2 y (StatExit rs m 0xfffffffffffffffe) := by
  have pc : y.pc = 0x2042da := h.pc
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip2042da rfl sameMx rfl) with []
  refine AvoidCert.jump (stamp _ _ ip2042e1 rfl sameMx rfl) 0x204302 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  exact ⟨rfl,by simpa using h.sp,by simpa using h.stride,by simp,h.ram⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles

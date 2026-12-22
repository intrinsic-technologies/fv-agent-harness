import Kernel.Proofs.FamilyFilesDentsOffset

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.FdPipe (ofilePointer)
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {rs : Direct.ProcessRun.Regs} {m : Ram} {n : BitVec 16} {j : Nat} {x y : View}

theorem dentsPop (pc : x.pc = 0x2045d4) (sp : x.regs[4] = 0x123fec0)
    (bx : memLoad x.ram 0x123fee8 64 = rs[3]) (stride : memLoad x.ram 0x123ff08 64 = rs[15])
    (ret : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    DentsCert 8 x (StatReturn rs x.ram x.regs[0]) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip2045d4 rfl sameMx rfl) with [sp]
  slot_avoid_step (markOther _ _ ip2045d8 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  slot_avoid_step (markOther _ _ ip2045d9 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  slot_avoid_step (markOther _ _ ip2045db rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  slot_avoid_step (markOther _ _ ip2045dd rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  slot_avoid_step (markOther _ _ ip2045df rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  slot_avoid_step (markOther _ _ ip2045e1 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (markOther _ _ ip2045e2 rfl sameMx rfl) 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · exact ret
  apply AvoidCert.done
  exact ⟨rfl,by simp,by simpa using bx,by simpa using stride,by simp,rfl⟩

theorem dentsBranch (af : Bool) (v : Addr) :
    (if condHolds 5 (testSpec af v v) then (0x2045d4 : Addr) else 0x2045c9) =
      if v = 0 then 0x2045c9 else 0x2045d4 := by
  have test : condHolds 5 (testSpec af v v) = !(v == 0) := ProcessKill.test_nz af v
  simp only [test,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,ite_not]

structure DentsTested (j : Nat) (x y : View) : Prop where
  pc : y.pc = if x.regs[0] = 0 then 0x2045c9 else 0x2045d4
  sp : y.regs[4] = 0x123fec0
  bp : y.regs[5] = 0x123ff10
  r12 : y.regs[12] = x.regs[12]
  len : y.regs[15] = BitVec.ofNat 64 (72*j)
  fault : y.regs[0] = 0xfffffffffffffff2
  ram : y.ram = x.ram

theorem DentsCopied.test (a : DentsCopied rs m n j x) :
    DentsCert 4 x (DentsTested j x) := by
  apply AvoidCert.atPc a.pc
  slot_avoid_step (markOther _ _ ip2045ba rfl sameMx rfl) with []
  slot_avoid_step (markOther _ _ ip2045bd rfl sameMx rfl) with []
  slot_avoid_step (markOther _ _ ip2045c4 rfl sameMx rfl) with []
  refine AvoidCert.jcc (markOther _ _ ip2045c7 rfl sameMx rfl) 0x2045d4 0x2045c9
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simpa using a.sp,by simpa using a.bp,by simp,by simpa using a.len,by simp,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store]
  exact dentsBranch _ _

theorem DentsTested.update (a : DentsTested j x y) (ok : x.regs[0] = 0)
    (valid : Fcntl.Valid n) (saved : DentsSaved rs n x.ram) :
    DentsCert 3 y (fun z => z.pc = 0x2045d4 ∧ z.regs[4] = 0x123fec0 ∧
      z.regs[0] = BitVec.ofNat 64 (72*j) ∧
      z.ram = memStore x.ram (ofilePointer n + 16) x.regs[12]) := by
  have pc := a.pc
  rw [ite_eq_left ok] at pc
  have file : memLoad y.ram 0x123fee0#64 64 = ofilePointer n := a.ram.symm ▸ saved.file
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip2045c9 rfl sameMx rfl) with [a.bp]
  · slot_guard [a.bp]
  slot_avoid_step (markOther _ _ ip2045cd rfl sameMx rfl) with []
  · rw [file]
    exact dentsOffsetArea valid
  · rw [file]
    exact dentsOffsetStore valid _
  slot_avoid_step (markOther _ _ ip2045d1 rfl sameMx rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,by simpa using a.sp,by simpa using a.len,?_⟩
  rw [file,a.ram,a.r12]

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles

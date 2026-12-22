import Kernel.Proofs.FsRecoverySlotForms
import Kernel.Proofs.FsRecoveryForkLoop
import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

slot_rule FsRecovery.Fork.ip208620
slot_rule FsRecovery.Fork.ip208621
slot_rule FsRecovery.Fork.ip208624
slot_rule FsRecovery.Fork.ip20863b
slot_rule FsRecovery.Fork.ip20863e
slot_rule FsRecovery.Fork.ip208642
slot_rule FsRecovery.Fork.ip20864c
slot_rule FsRecovery.Fork.ip20864e
slot_rule FsRecovery.Fork.ip208655
slot_rule FsRecovery.Fork.ip208664
slot_rule FsRecovery.Fork.ip208667
slot_rule FsRecovery.Fork.ip20866b
slot_rule FsRecovery.Fork.ip208678
slot_rule FsRecovery.Fork.ip208679
slot_rule FsRecovery.Fork.ip208626
slot_rule FsRecovery.Fork.ip208630
slot_rule FsRecovery.Fork.ip20866f
slot_rule FsRecovery.Fork.ip208676
slot_rule FsRecovery.Fork.ip208669

namespace FsRecovery.Fork
open Kernel.Proofs.Direct.FsRecovery Kernel.Proofs.Direct.FsRecovery.Fork
local notation "lm" => KernelLinkMap.pinned
variable {x y : View} {p c : Fin 16} {d : Fin 32}

theorem slot (i : Fin 16) (fd : Fin 32) : Inside Workspace (fdAddr lm i fd) 4 := by
  unfold Inside
  rw [descriptor_nat]
  have := i.isLt
  have := fd.isLt
  exact ⟨by omega, by omega, fun _ _ _ => .inl (by omega)⟩

theorem ref_slot (j : Nat) (hj : j < 128) : Inside Workspace (openFileAddr lm j) 4 := by
  unfold Inside
  rw [reference_nat hj]
  exact ⟨by omega, by omega, fun _ _ _ => .inl (by omega)⟩

theorem enter (pc : x.pc = 0x208620) (sp : x.regs[4] = 0x123fee8) :
    Cert 3 x (Entered x) := by
  apply Cert.atPc pc
  slot_step ip208620 with [sp]
  · slot_guard [sp]
  slot_step ip208621 with [sp]
  slot_step ip208624 with [sp]
  apply Cert.done
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨a,b,c⟩ := free
    simp [Ne.symm a, Ne.symm b, Ne.symm c]
  · rfl

theorem copy (pc : x.pc = 0x20864e) (index : x.regs[0] = BitVec.ofNat 64 d.val)
    (src : x.regs[6] = proc lm p) (dst : x.regs[7] = proc lm c) :
    Cert 2 x (Copied x p c d) := by
  have read : Inside Inputs (fdAddr lm p d) 4 := (slot p d).mono fun _ => Workspace.input
  have write := slot c d
  rw [descriptor_addr] at read write
  apply Cert.atPc pc
  slot_step ip20864e with [src,index]
  · exact read
  slot_step ip208655 with [dst,index]
  · exact write
  apply Cert.done
  refine ⟨rfl, ?_, ?_⟩
  · intro j hj free
    have ne : 1 ≠ j := fun h => free (by simp [h])
    simp [ne]
  · simp [Direct.FsRecovery.entry,descriptor_addr]

theorem select (pc : x.pc = 0x208644) (index : x.regs[0] = BitVec.ofNat 64 d.val)
    (src : x.regs[6] = proc lm p) :
    Cert 2 x (fun y =>
      y.pc = (if (Direct.FsRecovery.entry x.ram p d).extractLsb' 16 8 &&& 2 = 0 then 0x20864e else 0x208630) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step SlotModel.FsRecovery.Form16.ip208644 with [Direct.FsRecovery.Form16.test8,src,index,flag_addr]
  · exact ((slot p d).sub 2 1 (by decide)).mono fun _ => Workspace.input
  refine Cert.jcc ip20864c 0x208630 0x20864e (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  rw [entry_flag]
  exact flag_branch _ _

theorem lookup (pc : x.pc = 0x20865c) (index : x.regs[0] = BitVec.ofNat 64 d.val)
    (src : x.regs[6] = proc lm p) :
    Cert 3 x (LookedUp x (Direct.FsRecovery.entry x.ram p d)) := by
  have read : Inside Inputs (fdAddr lm p d) 2 := by
    have sub := (slot p d).sub 0 2 (by decide)
    rw [show fdAddr lm p d + BitVec.ofNat 64 0 = fdAddr lm p d from BitVec.add_zero _] at sub
    exact sub.mono fun _ => Workspace.input
  apply Cert.atPc pc
  slot_step SlotModel.FsRecovery.Form16.ip20865c with [Direct.FsRecovery.Form16.read16,Direct.FsRecovery.Form16.halfword,src,index,slot_addr,load_number]
  · exact read
  refine Cert.issue ip208664 rfl trivial (fun _ => ?_)
  simp [Direct.Form.test64,Direct.Form.flagOp,Effect.apply,Write.ram,View.reg,rmReg,srcReg,gprNumber,modrmRm,modrmReg,rexB,rexR]
  refine Cert.jcc ip208667 0x20863b 0x208669 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨number_branch _ _, ?_, ?_, rfl⟩
  · simp
  · intro j hj free
    have ne : 1 ≠ j := fun h => free (by simp [h])
    simp [ne]

end FsRecovery.Fork

slot_rule FsRecovery.Fork.advance
slot_rule FsRecovery.Fork.leave
slot_rule FsRecovery.Fork.clear
slot_rule FsRecovery.Fork.increment
slot_rule FsRecovery.Fork.address
slot_rule FsRecovery.Fork.addRef
slot_rule FsRecovery.Fork.unmarked
slot_rule FsRecovery.Fork.body
slot_rule FsRecovery.Fork.next
slot_rule FsRecovery.Fork.loop
slot_rule FsRecovery.Fork.fd_fork_copy
end Kernel.Proofs.Direct.SlotModel

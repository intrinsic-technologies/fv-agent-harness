import Kernel.Proofs.FsSyscallSweep

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.FsRecovery.Fork (slot_addr flag_addr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {x : View} {i : Fin 16} {d : Fin 32} {s : Addr} {j : Fin 128} {v : BitVec 16}

theorem clearExecAvoid (pc : x.pc = clearPc true) (ptr : x.regs[3] = proc lm i)
    (idx : x.regs[14] = BitVec.ofNat 64 d.val) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 5 x (Cleared x true i d) := by
  have half : Inside Workspace (fdAddr lm i d) 2 := by
    have sub := (Fork.slot i d).sub 0 2 (by decide)
    rw [show fdAddr lm i d + BitVec.ofNat 64 0 = fdAddr lm i d from BitVec.add_zero _] at sub
    exact sub
  have cell := fd_nat i d
  have flag := fd_nat2 i d
  apply AvoidCert.atPc (pc := 0x202334) pc
  slot_avoid_step (mark _ _ Form16.ip202334 rfl unchanged) with
    [Direct.FsRecovery.Form16.read16X,Direct.FsRecovery.Form16.halfword,ptr,idx,slot_addr]
  · exact half.mono fun _ => Workspace.input
  slot_avoid_step (mark _ _ ip20233d rfl unchanged) with [storeImm16X,ptr,idx,slot_addr]
  · exact half
  · exact avoid_fdArea i (by omega) (by omega)
  slot_avoid_step (mark _ _ ip202348 rfl unchanged) with [Form.storeImm8,ptr,idx,flag_addr]
  · exact (Fork.slot i d).sub 2 1 (by decide)
  · exact avoid_fdArea i (by omega) (by omega)
  slot_avoid_step (mark _ _ ip202351 rfl unchanged) with [Direct.PrepMap.test32,handle_low]
  refine AvoidCert.jcc (mark _ _ ip202353 rfl unchanged) 0x202320 0x202355
    (by decide +kernel) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨?_,?_,?_,?_⟩
  · apply ite_congr
    · exact propext (handle_test _ (handle x.ram i d))
    · intro; rfl
    · intro; rfl
  · simp [handle]
  · intro k hk free
    have ne : 7 ≠ k := fun e => free (by simp [e])
    simp [ne]
  · rfl

theorem callPutExec (pc : x.pc = decPc true) (sp : x.regs[4] = s) (st : Room s 48)
    (arg : x.regs[7] = v.setWidth 64) (slot : v.toNat = j.val + 1) :
    Kernel.Proofs.Registry.PC.Journal.Cert 2 x (PutCall x s (backPc true) j) := by
  have prev := (st.inode (by decide)).prev
  have prev' : (s - 8#64).toNat = s.toNat - 8 := prev
  have bounds := st
  unfold Room at bounds
  apply AvoidCert.atPc (pc := 0x202355) pc
  slot_avoid_step (mark _ _ ip202355 rfl unchanged) with
    [Direct.RandomRun.dec32,Direct.RandomRun.dec_value,arg,handle_low,dec_handle slot]
  refine AvoidCert.call (mark _ _ ip202357 rfl unchanged) 0x2021e0 0x20235c
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · rw [sp]; exact st.save (by decide)
  · first
    | exact Kernel.Proofs.Registry.PC.Journal.above (by omega) (by omega)
    | (apply Kernel.Proofs.Registry.PC.Journal.above <;> simp [sp] <;> omega)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp [sp]
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)
  · rw [sp]
    rfl

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close

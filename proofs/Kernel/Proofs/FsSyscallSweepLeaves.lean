import Kernel.Proofs.FsSyscallCellNoAlloc
import Kernel.Proofs.FsRecoveryCloseTable

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
registry_journal SlotModel.FsRecovery.Close.select
registry_journal SlotModel.FsRecovery.Close.advance
registry_journal SlotModel.FsRecovery.Close.after_call
registry_journal SlotModel.FsRecovery.Close.leave
end Kernel.Proofs.Registry.PC.Journal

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

theorem clearAllAvoid (pc : x.pc = clearPc false) (ptr : x.regs[3] = proc lm i)
    (idx : x.regs[14] = BitVec.ofNat 64 d.val) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 5 x (Cleared x false i d) := by
  have half : Inside Workspace (fdAddr lm i d) 2 := by
    have sub := (Fork.slot i d).sub 0 2 (by decide)
    rw [show fdAddr lm i d + BitVec.ofNat 64 0 = fdAddr lm i d from BitVec.add_zero _] at sub
    exact sub
  have cell := fd_nat i d
  have flag := fd_nat2 i d
  apply AvoidCert.atPc (pc := 0x2022d9) pc
  slot_avoid_step (mark _ _ ip2022d9 rfl unchanged) with
    [Direct.FsRecovery.Form16.read16X,Direct.FsRecovery.Form16.halfword,ptr,idx,slot_addr]
  · exact half.mono fun _ => Workspace.input
  slot_avoid_step (mark _ _ ip2022e2 rfl unchanged) with [storeImm16X,ptr,idx,slot_addr]
  · exact half
  · exact avoid_fdArea i (by omega) (by omega)
  slot_avoid_step (mark _ _ ip2022ed rfl unchanged) with [Form.storeImm8,ptr,idx,flag_addr]
  · exact (Fork.slot i d).sub 2 1 (by decide)
  · exact avoid_fdArea i (by omega) (by omega)
  slot_avoid_step (mark _ _ ip2022f6 rfl unchanged) with [Direct.PrepMap.test32,handle_low]
  refine AvoidCert.jcc (mark _ _ ip2022f8 rfl unchanged) 0x2022d0 0x2022fa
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

theorem callPutAll (pc : x.pc = decPc false) (sp : x.regs[4] = s) (st : Room s 48)
    (arg : x.regs[7] = v.setWidth 64) (slot : v.toNat = j.val + 1) :
    Kernel.Proofs.Registry.PC.Journal.Cert 2 x (PutCall x s (backPc false) j) := by
  have prev := (st.inode (by decide)).prev
  have prev' : (s - 8#64).toNat = s.toNat - 8 := prev
  have bounds := st
  unfold Room at bounds
  apply AvoidCert.atPc (pc := 0x2022fa) pc
  slot_avoid_step (mark _ _ ip2022fa rfl unchanged) with
    [Direct.RandomRun.dec32,Direct.RandomRun.dec_value,arg,handle_low,dec_handle slot]
  refine AvoidCert.call (mark _ _ ip2022fc rfl unchanged) 0x2021e0 0x202301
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

theorem enterAll (pc : x.pc = startPc false) (arg : x.regs[7] = proc lm i)
    (sp : x.regs[4] = s) (st : Room s 72) :
    Kernel.Proofs.Registry.PC.Journal.Cert 7 x (Entered x false i s) := by
  have t := Room.next (n := 64) st
  have u := Room.next (n := 56) t
  have th : (s - 8#64).toNat + 8 = s.toNat ∧ (s - 8#64 - 8#64).toNat + 16 = s.toNat ∧
      (s - 8#64 - 8#64 - 8#64).toNat + 24 = s.toNat := st.three (by decide)
  have bounds := st
  unfold Room at bounds
  apply AvoidCert.atPc (pc := 0x2022c0) pc
  slot_avoid_step (mark _ _ ip2022c0 rfl unchanged) with [sp]
  · exact st.save (by decide)
  · exact Kernel.Proofs.Registry.PC.Journal.above (by omega) (by omega)
  slot_avoid_step (mark _ _ ip2022c1 rfl unchanged) with [sp]
  slot_avoid_step (mark _ _ ip2022c4 rfl unchanged) with [sp]
  · exact t.save (by decide)
  · exact Kernel.Proofs.Registry.PC.Journal.above (by omega) (by omega)
  slot_avoid_step (mark _ _ ip2022c6 rfl unchanged) with [sp]
  · exact u.save (by decide)
  · exact Kernel.Proofs.Registry.PC.Journal.above (by omega) (by omega)
  slot_avoid_step (mark _ _ ip2022c7 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip2022ca rfl unchanged) with [Direct.PrepCert.Form.xor32X]
  refine AvoidCert.jump (mark _ _ ip2022cd rfl unchanged) 0x2022d9 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,rfl⟩
  · simp
  · simp
  · simp [arg]
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close

import Kernel.Proofs.ProcessFilePoolHeaders

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Registry.PC.Avoid (OtherSite markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.FsRecovery.Fork (slot_addr flag_addr)
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.FsRecovery
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (fd_nat fd_nat2)
open LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
local notation "lm" => KernelLinkMap.pinned

theorem clear {x : View} {i : Fin 16} {d : Fin 32} (peer : i ≠ 1) (pc : x.pc = 0x202af0)
    (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = BitVec.ofNat 64 d.val)
    (nz : Close.handle x.ram i d ≠ 0) :
    Tracked Close.Reap.ReleaseAll OtherSite 6 x (SysClose.Cleared x i d) := by
  apply Tracked.withHeaders
  have half : Inside SlotModel.Workspace (fdAddr lm i d) 2 := by
    have sub := (SlotModel.FsRecovery.Fork.slot i d).sub 0 2 (by decide)
    rw [show fdAddr lm i d + BitVec.ofNat 64 0 = fdAddr lm i d from BitVec.add_zero _] at sub
    exact sub
  have cell := fd_nat i d
  have flag := fd_nat2 i d
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SysClose.ip202af0 rfl unchanged rfl) with [fd,SysClose.extend_fd]
  slot_avoid_step (markOther _ _ SysClose.ip202af2 rfl unchanged rfl) with
    [Direct.FsRecovery.Form16.read16,Direct.FsRecovery.Form16.halfword,arg,slot_addr]
  · exact half.mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (markOther _ _ SysClose.ip202afa rfl unchanged rfl) with
    [SlotModel.Form.legacyStoreImm16,arg,slot_addr]
  · exact half
  · exact peerStore peer (by omega) (by omega)
  slot_avoid_step (markOther _ _ SysClose.ip202b04 rfl unchanged rfl) with
    [SlotModel.Form.legacyStoreImm8,arg,flag_addr]
  · exact (SlotModel.FsRecovery.Fork.slot i d).sub 2 1 (by decide)
  · exact peerStore peer (by omega) (by omega)
  slot_avoid_step (markOther _ _ SysClose.ip202b0c rfl unchanged rfl) with
    [Direct.PrepMap.test32,Close.handle_low]
  refine AvoidCert.jcc (markOther _ _ SysClose.ip202b0e rfl unchanged rfl)
    0x202b21 0x202b10 (by decide +kernel) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨?_,?_,?_,rfl⟩
  · apply ite_eq_right
    intro eq
    exact nz ((Close.handle_test _ (Close.handle x.ram i d)).mp eq)
  · simp [Close.handle]
  · intro k hk free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

end Kernel.Proofs.Direct.ProcessFilePool

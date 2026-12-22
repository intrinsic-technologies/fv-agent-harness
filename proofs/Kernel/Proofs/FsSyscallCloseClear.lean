import Kernel.Proofs.FsSyscallCloseLookup
import Kernel.Proofs.FsRecoverySysCloseClear

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.KernelObjects.FdPipe
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.FsRecovery.Fork (slot_addr flag_addr)
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

def ReleaseAll (p : Addr) : Prop := ReleaseP (fun _ => True) p

theorem ReleaseAll.of {U : Fin 4 → Prop} {p : Addr} (hp : ReleaseP U p) : ReleaseAll p := by
  rcases hp with role | ⟨q,_,win⟩
  · exact .inl role
  · exact .inr ⟨q,trivial,win⟩

theorem fd_nat (i : Fin 16) (d : Fin 32) :
    (fdAddr lm i d).toNat = 0x20d210 + 912 * i.val + 776 + 4 * d.val := by
  rw [Kernel.Proofs.Registry.fd_address]
  change (BitVec.ofNat 64 (0x20d210 + 912 * i.val + (776 + 4 * d.val))).toNat = _
  rw [addr_nat (by omega)]
  omega

theorem fd_nat2 (i : Fin 16) (d : Fin 32) :
    (fdAddr lm i d + 2#64).toNat = 0x20d210 + 912 * i.val + 776 + 4 * d.val + 2 := by
  rw [BitVec.toNat_add,fd_nat]
  simp only [BitVec.toNat_ofNat]
  omega

theorem avoid_fdArea {a : Addr} {n : Nat} {v : BitVec n} (i : Fin 16)
    (lo : 0x20d210 + 912 * i.val + 776 ≤ a.toNat)
    (hi : a.toNat + n/8 ≤ 0x20d210 + 912 * i.val + 904) :
    Avoids ReleaseAll (Write.store a v).journal := by
  have := i.isLt
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rintro p hp (⟨j,role⟩ | ⟨q,_,used⟩)
    · have := j.isLt
      unfold Window at hp role
      omega
    · have := q.isLt
      unfold BootRow Window at hp used
      omega

theorem clearAvoid {x : View} {i : Fin 16} {d : Fin 32} (pc : x.pc = 0x202af0)
    (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = BitVec.ofNat 64 d.val)
    (nz : Close.handle x.ram i d ≠ 0) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 6 x (SysClose.Cleared x i d) := by
  have half : Inside Workspace (fdAddr lm i d) 2 := by
    have sub := (Fork.slot i d).sub 0 2 (by decide)
    rw [show fdAddr lm i d + BitVec.ofNat 64 0 = fdAddr lm i d from BitVec.add_zero _] at sub
    exact sub
  have cell := fd_nat i d
  have flag := fd_nat2 i d
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ SysClose.ip202af0 rfl unchanged) with [fd,SysClose.extend_fd]
  slot_avoid_step (mark _ _ SysClose.ip202af2 rfl unchanged) with
    [Direct.FsRecovery.Form16.read16,Direct.FsRecovery.Form16.halfword,arg,slot_addr]
  · exact half.mono fun _ => Workspace.input
  slot_avoid_step (mark _ _ SysClose.ip202afa rfl unchanged) with [Form.legacyStoreImm16,arg,slot_addr]
  · exact half
  · exact avoid_fdArea i (by omega) (by omega)
  slot_avoid_step (mark _ _ SysClose.ip202b04 rfl unchanged) with [Form.legacyStoreImm8,arg,flag_addr]
  · exact (Fork.slot i d).sub 2 1 (by decide)
  · exact avoid_fdArea i (by omega) (by omega)
  slot_avoid_step (mark _ _ SysClose.ip202b0c rfl unchanged) with [Direct.PrepMap.test32,Close.handle_low]
  refine AvoidCert.jcc (mark _ _ SysClose.ip202b0e rfl unchanged) 0x202b21 0x202b10
    (by decide +kernel) rfl (by decide) rfl ?_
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

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close

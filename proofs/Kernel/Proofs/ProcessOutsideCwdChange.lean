import Kernel.Proofs.ProcessOutsideGetpid
import Kernel.Proofs.ProcessOutsideWaitReply
import Kernel.Proofs.NicAdminChdirFilter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Cwd.Change
open X86Proofs
open X86 X86.Helpers X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open SlotModel.SysTransition (Origin Fresh number)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change Safe.routeChdir
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change Safe.tail2084ec
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirDenied
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirPush
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirLeas
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirMoves
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirCall1
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirCallStep
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirArgs
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirEnter
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirUnwind
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirUnwindAt
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirErr
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirNoEntS
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirNotDirS
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirToPermS
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirNoSearchS
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirUnwindAtRam
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirFinishS
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirTestOld
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirTestUsed
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirTestHeld
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirBeginFree
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirRead
set_option maxHeartbeats 1800000 in
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirMask
outside_driver_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Change chdirAdvance

variable {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View}

theorem closed (o : Origin s j i ip x) (nr : regRax (s j).cpu = 16)
    (cap : field (s j) i lm.procFsCapOff = 0) :
    Save.Safe.Proof (162 + ((9 + 10) + (2 + (4 + 14)))) x
      (SlotModel.SysTransition.Answer i x 0xfffffffffffffff3) := by
  apply AvoidCert.bind (Save.LoaderBoundary.protectedOrigin o)
  intro y f
  have num : number y = 16 := (f.user _ o.regs).1.trans nr
  have route : Save.Safe.Route 0x2082af 0x2084ec (number y) 10 :=
    num.symm ▸ Safe.routeChdir
  apply AvoidCert.bind
    (Save.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply AvoidCert.bind (Safe.tail2084ec h.pc (h.toArgs.toHeld.stack f.toCaller))
  rintro u ⟨pc,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp : u.regs[4] = 0x123ff18 := (keep 4 (by decide) (by decide)).trans f.spAt
  have ram : u.ram = SlotModel.SysTransition.pushed y := mem.trans h.mem
  have word : memLoad u.ram 0x123ff18 64 = 0x200cae := by
    rw [ram,← f.spAt]
    exact f.toCaller.returnWord
  have capWord : memLoad u.ram (fieldAddr i 708) 32 = 0 := by
    have fr := (o.guards.trans f.afterPush.guards).mono (Q := RoleBytes) fun _ hp => .inr hp
    rw [ram]
    exact (fr.load (n := 32) (role_inside i (off := 708) (by decide) (by decide))).trans
      ((field_load (s j) i (off := 708) (by decide)).trans (congrArg UInt32.toBitVec cap))
  apply AvoidCert.bind (AvoidCert.atPc pc
    (chdirDenied u.regs u.flags u.ram ((keep 7 (by decide) (by decide)).trans f.proc)
      sp word capWord))
  intro v d
  have same : KeepsRegs [0,1,2,4,6,8,9] y.regs v.regs := by
    intro t ht ok
    simp at ok
    exact (d.keep t ht (by simp; omega)).trans (keep t ht (by simp; omega))
  have rej : SlotModel.SysTransition.Rejected y 0x200cae 0xfffffffffffffff3 v := by
    refine ⟨d.pc,d.value,?_,same 5 (by decide) (by decide),same 7 (by decide) (by decide),same,
      d.memory.trans ram⟩
    rw [d.sp,f.spAt]
    rfl
  exact Reject.Safe.Rejected.answer rej f o (by decide)

end Kernel.Proofs.Direct.ProcessOutside.Cwd.Change

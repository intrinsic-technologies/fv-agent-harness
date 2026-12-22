import Kernel.Proofs.ProcessFilesClose

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FsRecovery.SysClose (room index)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j t : Nat} {i : Fin 16} {ip : Addr}

theorem CloseAt.value (h : CloseAt w e sig b j i ip t c) :
    c.cpu.GPR[0] = -9 ∨
      c.cpu.GPR[0] = 0 ∧ ∃ fd : Fin 32, fd.val = (traceWith e sig b j).cpu.GPR[7].toNat ∧
        ramReadU16 c.cpu.external (Transport.fdAddr ProcessView.link i fd) = 0 := by
  obtain ⟨_,_,_,src,_,_,x,_,_,_,fresh,hd,_,_,_,_,_,_,_,_,v,ex,_,vm⟩ := h
  change (view c).regs[0] = -9 ∨ (view c).regs[0] = 0 ∧ _
  rw [vm.regs]
  by_cases ok : v.regs[0] = 0
  · obtain ⟨arg,effect⟩ := ex.successful ok
    have fd : x.regs[6] = (traceWith e sig b j).cpu.GPR[7] :=
      (hd.args 0).2.1.trans (fresh.user _ src.origin.regs).2.1
    have val := congrArg BitVec.toNat (arg.symm.trans fd)
    have lo := (index x).isLt
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at val
    refine .inr ⟨ok,index x,val,UInt16.toNat_inj.mp ?_⟩
    have tables : Frame FsRun.TableBytes v.ram c.cpu.external :=
      vm.mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)
    have addr := tables.load (n := 16) ((FsRun.TableBytes.fd i (index x)).sub 0 2 (by decide))
    rw [BitVec.add_zero,(FsRecovery.descriptor_reads _ _ _).1,
      (FsRecovery.descriptor_reads _ _ _).1] at addr
    exact (congrArg BitVec.toNat addr).trans (effect.cleared room).1
  exact .inl (ex.error ok).1

end Kernel.Proofs.Direct.ProcessFiles

import Kernel.Proofs.ScheduleRunBuffer
import Kernel.Proofs.RunNmiReturn
import Kernel.Proofs.SlotModelContext
import Kernel.Proofs.UserInstrFull

namespace Kernel.Proofs.Direct.Schedule.UserReturn
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptFrame
open scoped X86.Machine.Hardware X86.Runtime.Syntax Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

structure AtReturn (s : BusCpu) (ip usp fl : Addr) : Prop where
  stack : UserStack s.external.ram ip usp fl
  sp : regRsp s = 0x123ffd8
  low : ip.toNat < 2^47
  tables : Tables s
  cs : DescriptorRead.loaded s.CS 0x2b 0x00affb000000ffff = RunNmi.ucs
  ss : DescriptorRead.loaded s.SS 0x23 0x00cff3000000ffff = RunNmi.uss
  data : RunNmi.Segments s
  vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation
  nt : s.RFLAGS.extractLsb' 14 1 = 0

variable {s : BusCpu} {ip usp fl : Addr} {b : PlatformState}
variable {w : InitialWorld} {e : PlatformEnv}

theorem AtReturn.of_slot [Kernel.Proofs.NetworkConfig] (ready : SlotModel.Ready w e b) (seg : SlotModel.Segments b)
    (data : UserInstr.Segments b.cpu) (saved : UserStack b.cpu.external ip usp fl)
    (sp : b.cpu.GPR[4] = 0x123ffd8) (low : ip.toNat < 2^47) :
    AtReturn (input e b) ip usp fl := by
  refine ⟨saved,sp,low,ready.tables,?_,?_,
    ⟨data.ds,data.es,data.fs,data.gs,data.fsBase,data.gsBase⟩,ready.vmx,ready.nt⟩
  · exact congrArg (fun cs => DescriptorRead.loaded cs 0x2b 0x00affb000000ffff) seg.loadedCS
  · exact congrArg (fun ss => DescriptorRead.loaded ss 0x23 0x00cff3000000ffff) seg.loadedSS

theorem AtReturn.prepare (h : AtReturn s ip usp fl) :
    AtReturn (Nmi.prepareReturn s) ip usp fl :=
  ⟨h.stack,h.sp,h.low,h.tables.transfer rfl (Frame.refl _),h.cs,h.ss,
    ⟨h.data.ds,h.data.es,h.data.fs,h.data.gs,h.data.fsBase,h.data.gsBase⟩,h.vmx,h.nt⟩

theorem AtReturn.ntClear (h : AtReturn s ip usp fl) :
    RFLAGS.NT.run (Nmi.unblocked s) = (.ok 0,Nmi.unblocked s) := by
  rw [← h.nt]; rfl

def leave (s : BusCpu) (ip usp fl : Addr) : BusCpu :=
  RunNmi.returnUser (Nmi.popState (Nmi.prepareReturn s)) ip usp fl

theorem AtReturn.pop (h : AtReturn s ip usp fl) : AtReturn (Nmi.popState s) ip usp fl := by
  have initial : AtReturn (Nmi.unblocked s) ip usp fl :=
    ⟨h.stack,h.sp,h.low,Nmi.table_unblock h.tables,h.cs,h.ss,
      ⟨h.data.ds,h.data.es,h.data.fs,h.data.gs,h.data.fsBase,h.data.gsBase⟩,h.vmx,h.nt⟩
  have read (t : BusCpu) (r : AtReturn t ip usp fl) : AtReturn (dataAccess t "load") ip usp fl :=
    ⟨r.stack,r.sp,r.low,r.tables.after_load,r.cs,r.ss,
      ⟨r.data.ds,r.data.es,r.data.fs,r.data.gs,r.data.fsBase,r.data.gsBase⟩,r.vmx,r.nt⟩
  exact read _ (read _ (read _ initial))

variable [inst : Bindings]

theorem body (hc : SlotCore inst s) (h : AtReturn s ip usp fl)
    (ord : InterruptBuffer.Ordered inst) :
    (Iret_Protected_Or_IA32e_Mode 64 0x2b ip fl 0x123fff0).run s =
      (.ok (),RunNmi.returnUser s ip usp fl) := by
  have ht : SlotCore inst (afterLinear s) := hc.transfer_eq rfl rfl
  exact RunNmi.iretUser (RunNmi.accessCore hc) hc.priv h.tables h.cs hc.stack h.ss h.data
    (RunNmi.canonical_of_48 _ ((RunNmi.canonical48 ip).mpr (.inl h.low)))
    (tail_target (s := afterLinear s) h.stack ht ord RunNmi.ucs ip)

theorem operation (hc : SlotCore inst s) (h : AtReturn s ip usp fl)
    (ord : InterruptBuffer.Ordered inst) :
    (Instructions.Operations.IRET 64).run s =
      (.ok (),RunNmi.returnUser (Nmi.popState s) ip usp fl) := by
  have hu := RunNmi.unblockCore hc
  have hp := RunNmi.popCore hc
  unfold Instructions.Operations.IRET
  spec_bind_rfl
  spec_bind_with (liftM_run_of_ok (show Serialize_Instructions = .ok () from rfl) s)
  spec_bind_with (RunNmi.mode (RunNmi.accessCore hc))
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (get_run s)
  spec_bind_with (Nmi.readNoVmx h.vmx)
  spec_bind_with (Nmi.unblock s)
  spec_bind_with h.ntClear
  spec_bind_with (header h.stack hu ord h.sp)
  spec_bind_with (RunNmi.fred (RunNmi.accessCore hp))
  spec_bind_with (show (Segment_Selector.RPL.partial (Runtime.InitializedBits.ofValue 0x2b) :
    Walk.Action (BitVec 2)).run (Nmi.popState s) = (.ok 3,Nmi.popState s) from rfl)
  spec_bind_with (Nmi.readPriv hp.priv)
  spec_bind_rfl
  exact body hp h.pop ord

theorem iret_step (cpu : Input s) (pc : s.RIP = 0x2071c6)
    (h : AtReturn s ip usp fl) (ord : InterruptBuffer.Ordered inst) :
    X86.Machine.step s = some (.next (leave s ip usp fl)) := by
  have pre : SlotCore inst (Nmi.prepareReturn s) := cpu.core.transfer_eq rfl rfl
  exact iret cpu.armed cpu.code pc (operation pre h.prepare ord) rfl cpu.armed.ready.repeatClear
    (in64BitMode_of_flatCode64 RunNmi.ucs_flat cpu.core.machine.lma)

end Kernel.Proofs.Direct.Schedule.UserReturn

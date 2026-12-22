import Kernel.Proofs.ScheduleRunIretLive
import Kernel.Proofs.SlotModelTrapCert

namespace Kernel.Proofs.Direct.Schedule.UserReturn
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure ExitState (b : PlatformState) : Prop where
  segments : SlotModel.Trap.Segments b
  data : UserInstr.Segments b.cpu
  nonCode : b.cpu.SS.is_code = some false
  flatStack : b.cpu.SS.is_64bit_mode_data_segment = some false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {ip usp fl : Addr} {x : View} {m : Ram}

theorem ExitState.kernel (h : SlotModel.KernelState b) : ExitState b :=
  ⟨.inl h.segments,h.data,by rw [h.ss]; rfl,by rw [h.ss]; rfl⟩

theorem ExitState.raise (h : ExitState b) (s : Option AsyncSignal) :
    ExitState (raiseSignal s b) := by
  have seg : SlotModel.Trap.Segments (raiseSignal s b) := by
    rcases h.segments with ordinary | ⟨cs,old,ss⟩
    · exact .inl (ordinary.raise s)
    · rcases s with _ | (_ | _) <;> exact .inr ⟨cs,old,ss⟩
  rcases s with _ | (_ | _) <;> exact ⟨seg,h.data.transfer rfl rfl rfl rfl,h.nonCode,h.flatStack⟩

variable [Kernel.Proofs.NetworkConfig]

theorem AtReturn.of_exit (ready : SlotModel.Ready w e b) (state : ExitState b)
    (saved : UserStack b.cpu.external ip usp fl) (sp : b.cpu.GPR[4] = 0x123ffd8)
    (low : ip.toNat < 2^47) : AtReturn (input e b) ip usp fl := by
  rcases state.segments with seg | ⟨cs,_⟩
  · exact .of_slot ready seg state.data saved sp low
  have data := state.data
  have stack : b.cpu.SS.is_stack = some true := ready.core.stack
  refine ⟨saved,sp,low,ready.tables,?_,?_,
    ⟨data.ds,data.es,data.fs,data.gs,data.fsBase,data.gsBase⟩,ready.vmx,ready.nt⟩
  · change DescriptorRead.loaded b.cpu.CS _ _ = _
    rw [cs]
    rfl
  · change DescriptorRead.loaded b.cpu.SS _ _ = _
    unfold DescriptorRead.loaded
    rw [stack,state.nonCode,state.flatStack]
    rfl

theorem AtIret.of_exit (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (state : ExitState b)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) b))
    (p : SlotModel.Schedule.Popped m x) (mt : Matches x (view b))
    (stack : UserStack x.ram ip usp fl) (low : ip.toNat < 2^47) :
    AtIret w e (raiseSignal (sig k) b) ip usp fl := by
  let a := raiseSignal (sig k) b
  have ma : Matches x (view a) := by rw [show view a = view b from view_raise _ _]; exact mt
  have sp : (view a).regs[4] = 0x123ffd8 := by rw [ma.regs,p.sp]
  have ra := ready.raise (sig k)
  exact ⟨ra,clear,ma.pc.trans p.pc,
    .of_exit ra (state.raise (sig k)) (stack.frame ma.mem) sp low,
    InterruptBuffer.ordered env a.tsc⟩

end Kernel.Proofs.Direct.Schedule.UserReturn

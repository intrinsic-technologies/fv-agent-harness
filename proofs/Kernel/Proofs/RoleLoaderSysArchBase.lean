import Kernel.Proofs.ScheduleRunStartupBase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {o : StepObs} {gs : Bool} {v : Addr}

def BasedSegments (gs : Bool) (v : Addr) : Prop :=
  ∀ t : BusCpu, UserInstr.Segments t → UserInstr.Segments (afterBase gs v t)

theorem basePostAny (based : BasedSegments gs v) (s : SlotModel.KernelState a)
    (ready : SlotModel.Ready w e a) (clear : ¬ Resume.Pending a)
    (ord : UserAccess.OrdinaryData a.cpu)
    (svc : Nmi.LiveServiced w e a (afterBase gs v (input e a)) c o) : BasePost w e gs v a c := by
  letI : Bindings := bindAt e a
  obtain ⟨pc,regs,_,root,bus,_,fs,gt⟩ := base_effect (ready.cpuInput clear) gs v
  have seg := based (input e a) (s.data.transfer rfl rfl rfl rfl)
  have setup := Setup.serviced s (base_ready ready svc) svc bus
    (by cases gs <;> rfl) root (by cases gs <;> rfl) regs seg
  have same : UserAccess.OrdinaryData (input e a) := ord.transfer rfl rfl rfl rfl
  refine ⟨setup,(congrArg (·.RIP) svc.cpu).trans pc,?_,
    (congrArg (·.FS) svc.cpu).trans fs,(congrArg (·.GS) svc.cpu).trans gt⟩
  exact (same.afterBase gs v).transfer (congrArg (·.DS) svc.cpu) (congrArg (·.ES) svc.cpu)
    (congrArg (·.FS) svc.cpu) (congrArg (·.GS) svc.cpu)

end Kernel.Proofs.Direct.Schedule

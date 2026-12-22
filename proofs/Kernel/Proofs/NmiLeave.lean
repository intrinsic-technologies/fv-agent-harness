import Kernel.Proofs.NmiPaused

namespace Kernel.Proofs.Direct.Nmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000

open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptReplay
variable {w : InitialWorld} {e : PlatformEnv} {b d c : PlatformState} {s : BusCpu}
variable {x : X86.State Ram}

def returnedCpu (x : X86.State Ram) (s : BusCpu) : BusCpu :=
  {s with
    RIP := x.RIP
    Next_IP := BitVec.add (BitVec.add s.RIP 1#64) 1#64
    SS := kss
    GPR := Vector.set s.GPR (gprIndex 4) (regRsp x)
    Branch_Taken := true
    oracle := oracleSkip s.oracle 4384
    traceEventsRev := List.replicate 7 ("isa.memory","load") ++ s.traceEventsRev
    Event_Blocked := {s.Event_Blocked with NMI_BLOCKED := false}
    Repeat_String_RF_Pending := false
    Execution_Debug_Cause := .Debug_No_Exception
    «FRED::Event_Delivery_In_Progress» := false
    Concurrent_Exception := {s.Concurrent_Exception with valid := false}
    Default_Error_Code := 0
    Committed_To_Task_Switch := false
    Saving_Task_State_During_Task_Switch := false
    CET_Tracker_Updated := false}

theorem leave_eq (x : X86.State Ram) (s : BusCpu) : leave x s = returnedCpu x s := by
  unfold leave
  rw [iretResult_eq]
  simp only [unblocked,prepareReturn,afterFetches,oracleSkip_oracleSkip]
  rfl

theorem Paused.other (p : Paused e x s) (u : Uart.Bus) (f : Frame Region s.external.ram u.ram) :
    Paused e x {s with external := u} := by
  have r := p.restore
  refine ⟨?_,p.context.other u f,⟨InterruptReplay.saved r.saved f,r.cs,r.ss,r.text,r.flags,r.sp⟩,
    p.masked,p.rip,p.block,p.event,p.kernel⟩
  intro tick
  letI : Bindings := mkStepBindings e.staticBindings tick
  exact (p.cpu tick).alternate u (f.mono fun _ h => .inl h)

theorem Paused.retire (p : Paused e x s) (he : EnvValid c6iMetalLayout e) (tick : Addr) :
    letI : Bindings := mkStepBindings e.staticBindings tick
    X86.Machine.step s = some (.next (returnedCpu x s)) := by
  letI : Bindings := mkStepBindings e.staticBindings tick
  have a := p.cpu tick
  rw [← leave_eq]
  obtain ⟨cfg, code⟩ := a.code
  letI := cfg
  exact leave_step p.kernel a.armed code p.rip p.context p.restore (InterruptBuffer.ordered he tick)

theorem return_other (x : X86.State Ram) (s : BusCpu) (u : Uart.Bus) :
    {(returnedCpu x s) with external := u} = returnedCpu x {s with external := u} := rfl

theorem uniform_leave (p : Paused e x (input e d)) (he : EnvValid c6iMetalLayout e) :
    Uniform e d (returnedCpu x (input e d)) := by
  letI : Bindings := bindAt e d
  have a : BusStep e d (returnedCpu x (input e d)) := p.retire he d.tsc
  apply leaveUniform a rfl
  intro m st f
  let u : Uart.Bus := ⟨m,st,[],[]⟩
  exact ⟨returnedCpu x {input e d with external := u},(p.other u f).retire he d.tsc,
    rfl,return_other x (input e d) u⟩

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem left (hw : valid w) (p : Paused e x (input e d)) (he : EnvValid c6iMetalLayout e)
    (cold : Service.Cold w d) :
    let t := returnedCpu x (input e d)
    Serviced w e d t (complete e d t).1 := by
  letI : Bindings := bindAt e d
  have m : EntryCore (bindAt e d) (input e d) := Core.entry (p.cpu d.tsc).armed.model p.kernel
  exact service hw cold (uniform_leave p he).1 m.cs m.priv (Frame.refl _) rfl
    ⟨List.replicate 7 "load",rfl⟩

end Kernel.Proofs.Direct.Nmi

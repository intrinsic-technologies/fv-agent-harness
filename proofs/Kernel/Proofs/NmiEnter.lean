import Kernel.Proofs.NmiDispatch
import Kernel.Proofs.NmiService
import Kernel.Proofs.InterruptReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Nmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 240000

open Kernel.Spec.Guarantees.Definitions InterruptReplay DescriptorRead

variable {s : BusCpu} {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

def enter (s : BusCpu) : BusCpu :=
  {s with
    RIP := 0x207290
    Branch_Taken := true
    GPR := Vector.set s.GPR (gprIndex 4) 0x1208fd8
    external := InterruptFrame.pushed (image s) s.external
    oracle := oracleSkip s.oracle 3152
    traceEventsRev := List.replicate 5 ("isa.memory","store") ++
      List.replicate 4 ("isa.memory","load") ++ s.traceEventsRev
    Current_Event := .No_Event
    Event_Blocked := {s.Event_Blocked with NMI_BLOCKED := true}
    «Monitor::Is_Armed» := false
    «Monitor::Address» := 0
    «Monitor::Is_User_Monitor» := false
    Repeat_String_Operation := false
    Repeat_String_RF_Pending := false
    «MSRLIST::In_Process» := false
    Execution_Debug_Cause := .Debug_No_Exception
    «FRED::Event_Delivery_In_Progress» := false
    Concurrent_Exception := {s.Concurrent_Exception with valid := false}
    Default_Error_Code := 0
    Committed_To_Task_Switch := false
    Saving_Task_State_During_Task_Switch := false
    CET_Tracker_Updated := false}

omit [Kernel.Proofs.NetworkConfig] in
theorem enter_eq (s : BusCpu) :
    enter s = finishInterrupt (vectorEnd (cleared (resetStepFields s))) := by
  rw [vectorEnd_eq]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Context.other (h : Context s) (u : Uart.Bus) (f : Frame Region s.external.ram u.ram) :
    Context {s with external := u} :=
  ⟨InterruptReplay.tables h.tables u f, InterruptReplay.backed h.backed f,
    h.ss,h.vmx,h.nt,h.vm⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Accept.other (a : Accept s) (u : Uart.Bus) (f : Frame Region s.external.ram u.ram) :
    Accept {s with external := u} :=
  ⟨⟨a.vec.extra.other u f,a.vec.fl.of_eq rfl,a.vec.active,a.vec.single,a.vec.task,a.vec.commit⟩,
    a.err,a.event,a.sti,a.mov,a.free,a.enable,a.breakpt,a.busLock⟩

theorem enabled (h : CpuBoundary w e b) (x : ContextAt e b) (p : Resume.Pending b) :
    Accept (resetStepFields (input e b)) :=
  let r := h.run
  ⟨⟨⟨⟨x.tables.gdtr,x.tables.idtr,x.tables.tr,x.tables.ldtr,x.tables.installed⟩,
      x.backed,x.ss,x.vmx,x.nt,x.vm⟩,(flags h x).of_eq rfl,r.active,r.singleStep,r.taskSwitch,rfl⟩,
    rfl,p,r.sti,r.movss,h.free,h.aet,r.breakpoint,r.busLock⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem enter_step [inst : Bindings] (hc : EntryCore inst s) (a : Accept (resetStepFields s)) :
    X86.Machine.step s = some (.next (enter s)) := by
  rw [enter_eq]
  have pre : EntryCore inst (resetStepFields s) := hc.transfer_eq rfl rfl
  exact delivery s _ (accept_nmi pre a)

omit [Kernel.Proofs.NetworkConfig] in
theorem enter_bus (e : PlatformEnv) (b : PlatformState) :
    (enter (input e b)).external = InterruptFrame.pushed b.cpu (input e b).external := rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem enter_other (s : BusCpu) (u : Uart.Bus) :
    {(enter s) with external := (enter {s with external := u}).external} =
      enter {s with external := u} := rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem push_other (s : BusCpu) (u : Uart.Bus) :
    (enter {s with external := u}).external = InterruptFrame.pushed (image s) u :=
  InterruptFrame.pushed_with_ram (image s) u u.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem push_input (e : PlatformEnv) (b : PlatformState) (u : Uart.Bus) :
    InterruptFrame.pushed (image (input e b)) u = InterruptFrame.pushed b.cpu u := by
  exact congrArg (fun x => InterruptFrame.pushed x u) (show image (input e b) = b.cpu from rfl)

theorem uniform_enter (h : CpuBoundary w e b) (x : ContextAt e b) (p : Resume.Pending b) :
    Uniform e b (enter (input e b)) := by
  letI : Bindings := bindAt e b
  let s := input e b
  have a := enabled h x p
  have step : BusStep e b (enter s) := enter_step h.core a
  apply enterUniform b.cpu step (enter_bus e b)
  intro m st f
  let u : Uart.Bus := ⟨m,st,[],[]⟩
  exact ⟨enter {s with external := u},enter_step (InterruptReplay.core h.core u f)
    (a.other u f),(push_other s u).trans (push_input e b u),enter_other s u⟩

theorem entered (h : Boundary w e b) (x : ContextAt e b) (p : Resume.Pending b) :
    let t := enter (input e b)
    Serviced w e b t (complete e b t).1 := by
  have step := (uniform_enter h.toCpuBoundary x p).1
  refine service h.world h.cold step h.core.cs h.core.priv ?_ ?_ ?_
  · rw [enter_bus]
    exact InterruptFrame.nic_frame h.world b.cpu (input e b).external
  · rw [enter_bus, InterruptFrame.quiet]; rfl
  · exact ⟨["store","store","store","store","store","load","load","load","load"],rfl⟩

end Kernel.Proofs.Direct.Nmi

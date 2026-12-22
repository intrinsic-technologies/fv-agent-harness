import Kernel.Proofs.RunNmiDispatch
import Kernel.Proofs.UserStateCore
import Kernel.Proofs.UserInstr

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptReplay
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {e : PlatformEnv} {a : PlatformState} {i : Fin 16} {s : BusCpu}

structure Prepared (inst : Bindings) (s : BusCpu) : Prop where
  access : Access inst s
  accept : Accept (resetStepFields s)

def alternateInput (s : BusCpu) (u : Uart.Bus) (trace : List (String × String)) : BusCpu :=
  {s with external := u, traceEventsRev := trace}

variable [inst : Bindings]

theorem Prepared.replay (h : Prepared inst s) (u : Uart.Bus) (trace : List (String × String))
    (access : Access inst {s with external := u}) (installed : Descriptors.Installed u.ram)
    (backed : InterruptFrame.Backed u.ram) : Prepared inst (alternateInput s u trace) :=
  let a := h.accept
  let v := a.vec
  let t := v.tables
  ⟨access.same rfl rfl,
    ⟨⟨⟨t.gdtr,t.idtr,t.tr,t.ldtr,installed⟩,backed,v.cs,v.stack,v.ss,v.vmx,
      v.active,v.single,v.task,v.commit⟩,a.err,a.event,a.mov,a.free,a.enable,a.breakpt,a.busLock⟩⟩

theorem Prepared.region (h : Prepared inst s) (u : Uart.Bus) (trace : List (String × String))
    (hf : Frame Region s.external.ram u.ram) : Prepared inst (alternateInput s u trace) :=
  h.replay u trace (h.access.transfer rfl (hf.mono fun _ hp => .inl (.inr (.inl hp))))
    (h.accept.vec.tables.installed.frame (hf.mono fun _ hp => .inr (.inl hp)))
    (InterruptReplay.backed h.accept.vec.backed hf)

theorem Prepared.slotBacked (h : Prepared inst s) (cr : s.CR3 = c6iMetalLayout.slotPml4 i)
    (u : Uart.Bus) (trace : List (String × String)) (back : InterruptFrame.Backed u.ram)
    (hf : Frame (Visible i) s.external.ram u.ram) : Prepared inst (alternateInput s u trace) :=
  h.replay u trace (h.access.other cr u hf)
    (h.accept.vec.tables.installed.descriptor_frame (hf.mono fun _ hp => .inr (.inr hp)))
    back

theorem Prepared.slot (h : Prepared inst s) (cr : s.CR3 = c6iMetalLayout.slotPml4 i)
    (u : Uart.Bus) (trace : List (String × String)) (same : SameBacking u.ram s.external.ram)
    (hf : Frame (Visible i) s.external.ram u.ram) : Prepared inst (alternateInput s u trace) :=
  h.slotBacked cr u trace (fun p hp => (same p).mpr (h.accept.vec.backed p hp)) hf

theorem Prepared.step (h : Prepared inst s) :
    X86.Machine.step s = some (.next (enter s)) := enter_step h.access h.accept

omit inst in
theorem uniform_enter (h : Prepared (bindAt e a) (input e a)) :
    Uniform e a (enter (input e a)) := by
  letI : Bindings := bindAt e a
  let s := input e a
  apply enterUniform a.cpu h.step (enter_bus e a)
  intro m st f
  let u : Uart.Bus := ⟨m,st,[],[]⟩
  exact ⟨enter {s with external := u},(h.region u s.traceEventsRev f).step,
    (Nmi.push_other s u).trans (Nmi.push_input e a u),rfl⟩

structure Delivered (e : PlatformEnv) (a : PlatformState) (i : Fin 16) : Prop where
  prepared : Prepared (bindAt e a) (input e a)
  root : a.cpu.CR3 = c6iMetalLayout.slotPml4 i

omit inst in
theorem Delivered.step (h : Delivered e a i) : BusStep e a (enter (input e a)) :=
  letI : Bindings := bindAt e a
  h.prepared.step

omit inst in
theorem Delivered.alternateTrace (h : Delivered e a i) (st : UInt8) (m : Ram)
    (same : SameBacking m a.cpu.external) (hf : Frame (Visible i) a.cpu.external m)
    (trace : List (String × String)) :
    letI : Bindings := bindAt e a
    Uart.instruction {a.cpu with external := m, traceEventsRev := trace} st =
      some (.next (enter (alternateInput (input e a) ⟨m,st,[],[]⟩ trace))) :=
  letI : Bindings := bindAt e a
  (h.prepared.slot h.root ⟨m,st,[],[]⟩ trace same hf).step

omit inst in
theorem Delivered.alternate (h : Delivered e a i) (st : UInt8) (m : Ram)
    (same : SameBacking m a.cpu.external) (hf : Frame (Visible i) a.cpu.external m) :
    UserInstr.Alternate e a st m (enter {(input e a) with external := ⟨m,st,[],[]⟩}) :=
  h.alternateTrace st m same hf a.cpu.traceEventsRev

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
omit inst in
theorem user (onSlot : UserState.OnSlot i a) (he : EnvValid c6iMetalLayout e)
    (back : InterruptFrame.Backed a.cpu.external)
    (cs : DescriptorRead.loaded a.cpu.CS 8 0x00af9b000000ffff = kcs)
    (ss : a.cpu.SS.selector = 0x23) (stack : a.cpu.SS.is_stack = some true)
    (valid : a.cpu.SS.descriptor_valid = some true)
    (event : a.cpu.Current_Event = .NMI_Event)
    (mov : a.cpu.Event_Blocked.MOVSS_BLOCKING = false)
    (free : a.cpu.Event_Blocked.NMI_BLOCKED = false)
    (enable : a.cpu.AET_EVENT_CTRL.ENABLE = 0)
    (single : a.cpu.Debug_Single_Step_Trap_Detected = false)
    (task : a.cpu.Debug_Task_Switch_Trap_Detected = false)
    (breakpt : a.cpu.Debug_Breakpoint_Trap_Detected = false)
    (busLock : a.cpu.Debug_Bus_Lock_Trap_Detected = false) : Delivered e a i := by
  have t := onSlot.tables e
  have bounds : 0 ≤ a.cpu.CPL ∧ a.cpu.CPL ≤ 3 := by rw [onSlot.user.cpl]; decide
  have nn : Is_Null_Segment_Selector a.cpu.SS.selector = .ok false := by rw [ss]; rfl
  exact ⟨⟨⟨onSlot.machine he,onSlot.user.flat,bounds,onSlot.system.dr7,onSlot.image.boot,
    .inr ⟨i,onSlot.root,onSlot.supervisor⟩⟩,
    ⟨⟨⟨t.gdtr,t.idtr,t.tr,t.ldtr,t.installed⟩,back,cs,stack,⟨false,nn,valid⟩,
      onSlot.user.vmx,onSlot.user.active,single,task,rfl⟩,
      rfl,event,mov,free,enable,breakpt,busLock⟩⟩,onSlot.root⟩

end Kernel.Proofs.Direct.RunNmi

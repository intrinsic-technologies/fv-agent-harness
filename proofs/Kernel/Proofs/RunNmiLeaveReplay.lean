import Kernel.Proofs.RunNmiLeave
import Kernel.Proofs.RunNmiReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptReplay Schedule
open scoped X86.Machine.Hardware X86.Runtime.Syntax Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {s : BusCpu} {b : X86.State Ram} {e : PlatformEnv} {a : PlatformState}

section
variable [inst : Bindings]

theorem HandlerInput.region (h : HandlerInput inst b s) (u : Uart.Bus)
    (trace : List (String × String)) (hf : Frame Region s.external.ram u.ram) :
    HandlerInput inst b (alternateInput s u trace) := by
  let t := alternateInput s u trace
  have hc : SlotCore inst s := h.armed.model
  have ht : SlotCore inst t := hc.transfer rfl (hf.mono fun _ hp => .inl (.inr (.inl hp)))
  have f := ht.machine.env.features t
  have q := h.armed.ready
  have c := h.armed.cpu
  have r := h.restore
  have tab := r.tables
  exact ⟨⟨⟨c.cs,c.efer,c.cr4,c.debug,c.aet⟩,
    ⟨q.event,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
      q.tf,q.rf,q.repeatClear,q.msr⟩,⟨f _,f _,f _,f _,f _,f _⟩,ht⟩,
    h.code.frame (hf.mono fun _ hp => .inl (.inl hp)),h.pc,
    ⟨⟨tab.gdtr,tab.idtr,tab.tr,tab.ldtr,tab.installed.frame (hf.mono fun _ hp => .inr (.inl hp))⟩,
      InterruptReplay.saved r.saved hf,r.flags,r.vm,r.vmx,r.cs,r.can,r.sp⟩,h.ordered⟩

theorem Returning.region (h : Returning inst b s) (u : Uart.Bus)
    (trace : List (String × String)) (hf : Frame Region s.external.ram u.ram) :
    Returning inst b (alternateInput s u trace) :=
  ⟨h.toHandlerInput.region u trace hf,h.cs,h.ss,h.load⟩

theorem ReturningUser.region (h : ReturningUser inst b s) (u : Uart.Bus)
    (trace : List (String × String)) (hf : Frame Region s.external.ram u.ram) :
    ReturningUser inst b (alternateInput s u trace) :=
  let g := h.segments
  ⟨h.toHandlerInput.region u trace hf,h.cs,h.ss,h.load,⟨g.ds,g.es,g.fs,g.gs,g.fsBase,g.gsBase⟩⟩

theorem ReturningNull.region (h : ReturningNull inst b s) (u : Uart.Bus)
    (trace : List (String × String)) (hf : Frame Region s.external.ram u.ram) :
    ReturningNull inst b (alternateInput s u trace) :=
  ⟨h.toHandlerInput.region u trace hf,h.cs,h.ss⟩
end

theorem Returning.uniform (h : Returning (bindAt e a) b (input e a)) :
    Uniform e a (leave b (input e a)) := by
  letI : Bindings := bindAt e a
  apply leaveUniform h.step rfl
  intro m st hf
  let u : Uart.Bus := ⟨m,st,[],[]⟩
  exact ⟨leave b {input e a with external := u},(h.region u a.cpu.traceEventsRev hf).step,rfl,rfl⟩

theorem ReturningUser.uniform (h : ReturningUser (bindAt e a) b (input e a)) :
    Uniform e a (leaveUser b (input e a)) := by
  letI : Bindings := bindAt e a
  apply leaveUniform h.step rfl
  intro m st hf
  let u : Uart.Bus := ⟨m,st,[],[]⟩
  exact ⟨leaveUser b {input e a with external := u},(h.region u a.cpu.traceEventsRev hf).step,rfl,rfl⟩

theorem ReturningNull.uniform (h : ReturningNull (bindAt e a) b (input e a)) :
    Uniform e a (leaveNull b (input e a)) := by
  letI : Bindings := bindAt e a
  apply leaveUniform h.step rfl
  intro m st hf
  let u : Uart.Bus := ⟨m,st,[],[]⟩
  exact ⟨leaveNull b {input e a with external := u},(h.region u a.cpu.traceEventsRev hf).step,rfl,rfl⟩

end Kernel.Proofs.Direct.RunNmi

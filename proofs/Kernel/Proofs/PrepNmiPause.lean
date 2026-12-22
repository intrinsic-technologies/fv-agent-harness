import Kernel.Proofs.PrepNmiDispatch
import Kernel.Proofs.PrepNmiReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Start (early : Bool) (s : Cpu) : Prop where
  code : Immutable s.external
  ctx : Context early (Normal s)
  run : Prelude.ExecutionReady {Normal s with Current_Event := .No_Event}
  aet : s.AET_EVENT_CTRL.ENABLE = 0
  masked : interruptFlag (Normal s) = 0
  free : s.Event_Blocked.NMI_BLOCKED = false
  text : inText s.RIP

variable {early : Bool} {s x : Cpu}

theorem Start.event (h : Start early s) (ev : Asynchronous_Event_Type) (v : Int) :
    Start early {s with Current_Event := ev, Interrupt_Vector := v} :=
  let q := h.run
  ⟨h.code,h.ctx.event ev v,⟨rfl,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,
    q.breakpoint,q.busLock,q.tf,q.rf,rfl,q.msr⟩,h.aet,h.masked,h.free,h.text⟩

theorem Start.raise (h : Start early s) (a : Option AsyncSignal) :
    Start early (raiseCpuSignal a s) := by
  rcases a with _ | (_ | v)
  · exact h
  · exact h.event .NMI_Event s.Interrupt_Vector
  · exact h.event .Interrupt_Event (Int.ofNat v.val)

theorem Start.accept (h : Start early s) (pending : s.Current_Event = .NMI_Event) :
    Accept early (resetStepFields s) := by
  let q := h.run
  let c := h.ctx
  have bit (i : Nat) (hi : i ≠ 16) :
      (Normal s).RFLAGS.extractLsb' i 1 = s.RFLAGS.extractLsb' i 1 := clean_bit _ _ hi
  have nt := (bit 14 (by decide)).symm.trans c.nt
  have vm := (bit 17 (by decide)).symm.trans c.vm
  have fl : Flags s := ⟨(bit 8 (by decide)).symm.trans q.tf.1,
    (bit 9 (by decide)).symm.trans h.masked,vm,nt⟩
  exact ⟨⟨⟨⟨c.tables.gdtr,c.tables.idtr,c.tables.tr,c.tables.ldtr,c.tables.installed⟩,
    c.backed,c.ss,c.vmx,nt,vm,c.rsp⟩,fl.of_eq rfl,q.active,q.singleStep,q.taskSwitch,rfl⟩,
    rfl,pending,q.sti,q.movss,h.free,h.aet,q.breakpoint,q.busLock⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem reg_stack (early : Bool) (s : Cpu) : regRsp (enter early s) = slot early 0 := by
  change (Vector.set s.GPR 4 (slot early 0))[4] = _
  simp

theorem Start.enter_handler (h : Start early s) : Handler early (enter early s) :=
  let c := h.ctx
  ⟨⟨c.tables.gdtr,c.tables.idtr,c.tables.tr,c.tables.ldtr,
    c.tables.installed.frame ((frame early s s.external).mono fun _ hp hs => hs.off_area hp)⟩,
    c.ss,c.nt,c.vmx⟩

variable [inst : Bindings]

omit [Kernel.Proofs.NetworkConfig] in
theorem core_event (hc : PrepRam.Core inst s) (ev : Asynchronous_Event_Type) (v : Int) :
    PrepRam.Core inst {s with Current_Event := ev, Interrupt_Vector := v} :=
  let m := hc.machine
  ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    hc.cs,hc.priv,hc.debug,hc.seg,hc.stack,hc.root,hc.tables⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem core_raise (hc : PrepRam.Core inst s) (a : Option AsyncSignal) :
    PrepRam.Core inst (raiseCpuSignal a s) := by
  rcases a with _ | (_ | v)
  · exact hc
  · exact core_event hc .NMI_Event s.Interrupt_Vector
  · exact core_event hc .Interrupt_Event (Int.ofNat v.val)

omit [Kernel.Proofs.NetworkConfig] in
theorem core_raw (hc : PrepRam.Core inst (Normal s)) : PrepRam.Core inst s :=
  PrepRam.Core.of_flagsRepeat (s := s) (flags := clean s.RFLAGS) (rep := false) hc

omit [Kernel.Proofs.NetworkConfig] in
theorem enter_core (early : Bool) (hc : PrepRam.Core inst s) :
    PrepRam.Core inst (enter early s) :=
  let k := five_core early hc s
  let m := hc.machine
  ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    hc.cs,hc.priv,hc.debug,hc.seg,hc.stack,hc.root,
    by have ht := k.tables; rw [five_external] at ht; exact ht⟩

structure Paused (early : Bool) (x s : Cpu) : Prop where
  armed : IRQ.Armed s
  code : Immutable s.external
  handler : Handler early s
  restore : Restore early x s
  masked : interruptFlag s = 0
  rip : s.RIP = 0x207290
  block : s.Event_Blocked.NMI_BLOCKED = true

theorem Start.paused (h : Start early s) (hc : PrepRam.Core inst s) :
    Paused early s (enter early s) := by
  let t := enter early s
  have m : PrepRam.Core inst t := enter_core early hc
  have f := m.machine.env.features t
  have q := h.run
  have irq : IRQ.Allowed t := ⟨q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,.inl rfl⟩
  have armed : IRQ.Armed t :=
    ⟨⟨m.cs ▸ kcs_flat,⟨m.machine.lme,m.machine.lma⟩,
      by rw [m.machine.cr4]; exact ⟨rfl,rfl⟩,⟨m.debug⟩,h.aet⟩,
     ⟨irq,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,q.tf,q.rf,
       rfl,rfl⟩,⟨f _,f _,f _,f _,f _,f _⟩,m⟩
  exact ⟨armed,h.code.frame ((frame early s s.external).mono fun _ hp hs => hs.off_code hp),
    h.enter_handler,⟨saved early s s.external,hc.cs,h.ctx.ss,h.text,clean_saved s,reg_stack early s⟩,
    h.masked,rfl,rfl⟩

theorem Paused.event (p : Paused early x s) (ev : Asynchronous_Event_Type) (v : Int)
    (ok : ev = .Interrupt_Event ∨ ev = .NMI_Event) :
    Paused early x {s with Current_Event := ev, Interrupt_Vector := v} := by
  let t := {s with Current_Event := ev, Interrupt_Vector := v}
  have a := p.armed
  have q := a.ready
  have m : PrepRam.Core inst t := core_event (s := s) (inst := inst) a.model ev v
  have f := m.machine.env.features t
  have irq : IRQ.Allowed t := ⟨q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,.inr
    (ok.imp (fun he => ⟨he,p.masked⟩) (fun he => ⟨he,p.block⟩))⟩
  let c := p.handler
  exact ⟨⟨⟨a.cpu.cs,a.cpu.efer,a.cpu.cr4,a.cpu.debug,a.cpu.aet⟩,
    ⟨irq,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
      q.tf,q.rf,q.repeatClear,q.msr⟩,⟨f _,f _,f _,f _,f _,f _⟩,m⟩,p.code,
    ⟨⟨c.tables.gdtr,c.tables.idtr,c.tables.tr,c.tables.ldtr,c.tables.installed⟩,c.ss,c.nt,c.vmx⟩,
    p.restore.same rfl rfl rfl,p.masked,p.rip,p.block⟩

theorem Paused.raise (p : Paused early x s) (a : Option AsyncSignal) :
    Paused early x (raiseCpuSignal a s) := by
  rcases a with _ | (_ | v)
  · exact p
  · exact p.event .NMI_Event s.Interrupt_Vector (.inr rfl)
  · exact p.event .Interrupt_Event (Int.ofNat v.val) (.inl rfl)

theorem Start.deliver (h : Start early s) (hc : PrepRam.Core inst (Normal s))
    (a : Option AsyncSignal) (pending : (raiseCpuSignal a s).Current_Event = .NMI_Event) :
    X86.Machine.step (raiseCpuSignal a s) = some (.next (enter early (raiseCpuSignal a s))) :=
  enter_step (core_raise (core_raw hc) a) ((h.raise a).accept pending)

theorem Start.retire (h : Start early s) (hc : PrepRam.Core inst (Normal s))
    (o : Buffer.Ordered inst) (a b : Option AsyncSignal) :
    let d := raiseCpuSignal b (enter early (raiseCpuSignal a s))
    X86.Machine.step d = some (.next (returnedCpu s d)) := by
  have p := ((h.raise a).paused (core_raise (core_raw hc) a)).raise b
  have step := leave_step p.armed p.code p.rip p.handler p.restore o
  have back (t : Cpu) : returnedCpu (raiseCpuSignal a s) t = returnedCpu s t := by
    rcases a with _ | (_ | _) <;> rfl
  rw [back] at step
  exact step

end Kernel.Proofs.Direct.PrepNmi

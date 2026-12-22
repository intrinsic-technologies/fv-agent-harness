import Kernel.Proofs.PrepCertBase
import Kernel.Proofs.PrepRam

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Boundary (e : PlatformEnv) (hw : Hardware) (s : X86.State Ram) : Prop where
  code : Immutable s.external
  atTime : ∀ p k, PrepRam.Core (GrubBoot.bindings e hw p k) s
  run : Prelude.ExecutionReady {s with Current_Event := .No_Event}
  aet : s.AET_EVENT_CTRL.ENABLE = 0
  masked : interruptFlag s = 0
  free : s.Event_Blocked.NMI_BLOCKED = false
  vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation
  event : s.Current_Event = .No_Event ∨ s.Current_Event = .Interrupt_Event ∨
    s.Current_Event = .NMI_Event

variable {s t : X86.State Ram} {e : PlatformEnv} {hw : Hardware}

omit [Kernel.Proofs.NetworkConfig] in
theorem core_event {inst : Bindings} (h : PrepRam.Core inst s) (ev : Asynchronous_Event_Type)
    (v : Int) : PrepRam.Core inst {s with Current_Event := ev, Interrupt_Vector := v} := by
  have m := h.machine
  exact ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    h.cs,h.priv,h.debug,h.seg,h.stack,h.root,h.tables⟩

theorem Boundary.raise (h : Boundary e hw s) (x : Option AsyncSignal) :
    Boundary e hw (raiseCpuSignal x s) := by
  have q := h.run
  rcases x with _ | (_ | v)
  · exact h
  · exact ⟨h.code,fun p k => core_event (h.atTime p k) .NMI_Event s.Interrupt_Vector,
      q,h.aet,h.masked,h.free,h.vmx,.inr (.inr rfl)⟩
  · exact ⟨h.code,fun p k => core_event (h.atTime p k) .Interrupt_Event (Int.ofNat v.val),
      ⟨rfl,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,q.tf,q.rf,
        q.repeatClear,q.msr⟩,h.aet,h.masked,h.free,h.vmx,.inr (.inl rfl)⟩

theorem Boundary.advance (h : Boundary e hw s) (eq : fixedPart t = fixedPart s)
    (code : Immutable t.external) (keep : Frame BootPT.used s.external t.external) :
    Boundary e hw t := by
  have ev : t.Current_Event = s.Current_Event := congrArg (·.Current_Event) eq
  have fi : interruptFlag t = interruptFlag s :=
    extractLsb'_rflags_of_fixedPart eq 9 (by decide) (by decide) (by decide)
  refine ⟨code,fun p k => PrepRam.Core.transferUsed (inst := GrubBoot.bindings e hw p k)
    (h.atTime p k) eq keep,?_,
    Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) eq) h.aet,fi.trans h.masked,
    Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) eq) h.free,
    Eq.trans (congrArg (·.VMX_Operation_Mode) eq) h.vmx,?_⟩
  · exact executionReady_of_fixedPart h.run
      (congrArg (fun u => {u with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
  · rw [ev]
    exact h.event

theorem Boundary.armed (h : Boundary e hw s) (p : Pci) (k : Nat)
    (clear : s.Current_Event ≠ .NMI_Event) :
    letI : Bindings := GrubBoot.bindings e hw p k
    IRQ.Armed s := by
  letI : Bindings := GrubBoot.bindings e hw p k
  have he : s.Current_Event = .No_Event ∨ s.Current_Event = .Interrupt_Event :=
    h.event.imp_right (fun a => a.resolve_right clear)
  have st := h.atTime p k
  have f := st.machine.env.features s
  have q := h.run
  have irq : IRQ.Allowed s :=
    ⟨q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
      he.imp_right fun hh => .inl ⟨hh,h.masked⟩⟩
  exact ⟨⟨st.cs ▸ kcs_flat,⟨st.machine.lme,st.machine.lma⟩,
      by rw [st.machine.cr4]; exact ⟨rfl,rfl⟩,⟨st.debug⟩,h.aet⟩,
    ⟨irq,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,q.tf,q.rf,
      q.repeatClear,q.msr⟩,
    ⟨f _,f _,f _,f _,f _,f _⟩,st⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem project_raise (x : Option AsyncSignal) (s : X86.State Ram) :
    project (raiseCpuSignal x s) = project s := by
  rcases x with _ | (_ | v) <;> rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Allowed.frame {d : Write} (h : Allowed d) (m : Ram) :
    Frame Protected m (d.ram m) ∧ Frame Scratch m (d.ram m) := by
  cases d with
  | none => exact ⟨Frame.refl _,Frame.refl _⟩
  | store a v => exact ⟨PrepRam.store_frame m a v h.1,PrepRam.store_frame m a v h.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Realizes.frame {d : Effect} (r : Realizes s t d) (h : Allowed d.write) :
    Frame Protected s.external t.external ∧ Frame Scratch s.external t.external := by
  rw [r.ram]
  exact h.frame _

theorem Realizes.advance {d : Effect} (r : Realizes s t d) (h : Allowed d.write)
    (hb : Boundary e hw s) : Boundary e hw t :=
  hb.advance r.fixed (hb.code.frame ((r.frame h).1.mono fun _ hp => .inl hp))
    ((r.frame h).1.mono fun _ hp => .inr (.inl hp))

omit [Kernel.Proofs.NetworkConfig] in
theorem Realizes.result {d : Effect} (r : Realizes s t d) :
    project t = d.apply (project s) := by
  unfold project Effect.apply
  rw [r.ram,r.pc,r.regs,r.flags]

end Kernel.Proofs.Direct.PrepCert

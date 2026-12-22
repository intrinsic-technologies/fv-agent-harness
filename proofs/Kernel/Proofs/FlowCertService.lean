import Kernel.Proofs.FlowCertReplay
import Kernel.Proofs.DmaCold

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {o : StepObs}
variable {t : BusCpu} {d : Effect} {op : Form} {p : Addr} {m : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem Dma.offBar (cfg : Ena.Config) (h : Dma p) : ¬ cfg.bar0Range.contains p := by
  intro hit
  have lo := hit.1
  change cfg.mmioBase.toNat ≤ p.toNat at lo
  rw [Service.bar_base] at lo
  change 0xa8000000 ≤ p.toNat at lo
  have := h.bounds
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem DmaBacked.write (h : DmaBacked m) (z : Write) : DmaBacked (z.ram m) := by
  cases z with
  | none => exact h
  | store a v => exact fun p hp => memStore_isSome m a v p (h p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem DmaBacked.complete (h : DmaBacked t.external.ram) (e : PlatformEnv) (b : PlatformState) :
    DmaBacked (Direct.complete e b t).1.cpu.external := by
  intro p hp
  rw [Service.complete_byte]
  cases Service.lastStore (Direct.complete e b t).2.deviceJournal p with
  | none => exact h p hp
  | some => rfl

structure DmaIssued (e : PlatformEnv) (b : PlatformState) (t : BusCpu) (d : Effect) : Prop where
  uniform : DmaUniform e b t
  write : DmaWrite d.write
  raw : Realizes (input e b) t d

namespace DmaIssued
variable (a : DmaIssued e b t d)
include a

omit [Kernel.Proofs.NetworkConfig] in
theorem ram : t.external.ram = d.write.ram b.cpu.external := by
  rw [a.raw.bus,Write.projection]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem frame : Frame (fun p => ¬ Dma p) b.cpu.external t.external.ram := by
  rw [a.ram]
  exact a.write.keep _

omit [Kernel.Proofs.NetworkConfig] in
theorem bar : Frame b.nic.cfg.bar0Range.contains b.cpu.external t.external.ram :=
  a.frame.mono fun _ inside hit => hit.offBar _ inside

theorem service (h : Live.Ready w e b) :
    Nmi.LiveServiced w e b t (complete e b t).1 (complete e b t).2 := by
  have hw := h.cpu.world
  have step := a.uniform.1
  have cs : b.cpu.CS = kcs := h.cpu.core.cs
  have priv : t.CPL = 0 := Eq.trans (congrArg (·.CPL) a.raw.fixed) h.cpu.core.priv
  have uart : t.external.writesRev = [] := by
    rw [a.raw.bus,(a.write.log _).2]; rfl
  have poll := a.bar.mono (Service.poll_bar _)
  obtain ⟨frame,tail,post⟩ := Service.precise_poll (e := e) (t := t) hw h.precise poll
  obtain ⟨rd,wr⟩ := a.raw.port.empty
  exact ⟨step.retire,step.safe (by rw [cs]; rfl) (.inl priv),
    a.uniform.privateStep hw h.dma h.bar step.retire,a.uniform.noMmio hw,
    ⟨rd,wr,Service.precise_mmio_poll h.precise poll⟩,congrArg List.reverse uart,
    rfl,rfl,rfl,rfl,rfl,frame,post,tail⟩

theorem context (h : Live.Ready w e b) (svc : Nmi.LiveServiced w e b t c o) :
    Nmi.ContextAt e c := by
  apply svc.context h.cpu.world
  apply Nmi.Context.transfer (s := input e b) h.context a.raw.fixed
  · exact a.frame.mono fun _ hp hit => hp.off_nic h.cpu.world (.inl hit)
  · apply (Nmi.Context.backed h.context).frame
    exact a.frame.mono fun _ hp hit => InterruptFrame.off_nic h.cpu.world hp (.inl hit)

theorem ready (h : Live.Ready w e b) (svc : Nmi.LiveServiced w e b t c o) :
    Live.Ready w e c := by
  have hw := h.cpu.world
  have eq : fixedPart c.cpu = fixedPart b.cpu := by rw [svc.cpu]; exact a.raw.fixed
  have ev : c.cpu.Current_Event = b.cpu.Current_Event := congrArg (·.Current_Event) eq
  have fi : interruptFlag c.cpu = interruptFlag b.cpu :=
    extractLsb'_rflags_of_fixedPart eq 9 (by decide) (by decide) (by decide)
  have code : Immutable t.external.ram :=
    h.cpu.code.frame (a.frame.mono fun p hp hit => im_disjoint hw p hp (.inl hit))
  refine ⟨⟨hw,svc.immutable hw code,svc.present hw ?_,?_,?_,
    Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) eq) h.cpu.aet,
    fi.trans h.cpu.masked,Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) eq) h.cpu.free,
    Eq.trans (congrArg (·.VMX_Operation_Mode) eq) h.cpu.vmx,?_⟩,
    a.context h svc,svc.precise,svc.dma h.dma,svc.bar h.bar⟩
  · rw [a.ram]
    exact d.write.present h.cpu.present
  · apply svc.atTime hw
    intro tick
    refine EntryCore.transferUsed (inst := mkStepBindings e.staticBindings tick) (t := t)
      (h.cpu.atTime tick) a.raw.fixed (a.frame.mono ?_)
    intro p hp hit
    have low := hp.area
    have := hit.bounds
    unfold BootPT.area at low
    omega
  · exact executionReady_of_fixedPart h.cpu.run
      (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
  · rw [ev]
    exact h.cpu.event

end DmaIssued

structure OrdinaryStep (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) (t : BusCpu)
    (d : Effect) : Prop where
  step : BusStep e b t
  raw : Realizes (input e b) t d
  fixed : Frame (Fixed w) b.cpu.external t.external.ram
  bar : Frame b.nic.cfg.bar0Range.contains b.cpu.external t.external.ram
  service : Nmi.LiveServiced w e b t (complete e b t).1 (complete e b t).2
  post : Live.Ready w e (complete e b t).1

theorem ordinaryStep (h : Live.Ready w e b) (back : DmaBacked b.cpu.external)
    (clear : ¬ Resume.Pending b) (site : Site b.cpu.RIP op ∨ DmaSite b.cpu.RIP op)
    (guard : op.guard (view b)) :
    ∃ t, OrdinaryStep w e b t (op.eval (view b) (sampleAt (input e b) op.bytes.length b.tsc)) := by
  have hw := h.cpu.world
  rcases site with site | site
  · obtain ⟨t,a⟩ := h.issue clear site guard
    have svc := a.service h
    exact ⟨t,a.uniform.1,a.raw,a.frame.mono (fun _ => Workspace.fixed hw),
      Service.bar_support hw _ (a.frame.mono fun _ => Workspace.device hw),svc,a.ready h svc⟩
  · let sample := sampleAt (input e b) op.bytes.length b.tsc
    obtain ⟨t,u,dma,raw⟩ := site.issue h clear back guard sample
    have a : DmaIssued e b t (op.eval (view b) sample) := ⟨u,dma,raw⟩
    have svc := a.service h
    exact ⟨t,u.1,raw,a.frame.mono (fun p hp hit => fixed_disjoint hw p hp (.inl hit)),
      a.bar,svc,a.ready h svc⟩

end Kernel.Proofs.Direct.FlowCert

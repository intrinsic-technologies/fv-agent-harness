import Kernel.Proofs.ConsoleRunReplay
import Kernel.Proofs.LiveCertificateStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2300000

variable {w : InitialWorld} {e : PlatformEnv} {a c : PlatformState}
  {t : BusCpu} {o : StepObs} {op : Op}

omit [Kernel.Proofs.NetworkConfig] in
theorem uart_not_nic (hw : valid w) (p : Addr) (hu : UartMemory p) :
    ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  change 0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000 at hu
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ DeviceSafe p
  unfold DeviceSafe
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem uart_stable (hw : valid w) (p : Addr) (hu : UartMemory p) :
    Resume.StableByte w p := by
  refine ⟨?_,fun bad => uart_not_nic hw p hu
    (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid bad)⟩
  change 0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000 at hu
  rw [InterruptFrame.inside]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem fixed_not_uart (hw : valid w) (p : Addr) (fix : Fixed w p) : ¬ UartMemory p := by
  intro hu
  rcases fix with code|key|no
  · exact outside_mmio hw p (.inl code) (.inr hu)
  · change 0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000 at hu
    have := (payload_iff hw _ _).mp key
    omega
  · exact no (.inr (.inr (.inr (.inr (.inr (.inr hu))))))

structure Serviced (op : Op) (w : InitialWorld) (e : PlatformEnv)
    (a c : PlatformState) (o : StepObs) : Prop where
  issued : ∃ t, Issued op e a t ∧ c = (complete e a t).1 ∧ o = (complete e a t).2
  step : Kernel.Proofs.Checked.Platform.step e a = .next c o
  safe : Ring0StepSafe e a
  quiet : CpuNicQuiet o
  writes : o.uartWrites = op.output (input e a)
  stores : storesAt e a = op.stores (input e a)
  staging : StagingStep e a c o
  privateStep : PrivateStep w e a c o
  fixed : Frame (Fixed w) a.cpu.external c.cpu.external
  ready : Live.Ready w e c
  mapped : Mapped (input e c)
  pc : c.cpu.RIP = (op.effect (input e a)).pc
  regs : c.cpu.GPR = (op.effect (input e a)).regs
  flags : c.cpu.RFLAGS = (op.effect (input e a)).flags
  pending : c.cpu.Current_Event = a.cpu.Current_Event
  memory : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    ((op.effect (input e a)).write.ram a.cpu.external) c.cpu.external

theorem Issued.service (h : Issued op e a t) (pre : Live.Ready w e a) :
    Serviced op w e a (complete e a t).1 (complete e a t).2 := by
  let c := (complete e a t).1
  have hw := pre.cpu.world
  have keep : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) a.cpu.external t.external.ram :=
    h.frame.mono fun p hp hu => uart_not_nic hw p hu hp
  obtain ⟨frame,_,post⟩ := Service.precise (e := e) (t := t) hw pre.precise keep
  have region : Frame InterruptReplay.Region a.cpu.external c.cpu.external :=
    (h.frame.mono fun p hp hu => InterruptReplay.Region.off_mmio hw p hp (.inr hu)).trans
      (Nmi.liveRegion hw frame)
  have table : Frame BootPT.area a.cpu.external c.cpu.external :=
    region.mono fun _ hp => .inl (.inr (.inl hp))
  have eq : fixedPart c.cpu = fixedPart a.cpu := h.raw.fixed
  have ev : c.cpu.Current_Event = a.cpu.Current_Event := congrArg (·.Current_Event) eq
  have fi : interruptFlag c.cpu = interruptFlag a.cpu :=
    extractLsb'_rflags_of_fixedPart eq 9 (by decide) (by decide) (by decide)
  have ready : Live.Ready w e c := by
    refine ⟨⟨hw,pre.cpu.code.frame (region.mono fun _ hp => .inl (.inl hp)),
      ?_,?_,?_,Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) eq) pre.cpu.aet,
      fi.trans pre.cpu.masked,
      Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) eq) pre.cpu.free,
      Eq.trans (congrArg (·.VMX_Operation_Mode) eq) pre.cpu.vmx,?_⟩,?_,post,pre.dma,pre.bar⟩
    · intro p hp
      rw [region p (.inl (.inr (.inr hp)))]
      exact pre.cpu.present p hp
    · exact fun tick => EntryCore.transfer (inst := mkStepBindings e.staticBindings tick)
        (t := input e c) (pre.cpu.atTime tick) eq table
    · exact executionReady_of_fixedPart pre.cpu.run
        (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
    · rw [ev]; exact pre.cpu.event
    · exact Nmi.Context.transfer (s := input e a) (t := input e c) pre.context eq
        (region.mono fun _ hp => .inr (.inl hp))
        ((Nmi.Context.backed pre.context).frame (region.mono fun _ hp => .inr (.inr hp)))
  have map : Mapped (input e c) := by
    refine ⟨Eq.trans (congrArg (·.CR3) eq) h.map.root,h.map.boot.frame table,
      h.map.slots.frame table,?_⟩
    intro p hp
    change (peek c.cpu.external p).isSome
    rw [frame p (uart_stable hw p hp).2]
    exact Op.backed_of_raw h.raw h.map.page p hp
  obtain ⟨rd,wr⟩ := h.raw.port.empty
  have priv : t.CPL = 0 := Eq.trans (congrArg (·.CPL) h.raw.fixed) pre.cpu.core.priv
  have cs : a.cpu.CS = kcs := pre.cpu.core.cs
  refine ⟨⟨t,h,rfl,rfl⟩,h.step.retire,h.step.safe (by rw [cs]; rfl) (.inl priv),
    ⟨rd,wr,Service.precise_mmio hw pre.precise keep⟩,h.journal.1,h.journal.2,
    h.staging hw pre.dma pre.bar,h.privateStep hw pre.dma pre.bar,
    (h.frame.mono (fixed_not_uart hw)).trans (device_frame_on h.step.retire h.step.ram
      pre.dma pre.bar (fixed_disjoint hw)),ready,map,
    h.raw.pc,h.raw.regs,h.raw.flags,ev,?_⟩
  have ram : t.external.ram = (op.effect (input e a)).write.ram a.cpu.external := by
    rw [h.raw.bus,Write.projection]; rfl
  rw [← ram]
  exact frame

theorem retire (site : op.At (input e a)) (pre : Live.Ready w e a)
    (clear : ¬ Resume.Pending a) (map : Mapped (input e a)) :
    ∃ c o, Serviced op w e a c o := by
  obtain ⟨_,h⟩ := issue site pre.cpu clear map
  exact ⟨_,_,h.service pre⟩

end Kernel.Proofs.Direct.Console

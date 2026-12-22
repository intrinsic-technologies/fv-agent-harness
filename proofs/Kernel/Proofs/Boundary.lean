import Kernel.Proofs.Masked
import Kernel.Proofs.ModuleBacking
import Kernel.Proofs.PageBacking
import Kernel.Proofs.Service
import Kernel.Proofs.Startup
import Kernel.Proofs.ResumeEvents
import Kernel.Proofs.PairBoot
import Kernel.Proofs.Security

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def busOf (b : PlatformState) (status : UInt8) : BusCpu :=
  {b.cpu with external := ⟨b.cpu.external,status,[],[]⟩}

def input (e : PlatformEnv) (b : PlatformState) : BusCpu :=
  busOf b (e.uartStatus b.stepNum)

abbrev bindAt (e : PlatformEnv) (b : PlatformState) :=
  mkStepBindings e.staticBindings b.tsc

def DeviceSafe (p : Addr) :=
  (0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
  (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000)

def Workspace (p : Addr) :=
  (0x20d210 ≤ p.toNat ∧ p.toNat < 0x62a9f0) ∨
  (0x1220000 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
  (0x1a01010 ≤ p.toNat ∧ p.toNat < 0x1a01020) ∨
  (0x1a03000 ≤ p.toNat ∧ p.toNat < 0x1a03010) ∨
  (0x1a06000 ≤ p.toNat ∧ p.toNat < 0x1a08008) ∨
  (0x1c10000 ≤ p.toNat ∧ p.toNat < 0x2090000)

def Inputs (p : Addr) : Prop :=
  Workspace p ∨ InitialArg p ∨ inData p ∨ BootPT.area p ∨ inBSS p ∨ ModuleInput p ∨
  (0x20c000 ≤ p.toNat ∧ p.toNat < 0x20c578)

omit [Kernel.Proofs.NetworkConfig] in
theorem Inputs.rom {p : Addr} (h : inRO p) : Inputs p :=
  .inr (.inr (.inr (.inr (.inr (.inr h)))))

omit [Kernel.Proofs.NetworkConfig] in
theorem Inputs.tables {p : Addr} (h : BootPT.area p) : Inputs p :=
  .inr (.inr (.inr (.inl h)))

def Workspace.cold (p : Addr) : Prop :=
  Workspace p ∧ ¬ (0x62a9c6 ≤ p.toNat ∧ p.toNat < 0x62a9cc) ∧
    ¬ (0x62a9d8 ≤ p.toNat ∧ p.toNat < 0x62a9dc)

omit [Kernel.Proofs.NetworkConfig] in
theorem Inputs.bss {p : Addr} (h : inBSS p) : Inputs p := .inl (.inl h)

def Present (m : Ram) := ∀ p, Inputs p → (peek m p).isSome

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.code {p} (hp : imm p) : ¬ Workspace p := by
  unfold imm inText inRO at hp
  unfold Workspace; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.tables {p} (hp : BootPT.used p) : ¬ Workspace p := by
  unfold BootPT.used at hp
  unfold Workspace; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.device {w : InitialWorld} (hw : valid w) {p} (hp : NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    ¬ Workspace p := by
  unfold NicMemory at hp
  rw [nic_addr hw] at hp
  change DeviceSafe p at hp
  unfold Workspace
  unfold DeviceSafe at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.fixed {w : InitialWorld} (hw : valid w) {p} (hp : Fixed w p) :
    ¬ Workspace p := by
  rcases hp with hc|hk|ho
  · exact code hc
  · have := (payload_iff hw _ _).mp hk
    unfold Workspace; omega
  · intro h
    apply ho
    rcases h with hb|hs|ht
    · left; change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000; omega
    · right; left; change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000; omega
    · right; right; left; change 0x1a00000 ≤ p.toNat ∧ p.toNat < 0x21a00000; omega

structure CpuBoundary (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) : Prop where
  world : valid w
  code : Immutable b.cpu.external
  present : Present b.cpu.external
  atTime : ∀ tick, EntryCore (mkStepBindings e.staticBindings tick) (input e b)
  run : Prelude.ExecutionReady {b.cpu with Current_Event := .No_Event}
  aet : b.cpu.AET_EVENT_CTRL.ENABLE = 0
  masked : interruptFlag b.cpu = 0
  free : b.cpu.Event_Blocked.NMI_BLOCKED = false
  vmx : b.cpu.VMX_Operation_Mode = .Outside_VMX_Operation
  event : b.cpu.Current_Event = .No_Event ∨ b.cpu.Current_Event = .Interrupt_Event ∨
    b.cpu.Current_Event = .NMI_Event

structure Boundary (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) : Prop
    extends CpuBoundary w e b where
  cold : Service.Cold w b

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
variable {sig : SignalSchedule} {i : Nat}

theorem initial_present (hb : Booted pin w e b) : Present b.cpu.external := by
  have hs := boot_args hb
  have byte (a : Nat) (p : Addr) (lo : a ≤ p.toNat) :
      p = BitVec.ofNat 64 a + BitVec.ofNat 64 (p.toNat-a) := by
    rw [← BitVec.ofNat_add,Nat.add_sub_cancel' lo]
    simp
  have stack (p : Addr) (lo : 0x1220000 ≤ p.toNat) (hi : p.toNat < 0x123fff8) :
      (peek b.cpu.external p).isSome := by rw [hs.stack p lo hi]; rfl
  intro p hp
  have cover : InitialArg p ∨ inData p ∨ BootPT.area p ∨ inBSS p ∨ ModuleInput p ∨
      (0x20c000 ≤ p.toNat ∧ p.toNat < 0x20c578) := by
    rcases hp with hw|rest
    · unfold InitialArg inData BootPT.area inBSS
      unfold Workspace at hw
      omega
    · exact rest
  rcases cover with (hp|hp)|hd|ht|hz|hm|hcfg
  · by_cases lt : p.toNat < 0x801020
    · rw [byte _ p hp.1,hs.seed _ (by omega)]; rfl
    · rw [byte 0x801020 p (by omega),hs.epoch _ (by omega)]; rfl
  · by_cases lt : p.toNat < 0x123fff8
    · exact stack p hp.1 lt
    · rw [byte 0x123fff8 p (by omega),hs.ret _ (by omega)]; rfl

  · exact PageBacking.data_present hb hd
  · exact PageBacking.present hb ht
  · rw [boot_bss hb p hz]; rfl
  · exact module_present hb hm
  · rw [boot_immutable hb p (.inr (by unfold inRO; omega))]
    rfl

theorem Boundary.boot (hb : Booted pin w e b) : Boundary w e b := by
  have pt := BootPT.boot hb
  have hs := entry hb
  have root : b.cpu.CR3 = 0x1a00000 := hs.root.trans (congrArg LayoutConfig.kernelPml4 hb.1.1.layoutIsC6iMetal)
  obtain ⟨d,hd,_⟩ := hs.memory
  refine ⟨⟨hb.1,boot_immutable hb,initial_present hb,?_,?_,?_,hs.masked,hs.unblocked,?_,?_⟩,Service.boot hb⟩
  · intro tick
    have facts : Cache.Firmware (input e b) ∧
        (input e b).IA32_EFER.NXE = 1 ∧ (input e b).IA32_EFER.LME = 1 ∧
        (input e b).IA32_EFER.LMA = 1 := by
      rw [boot_entry_eq hb hd]
      exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
    refine ⟨⟨facts.1,⟨e,hb.2.1,rfl,rfl⟩,hs.cr4,facts.2.1,facts.2.2.1,facts.2.2.2,
      show b.cpu.CR3.toNat < 2^38 by rw [root]; decide⟩,?_,hs.ring,?_,?_,?_,?_⟩
    · rw [boot_entry_eq hb hd]; rfl
    · rw [boot_entry_eq hb hd]; rfl
    · rw [boot_entry_eq hb hd]; intro j; cases j <;> exact ⟨rfl,rfl⟩
    · change LowMap _ b.cpu.external b.cpu.CR3
      rw [root]; exact LowMap.boot (inst := mkStepBindings e.staticBindings tick) pt
    · rw [boot_entry_eq hb hd]; rfl
  · rw [boot_entry_eq hb hd]
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨?_⟩,⟨?_⟩,rfl,rfl⟩
    · change (2#64).extractLsb' 8 1 = 0; decide
    · change (2#64).extractLsb' 16 1 = 0; decide
  · rw [boot_entry_eq hb hd]; rfl
  · rw [boot_entry_eq hb hd]; rfl
  · rw [boot_entry_eq hb hd]
    change (if w.bootHandoff.interruptPending then Asynchronous_Event_Type.Interrupt_Event
      else .No_Event) = _ ∨ _
    cases h : w.bootHandoff.interruptPending
    · exact .inl rfl
    · right; left
      change (if w.bootHandoff.interruptPending then Asynchronous_Event_Type.Interrupt_Event
        else .No_Event) = _
      rw [h]; rfl

theorem CpuBoundary.core (h : CpuBoundary w e b) : EntryCore (bindAt e b) (input e b) :=
  h.atTime b.tsc

omit [Kernel.Proofs.NetworkConfig] in
theorem Core.event {s : BusCpu} {inst} (h : Core inst s) (ev : Asynchronous_Event_Type) (v : Int) :
    Core inst {s with Current_Event := ev, Interrupt_Vector := v} := by
  have m := h.machine
  exact ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    h.cs,h.code,h.mode,h.rpl,h.priv,h.debug,h.seg,h.mapping,h.stack⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem EntryCore.event {s : BusCpu} {inst} (h : EntryCore inst s) (ev : Asynchronous_Event_Type) (v : Int) :
    EntryCore inst {s with Current_Event := ev, Interrupt_Vector := v} := by
  have m := h.machine
  exact ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    h.cs,h.priv,h.debug,h.seg,h.mapping,h.stack⟩

theorem CpuBoundary.raise (h : CpuBoundary w e b) (x : Option AsyncSignal) :
    CpuBoundary w e (raiseSignal x b) := by
  have q := h.run
  rcases x with _ | (_ | v)
  · exact h
  · exact ⟨h.world,h.code,h.present,
      fun tick => (h.atTime tick).event .NMI_Event b.cpu.Interrupt_Vector,
      q,h.aet,h.masked,h.free,h.vmx,.inr (.inr rfl)⟩
  · exact ⟨h.world,h.code,h.present,
      fun tick => (h.atTime tick).event .Interrupt_Event (Int.ofNat v.val),
      ⟨rfl,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,q.tf,q.rf,
        q.repeatClear,q.msr⟩,h.aet,h.masked,h.free,h.vmx,.inr (.inl rfl)⟩

theorem Boundary.raise (h : Boundary w e b) (x : Option AsyncSignal) :
    Boundary w e (raiseSignal x b) := ⟨h.toCpuBoundary.raise x,h.cold.raise x⟩

theorem Boundary.advance (h : Boundary w e b) (hc : Service.Cold w c)
    (eq : fixedPart c.cpu = fixedPart b.cpu)
    (keep : Frame (fun p => ¬ Workspace p) b.cpu.external c.cpu.external)
    (pr : Present c.cpu.external) : Boundary w e c := by
  have ev : c.cpu.Current_Event = b.cpu.Current_Event := congrArg (·.Current_Event) eq
  have fi : interruptFlag c.cpu = interruptFlag b.cpu :=
    extractLsb'_rflags_of_fixedPart eq 9 (by decide) (by decide) (by decide)
  refine ⟨⟨h.world,h.code.frame (fun p hp => keep p (Workspace.code hp)),pr,?_,?_,
    Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) eq) h.aet,fi.trans h.masked,
    Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) eq) h.free,
    Eq.trans (congrArg (·.VMX_Operation_Mode) eq) h.vmx,?_⟩,hc⟩
  · exact fun tick => EntryCore.transferUsed (inst := mkStepBindings e.staticBindings tick) (t := input e c) (h.atTime tick) eq (fun p hp => keep p (Workspace.tables hp))
  · exact executionReady_of_fixedPart h.run
      (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
  · rw [ev]; exact h.event

theorem CpuBoundary.armed (h : CpuBoundary w e b) (n : ¬ Resume.Pending b) :
    letI : Bindings := bindAt e b
    IRQ.Armed (input e b) := by
  letI : Bindings := bindAt e b
  have he : b.cpu.Current_Event = .No_Event ∨ b.cpu.Current_Event = .Interrupt_Event :=
    h.event.imp_right (fun p => p.resolve_right n)
  have f := h.core.machine.env.features (input e b)
  have q := h.run
  have st := h.core
  have irq : IRQ.Allowed (input e b) :=
    ⟨q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
      he.imp_right fun hh => .inl ⟨hh,h.masked⟩⟩
  exact ⟨⟨st.cs ▸ kcs_flat,⟨st.machine.lme,st.machine.lma⟩,
      by rw [st.machine.cr4]; exact ⟨rfl,rfl⟩,⟨st.debug⟩,h.aet⟩,
    ⟨irq,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,q.tf,q.rf,
      q.repeatClear,q.msr⟩,
    ⟨f _,f _,f _,f _,f _,f _⟩,st.flat⟩
end Kernel.Proofs.Direct

import Kernel.Proofs.ColdTrace
import Kernel.Proofs.InterruptPush
import Kernel.Proofs.DescriptorRead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.InterruptReplay
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Region (p : Addr) : Prop :=
  Support p ∨ Descriptors.Area p ∨ NmiFrameBytes awsInterruptProfile p

def Uniform (e : PlatformEnv) (a : PlatformState) (t : BusCpu) : Prop :=
  BusStep e a t ∧ ∀ {m : Ram} (status : UInt8) {P : Addr → Prop},
    (∀ p, Region p → ¬ P p) → AgreeOutside P m a.cpu.external →
    letI : Bindings := bindAt e a
    ∃ u, Uart.instruction {a.cpu with external := m} status = some (.next u) ∧
      Replay P t u ⟨m,status,[],[]⟩

variable {w : InitialWorld} {e : PlatformEnv} {a b c y : PlatformState}
  {sig : SignalSchedule} {k : Nat} {o : StepObs} {s t u : BusCpu}
  {m n : Ram} {P : Addr → Prop} {status : UInt8}

omit [Kernel.Proofs.NetworkConfig] in
theorem Region.low {p : Addr} (hp : Region p) : p.toNat < 2^30 := by
  rcases hp with h | h | h
  · exact h.low
  · exact Nat.lt_trans h.2 (by decide)
  · exact Nat.lt_trans ((InterruptFrame.inside p).mp h).2 (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem Region.off_mmio (hw : valid w) (p : Addr) (hp : Region p) : ¬ MmioMemory w p := by
  have low := hp.low
  unfold MmioMemory
  rw [nic_addr hw]
  change ¬ ((0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) ∨
    (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000))
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Region.off_payload (hw : valid w) (id : InodeId) (p : Addr) (hp : Region p) :
    ¬ w.inPayload id p := by
  have low := hp.low
  rw [payload_iff hw]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem region_frame (sep : ∀ p, Region p → ¬ P p) (same : AgreeOutside P n m) :
    Frame Region m n := fun p hp => same p (sep p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem core [inst : Bindings] (hc : EntryCore inst s) (other : Uart.Bus)
    (f : Frame Region s.external.ram other.ram) : EntryCore inst {s with external := other} :=
  hc.transfer rfl (f.mono fun _ h => .inl (.inr (.inl h)))

omit [Kernel.Proofs.NetworkConfig] in
theorem tables (h : DescriptorRead.Tables s) (other : Uart.Bus)
    (f : Frame Region s.external.ram other.ram) :
    DescriptorRead.Tables {s with external := other} :=
  ⟨h.gdtr,h.idtr,h.tr,h.ldtr,h.installed.frame (f.mono fun _ hp => .inr (.inl hp))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem backed (h : InterruptFrame.Backed m) (f : Frame Region m n) :
    InterruptFrame.Backed n :=
  h.frame (f.mono fun _ hp => .inr (.inr hp))

omit [Kernel.Proofs.NetworkConfig] in
theorem saved {x : X86.State Ram} (h : InterruptFrame.Saved x m) (f : Frame Region m n) :
    InterruptFrame.Saved x n :=
  h.frame (f.mono fun _ hp => .inr (.inr hp))

omit [Kernel.Proofs.NetworkConfig] in
theorem enterReplay (x : X86.State Ram)
    (left : t.external = InterruptFrame.pushed x (input e a).external)
    (right : u.external = InterruptFrame.pushed x ⟨m,status,[],[]⟩)
    (cpu : {t with external := u.external} = u)
    (sep : ∀ p, Region p → ¬ P p) (same : AgreeOutside P m a.cpu.external) :
    Replay P t u ⟨m,status,[],[]⟩ := by
  let alt : Uart.Bus := ⟨m,status,[],[]⟩
  refine ⟨⟨cpu,?_,?_⟩,?_,?_⟩
  · rw [left,right,InterruptFrame.quiet,InterruptFrame.quiet]
    rfl
  · rw [left,right]
    exact InterruptFrame.pushed_agree x (input e a).external alt (fun p hp => (same p hp).symm)
  · rw [right]
    exact fun p hp => InterruptFrame.frame x alt p (fun hit => sep p (.inr (.inr hit)) hp)
  · have journals : t.external.storesRev.reverse = u.external.storesRev.reverse := by
      rw [left,right,InterruptFrame.chronological,InterruptFrame.chronological]
      rfl
    have rev := congrArg List.reverse journals
    rw [List.reverse_reverse,List.reverse_reverse] at rev
    exact rev

omit [Kernel.Proofs.NetworkConfig] in
theorem leaveReplay (left : t.external = (input e a).external)
    (right : u.external = ⟨m,status,[],[]⟩)
    (cpu : {t with external := u.external} = u)
    (_sep : ∀ p, Region p → ¬ P p) (same : AgreeOutside P m a.cpu.external) :
    Replay P t u ⟨m,status,[],[]⟩ := by
  refine ⟨⟨cpu,?_,?_⟩,?_,?_⟩
  · rw [left,right]
    rfl
  · rw [left,right]
    exact fun p hp => (same p hp).symm
  · rw [right]
    exact fun _ _ => rfl
  · rw [left,right]
    rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Uniform.noMmio (h : Uniform e a t) (hw : valid w) : CpuNoMmioReads w e a := by
  letI : Bindings := bindAt e a
  have step : Uart.instruction a.cpu (e.uartStatus a.stepNum) = some (.next t) := h.1
  refine ⟨{t with external := t.external.ram},t.external.writesRev.reverse,?_,?_⟩
  · unfold Uart.runCpu
    rw [step]
  · intro st other _ same
    obtain ⟨u,next,rel⟩ := h.2 st (Region.off_mmio hw) same
    refine ⟨{u with external := u.external.ram},?_,?_,rel.agree.ram,rel.untouched⟩
    · unfold Uart.runCpu
      rw [next,rel.agree.uart]
    · exact congrArg (fun z : BusCpu => {z with external := u.external.ram}) rel.agree.cpu

omit [Kernel.Proofs.NetworkConfig] in
theorem Uniform.replay (h : Uniform e a t) (sep : ∀ p, Region p → ¬ P p)
    (same : StatesAgreeOutside P a y) :
    ∃ u, BusStep e y u ∧ Replay P t u (input e y).external := by
  have frame : AgreeOutside P y.cpu.external a.cpu.external :=
    fun p hp => (same.2.2.2.2.2 p hp).symm
  obtain ⟨u,next,rel⟩ := h.2 (e.uartStatus y.stepNum) sep frame
  refine ⟨u,?_,rel⟩
  unfold BusStep
  rw [← same.2.2.1,← same.2.2.2.2.1]
  exact next

omit [Kernel.Proofs.NetworkConfig] in
theorem Uniform.privateOfConfig (h : Uniform e a t) (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (step : Kernel.Proofs.Checked.Platform.step e a = .next c o) : PrivateStep w e a c o := by
  obtain ⟨x,hx,rfl,rfl⟩ := retired_iff.mp step
  have eq := RunSecurity.bus_unique hx h.1
  subst x
  constructor
  intro alt same
  obtain ⟨u,hu,rel⟩ := h.replay (Region.off_payload hw 3) same
  obtain ⟨obs,post⟩ := Service.paired_key hw e same dma bar
    rel.agree.cpu rel.agree.uart rel.agree.ram
  have cfg := congrArg NicState.cfg same.1
  refine ⟨_,?_,post,?_,?_⟩
  · rw [obs]
    exact hu.retire
  · rw [h.1.stores,hu.stores,rel.journal]
  · have cpu : Frame (w.inPayload 3) alt.cpu.external u.external.ram := rel.untouched
    exact cpu.trans (device_frame_on hu.retire hu.ram
      (cfg ▸ dma) (cfg ▸ bar) (key_disjoint hw))

omit [Kernel.Proofs.NetworkConfig] in
theorem Uniform.privateStep (h : Uniform e a t) (hw : valid w)
    (cold : Service.Cold w a) (step : Kernel.Proofs.Checked.Platform.step e a = .next c o) :
    PrivateStep w e a c o :=
  h.privateOfConfig hw cold.dma cold.bar step

omit [Kernel.Proofs.NetworkConfig] in
theorem Uniform.cold (h : Uniform e (raiseSignal (sig k) b) t) (hw : valid w)
    (cold : Service.Cold w (raiseSignal (sig k) b))
    (keep : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) (raiseSignal (sig k) b).cpu.external t.external.ram)
    (edge : Edge e sig k b c {}) (ip : inText b.cpu.RIP)
    (safe : Ring0StepSafe e (raiseSignal (sig k) b))
    (frame : Frame (Fixed w) b.cpu.external c.cpu.external) (priv : c.cpu.CPL = 0)
    (masked : interruptFlag c.cpu = 0)
    (stores : ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) b) →
      NmiFrameBytes awsInterruptProfile p) :
    ColdEdge w e sig k b c {} := by
  refine ⟨ip,rfl,safe,h.noMmio hw,frame,priv,masked,fun p v hv => .inr (stores p v hv),
    h.privateStep hw cold edge,?_⟩
  intro rx
  unfold Edge
  rw [Service.rx_step cold h.1 keep rx]
  exact edge

omit [Kernel.Proofs.NetworkConfig] in
theorem enterUniform (x : X86.State Ram) (actual : BusStep e a t)
    (left : t.external = InterruptFrame.pushed x (input e a).external)
    (other : ∀ {m : Ram} (st : UInt8), Frame Region a.cpu.external m →
      letI : Bindings := bindAt e a
      ∃ u, Uart.instruction {a.cpu with external := m} st = some (.next u) ∧
        u.external = InterruptFrame.pushed x ⟨m,st,[],[]⟩ ∧ {t with external := u.external} = u) :
    Uniform e a t := by
  refine ⟨actual,?_⟩
  intro m st P sep same
  obtain ⟨u,step,right,cpu⟩ := other st (region_frame sep same)
  exact ⟨u,step,enterReplay x left right cpu sep same⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem leaveUniform (actual : BusStep e a t) (left : t.external = (input e a).external)
    (other : ∀ {m : Ram} (st : UInt8), Frame Region a.cpu.external m →
      letI : Bindings := bindAt e a
      ∃ u, Uart.instruction {a.cpu with external := m} st = some (.next u) ∧
        u.external = ⟨m,st,[],[]⟩ ∧ {t with external := u.external} = u) :
    Uniform e a t := by
  refine ⟨actual,?_⟩
  intro m st P sep same
  obtain ⟨u,step,right,cpu⟩ := other st (region_frame sep same)
  exact ⟨u,step,leaveReplay left right cpu sep same⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem enter_stores (x : X86.State Ram) (step : BusStep e a t)
    (left : t.external = InterruptFrame.pushed x (input e a).external) :
    ((storesAt e a).map Prod.fst).Perm (nmiFrameAddresses awsInterruptProfile) := by
  rw [step.stores,left]
  exact InterruptFrame.stores x _ rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem leave_stores (step : BusStep e a t) (left : t.external = (input e a).external) :
    storesAt e a = [] := by
  rw [step.stores,left]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem fixed_outside (hw : valid w) (p : Addr) (h : Fixed w p) :
    ¬ NmiFrameBytes awsInterruptProfile p := by
  intro hit
  have lo := (InterruptFrame.inside p).mp hit
  rcases h with code | key | undeclared
  · unfold imm inText inRO at code
    omega
  · exact Region.off_payload hw 3 p (.inr (.inr hit)) key
  · apply undeclared
    right
    left
    change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Uniform.coldOfFrame (h : Uniform e (raiseSignal (sig k) b) t) (hw : valid w)
    (cold : Service.Cold w (raiseSignal (sig k) b))
    (edge : Edge e sig k b c {}) (ip : inText b.cpu.RIP)
    (safe : Ring0StepSafe e (raiseSignal (sig k) b)) (priv : c.cpu.CPL = 0)
    (masked : interruptFlag c.cpu = 0)
    (cpu : Frame (fun p => ¬ NmiFrameBytes awsInterruptProfile p)
      (raiseSignal (sig k) b).cpu.external t.external.ram)
    (stores : ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) b) →
      NmiFrameBytes awsInterruptProfile p) :
    ColdEdge w e sig k b c {} := by
  have keep : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) (raiseSignal (sig k) b).cpu.external t.external.ram :=
    cpu.mono fun _ hp hit => InterruptFrame.off_nic hw hit hp
  have frame : Frame (Fixed w) b.cpu.external c.cpu.external := by
    rw [← (raised_fields (sig k) b).2.2.2.2.1]
    exact (cpu.mono (fixed_outside hw)).trans
      (device_frame_on edge h.1.ram cold.dma cold.bar (fixed_disjoint hw))
  exact h.cold hw cold keep edge ip safe frame priv masked stores

omit [Kernel.Proofs.NetworkConfig] in
theorem Uniform.coldEnter (h : Uniform e (raiseSignal (sig k) b) t) (hw : valid w)
    (cold : Service.Cold w (raiseSignal (sig k) b))
    (edge : Edge e sig k b c {}) (ip : inText b.cpu.RIP)
    (safe : Ring0StepSafe e (raiseSignal (sig k) b)) (priv : c.cpu.CPL = 0)
    (masked : interruptFlag c.cpu = 0) (x : X86.State Ram)
    (left : t.external = InterruptFrame.pushed x (input e (raiseSignal (sig k) b)).external) :
    ColdEdge w e sig k b c {} := by
  apply h.coldOfFrame hw cold edge ip safe priv masked
  · rw [left]
    exact InterruptFrame.frame x _
  · exact perm_nmiFrameAddresses_subset (prof := awsInterruptProfile) (by decide) (by decide)
      (enter_stores x h.1 left)

omit [Kernel.Proofs.NetworkConfig] in
theorem Uniform.coldLeave (h : Uniform e (raiseSignal (sig k) b) t) (hw : valid w)
    (cold : Service.Cold w (raiseSignal (sig k) b))
    (edge : Edge e sig k b c {}) (ip : inText b.cpu.RIP)
    (safe : Ring0StepSafe e (raiseSignal (sig k) b)) (priv : c.cpu.CPL = 0)
    (masked : interruptFlag c.cpu = 0)
    (left : t.external = (input e (raiseSignal (sig k) b)).external) :
    ColdEdge w e sig k b c {} := by
  apply h.coldOfFrame hw cold edge ip safe priv masked
  · rw [left]
    exact .refl _
  · rw [leave_stores h.1 left]
    exact fun _ _ h => nomatch h

end Kernel.Proofs.Direct.InterruptReplay

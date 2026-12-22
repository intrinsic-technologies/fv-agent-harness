import Kernel.Proofs.NicAdminLoad
import Kernel.Proofs.LiveCertificateReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}
  {s t : BusCpu} {op : Form} {eff : Effect} {P : Addr → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem LoadSite.replay [Bindings] (site : LoadSite s.RIP op) (h : CpuInput s)
    (backed : DmaBacked s.external.ram) (g : op.guard (project s))
    (step : X86.Machine.step s = some (.next t)) (other : Uart.Bus)
    (sep : ∀ p, Support p ∨ Dma p → ¬ P p) (same : AgreeOutside P other.ram s.external.ram)
    (log : s.external.storesRev = other.storesRev)
    (out : s.external.writesRev = other.writesRev) :
    ∃ u, X86.Machine.step {s with external := other} = some (.next u) ∧ Replay P t u other := by
  let s' := {s with external := other}
  have frame : Frame Support s.external.ram other.ram := fun p hp => same p (sep p (.inl hp))
  have dma : Frame Dma s.external.ram other.ram := fun p hp => same p (sep p (.inr hp))
  have alt : DmaBacked other.ram := by
    intro p hp
    rw [dma p hp]
    exact backed p hp
  have related : Matches (project s) (project s') := ⟨rfl,rfl,rfl,
    frame.mono fun _ hp => .inr (.inr hp)⟩
  obtain ⟨g',eq⟩ := site.stable related g
  let sample := sampleAt s op.bytes.length 0
  obtain ⟨none,v,sv,bv,left⟩ := site.checked s h backed site.bytes g sample
  obtain ⟨_,u,su,bu,right⟩ :=
    site.checked s' (h.alternate other frame) alt site.bytes g' sample
  have sameT : v = t := StepResult.next.inj (Option.some.inj (sv.symm.trans step))
  subst v
  rw [eq dma sample sample] at right
  have allowed : (op.eval (project s) sample).write.allowed := by rw [none]; trivial
  exact ⟨u,su,left.replay right (bv.trans bu.symm) allowed
    (fun p hp => sep p (.inl hp)) same log out⟩

structure LoadIssue (e : PlatformEnv) (b : PlatformState) (t : BusCpu) (eff : Effect) : Prop where
  step : BusStep e b t
  raw : Realizes (input e b) t eff
  none : eff.write = .none
  replay : ∀ {m : Ram} (status : UInt8) {P : Addr → Prop},
    (∀ p, Support p ∨ Dma p → ¬ P p) → AgreeOutside P m b.cpu.external →
    letI : Bindings := bindAt e b
    ∃ u, Uart.instruction {b.cpu with external := m} status = some (.next u) ∧
      Replay P t u ⟨m,status,[],[]⟩

theorem LoadSite.issue (site : LoadSite b.cpu.RIP op) (h : Live.Ready w e b)
    (backed : DmaBacked b.cpu.external) (clear : ¬ Resume.Pending b)
    (g : op.guard (view b)) (sample : Sample) :
    ∃ t, LoadIssue e b t (op.eval (view b) sample) := by
  letI : Bindings := bindAt e b
  have cpu := h.cpu.cpuInput clear
  obtain ⟨none,t,step,_,raw⟩ := site.checked (input e b) cpu backed site.bytes g sample
  refine ⟨t,step,raw,none,?_⟩
  intro m status P sep same
  exact LoadSite.replay (s := input e b) site cpu backed g step ⟨m,status,[],[]⟩ sep same rfl rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem LoadIssue.bus (h : LoadIssue e b t eff) : t.external = (input e b).external := by
  rw [h.raw.bus,h.none]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem LoadIssue.memory (h : LoadIssue e b t eff) :
    retiredMemory e b = some b.cpu.external := by
  rw [h.step.ram,h.bus]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem LoadIssue.stores (h : LoadIssue e b t eff) : storesAt e b = [] := by
  rw [h.step.stores,h.bus]
  rfl

end Kernel.Proofs.Direct.NicAdmin

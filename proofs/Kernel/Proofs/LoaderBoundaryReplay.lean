import Kernel.Proofs.LoaderBoundaryBoot
import Kernel.Proofs.LoaderBoundaryCert
import Kernel.Proofs.ConsoleRunStaging
import Kernel.Proofs.LiveCertificateReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {a b c y : PlatformState} {o : StepObs}
  {s t u : BusCpu} {eff : Effect} {P : Addr → Prop} {op : Form} {p : Addr}

def Footprint (p : Addr) : Prop := Direct.Support p ∨ RoleLoader.Area p

omit [Kernel.Proofs.NetworkConfig] in
theorem Footprint.inputs (h : Inputs p) : Footprint p :=
  h.imp_left fun old => .inr (.inr old)

omit [Kernel.Proofs.NetworkConfig] in
theorem Footprint.mmio (hw : valid w) (p : Addr) (h : Footprint p) : ¬ MmioMemory w p := by
  rcases h with old | area
  · exact outside_mmio hw p old
  unfold MmioMemory
  rw [nic_addr hw]
  change ¬ ((0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) ∨
    (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000))
  unfold RoleLoader.Area at area
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Footprint.payload (hw : valid w) (p : Addr) (h : Footprint p) : ¬ w.inPayload 3 p := by
  rcases h with old | area
  · exact outside_payload hw 3 p old
  rw [payload_iff hw]
  unfold RoleLoader.Area at area
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Footprint.staging (p : Addr) (h : Footprint p) : ¬ Console.Staging p := by
  rcases h with old | area
  · exact Console.Staging.off_region p (.inl old)
  intro hit
  have := hit.bounds
  unfold RoleLoader.Area at area
  omega

structure Ready (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) : Prop
    extends Live.Ready w e b where
  present : Present b.cpu.external

theorem Ready.raise (h : Ready w e b) (signal : Option AsyncSignal) :
    Ready w e (raiseSignal signal b) :=
  ⟨h.toReady.raise signal,by rw [(raised_fields signal b).2.2.2.2.1]; exact h.present⟩

theorem Ready.cpuInput (h : Ready w e b) (clear : ¬ Resume.Pending b) :
    letI : Bindings := bindAt e b
    CpuInput (input e b) := by
  letI : Bindings := bindAt e b
  exact ⟨h.cpu.armed clear,h.cpu.code.codeImage,h.present⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem CpuInput.alternate [Bindings] (h : CpuInput s) (other : Uart.Bus)
    (fr : Frame Footprint s.external.ram other.ram) : CpuInput {s with external := other} :=
  let alt := h.direct.alternate other (fr.mono fun _ => Or.inl)
  ⟨alt.armed,alt.code,h.present.frame (fr.mono fun _ => Footprint.inputs)⟩

def Uniform (e : PlatformEnv) (b : PlatformState) (t : BusCpu) : Prop :=
  BusStep e b t ∧ ∀ {m : Ram} (status : UInt8) {P : Addr → Prop},
    (∀ p, Footprint p → ¬ P p) → AgreeOutside P m b.cpu.external →
    letI : Bindings := bindAt e b
    ∃ u, Uart.instruction {b.cpu with external := m} status = some (.next u) ∧
      Replay P t u ⟨m,status,[],[]⟩

structure Issued (e : PlatformEnv) (b : PlatformState) (t : BusCpu) (eff : Effect) : Prop where
  uniform : Uniform e b t
  allowed : Allowed eff.write
  raw : Realizes (input e b) t eff

omit [Kernel.Proofs.NetworkConfig] in
theorem replay {other : Uart.Bus} (h : Realizes s t eff)
    (j : Realizes {s with external := other} u eff) (r : residue t = residue u)
    (hw : Allowed eff.write) (sep : ∀ p, Footprint p → ¬ P p)
    (same : AgreeOutside P other.ram s.external.ram)
    (log : s.external.storesRev = other.storesRev)
    (out : s.external.writesRev = other.writesRev) : Replay P t u other := by
  have wr := hw.log s.external
  have wr' := hw.log other
  have mem : Frame (fun p => ¬ P p) s.external.ram other.ram := same
  refine ⟨⟨h.full j r,?_,?_⟩,?_,?_⟩
  · rw [h.bus,j.bus,wr.2,wr'.2,out]
  · rw [h.bus,j.bus,Write.projection,Write.projection]
    exact fun p hp => (Write.pair (z := eff.write) mem p hp).symm
  · rw [j.bus,Write.projection]
    exact fun p hp => hw.keep _ p fun hit => sep p (.inputs (.inl hit.input)) hp
  · rw [h.bus,j.bus,wr.1,wr'.1,log]

theorem Ready.issue (h : Ready w e b) (clear : ¬ Resume.Pending b)
    (site : Site b.cpu.RIP op) (guard : op.guard (view b)) :
    ∃ t, Issued e b t (op.eval (view b) (sampleAt (input e b) op.bytes.length b.tsc)) := by
  letI : Bindings := bindAt e b
  have cpu := h.cpuInput clear
  obtain ⟨allowed,t,step,book,raw⟩ :=
    site.checked b.tsc rfl (input e b) cpu h.cpu.vmx site.bytes guard
  refine ⟨t,⟨step,?_⟩,allowed,raw⟩
  intro m status P sep same
  let alt : Uart.Bus := ⟨m,status,[],[]⟩
  let s := {input e b with external := alt}
  have fr : Frame Footprint b.cpu.external m := fun p hp => same p (sep p hp)
  have related : Matches (view b) (project s) := ⟨rfl,rfl,rfl,fr.mono fun _ => Footprint.inputs⟩
  obtain ⟨g,eq⟩ := site.stable related guard
  obtain ⟨_,u,step',book',raw'⟩ :=
    site.checked b.tsc rfl s (cpu.alternate alt fr) h.cpu.vmx site.bytes g
  rw [eq] at raw'
  exact ⟨u,step',replay raw raw' (book.trans book'.symm) allowed sep same rfl rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Uniform.noMmio (h : Uniform e a t) (hw : valid w) : CpuNoMmioReads w e a := by
  letI : Bindings := bindAt e a
  have step : Uart.instruction a.cpu (e.uartStatus a.stepNum) = some (.next t) := h.1
  refine ⟨{t with external := t.external.ram},t.external.writesRev.reverse,?_,?_⟩
  · unfold Uart.runCpu
    rw [step]
  · intro st other _ same
    obtain ⟨u,next,rel⟩ := h.2 st (Footprint.mmio hw) same
    refine ⟨{u with external := u.external.ram},?_,?_,rel.agree.ram,rel.untouched⟩
    · unfold Uart.runCpu
      rw [next,rel.agree.uart]
    · exact congrArg (fun z : BusCpu => {z with external := u.external.ram}) rel.agree.cpu

omit [Kernel.Proofs.NetworkConfig] in
theorem Uniform.replay (h : Uniform e a t) (sep : ∀ p, Footprint p → ¬ P p)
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
  obtain ⟨u,hu,rel⟩ := h.replay (Footprint.payload hw) same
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
theorem Uniform.staging (h : Uniform e a t) (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase) :
    Console.StagingStep e a (complete e a t).1 (complete e a t).2 :=
  Console.StagingStep.ofReplay hw dma bar h.1 fun _ => h.replay Footprint.staging

omit [Kernel.Proofs.NetworkConfig] in
theorem Issued.log (issue : Issued e b t eff) : storesAt e b = eff.write.journal := by
  rw [issue.uniform.1.stores,issue.raw.bus,(issue.allowed.log _).1]
  change (eff.write.journal.reverse ++ []).reverse = _
  simp

end Kernel.Proofs.Direct.LoaderBoundary

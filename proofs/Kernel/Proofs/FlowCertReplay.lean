import Kernel.Proofs.FlowCertDma
import Kernel.Proofs.LiveCertificateStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {w : InitialWorld} {e : PlatformEnv} {a b c : PlatformState} {o : StepObs}
variable {s t u : BusCpu} {d : Effect} {z : Write} {P : Addr → Prop} {op : Form}

omit [Kernel.Proofs.NetworkConfig] in
theorem DmaWrite.keep (h : DmaWrite z) (m : Ram) :
    Frame (fun p => ¬ Dma p) m (z.ram m) := by
  cases z with
  | none => contradiction
  | @store n a v =>
    change Inside Dma a (n/8) at h
    exact fun p hp => memStore_getElem?_of_ne m a v p (fun i hi he => hp (he ▸ h.byte i hi))

omit [Kernel.Proofs.NetworkConfig] in
theorem DmaWrite.log (h : DmaWrite z) (m : Uart.Bus) :
    (z.bus m).storesRev = z.journal.reverse ++ m.storesRev ∧
    (z.bus m).writesRev = m.writesRev := by
  cases z with
  | none => contradiction
  | @store n a v =>
    change Inside Dma a (n/8) at h
    exact BusMemory.exact_log _ _ _ h.1

def DmaSupport (p : Addr) := Support p ∨ Dma p

omit [Kernel.Proofs.NetworkConfig] in
theorem DmaSupport.low {p : Addr} (hp : DmaSupport p) : p.toNat < 2^30 := by
  rcases hp with h | h
  · exact h.low
  · exact Nat.lt_trans h.bounds.2 (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem DmaSupport.offMmio (hw : valid w) (p : Addr) (hp : DmaSupport p) :
    ¬ MmioMemory w p := by
  have := hp.low
  unfold MmioMemory
  rw [nic_addr hw]
  change ¬ ((0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) ∨
    (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000))
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem DmaSupport.offPayload (hw : valid w) (id : InodeId) (p : Addr) (hp : DmaSupport p) :
    ¬ w.inPayload id p := by
  have := hp.low
  rw [payload_iff hw]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem DmaWrite.replay (allowed : DmaWrite d.write) {other : Uart.Bus}
    (h : Realizes s t d) (j : Realizes {s with external := other} u d)
    (r : residue t = residue u) (sep : ∀ p, DmaSupport p → ¬ P p)
    (same : AgreeOutside P other.ram s.external.ram)
    (log : s.external.storesRev = other.storesRev)
    (out : s.external.writesRev = other.writesRev) : Replay P t u other := by
  have wr := allowed.log s.external
  have wr' := allowed.log other
  have ht := h.bus
  have hu := j.bus
  have mem : Frame (fun p => ¬ P p) s.external.ram other.ram := same
  refine ⟨⟨h.full j r,?_,?_⟩,?_,?_⟩
  · rw [ht,hu,wr.2,wr'.2,out]
  · rw [ht,hu,Write.projection,Write.projection]
    exact fun p hp => (Write.pair (z := d.write) mem p hp).symm
  · rw [hu,Write.projection]
    exact fun p hp => allowed.keep _ p fun hit => sep p (.inr hit) hp
  · rw [ht,hu,wr.1,wr'.1,log]

def DmaUniform (e : PlatformEnv) (a : PlatformState) (t : BusCpu) : Prop :=
  BusStep e a t ∧ ∀ {m : Ram} (status : UInt8) {P : Addr → Prop},
    (∀ p, DmaSupport p → ¬ P p) → AgreeOutside P m a.cpu.external →
    letI : Bindings := bindAt e a
    ∃ u, Uart.instruction {a.cpu with external := m} status = some (.next u) ∧
      Replay P t u ⟨m,status,[],[]⟩

theorem DmaSite.issue (site : DmaSite b.cpu.RIP op) (ready : Live.Ready w e b)
    (clear : ¬ Resume.Pending b) (backed : DmaBacked b.cpu.external)
    (guard : op.guard (view b)) (sample : Sample) :
    let d := op.eval (view b) sample
    ∃ t, DmaUniform e b t ∧ DmaWrite d.write ∧ Realizes (input e b) t d := by
  letI : Bindings := bindAt e b
  have cpu := ready.cpu.cpuInput clear
  obtain ⟨allowed,t,step,book,first⟩ := site.checked (input e b) cpu backed site.bytes guard sample
  refine ⟨t,⟨step,?_⟩,allowed,first⟩
  intro m status P sep same
  let other : Uart.Bus := ⟨m,status,[],[]⟩
  let alt := {input e b with external := other}
  have support : Frame Support b.cpu.external m := fun p hp => same p (sep _ (.inl hp))
  have backed' : DmaBacked m := by
    intro p hp
    have eq : peek m p = peek b.cpu.external p := same p (sep p (.inr hp))
    rw [eq]
    exact backed p hp
  have matchAlt : Matches (project (input e b)) (project alt) :=
    ⟨rfl,rfl,rfl,support.mono fun _ hp => .inr (.inr hp)⟩
  obtain ⟨g,eq⟩ := site.stable matchAlt guard
  obtain ⟨_,u,step',book',second⟩ :=
    site.checked alt (cpu.alternate other support) backed' site.bytes g sample
  rw [eq] at second
  exact ⟨u,step',allowed.replay (other := other) first second
    (book.trans book'.symm) sep same rfl rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem DmaUniform.noMmio (h : DmaUniform e a t) (hw : valid w) : CpuNoMmioReads w e a := by
  letI : Bindings := bindAt e a
  have step : Uart.instruction a.cpu (e.uartStatus a.stepNum) = some (.next t) := h.1
  refine ⟨{t with external := t.external.ram},t.external.writesRev.reverse,?_,?_⟩
  · unfold Uart.runCpu
    rw [step]
  · intro st other _ same
    obtain ⟨u,next,rel⟩ := h.2 st (DmaSupport.offMmio hw) same
    refine ⟨{u with external := u.external.ram},?_,?_,rel.agree.ram,rel.untouched⟩
    · unfold Uart.runCpu
      rw [next,rel.agree.uart]
    · exact congrArg (fun z : BusCpu => {z with external := u.external.ram}) rel.agree.cpu

omit [Kernel.Proofs.NetworkConfig] in
theorem DmaUniform.replay (h : DmaUniform e a t) (sep : ∀ p, DmaSupport p → ¬ P p)
    (same : StatesAgreeOutside P a b) :
    ∃ u, BusStep e b u ∧ Replay P t u (input e b).external := by
  have frame : AgreeOutside P b.cpu.external a.cpu.external :=
    fun p hp => (same.2.2.2.2.2 p hp).symm
  obtain ⟨u,next,rel⟩ := h.2 (e.uartStatus b.stepNum) sep frame
  refine ⟨u,?_,rel⟩
  unfold BusStep
  rw [← same.2.2.1,← same.2.2.2.2.1]
  exact next

omit [Kernel.Proofs.NetworkConfig] in
theorem DmaUniform.privateStep (h : DmaUniform e a t) (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (step : Kernel.Proofs.Checked.Platform.step e a = .next c o) : PrivateStep w e a c o := by
  obtain ⟨x,hx,rfl,rfl⟩ := retired_iff.mp step
  have eq := RunSecurity.bus_unique hx h.1
  subst x
  constructor
  intro alt same
  obtain ⟨u,hu,rel⟩ := h.replay (DmaSupport.offPayload hw 3) same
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

end Kernel.Proofs.Direct.FlowCert

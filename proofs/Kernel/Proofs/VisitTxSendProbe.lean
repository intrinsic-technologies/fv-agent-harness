import Kernel.Proofs.VisitTxSendQueue
import Kernel.Proofs.SysCallTxCompleteLeaf

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Probe
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
open Direct.SlotModel.NetRun (probe probe_public)
open Direct.SlotModel.NetRun.TxComplete (cmpProbe)
open Direct.Assembly.Slice (StrongTick)
open Direct.RunIngress (PairedAll CopyRead)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k : Nat} {o : StepObs} {pc p : Addr} {op : Form}
  {D : Addr → Prop} {code : List UInt8} {n bits : Nat} {am : AddrMode} {v : BitVec bits}

theorem testLocal (bound : Inside D p (bits/8)) :
    Direct.HighCert.Local D (probe p code n bits am v) := by
  apply Direct.HighCert.Form.local_of_mem
  intro x m fr g
  change IngressFilter.Low x.ram (x.ea am n) p (bits/8) at g
  have stable : ∀ i < bits/8, Direct.HighCert.Dma (p+bump i) → D (p+bump i) :=
    fun i hi _ => bound.byte i hi
  have other := g.read.transfer (fun _ => id) stable fr
  refine ⟨⟨g.eq,g.bounds,other.present⟩,fun _ => ?_⟩
  simp only [probe,Direct.HighCert.Region.load (n := bits) g.read stable fr]

theorem compareLocal (bound : Inside D p (bits/8)) :
    Direct.HighCert.Local D (cmpProbe p code n bits am v) := by
  apply Direct.HighCert.Form.local_of_mem
  intro x m fr g
  change IngressFilter.Low x.ram (x.ea am n) p (bits/8) at g
  have stable : ∀ i < bits/8, Direct.HighCert.Dma (p+bump i) → D (p+bump i) :=
    fun i hi _ => bound.byte i hi
  have other := g.read.transfer (fun _ => id) stable fr
  refine ⟨⟨g.eq,g.bounds,other.present⟩,fun _ => ?_⟩
  simp only [cmpProbe,Direct.HighCert.Region.load (n := bits) g.read stable fr]

theorem comparePublic (bound : Inside FlowCert.Dma p (bits/8)) :
    Direct.HighCert.Public w (cmpProbe p code n bits am v) := by
  intro hw x m fr g
  have off : Inside (fun q => ¬ w.inPayload 3 q) p (bits/8) := by
    apply bound.mono
    intro q dma
    change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000 at dma
    rw [payload_iff hw]
    omega
  change IngressFilter.Low x.ram (x.ea am n) p (bits/8) at g
  refine ⟨⟨g.eq,g.bounds,?_⟩,fun _ => ?_⟩
  · intro j hj
    change (peek m (p + BitVec.ofNat 64 j)).isSome = true
    rw [fr _ (off.byte j hj)]
    exact g.present j hj
  · simp only [cmpProbe,fr.load (n := bits) off]

variable [Kernel.Proofs.NetworkConfig]

theorem secure (s : NetRun.Sampled w e sig pc op k a c o) (seg : Segments a)
    (locality : Direct.HighCert.Local D op) (pub : Direct.HighCert.Public w op) :
    HighCert.KernelSecure D (fun _ _ => False) w e sig k a c o := by
  have site : HighCert.Site D pc op :=
    ⟨s.site.checked,locality,s.site.bytes,s.site.trace,s.site.present⟩
  refine ⟨.issue (x := view a) (pc := pc) (op := op)
    ⟨s.ready,seg,s.clear,.memory site ?_,s.ip,.refl _,s.guard,s.bus⟩,s.live pub⟩
  intro q u val mem
  rw [s.none] at mem
  exact (List.not_mem_nil mem).elim

theorem strong (s : NetRun.Sampled w e sig pc op k a c o) (seg : Segments a)
    (locality : Direct.HighCert.Local D op) (pub : Direct.HighCert.Public w op)
    (allowed : CopyRead w e sig b k D) (hm : restricted w a.cpu.external)
    (active : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0) :
    StrongTick w e sig b k a c o := by
  have chk := secure s seg locality pub
  have ctrl : RunControl a := ⟨fun _ => s.ip.symm ▸ s.site.bytes.1,s.ready.masked⟩
  refine ⟨⟨rxSecureTick chk ctrl hm active,
    .quiet (NicAdmin.Mac.noStores s.replays s.stores) chk.live.quiet.2.2⟩,?_⟩
  exact PairedAll.any (.inl (.inr (.inr (.inr (.inr ⟨_,_,chk.kernel,allowed⟩)))))

theorem reads : CopyRead w e sig b k (Window 0x1603000 4096) := by
  rintro q _ win (⟨_,lo,_⟩ | ⟨stack,_⟩ | ⟨lo,_,_⟩) <;> unfold Window at win
  · change 0x1610000 ≤ q.toNat at lo
    omega
  · change _ ∧ q.toNat < 0x1209000 at stack
    omega
  · change 0x1605000 ≤ q.toNat at lo
    omega

theorem tx (s : NetRun.Sampled w e sig pc op k a c o) (seg : Segments a)
    (bound : Inside (Window 0x1603000 4096) p (bits/8))
    (form : op = probe p code n bits am v ∨ op = cmpProbe p code n bits am v)
    (hm : restricted w a.cpu.external) (active : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0) :
    StrongTick w e sig b k a c o := by
  have dma : Inside FlowCert.Dma p (bits/8) := by
    apply bound.mono
    intro q win
    unfold Window at win
    change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000
    omega
  rcases form with rfl | rfl
  · exact strong s seg (testLocal bound) (probe_public dma) reads hm active
  · exact strong s seg (compareLocal bound) (comparePublic dma) reads hm active

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Probe

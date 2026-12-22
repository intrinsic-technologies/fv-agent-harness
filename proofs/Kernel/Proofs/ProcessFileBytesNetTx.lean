import Kernel.Proofs.ProcessFileBytesNetPool
import Kernel.Proofs.UserCopyReplay
import Kernel.Proofs.VisitFstatQueueFront

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Net
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (VisitInvariant PhysicalTick)
open SlotModel.NetRow SlotModel.NetRow.VisitTx
open SlotModel.StackOnly.HighCert (NoRxVisit)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

def Tracked (H : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check :=
  fun k a c o => PhysicalTick H w e sig b k a c o ∧ PoolFrame a c

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState}

section
variable {i j k h p t : Nat} {o : StepObs} {f : ByteArray}

theorem txLeaf (cur : LiveCall w e sig b j k a) (edge : Edge e sig k a c o)
    (leaf : RxLeaf w e sig k a c o) (sent : SentAt w e sig b k)
    (service : RunIngress.ServiceAt e (steppedWith e sig b k)) :
    Tracked VisitInvariant w e sig b k a c o ∧ LiveCall w e sig b j (k+1) c := by
  obtain ⟨tick,next⟩ := cur.leaf edge leaf sent service
  have hw := cur.cut.boot.1
  exact ⟨⟨tick,kernelPool hw leaf.1.1.kernel⟩,next⟩

theorem txStage {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (cur : Idle w e sig b j p h k a) (pool : Pool D J)
    (step : NoRxVisit D J w e sig k a c o) :
    Tracked VisitInvariant w e sig b k a c o ∧ Idle w e sig b j p h (k+1) c := by
  obtain ⟨tick,next⟩ := cur.stage pool step
  have hw := cur.live.cut.boot.1
  refine ⟨⟨tick,securePool hw step.1.kernel ?_⟩,next⟩
  intro q hp x wr
  have hi := (pool.write q x wr).2
  have lo : 0x100000000 ≤ q.toNat := hp.1
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem txAdvance [Kernel.Proofs.NetworkConfig] (cur : Idle w e sig b j p h k a) (edge : Edge e sig k a c o)
    (s : Budget.Tick w e sig k a c o) :
    Tracked VisitInvariant w e sig b k a c o ∧ Idle w e sig b j p h (k+1) c := by
  obtain ⟨tick,next⟩ := Budget.advance cur edge s
  exact ⟨⟨tick,kernelPool cur.live.cut.boot.1 s.1.1.1.kernel⟩,next⟩

theorem txDoor (s : Door p w e sig k a c o)
    (cur : Descriptor.Pending w e sig b j p h k a) (edge : Edge e sig k a c o)
    (dma : FlowCert.DmaBacked a.cpu.external)
    (post : NetRun.Posted w (traceWith e sig b) (obsWith e sig b) k p j f) :
    Tracked VisitInvariant w e sig b k a c o ∧ Flying w e sig b j k p h f (k+1) c := by
  obtain ⟨tick,next⟩ := s.publish cur edge dma post
  exact ⟨⟨tick,barPool cur.live.cut.boot.1 s.kernel⟩,next⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem txPoll [Kernel.Proofs.NetworkConfig] (cur : Flying w e sig b j t p h f k a) (edge : Edge e sig k a c o)
    (s : Probe.Step w e sig b k a c o) :
    Tracked VisitInvariant w e sig b k a c o ∧ Flying w e sig b j t p h f (k+1) c := by
  obtain ⟨tick,next⟩ := cur.next edge s
  have hb := cur.live.cut.boot
  refine ⟨⟨tick,?_⟩,next⟩
  rcases s.io with kernel | empty
  · exact kernelPool hb.1 kernel
  have cfg : a.nic.cfg = b.nic.cfg := by
    rw [← cur.live.cut.actual]
    exact RunIngress.trace_cfg e sig b k
  have dma : a.nic.cfg.dma = c6iMetalLayout.nicDma := by rw [cfg]; exact (entry hb).dma
  have bar : a.nic.cfg.mmioBase = w.nicMmioBase := by rw [cfg]; exact (entry hb).bar
  intro q hp
  apply s.cpu.log.unchangedRead edge dma bar
    (Direct.HighCopy.PoolBacked.off_nic hb.1 q hp)
  exact MacLog.select.empty.mpr fun _ mem => by rw [empty] at mem; cases mem

theorem txSelected {ip : Addr} (out : SlotModel.NetRow.VisitTx.Returned w e sig b j a k c)
    (dispatch : SlotModel.NetRow.VisitTx.Dispatch w e sig b j ip i a)
    (path : Span e sig (Tracked VisitInvariant w e sig b) i a k c) :
    SlotModel.Selected w e 0 c :=
  out.selected dispatch (path.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ step => step.1)

end

theorem txDescriptor {p j k h : Nat} {o : StepObs}
    (cur : Descriptor.Pending w e sig b j p h k a) (s : Descriptor.Step p w e sig k a c o) :
    Tracked VisitInvariant w e sig b k a c o ∧ Descriptor.Pending w e sig b j p h (k+1) c := by
  obtain ⟨tick,next⟩ := cur.next s
  refine ⟨⟨tick,?_⟩,next⟩
  refine securePool cur.live.cut.boot.1 s.secure ?_
  intro q hp _ wr
  have dma := DmaRun.input_dma q (SlotModel.NetRun.Send.DescriptorByte.input wr)
  change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000 at dma
  have lo : 0x100000000 ≤ q.toNat := hp.1
  omega

end Kernel.Proofs.Direct.ProcessFileBytes.Net

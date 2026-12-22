import Kernel.Proofs.ProcessSwitchImageNetRx
import Kernel.Proofs.ProcessSwitchRxFpBar
import Kernel.Proofs.ProcessSwitchStepFp
import Kernel.Proofs.UserCopyReplay
import Kernel.Proofs.VisitFstatQueueFront

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.TxFp
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (VisitInvariant PhysicalTick)
open SlotModel.NetRow SlotModel.NetRow.VisitTx
open SlotModel.StackOnly.HighCert (NoRxVisit)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 520000
set_option pp.structureInstances false

def Tracked (H : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check :=
  fun k a c o => PhysicalTick H w e sig b k a c o ∧ Simd a c

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState}

section
variable {i j k h p t : Nat} {o : StepObs} {f : ByteArray}

theorem txLeaf (cur : LiveCall w e sig b j k a) (edge : Edge e sig k a c o)
    (leaf : RxLeaf w e sig k a c o) (sent : SentAt w e sig b k)
    (service : RunIngress.ServiceAt e (steppedWith e sig b k)) :
    Tracked VisitInvariant w e sig b k a c o ∧ LiveCall w e sig b j (k+1) c := by
  obtain ⟨tick,next⟩ := cur.leaf edge leaf sent service
  exact ⟨⟨tick,leaf.1.1.kernel.simd⟩,next⟩

theorem txStage {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (cur : Idle w e sig b j p h k a) (pool : Pool D J)
    (step : NoRxVisit D J w e sig k a c o) :
    Tracked VisitInvariant w e sig b k a c o ∧ Idle w e sig b j p h (k+1) c := by
  obtain ⟨tick,next⟩ := cur.stage pool step
  exact ⟨⟨tick,step.1.kernel.kernel.simd⟩,next⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem txAdvance [Kernel.Proofs.NetworkConfig] (cur : Idle w e sig b j p h k a) (edge : Edge e sig k a c o)
    (s : Budget.Tick w e sig k a c o) :
    Tracked VisitInvariant w e sig b k a c o ∧ Idle w e sig b j p h (k+1) c := by
  obtain ⟨tick,next⟩ := Budget.advance cur edge s
  exact ⟨⟨tick,s.1.1.1.kernel.simd⟩,next⟩

theorem txDoor (s : Door p w e sig k a c o)
    (cur : Descriptor.Pending w e sig b j p h k a) (edge : Edge e sig k a c o)
    (dma : FlowCert.DmaBacked a.cpu.external)
    (post : NetRun.Posted w (traceWith e sig b) (obsWith e sig b) k p j f) :
    Tracked VisitInvariant w e sig b k a c o ∧ Flying w e sig b j k p h f (k+1) c := by
  obtain ⟨tick,next⟩ := s.publish cur edge dma post
  exact ⟨⟨tick,s.kernel.simd⟩,next⟩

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
  exact ⟨⟨tick,s.secure.kernel.simd⟩,next⟩

theorem sampleSimd {pc : Addr} {op : Form} {k : Nat} {o : StepObs}
    (s : SlotModel.NetRun.Sampled w e sig pc op k a c o) : Simd a c := by
  have issue : SlotModel.HighCert.TrapWitness (fun _ => True) (fun _ _ => False)
      w e sig k a c o (view a) pc op :=
    ⟨s.ready,s.clear,.memory s.site (by
      intro q p v mem
      rw [s.none] at mem
      exact (List.not_mem_nil mem).elim),s.ip,.refl _,s.guard,s.bus⟩
  exact .ofVectorFp issue.vectorFp

theorem pollSimd {k : Nat} {o : StepObs}
    (tick : SlotModel.NetRun.TxComplete.Leaf.Cq.TxTick w e sig k a c o) : Simd a c := by
  rcases tick with leaf | pause | ⟨_,_,sample,_⟩
  · exact leaf.1.1.kernel.simd
  · exact .ofVectorFp pause.1.slot.vectorFp
  exact sampleSimd sample

omit [Kernel.Proofs.NetworkConfig] in
theorem txPollPlan {i j h p t n : Nat} {f : ByteArray} {R : Resume.Post} [Kernel.Proofs.NetworkConfig]
    (cur : Flying w e sig b j t p h f i a)
    (path : Resume.PlanCost e sig (SlotModel.NetRun.TxComplete.Leaf.Cq.TxTick w e sig) n i a R) :
    Resume.PlanCost e sig (Tracked VisitInvariant w e sig b) n i a
      (fun k c => (Span e sig (Probe.Step w e sig b) i a k c ∧ i+n ≤ k ∧ R k c) ∧
        Flying w e sig b j t p h f k c) := by
  have hw := cur.live.cut.boot.1
  have run := path.history.mapState (Q := Tracked VisitInvariant w e sig b)
    (H := Flying w e sig b j t p h f) cur (by
    intro _ _ _ _ edge tick old
    obtain ⟨physical,next⟩ := old.next edge (Probe.Step.ofTick hw edge tick)
    exact ⟨⟨physical,pollSimd tick⟩,next⟩)
  refine run.weaken ?_
  rintro _ _ ⟨⟨steps,len,out⟩,last⟩
  have probes := steps.map (Q := Probe.Step w e sig b) fun _ _ _ _ edge tick =>
    Probe.Step.ofTick hw edge tick
  exact ⟨⟨probes,len,out⟩,last⟩

end Kernel.Proofs.Direct.ProcessSwitch.TxFp

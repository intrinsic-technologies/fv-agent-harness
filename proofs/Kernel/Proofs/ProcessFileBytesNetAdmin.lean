import Kernel.Proofs.ProcessFileBytesNetTx

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Net
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (VisitInvariant PhysicalTick VisitBacking)
open SlotModel.NetRow SlotModel.NetRow.VisitTx
open SlotModel.NetRun.Admin.X.Low (AdminTick AdminTickS)
open RunGuardPhysicalTeardown (SentState)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 720000
set_option pp.structureInstances false

theorem txBacking {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x y : PlatformState} {k l : Nat} (h : VisitBacking x)
    (path : Span e sig (Tracked H w e sig b) k x l y) : VisitBacking y :=
  h.through (path.map (Q := PhysicalTick H w e sig b) fun _ _ _ _ _ step => step.1)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k k0 t p h : Nat}

theorem txFlag {f : ByteArray} {o : StepObs} (cur : LiveCall w e sig b j k a)
    (flight : EgressRun.InFlight w e sig b t p f k a) (edge : Edge e sig k a c o)
    (s : Teardown.FlagEdge w e sig k a c o)
    (adopted : EgressRun.Adopted w e sig b k0) (le : k0 ≤ k) :
    Tracked VisitInvariant w e sig b k a c o ∧ LiveCall w e sig b j (k+1) c ∧
      EgressRun.InFlight w e sig b t p f (k+1) c := by
  obtain ⟨tick,next⟩ := Teardown.LiveCall.flightFlag cur flight edge s adopted le
  exact ⟨⟨tick,kernelPool cur.cut.boot.1 s.1.1⟩,next⟩

variable {o : StepObs}

theorem adminPool (hw : valid w) (s : AdminTick w e sig h k a c o) : PoolFrame a c := by
  rcases s with (leaf | aq | tail) | bell | (leaf | pause | ⟨_,_,sample,_⟩)
  · exact kernelPool hw leaf.1.1.kernel
  · refine securePool hw aq.secure ?_
    intro q hp _ wr
    have dma := DmaRun.input_dma q (SlotModel.NetRun.Admin.AqByte.input wr)
    change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000 at dma
    have lo : 0x100000000 ≤ q.toNat := hp.1
    omega
  · exact kernelPool hw tail.1.1.kernel
  · exact barPool hw bell.kernel
  · exact kernelPool hw leaf.1.1.kernel
  · exact kernelPool hw (.inl pause.1.slot)
  exact sample.frame.mono fun _ hp => (ProcessFiles.poolOutside hw hp).1

theorem txAdmin (cur : LiveCall w e sig b j k a) (sent : SentState w e sig b k a)
    (edge : Edge e sig k a c o) (s : AdminTickS w e sig h k0 k a c o)
    (safe : RunService.Preserves e sig k a c o)
    (complete : ∀ l, k0 ≤ l → (traceWith e sig b l).cpu.RIP = 0x209e14 → MacLog.At w e sig b l →
      MacLog.Complete w (MacLog.stores e sig b) l)
    (off : Tx.nicOffline FsRun.lm a) :
    Tracked VisitInvariant w e sig b k a c o ∧ LiveCall w e sig b j (k+1) c ∧
      SentState w e sig b (k+1) c ∧ Tx.nicOffline FsRun.lm c := by
  obtain ⟨tick,next⟩ := Teardown.LiveCall.adminTick cur sent edge s safe complete off
  have hw := cur.cut.boot.1
  exact ⟨⟨tick,adminPool hw s.1⟩,next⟩

end Kernel.Proofs.Direct.ProcessFileBytes.Net

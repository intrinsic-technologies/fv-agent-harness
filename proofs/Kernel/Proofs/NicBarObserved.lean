import Kernel.Proofs.NicBarPublished

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.World Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j d u p h c a sample branch start : Nat}

theorem observed
    (history : EventHistory (traceWith e sig b) (obsWith e sig b) start sample)
    (link : LinkThrough (traceWith e sig b) (obsWith e sig b) start u p h)
    (consume : Consumed (traceWith e sig b) c p)
    (ack : Acknowledged (traceWith e sig b) (obsWith e sig b) a h)
    (off : DisabledAt (traceWith e sig b) (obsWith e sig b) d sample)
    (empty : (traceWith e sig b sample).nic.dev.ctrl.produced = h)
    (credit : (traceWith e sig b sample).nic.dev.ctrl.credits = h+16)
    (clean : (traceWith e sig b sample).nic.dev.ctrl.failed = false)
    (load : EmptySample (traceWith e sig b) sample h)
    (test : EmptyBranch (traceWith e sig b) branch h)
    (uc : u < c) (ca : c < a) (as' : a < sample) (sb : sample < branch) (bi : branch < i)
    (cov : CoveredPrefix e sig b sample)
    (path : Span e sig (SampleStep e sig) sample (traceWith e sig b sample) i x)
    (ready : Live.Ready w e x) (zero : FlagZero (traceWith e sig b) i)
    (pub : NicExec.FlagResult w e sig 0x209407 0x209411 1 i x j y) :
    ObservedLinkUp (traceWith e sig b) (obsWith e sig b) j ∧
      Console.PendingHistory (traceWith e sig b) (obsWith e sig b) j := by
  obtain ⟨covered,actual,_⟩ := path.traced rfl cov
  have last := publication_steps pub
  obtain ⟨⟨k,lo,rfl,write⟩,_⟩ := publication pub ready actual covered zero
  exact observedAtPublication history link consume ack off empty credit clean load test
    uc ca as' sb (Nat.lt_of_lt_of_le bi lo) cov (path.trans last) write

end Kernel.Proofs.Direct.NicBar

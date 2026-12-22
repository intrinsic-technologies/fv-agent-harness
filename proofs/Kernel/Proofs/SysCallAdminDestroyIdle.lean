import Kernel.Proofs.DmaRunDestroy
import Kernel.Proofs.SysCallAdminDestroyRun
import Kernel.Proofs.HighCopyIngressNetRxSample
import Kernel.Proofs.AssemblyPhysicalLeaf
import Kernel.Proofs.RunServiceGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open NetRun.Destroy (NoUserReply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {i l r : Nat} {live : List RxCompletion} {K : Check}

theorem destroyIdle (hb : Booted pin w e b)
    (hist : History (traceWith e sig b) (obsWith e sig b) i)
    (start : traceWith e sig b i = x) (cover : CoveredPrefix e sig b i)
    (head : 11 ≤ x.nic.dev.adminHead)
    (prior : NoUserReply (traceWith e sig b) (obsWith e sig b) i)
    (post : Span e sig K i x l y) (prot : ∀ {k a c o}, K k a c o → Protected e sig k a c o)
    (free : y.nic.dev.ctrl.adminTail = none) (active : RunService.Active e sig b r live i x)
    (safe : ∀ {k a c o}, Edge e sig k a c o → K k a c o → RunService.Preserves e sig k a c o) :
    Idle (traceWith e sig b) (obsWith e sig b) l ∧ x.nic.dev.adminHead ≤ y.nic.dev.adminHead := by
  have path := post.fold (fun k a => RunService.Active e sig b r live k a ∧
      Span e sig (fun t u v obs => Protected e sig t u v obs ∧ KernelCheck e sig t u v obs)
        i x k a) ⟨active,.zero _ _⟩ (by
    rintro _ _ _ _ ⟨before,span⟩ edge step
    have keep := safe edge step
    exact ⟨(before.edge edge keep).1,span.snoc edge ⟨prot step,
      .of_targets before.admin before.tx keep.register (fun bus => before.targets edge bus keep)⟩⟩)
  obtain ⟨hl,le⟩ := hist.through hb start cover head path.2
  obtain ⟨_,atL,steps⟩ := (path.2.map (Q := Protected e sig) fun _ _ _ _ _ s => s.1).traced start cover
  refine ⟨⟨hl,?_,?_,prior.kernel fun j lo hi => (steps j lo hi).1.1⟩,le⟩
  · rw [atL]; exact Nat.le_trans head le
  · rw [atL]; exact free

theorem pollProtected (hw : valid w) {k : Nat} {a c : PlatformState} {o : StepObs}
    (s : SlotModel.NetRun.Admin.X.PollTick w e sig k a c o) : Protected e sig k a c o := by
  rcases s with s | ⟨p,_,other,ctrl⟩ | ⟨pc,op,s,_⟩
  · exact (NetRun.DenialVisit.Leaf.checked (b := a) hw s).2.protect
  · exact (SlotModel.NetRow.rxPause (b := a) hw p ctrl other).guarded.protect
  · obtain ⟨_,_,svc⟩ := s.bus
    exact (SlotModel.NetRow.rxSampleCpu s svc.quiet.2.2).protect

theorem destroyIdlePoll (hb : Booted pin w e b)
    (hist : History (traceWith e sig b) (obsWith e sig b) i)
    (start : traceWith e sig b i = x) (cover : CoveredPrefix e sig b i)
    (head : 11 ≤ x.nic.dev.adminHead)
    (prior : NoUserReply (traceWith e sig b) (obsWith e sig b) i)
    (post : Span e sig (SlotModel.NetRun.Admin.X.PollTick w e sig) i x l y)
    (free : y.nic.dev.ctrl.adminTail = none) (active : RunService.Active e sig b r live i x) :
    Idle (traceWith e sig b) (obsWith e sig b) l ∧ x.nic.dev.adminHead ≤ y.nic.dev.adminHead :=
  destroyIdle hb hist start cover head prior post (pollProtected hb.1) free active fun edge tick =>
    let guard := SlotModel.NetRun.Admin.X.Low.PollTick.guarded hb.1 edge tick
    guard.cpu.preserves guard.empty guard.register

end Kernel.Proofs.Direct.DmaRun

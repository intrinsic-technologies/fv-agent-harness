import Kernel.Proofs.FlowCertAdminBar
import Kernel.Proofs.NicExecPostRx
import Kernel.Proofs.NicExecEnterRoles
import Kernel.Proofs.NicExecCqStage
import Kernel.Proofs.EntryRestoreStringQueue
import Kernel.Proofs.NicExecPrePostSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j : Nat} {r : Regs} {m : Ram}

structure RssCall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (r : Regs) (i : Nat) (x : PlatformState)
    (j : Nat) (y : PlatformState) : Prop where
  fields : StringStep x y
  before : BeforePost e sig b j y
  cq : Frame RunService.CqPage x.cpu.external y.cpu.external
  entry : ∃ k z, Span e sig (PC.protect (Guarded w e sig)) i x k z ∧
    FlowCert.SubmitRx w e x z ∧ Span e sig (PC.protect (FlowCert.Guarded w e sig)) k z j y ∧
    FlowCert.SubmitRss w e r 0x209134 z y

theorem RssCall.history (out : RssCall w e sig b r i x j y)
    (hb : Booted pin w e b) (tx : EgressRun.BeforeTx e sig b i x)
    (mac : EgressRun.Adopted w e sig b i) : NicBar.RxHistory w e sig b i x j y := by
  obtain ⟨k,z,pre,_,post,_⟩ := out.entry
  have start : NicBar.RxHistory w e sig b i x i x :=
    ⟨tx,mac,rfl,fun _ lo hi => by omega⟩
  have mid := pre.fold (NicBar.RxHistory w e sig b i x) start
    (fun _ _ _ _ prev edge q => historyGuard prev hb edge q.1)
  refine post.fold (NicBar.RxHistory w e sig b i x) mid ?_
  intro l a c o prev edge q
  apply prev.next hb edge (.inl q.1)
  unfold EgressRun.QuietTx Tx.txDoorbellWrites
  simp only [q.1.1.live.quiet.2.2,List.filter_nil]

theorem RssCall.frame (out : RssCall w e sig b r i x j y) :
    Frame (fun p => Resume.StableByte w p ∧ FlowCert.queueOutside p)
      x.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,route,_,entry⟩ := out.entry
  exact (route.frame.mono fun _ hp => hp.1).trans entry.frame

end Kernel.Proofs.Direct.NicExec.Queue

import Kernel.Proofs.VisitTokenPlan
import Kernel.Proofs.VisitRandomQueue
import Kernel.Proofs.AssemblyLiveReplay
import Kernel.Proofs.HighCopyIngressNetRxAnswerTick
import Kernel.Proofs.NicBarNetTxHead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TokenRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (AnswerStop UserResources)
open NetRun.DenialVisit
open RunGuardCold.Fresh (FreshKeep FreshKeepW Pick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- Both queue proofs use the same scheduled service reply. An authorized
    caller cannot have issued a refused request. Other slots keep their replies. -/
theorem finishQueue {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b d : PlatformState} {k l n cost : Nat} {ip r : Addr} {R : Prop}
    (entry : PhysicalEntry ServiceVisits w e sig b k 0)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) k)
    (span : Span e sig (PhysicalTick VisitInvariant w e sig b) (k+1)
      (traceWith e sig b (k+1)) l d)
    (pos : 0 < cost) (pick : Pick w e sig b k n 0 ip r cost l d) (resources : UserResources w d)
    (keep : Frame (FreshKeep 0) (traceWith e sig b k).cpu.external d.cpu.external)
    (filter : Frame (Window 0x62a9c0 22) (traceWith e sig b k).cpu.external d.cpu.external)
    (queue : Frame (FreshKeepW 0) (traceWith e sig b k).cpu.external d.cpu.external → R) :
    AnswerStop w e sig b k 0 l d ∧ Transfer (traceWith e sig b) k l ∧
      RunGuardCold.ParkLocal (traceWith e sig b) l d ∧ R := by
  have run : SlotModel.Schedule.stateWord d.cpu.external 0 = 1 :=
    (ProcessRun.field_load d 0 (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec pick.post.runnable)
  have fr : Frame (FreshKeepW 0) (traceWith e sig b k).cpu.external d.cpu.external :=
    keep.mono fun _ hp => hp.1
  exact ⟨⟨r,pick.ready pos resources⟩,
    NetRow.netReplyTransfer entry svc (entry.backedVisit.forgetBacking.cut span).actual
      pick.post.answer (fun _ ne => FreshKeep.held keep ne),
    entry.freshLocal span pick.post.answer.selected.ready.core.priv run fr filter,queue fr⟩

theorem tokenLive : LiveQueueRow
    (fun r _ s k => r = 36 ∧ Transport.service KernelLinkMap.pinned s k) AnswerStop := by
  intro w e sig b k i n ip entry call ok src
  obtain ⟨num,svc⟩ := ok
  have nr : regRax (traceWith e sig b k).cpu = 36 := BitVec.eq_of_toNat_eq (by simpa using num)
  obtain rfl := NetRow.serviceSlot entry.src svc
  have visit := entry.backedVisit.forgetBacking
  obtain ⟨m,pos,path⟩ := tokenTypedLocal visit call nr svc
  have typed := path.map (Q := RandomRow.CallTick 0 w e sig b) fun _ _ _ _ _ hit => hit.1
  refine ⟨m,pos,(RandomRow.liftCall visit call nr typed.history).history.weaken ?_⟩
  rintro l d ⟨span,_,steps,_,r,cost,cpos,pick,res,keep,filter⟩
  exact finishQueue entry svc span cpos pick res keep filter
    (src.fresh entry steps fun hit => (RandomRow.CallTick.guarded entry.here.boot.1 hit).toQuietCpu)

end Kernel.Proofs.Direct.SlotModel.TokenRow

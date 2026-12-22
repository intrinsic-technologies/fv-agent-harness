import Kernel.Proofs.ProcessFileBytesPark
import Kernel.Proofs.ProcessOutsideWaitReply
import Kernel.Proofs.ProcessSwitchWaitRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold.Fresh
open ProcessSwitch
open SlotModel.ProcessRun.Orphan (frame_live)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {i : Fin 16} {j k l t : Nat} {ip : Addr}

theorem waitEarlier (hw : valid w) (before : Frame (FreshKeep i) a.cpu.external h.cpu.external)
    (res : SlotModel.HighCert.TrapResult (fun _ => False) w e h (VisitWait.Result w i h) c)
    {d : PlatformState} {r : Nat} (post : VisitWait.ReplyPost w e sig i t c r d)
    (v : Fin 16) (blocked : Blocked d v) : Transport.live ProcessRun.lm a v := by
  obtain ⟨_,_,_,_,_,_,_,_,tram,mt⟩ := post
  have kept := FreshKeep.guards (VisitWrite.replyKeep tram mt)
  have live : Transport.live ProcessRun.lm c v :=
    (frame_live (c := c) (.refl _) v).mpr
      ((frame_live (c := d) (kept.mono fun _ hp => .inr hp) v).mp
        ((frame_live (c := d) (.refl _) v).mpr (.inr blocked.1)))
  obtain ⟨_,_,_,_,_,_,_,⟨_,done,sh⟩,rel,_⟩ := res
  have old := SlotModel.SysTransition.waitPrior
    (SlotModel.SysTransition.waitState hw (.inl rfl) done sh rel) v live
  have roles := (FreshKeep.guards before).mono (Q := ProcessRun.RoleBytes) fun _ hp => .inr hp
  exact (frame_live (c := a) (.refl _) v).mpr ((frame_live (c := h) roles v).mp old)

theorem afterWait (history : UserScans) (schedule : ScanBound)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (before : Frame (FreshKeep i) (traceWith e sig b j).cpu.external h.cpu.external)
    (res : SlotModel.HighCert.TrapResult (fun _ => False) w e h (VisitWait.Result w i h)
      (traceWith e sig b t))
    (saved : Stored w e sig b j i ip (traceWith e sig b t))
    (stride : (view (traceWith e sig b t)).regs[15] = SlotModel.Schedule.stride i)
    (reply : VisitWait.ReplyCost e sig w b 14 t (traceWith e sig b t)
      (Assembly.Slice.AnswerStop w e sig b j i))
    (lo : j < t) (le : t ≤ l) (cov : CoveredPrefix e sig b l)
    (adj : Adjacent (traceWith e sig b) j l) :
    Backward (traceWith e sig b) t l := by
  obtain ⟨v,_,env,rep,top,run,ans,rd,kc,out⟩ := reply
  have same := VisitWait.stride_injective (rep.stride.symm.trans stride)
  subst v
  have plan := ProcessOutside.savedReply
    (VisitWait.replyPlan (sig := sig) (l := t) (b := b) env rep top run ans rd kc)
  obtain ⟨m,d,span,hi,_,long,post⟩ := KeyHandoff.before_user plan.history.toPrefix
    rfl (cov.mono le) (fun hit => hit.1) le adj.later
  obtain ⟨_,ready⟩ := out post
  obtain ⟨_,_,peers⟩ := saved.answer post ready
  have first := history ent.here.boot ent.start.covered ent.src.user.cpu.ready.slot.user.cpl
  have jm : j < m := by omega
  have scan : AtScan w e sig b m d := by
    apply first.peers ent jm hi adj
    intro p blocked
    have ne : p ≠ i := by
      rintro rfl
      exact absurd (ready.runnable.symm.trans blocked.1) (by decide)
    exact ⟨ne,peers p ne (waitEarlier ent.here.boot.1 before res post p blocked)⟩
  obtain ⟨_,actual,steps⟩ := span.traced rfl (cov.mono le)
  have fs : KernelObjects.Ramfs.RamfsInv FsRun.poolWords (traceWith e sig b m).cpu.external := by
    rw [actual]
    exact ready.resources.tables.boot.fs
  have fr : Throughout (traceWith e sig b) t m :=
    fun u tu um => ⟨(steps u tu um).2.1,(steps u tu um).2.2⟩
  have rest := (schedule cov adj.later (approachAnswer ready) scan hi
    (fun u mu ul => adj.quiet u (Nat.lt_of_lt_of_le jm mu) ul)).1
  exact (fr.backwardOfEnd (by omega) fs).trans (rest fs).2 hi

end Kernel.Proofs.Direct.ProcessFileBytes

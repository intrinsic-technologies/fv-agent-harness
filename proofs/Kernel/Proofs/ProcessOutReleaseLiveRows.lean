import Kernel.Proofs.ProcessOutReleaseLiveFollow
import Kernel.Proofs.ProcessFilesDupReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Release.Live
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AnswerAt ScheduledAnswer)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {j n t : Nat}

private theorem answer {m : Nat} {d : PlatformState} {r : Addr}
    (entryAt : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (post : RunGuardCold.Altered.Post w e sig b j i ip r 1 m d)
    (res : Assembly.Slice.UserResources w d) :
    Assembly.Slice.AnswerStop w e sig b j i m d := by
  have chk := (entryAt.log.user entryAt.src.user.cpu.ready.slot.user.cpl).1
  have pick : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 m d :=
    ⟨entryAt.here,entryAt.src,chk,call,post⟩
  exact ⟨r,pick.ready (by decide) res⟩

open SlotModel.FsRecovery.SysClose in
theorem closeCut (route : Route) (put : InodePutIntact)
    (entryAt : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 5) (lt : j < t)
    (user : (traceWith e sig b t).cpu.CPL = 3) :
    Finish w e sig b j i t := by
  apply Live.dispatch route entryAt call nr (by decide) lt user
  rintro l c lo le actual cov before ⟨k,a,pre,ent,hist,sel,kp,dk,x,y,fresh,hd,mt⟩
  have rt : RuntimeTables w (view a).ram :=
    entryAt.src.resources.tables.frame (ent.frame.mono fun _ hp => Records.input hp)
  have rty := handler_tables fresh hd rt sel.ready mt
  have cert := Kernel.Proofs.OutReleaseLiveReplay.Kernel.Proofs.Direct.ProcessOutside.Release.Replies.close
    (U := SlotModel.FsRecovery.Close.UsedAt (closedRam x i)) fresh hd rty
    (fresh_ready ent.origin fresh) (fun _ h => h)
  apply Live.follow put call lo le actual cov user before sel cert mt
  · rintro z r ⟨_,_,_,ex,ram⟩ ⟨_,_,_,ex',ram'⟩
    rw [ram,ram',ex.ram,ex'.ram]
  rintro m d len body rd kd kp2 dk2 z ⟨sched,tz,v,ex,ram⟩ mz
  have run : CloseRun w e sig b j i ip k a m d :=
    ⟨ent,l,c,x,y,hist,body,fresh,hd,mt,sel,kp,dk,rd,kd,kp2,dk2,z,v,sched,tz,ex,ram,mz⟩
  have full : Span e sig (RunGuardCold.Altered.Step w e sig) k a m d :=
    (hist.map fun _ _ _ _ _ h => RunGuardCold.Altered.Step.ofHistory h).trans
      (body.map fun _ _ _ _ _ h => RunGuardCold.Altered.Step.ofAvoid h fun _ hp => .inl hp)
  obtain ⟨_,post⟩ := run.post call entryAt.src pre full len (BitVec.eq_of_toNat_eq nr)
  exact ⟨answer entryAt call post (run.resources call entryAt.src pre full post.tables),
    fun _ ne => run.held ne⟩

open SlotModel SlotModel.FsRun.Dup2 SlotModel.FsRun.Dup2.Reap in
theorem dupCut (route : Route) (put : InodePutIntact)
    (entryAt : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 28) (lt : j < t)
    (user : (traceWith e sig b t).cpu.CPL = 3) :
    Finish w e sig b j i t := by
  apply Live.dispatch route entryAt call nr (by decide) lt user
  rintro l c lo le actual cov before ⟨k,a,pre,ent,hist,sel,kp,dk,x,y,fresh,hd,mt⟩
  have src := entryAt.src
  have rt : RuntimeTables w (view a).ram :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => Records.input hp)
  have rtc : RuntimeTables w (view c).ram := tablesAtDup2 fresh hd mt rt sel.ready
  have cert := Live.dup ent.origin fresh hd mt rtc
  apply Live.follow put call lo le actual cov user before sel cert (Matches.refl _)
  · rintro z r ⟨_,post,_,_,ram⟩ ⟨_,post',_,_,ram'⟩
    obtain ⟨mem,ax⟩ := dupUnique post post'
    rw [ram,ram',mem,ax]
  rintro m d len body rd kd kp2 dk2 u ⟨z,_,ex,atS,ram⟩ mt'
  have full : Span e sig (RunGuardCold.Altered.Step w e sig) k a m d :=
    (hist.map fun _ _ _ _ _ h => RunGuardCold.Altered.Step.ofHistory h).trans
      (body.map fun _ _ _ _ _ h => RunGuardCold.Altered.Step.ofAvoid h fun _ hp => .inl hp)
  have kept := replyKeep ent fresh hd mt ex ram mt'
  have words := replyWords fresh hd mt ex ram
  have ans : AnswerAt (traceWith e sig b) j i (view (traceWith e sig b (j+1))) z.regs[0] (view d) := by
    refine ⟨⟨mt'.pc.trans atS.pc,by rw [mt'.regs,atS.sp],by rw [mt'.regs,atS.tf],
      (mt'.mem.load (by direct_bounds)).trans atS.ret⟩,?_,Dup2Keep.guards kept⟩
    intro q hq
    have word := (words.transfer mt'.mem) q hq
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from ent.regs] at word
    exact word
  have keep := kp.trans kp2
  have data := dk.trans dk2
  have steps := full.map (Q := SlotModel.KernelChecked w e sig) fun _ _ _ _ _ h => h.kernel
  have pt : Frame BootPT.area a.cpu.external d.cpu.external := fun q hq =>
    ((Dup2Keep.tables kept) q hq).trans (ent.frame q (Direct.Inputs.tables hq)).symm
  have init := ent.selected
  have seld : SlotModel.Selected w e i d :=
    ⟨rd,kd,init.system.transfer keep.regs,rd.image init.image pt,keep.root.trans init.root,
      SlotModel.KernelChecked.memory steps init.ready rd keep init.memory,
      by rw [data.debugctl]; exact init.off⟩
  have sa : ScheduledAnswer w e (traceWith e sig b) j i z.regs[0] d :=
    ⟨seld,data.ordinary ent.data,ans⟩
  have rtd : RuntimeTables w d.cpu.external := by
    have rt' : RuntimeTables w u.ram := by
      rw [ram]
      exact SlotModel.FsRecovery.SysClose.returned_tables ex.runtime i _
    exact rt'.frame (mt'.mem.mono fun _ hp => Records.input hp)
  have channels := dup2VisitChannels src call pre hist body ex (replyFiles ram mt') rtd
  have fixL := dup2Fixed src call pre hist body ex (replyFiles ram mt') rtd (BitVec.eq_of_toNat_eq nr)
  have hw := init.ready.world
  have res := src.resources
  have start := BootLayout.resourceIssued res.io res.dma call
  have mid := BootLayout.resourcePidSpan hw start.1 start.2 pre
  have fin := SlotModel.Schedule.resourceKernel hw mid.1 mid.2 steps
  have resources : Assembly.Slice.UserResources w d :=
    res.keep rtd fin (kept.mono fun _ hp => resource_dup2Keep hp)

  have post : RunGuardCold.Altered.Post w e sig b j i ip z.regs[0] 1 m d := by
    refine ⟨⟨k,a,pre,ent,full⟩,len,sa,(sa.state i).trans ent.origin.runnable,
      (SlotModel.SysTransition.same_current (Dup2Keep.guards kept)).trans ent.origin.current,
      channels,rtd,?_,Dup2Keep.peers kept src.peers,fixL⟩
    intro q hq
    exact ((Dup2Keep.driver kept) q hq).trans (call.call.frame q hq.input).symm
  exact ⟨answer entryAt call post resources,fun _ ne => Dup2Keep.held kept ne⟩

end Kernel.Proofs.Direct.ProcessOutside.Release.Live

namespace Kernel.Proofs.Direct.ProcessOutside.Release

theorem peerRow (route : Route) (put : InodePutIntact) : PeerRow := by
  intro w e sig b j i n ip t ent call
  dsimp only
  intro nr lt user
  rcases nr with close | dup
  · exact Live.closeCut route put ent call close lt user
  exact Live.dupCut route put ent call dup lt user

theorem liveRow (route : Route) (put : InodePutIntact) : LiveRow := by
  intro w e sig b j i n ip t ent call
  dsimp only
  intro nr lt user
  obtain ⟨m,d,lo,hi,actual,answer,along,_⟩ := peerRow route put ent call nr lt user
  exact ⟨m,d,lo,hi,actual,answer,along⟩

end Kernel.Proofs.Direct.ProcessOutside.Release

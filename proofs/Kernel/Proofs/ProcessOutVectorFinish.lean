import Kernel.Proofs.ProcessOutVectorPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall raxCell rax_field stateCell state_field procWord)
open RunGuardCold RunGuardCold.Fresh
open ProcessFiles Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j n l t : Nat} {i : Fin 16} {ip : Addr}

theorem widenWrite (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (rp : Replied w e sig b j i ip l c) :
    RepliedW w e sig b j i ip l c := by
  obtain ⟨k,a,pre,src,body,desc,keep,kp,dk,same,mx,words⟩ := rp.route
  have fr : Frame (FreshKeepW i) a.cpu.external c.cpu.external :=
    keep.mono fun _ hp => hp.1
  exact ⟨⟨k,a,pre,src,body.map (fun _ _ _ _ _ hit => .inl hit),desc,fr,kp,dk,mx,words⟩,
    rp.reply,rp.top,rp.state,rp.ready,rp.kernel,rp.memory,rp.prior,rp.tables,rp.io,rp.dma,
    channelsOf ent.src call pre src body fr same,fixedOf ent.src call pre src body same⟩

theorem Park.update (path : Span e sig (Park.Tick w e sig) l (traceWith e sig b l) t c)
    (cov : CoveredPrefix e sig b l) : Between (traceWith e sig b) l t := by
  have fr := path.fold (fun _ d => Frame FsRun.Metadata
    (traceWith e sig b l).cpu.external d.cpu.external) (Frame.refl _)
    fun _ _ _ _ old _ hit => old.trans hit.words
  unfold Between
  rw [(path.traced rfl cov).2.1]
  exact Update.of_agree (MetaAgree.of_agreeOn (FsRun.metadata_agreement fr)
    (by simp [ramfsInvSupport]))

theorem Park.cut (p : Blocked.Ready w e sig b i j l (traceWith e sig b l))
    (long : j+1+1 ≤ l) (le : l ≤ t) (before : Between (traceWith e sig b) (j+1) l) :
    Cut w e sig b j i t := by
  have run : memLoad (traceWith e sig b l).cpu.external (stateCell i) 32 = 1 := by
    rw [state_field]
    exact p.runnable
  have np : procWord i (traceWith e sig b l).cpu.external 14 ≠ 6 := by
    rw [p.retry.ax]
    intro six
    have el := p.retry.eligible
    rw [six] at el
    revert el
    unfold Assembly.Slice.RetryNumber
    decide
  have nr : memLoad (traceWith e sig b l).cpu.external (raxCell i) 64 ≠ 6 := by
    rw [rax_field]
    exact np
  have ticks := Kernel.Proofs.OutsidePark.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite.blockPlan
    (sig := sig) (l := l) p.boot.2.1 p.selected p.reply p.ret run p.block nr
  rcases ticks.until le with ⟨r,d,path,lo,hi,sel,kept,data,blocked⟩ | ⟨d,path⟩
  · have raw := path.map (Q := Blocked.Tick w e sig) fun _ _ _ _ _ s => s.raw
    have mx : d.cpu.MXCSR = (traceWith e sig b l).cpu.MXCSR :=
      raw.fold (fun _ z => z.cpu.MXCSR = (traceWith e sig b l).cpu.MXCSR) rfl
        fun _ _ _ _ prev _ hit => hit.mxcsr.trans prev
    exact .inr ⟨r,d,by omega,hi,(path.traced rfl p.covered).2.1,
      Update.trans before (Park.update path p.covered),
      .park (Blocked.scanBlocked p.waitingScan raw sel kept data mx blocked p.runnable p.saved p.retry)⟩
  exact .inl (Update.trans before (Park.update path p.covered))

theorem writeReply (wide : WideReply) : WriteReply := by
  intro w e sig b j i n ip l t ent call rp eligible long le before
  by_cases bl : (view (traceWith e sig b l)).regs[0] = KernelObjects.Dispatch.kBlock
  · have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
    exact Park.cut (rp.blocked ent.here ent.src chk call (cost := 1) (by decide) long eligible bl)
      long le before
  exact wide ent call (widenWrite ent call rp) bl long le before

end Kernel.Proofs.Direct.ProcessOutside

import Kernel.Proofs.ProcessSwitchForkShort

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open SlotModel.SysTransition (IssuedCall SuccNM)
open SlotModel.ProcessRun (copyRam)
open SlotModel.ProcessRun.Family (forkSuccessReady successTameStages rejectTame
  copyCapability forker_ne_zero refusedCopyReady SuccessTameTick)
open SlotModel.Schedule (stateWord)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open PipeRetry (Bound OtherCut OtherCalls NoTransfer KeepsCount)
open ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

namespace Fork
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b f x : PlatformState} {p c : Fin 16} {j k n h d init : Nat} {ip : Addr}

private theorem keepCopy (hw : valid w)
    (hit : SuccessTameTick w e sig b p c init k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    (traceWith e sig b k).cpu.CPL = 0 ∧ KeepsCount (traceWith e sig b) k := by
  refine ⟨hit.cpu.priv,?_⟩
  intro _ _ _ _ q _
  rw [ProcessPipeCall.countEq,ProcessPipeCall.countEq,forkSuccessCounts hw hit]

theorem copy (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip)
    (jk : j < k) (kd : k ≤ d) (bound : Bound e sig b d)
    (actual : traceWith e sig b k = f) (cov : CoveredPrefix e sig b k)
    (quiet : NoTransfer (Execution.traceWith e sig b) (j+1) k)
    (src : ForkCopyFrom w e sig b j p ip h x c k f) :
    OtherCut w e sig b p j d := by
  have hb := ent.here.boot
  have hw := hb.1
  have dz : c ≠ 0 := by have := src.big; omega
  have fa := src.entry.2
  obtain ⟨u,a,pre,enter,head⟩ := src.entry.1
  have pn := forker_ne_zero enter.origin.roles (.inl enter.origin.runnable) (copyCapability src)
  by_cases ok : Direct.UserImage.acceptable (copyRam f.cpu.external) p c
  · obtain ⟨cost,big,plan⟩ := successTameStages (k := k) (model := b) (sig := sig)
      call.env src.selected src.dma src.copy fa.entry.bx fa.entry.r15 src.resources.ret
      src.resources.run dz src.mem ok
    obtain ⟨l,y,_,ld,_,_,suffix,span,lo,_,sel,dma,_,dd,_,live,_,stages⟩ :=
      beforePrefix bound hb plan.toPrefix (fun _ _ step => keepCopy hw step) actual cov kd
    obtain ⟨r,z,scan,prep⟩ := src.route
    have entry := (forkService ent).backedVisit.forgetBacking
    have dormant := entry.prior.2.dormant (.inl ent.src.user.cpu.ready.slot.user.cpl)
    obtain ⟨ready,_,_,fr,_⟩ := forkSuccessReady ent.here ent.src ent.log call dormant
      ⟨u,a,r,z,pre,enter,head,scan,prep⟩ fa src.frame pn src.free src.selected src.data
      src.mx src.copy src.resources ok src.words span (by omega) sel dma dd live stages
    refine finish (by omega) ld (noTransferJoin quiet suffix) ready
      (forkLivePeers ent call src live) ?_
    intro v _ wait
    have child : stateWord y.cpu.external c = 1 := (live.installed ok).2.1
    have nc : v ≠ c := by
      rintro rfl
      exact absurd (child.symm.trans wait.1) (by decide)
    exact (SuccNM.state fr nc).symm.trans wait.1
  obtain ⟨cost,big,plan⟩ := rejectTame (k := k) (model := b) (sig := sig)
    call.env src.selected src.dma src.copy fa.entry.bx fa.entry.r15 src.resources.ret
    src.resources.run dz src.mem ok
  obtain ⟨l,y,_,ld,_,_,suffix,span,lo,_,sel,dma,_,dd,_,live⟩ :=
    beforePrefix bound hb plan.toPrefix
      (fun _ edge step => keep (p := p) hb edge (.inr (.inr ⟨c,dz,pn,step⟩))) actual cov kd
  obtain ⟨ready,fr,_⟩ := refusedCopyReady ent call src span (by omega) sel dma dd live ok
  refine finish (by omega) ld (noTransferJoin quiet suffix) ready ?_ (oldState fr)
  intro v ne alive
  have roles := (SlotModel.SysTransition.ForkNM.guards fr).mono
    (Q := ProcessRun.RoleBytes) fun _ hp => .inr hp
  exact ⟨peerSurvivor fr ne,(forkPeerReads ent call src live alive).2,
    ProcessRun.role_eq roles v (by decide) (by decide)⟩

end Fork

theorem forkBound : OtherCalls (· = 22) := by
  intro w e sig b j p n ip d ent call nr lt _ limit
  have ax : regRax (traceWith e sig b j).cpu = 22 := BitVec.eq_of_toNat_eq nr
  obtain ⟨k,f,jk,kd,path,actual,quiet,out⟩ :=
    beforePrefix limit ent.here.boot (forkBeforeCopy ent call ax)
      (fun _ edge step => Fork.keep (p := p) ent.here.boot edge step.1) rfl call.covered lt
  have cov := (path.traced rfl call.covered).1
  rcases out with short | ⟨h,x,c,src⟩
  · subst f
    rcases short with bad | full | none
    · exact Fork.refused ent call jk kd limit cov quiet bad (.inl rfl)
    · exact Fork.refused ent call jk kd limit cov quiet full (.inr rfl)
    exact Fork.exhausted ent call jk kd limit cov quiet none
  exact Fork.copy ent call jk kd limit actual cov quiet src

end Kernel.Proofs.Direct.ProcessSwitch

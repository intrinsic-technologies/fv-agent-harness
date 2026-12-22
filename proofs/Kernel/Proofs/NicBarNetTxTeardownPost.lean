import Kernel.Proofs.NicBarNetTxTeardownSqRun
import Kernel.Proofs.VisitTxSendSent

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (PhysicalTick VisitInvariant)
open Direct.RunGuardPhysicalTeardown (SentState Before After)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c y d : PlatformState} {j k l fin n : Nat} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem keptSymm {x z : PlatformState} (h : Kept x z) : Kept z x := by
  obtain ⟨⟨r,pat,deft,fixed,base,mask,mx⟩,tables⟩ := h
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩ := r
  exact ⟨⟨⟨a1.symm,a2.symm,a3.symm,a4.symm,a5.symm,a6.symm,a7.symm,a8.symm,a9.symm,a10.symm,
    a11.symm,a12.symm,a13.symm⟩,pat.symm,deft.symm,fixed.symm,base.symm,mask.symm,mx.symm⟩,
    fun p hp => (tables p hp).symm⟩

structure Post (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (a : PlatformState) (k : Nat) (c : PlatformState) (l : Nat) (d : PlatformState) : Prop where
  live : LiveCall w e sig b j l d
  after : After w e sig b l d
  sent : SentState w e sig b l d
  off : Tx.nicOffline FsRun.lm d
  ready : HighCert.Ready w e d
  state : KernelState d
  ticks : Span e sig (Tick w e sig) k c l d
  answer : Span e sig (RxAnswerTick sig) (j+1) (traceWith e sig b (j+1)) l d
  keptA : Kept a d
  dataA : DataKept a d
  reply : Frame ReplyBytes a.cpu.external d.cpu.external

theorem Post.ofSq (s : AfterSq w e sig b j a k c l y fin d) : Post w e sig b j a k c fin d := by
  obtain ⟨_,cut0,split⟩ := s.split
  exact ⟨s.live,Before.sq s.before cut0 split.1,s.sent,s.off,s.done.ready,s.done.state,s.ticks,
    s.answer,s.keptA,s.dataA,s.reply⟩

theorem Post.leaf (r : Post w e sig b j a k c l d) (handler : KernelHandler w e sig)
    (cert : Registry.PC.PhysicalJournal.Cert n (view d) Q)
    (frame : ∀ z, Q z → Frame ReplyBytes (view d).ram z.ram) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n l d (fun l' d' =>
      Post w e sig b j a k c l' d' ∧ Span e sig (RxLeaf w e sig) l d l' d' ∧
        Kept d d' ∧ ∃ z, Q z ∧ Matches z (view d')) := by
  have hb := r.live.cut.boot
  obtain ⟨dev,reg⟩ := r.after.device
  refine (r.live.followDevice dev reg handler r.ready.toReady r.state cert).weaken ?_
  rintro l' d' ⟨live,path,ans,rd,kd,kp,dk,z,hz,mz⟩
  have after' := r.after.ordinary hb path
  have sent' : SentState w e sig b l' d' :=
    path.fold (fun t x => SentState w e sig b t x) r.sent
      fun _ _ _ _ old edge s =>
        let q := RunService.QuietCpu.kernel s.1.1.kernel
        (old.step hb edge (.inl s) (q.cpu.preserves q.empty q.register)).2.2
  have dma : d.nic.cfg.dma = c6iMetalLayout.nicDma := by
    have d0 := (DmaRun.config hb sig l).1
    change (raiseSignal (sig l) (traceWith e sig b l)).nic.cfg.dma = c6iMetalLayout.nicDma at d0
    rw [(raised_fields _ _).1,r.live.cut.actual] at d0
    exact d0
  have off' : Tx.nicOffline FsRun.lm d' :=
    RunService.GuardedCpu.offlineSpan (path.map fun _ _ _ _ _ s => (rxLeafProgress hb.1 s).guarded) dma r.off
  have rdH : HighCert.Ready w e d' :=
    Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.readyAfter r.ready rd kp
      (path.map fun _ _ _ _ _ s => s.1.1.kernel)
  have reply' : Frame ReplyBytes a.cpu.external d'.cpu.external :=
    r.reply.trans ((frame z hz).trans (mz.mem.mono fun _ hq => hq.1))
  exact ⟨⟨live,after',sent',off',rdH,kd,r.ticks.trans (path.map fun _ _ _ _ _ s => .inl s),
    r.answer.trans ans,r.keptA.trans kp,r.dataA.trans dk,reply'⟩,path,kp,z,hz,mz⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown

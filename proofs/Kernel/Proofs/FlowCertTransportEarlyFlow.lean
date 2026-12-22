import Kernel.Proofs.FlowCertTransportEarlyMixed
import Kernel.Proofs.EntryRestoreStringFlow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open EntryRestore.Handoff (StringStep)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}
variable {sig : SignalSchedule} {i n : Nat} {stage : FlowCert.Phase w} {Q : View → Prop}

def FlowCursor (stage : FlowCert.Phase w) (e : PlatformEnv) (Q : View → Prop) :
    Resume.Assertion Nat :=
  fun n _ b => Live.Ready w e b ∧ stage.pre b ∧ FlowCert.DmaBacked b.cpu.external ∧
    ∃ x, GuardPath n x Q ∧ Matches x (view b) ∧ Frame stage.kept x.ram b.cpu.external

theorem flowNormal :
    Resume.Normal e sig (Kept (FlowCert.Guarded w e sig)) (Resume.Eligible sig)
      (FlowCursor stage e Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨h,pre,back,x,proof,hx,frame⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard cont =>
    have raised := h.raise (sig i)
    have clear : ¬ Resume.Pending (raiseSignal (sig i) b) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    have atSite : b.cpu.RIP = pc := hx.pc.trans hpc
    have localOp : Direct.Local op := by
      intro u v m g
      exact site.original.base.elim (fun s => s.stable m g) (fun s => s.stable m g)
    obtain ⟨guard',eq⟩ := localOp hx guard
    obtain ⟨c,o,sample,edge,step,post,next,back',res,kept,carry⟩ :=
      FlowCert.advance (op := op) (stage := stage) h pre back clear
        (atSite.symm ▸ site.original.base) guard'
    rw [eq] at res kept
    have backed : FlowCert.DmaBacked (raiseSignal (sig i) b).cpu.external :=
      (raised_fields (sig i) b).2.2.2.2.1.symm ▸ back
    have mt : Matches x (view (raiseSignal (sig i) b)) := by rw [view_raise]; exact hx
    have journal := site.original.log hpc guard raised backed clear mt
    have avoid := site.avoid hpc guard raised backed clear mt sample
    have stable : Frame BudgetBytes b.cpu.external c.cpu.external := by
      intro p hp
      exact (res.mem p (BudgetBytes.input hp)).trans
        (SlotModel.SysTransition.journalFrame b.cpu.external avoid p hp)
    have path := (GuardPath.issue site hpc guard cont).guarded.path
    have no : OutsideEntry b.cpu.RIP := atSite.symm ▸ site.outside
    refine ⟨n,c,o,rfl,edge,⟨⟨⟨⟨step,h.cpu.core.priv,
      .ordinary h back clear path hx⟩,journal⟩,no.1⟩,no.2,stable⟩,
      ⟨post,next,back',_,cont sample,(hx.apply _).trans res,?_⟩,carry⟩
    exact (Write.pair (z := (op.eval x sample).write) frame).trans kept

theorem flowPauses (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (Kept (FlowCert.Guarded w e sig)) (Resume.Eligible sig)
      (FlowCursor stage e Q) (fun n => n = 0) := by
  rintro n i b ⟨h,pre,back,x,proof,hx,frame⟩ more go
  have ip : inText b.cpu.RIP ∧ OutsideEntry b.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ =>
      have atSite : b.cpu.RIP = pc := hx.pc.trans hpc
      rw [atSite]
      exact ⟨site.original.base.elim (fun s => s.bytes.1) (fun s => s.bytes.1),site.outside⟩
  obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness h.cpu.world he h.cpu h.context ip.1
    h.precise h.dma h.bar go
  obtain ⟨_,next,back',kept⟩ := FlowCert.phasePause (stage := stage) h pre back trip
  have ring : d.cpu.CPL = 0 := by rw [trip.enter.cpu]; exact trip.raised.core.priv
  exact ⟨_,c,Kept.detour (P := FlowCert.Guarded w e sig) h trip ip.2
    ⟨⟨.enter trip,h.cpu.core.priv,.enter trip⟩,NicExec.SafeJournal.enter trip.trip.delivery⟩
    ⟨⟨.leave trip,ring,.leave trip⟩,NicExec.SafeJournal.leave trip.trip.restore⟩,
    ⟨h.resume trip,next,back',x,proof,hx.trans (Live.resumeMatches trip),
    frame.trans kept⟩,trip.consumes⟩

theorem followFlow (stage : FlowCert.Phase w) (he : EnvValid c6iMetalLayout e)
    (h : Live.Ready w e b) (pre : stage.pre b) (back : FlowCert.DmaBacked b.cpu.external)
    (proof : GuardPath n (view b) Q) :
    Resume.PlanCost e sig (Kept (FlowCert.Guarded w e sig)) n i b
      (fun _ c => Live.Ready w e c ∧ stage.pre c ∧ FlowCert.DmaBacked c.cpu.external ∧
        ∃ y, Q y ∧ Matches y (view c) ∧ Frame stage.kept y.ram c.cpu.external) := by
  have start : FlowCursor stage e Q n i b := ⟨h,pre,back,_,proof,.refl _,Frame.refl _⟩
  refine .segment (Inv := FlowCursor stage e Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start flowNormal (flowPauses he)
    id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,next,back',y,fin,matchY,kept⟩
  cases fin with
  | done result => exact ⟨post,next,back',y,result,matchY,kept⟩

theorem flow (phase : FlowCert.Phase w) (he : EnvValid c6iMetalLayout e)
    (h : Live.Ready w e b) (pre : phase.pre b) (back : FlowCert.DmaBacked b.cpu.external)
    (cert : GuardPath n (view b) (LoaderBoundary.KeepsDirection (view b) Q)) :
    Resume.PlanCost e sig (Kept (FlowCert.Guarded w e sig)) n i b
      (fun _ c => StringStep b c ∧ Live.Ready w e c ∧ phase.pre c ∧
        FlowCert.DmaBacked c.cpu.external ∧ ∃ y, Q y ∧ Matches y (view c) ∧
          Frame phase.kept y.ram c.cpu.external) := by
  apply (followFlow (i := i) (sig := sig) phase he h pre back cert).history.weaken
  rintro j c ⟨path,_,live,after,mem,_,post,mt,fr⟩
  have es := path.fold (fun _ a => a.cpu.ES = b.cpu.ES) rfl
    (fun _ _ _ _ prev edge step => (StringStep.flowES edge step.logged.1.1).trans prev)
  exact ⟨StringStep.ofResult es post mt,live,after,mem,_,post.1,mt,fr⟩

end Kernel.Proofs.Direct.NetRun.Early

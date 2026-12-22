import Kernel.Proofs.FlowCertTransportEarlyHost
import Kernel.Proofs.NicBarAqPath
import Kernel.Proofs.NicAdminSubmitCompletion
import Kernel.Proofs.EntryRestoreStringFlow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry FlowCert
open NicBar (AqPath AqQuiet)
open EntryRestore.Handoff (StringStep)
open NicAdmin.Submit (ReadyToSubmit completionPhase)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i n h : Nat} {b : PlatformState} {stage : Phase w} {Q : View → Prop}

def AqCursor (stage : Phase w) (e : PlatformEnv) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n i b => FlowCursor stage e Q n i b ∧ ∃ x, AqPath n x ∧ Matches x (view b)

theorem aqNormal : Resume.Normal e sig (Kept (AqPath.CheckStep w e sig)) (Resume.Eligible sig)
    (AqCursor stage e Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨prog,x,proof,hx⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x pc op site ip g keep rest =>
    have h := prog.1
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    have atSite : a.cpu.RIP = pc := hx.pc.trans ip
    obtain ⟨guard,eq⟩ := RunService.AdminPath.localForm site hx g
    obtain ⟨c,o,sample,edge,step,_,_,_,res,_⟩ :=
      FlowCert.advance (op := op) (sig := sig) (i := k) (stage := stage)
        h prog.2.1 prog.2.2.1 clear (atSite.symm ▸ site.base) guard
    rw [eq] at res
    obtain ⟨m,ret,fr⟩ := AqPath.retired site ip g keep raised
      ((raised_fields (sig k) a).2.2.2.2.1.symm ▸ prog.2.2.1)
      clear (by rw [view_raise]; exact hx)
    rw [(raised_fields (sig k) a).2.2.2.2.1] at fr
    obtain ⟨l,d,r,rank,edge',seen,next,carry⟩ := flowNormal prog more blocked
    obtain rfl := Nat.succ.inj rank
    obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (edge.symm.trans edge')
    exact ⟨_,_,_,rfl,edge,seen.relabel ⟨seen.logged,step.quiet.2.2,m,ret,fun _ => fr⟩,
      ⟨next,_,rest sample,(hx.apply _).trans res⟩,carry⟩

theorem aqPauses (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (Kept (AqPath.CheckStep w e sig)) (Resume.Eligible sig)
      (AqCursor stage e Q) (fun n => n = 0) := by
  rintro n k a ⟨⟨h,pre,back,z,prog,hz,mem⟩,x,proof,hx⟩ more go
  have ip : inText a.cpu.RIP ∧ OutsideEntry a.cpu.RIP := by
    cases prog with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ =>
      rw [show a.cpu.RIP = pc from hz.pc.trans hpc]
      exact ⟨site.original.base.elim (fun s => s.bytes.1) (fun s => s.bytes.1),site.outside⟩
  obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness h.cpu.world he h.cpu h.context ip.1
    h.precise h.dma h.bar go
  obtain ⟨_,after,back',kept⟩ := phasePause (stage := stage) h pre back trip
  have ring : d.cpu.CPL = 0 := by rw [trip.enter.cpu]; exact trip.raised.core.priv
  refine ⟨_,c,Kept.detour (P := AqPath.CheckStep w e sig) h trip ip.2 ?_ ?_,
    ⟨⟨h.resume trip,after,back',z,prog,hz.trans (Live.resumeMatches trip),mem.trans kept⟩,
      x,proof,hx.trans (Live.resumeMatches trip)⟩,trip.consumes⟩
  · exact ⟨⟨⟨⟨.enter trip,h.cpu.core.priv,.enter trip⟩,NicExec.SafeJournal.enter trip.trip.delivery⟩,
      ip.2.1⟩,AqQuiet.ofQuiet (.enter h trip)⟩
  · refine ⟨⟨⟨⟨.leave trip,ring,.leave trip⟩,NicExec.SafeJournal.leave trip.trip.restore⟩,
      ?_⟩,AqQuiet.ofQuiet (.leave trip)⟩
    unfold PC.skip
    rw [trip.trip.delivery.rip]
    decide

theorem aqFollow (stage : Phase w) (he : EnvValid c6iMetalLayout e)
    (h : Live.Ready w e b) (pre : stage.pre b) (back : DmaBacked b.cpu.external)
    (proof : AqPath n (view b)) (prog : GuardPath n (view b) Q) :
    Resume.PlanCost e sig (Kept (AqPath.CheckStep w e sig)) n i b
      (fun _ c => Live.Ready w e c ∧ stage.pre c ∧ DmaBacked c.cpu.external ∧
        ∃ y, Q y ∧ Matches y (view c) ∧ Frame stage.kept y.ram c.cpu.external) := by
  have init : AqCursor stage e Q n i b :=
    ⟨⟨h,pre,back,_,prog,.refl _,Frame.refl _⟩,_,proof,.refl _⟩
  refine .segment (Inv := AqCursor stage e Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0)
    init aqNormal (aqPauses he) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨⟨post,after,back',y,fin,matchY,kept⟩,_⟩
  cases fin with
  | done result => exact ⟨post,after,back',y,result,matchY,kept⟩

theorem aqWriteSpan (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (pre : ReadyToSubmit h b) (proof : AqPath n (view b))
    (prog : GuardPath n (view b) (LoaderBoundary.KeepsDirection (view b) Q)) :
    Resume.PlanCost e sig (Kept (AqPath.CheckStep w e sig)) n i b
      (fun j c => Span e sig (PC.protect (Guarded w e sig)) i b j c ∧
        StringStep b c ∧ Live.Ready w e c ∧ ReadyToSubmit h c ∧ DmaBacked c.cpu.external ∧
        ∃ y, Q y ∧ Matches y (view c) ∧ Frame (completionPhase w h).kept y.ram c.cpu.external) := by
  apply (aqFollow (i := i) (sig := sig) (completionPhase w h) he ready.toReady
    pre ready.dmaBacked proof prog).history.weaken
  rintro _ _ ⟨path,_,live,after,mem,_,post,mt,fr⟩
  have es := path.fold (fun _ a => a.cpu.ES = b.cpu.ES) rfl
    (fun _ _ _ _ prev edge step => (StringStep.flowES edge step.logged.1.1.1.1).trans prev)
  exact ⟨path.map (fun _ _ _ _ _ p => p.logged.1.1),StringStep.ofResult es post mt,live,after,mem,_,post.1,mt,fr⟩

end Kernel.Proofs.Direct.NetRun.Early

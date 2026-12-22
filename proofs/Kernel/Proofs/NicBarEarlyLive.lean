import Kernel.Proofs.NicBarEarlyRamfs
import Kernel.Proofs.RegistryPCRamfs
import Kernel.Proofs.SlotModelTables
import Kernel.Proofs.EntryRestoreStringStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

early_guard NicExec.prologue

end Kernel.Proofs.Direct.NetRun.Early

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {i k n : Nat} {o r : StepObs} {x : View} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem liveEnterFrame (hw : valid w) (precise : Service.Precise w b) (edge : Edge e sig k b d o)
    (step : BusStep e (raiseSignal (sig k) b) (Nmi.enter (input e (raiseSignal (sig k) b)))) :
    Frame (Resume.StableByte w) b.cpu.external d.cpu.external := by
  let a := raiseSignal (sig k) b
  let t := Nmi.enter (input e a)
  have cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) a.cpu.external t.external.ram :=
    (Nmi.enter_frame e a).mono fun _ hit nmi => InterruptFrame.off_nic hw nmi hit
  have svc := (Service.precise (e := e) (t := t) hw (precise.raise (sig k)) cpu).1
  have eq := (PlatformStepResult.next.inj (edge.symm.trans step.retire)).1
  rw [eq,← (raised_fields (sig k) b).2.2.2.2.1]
  exact ((Nmi.enter_frame e a).mono fun _ hp => hp.1).trans (svc.mono fun _ hp => hp.2)

theorem liveFrames (hw : valid w) (pre : Service.Precise w b)
    (trip : Nmi.LiveRoundTrip w e sig i b d c o r) :
    Frame BudgetBytes b.cpu.external d.cpu.external ∧
      Frame BudgetBytes d.cpu.external c.cpu.external := by
  have en := liveEnterFrame hw pre trip.trip.enter trip.uniformEnter.1
  have lv := SlotModel.leavingFrame en trip.trip
  exact ⟨en.mono fun _ hp => Inputs.stable hw (BudgetBytes.input hp),
    lv.mono fun _ hp => Inputs.stable hw (BudgetBytes.input hp)⟩

def GuardCursor (w : InitialWorld) (e : PlatformEnv) (Q : View → Prop) :
    Resume.Assertion Nat :=
  fun n _ b => Live.Ready w e b ∧ ∃ x, Guard n x Q ∧ Matches x (view b) ∧
    Frame (Resume.StableByte w) x.ram b.cpu.external

theorem guardNormal :
    Resume.Normal e sig (Kept (NicExec.Guarded w e sig)) (Resume.Eligible sig)
      (GuardCursor w e Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨h,x,proof,hx,fr⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site ip guard safe cont =>
    have raised := h.raise (sig i)
    have clear : ¬ Resume.Pending (raiseSignal (sig i) b) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    obtain ⟨c,o,step,post,carry⟩ :=
      Live.measure h site.original (hx.pc.trans ip) (site.original.stable hx guard).1 clear
    have res := step.resultFrom site.original hx guard
    have frame : Frame BudgetBytes b.cpu.external c.cpu.external := by
      intro q hq
      have inp := BudgetBytes.input hq
      exact (res.mem q inp).trans ((SlotModel.SysTransition.journalFrame x.ram
        (safe (reading e sig op i b)).2 q hq).trans (hx.mem q inp).symm)
    exact ⟨n,c,o,rfl,step.edge,
      ⟨⟨NicExec.guardedIssue site.original step hx guard (fun s => (safe s).1),
        fun eq => site.skip ((hx.pc.trans ip).symm.trans eq)⟩,
        fun eq => site.rx ((hx.pc.trans ip).symm.trans eq),frame⟩,
      ⟨post,_,cont (reading e sig op i b),res,
        NicExec.stableResult site.original step hx guard fr⟩,carry⟩

theorem guardPauses (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (Kept (NicExec.Guarded w e sig)) (Resume.Eligible sig)
      (GuardCursor w e Q) (fun n => n = 0) := by
  rintro n i b ⟨h,x,proof,hx,fr⟩ more go
  have ip : inText b.cpu.RIP ∧ Registry.PC.skip b ∧ b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : b.cpu.RIP = pc := hx.pc.trans hpc
      unfold Registry.PC.skip
      rw [atSite]
      exact ⟨site.original.bytes.1,site.skip,site.rx⟩
  obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness h.cpu.world he h.cpu h.context ip.1
    h.precise h.dma h.bar go
  obtain ⟨fd,fc⟩ := liveFrames h.cpu.world h.precise trip
  have no : Registry.PC.skip d ∧ d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    unfold Registry.PC.skip
    rw [trip.trip.delivery.rip]
    decide +kernel
  exact ⟨_,c,trip.trip.detour ⟨⟨⟨.enter h trip,.enter trip.trip.delivery⟩,ip.2.1⟩,ip.2.2,fd⟩
      ⟨⟨⟨.leave trip,.leave trip.trip.restore⟩,no.1⟩,no.2,fc⟩,
    ⟨h.resume trip,x,proof,hx.trans (Live.resumeMatches trip),fr.trans trip.trip.restore.frame⟩,
    trip.consumes⟩

theorem followGuard (he : EnvValid c6iMetalLayout e) (ready : Live.Ready w e b)
    (cert : Guard n (view b) Q) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) n i b
      (fun _ c => Live.Ready w e c ∧ ∃ y, Q y ∧ Matches y (view c) ∧
        Frame (Resume.StableByte w) y.ram c.cpu.external) := by
  have start : GuardCursor w e Q n i b := ⟨ready,_,cert,.refl _,.refl _⟩
  refine .segment (Inv := GuardCursor w e Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start guardNormal (guardPauses he) id
    (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,y,fin,matchY,fr⟩
  cases fin with
  | done result => exact ⟨post,y,result,matchY,fr⟩

end Kernel.Proofs.Direct.NetRun.Early

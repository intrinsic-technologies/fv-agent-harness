import Kernel.Proofs.FlowCertTransportEarlySample
import Kernel.Proofs.EntryRestoreHandoffPC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Install
open X86 X86.Machine X86.Helpers X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open EntryRestore EntryRestore.Rep NicExec Kernel.Proofs.Registry
open EntryRestore.Handoff (Timed)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i k n : Nat} {Q : View → Prop} {o : StepObs}

theorem repBudget {task : Wipe} (h : Wipe.Checked w e sig task k a c o) :
    Kept (Wipe.Checked w e sig task) k a c o := by
  have outside {i a} (cur : Wipe.Cursor task i a) : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    rw [cur.ip]
    cases task <;> decide
  have entry {i a d c o r}
      (ready : Live.Ready w e (normalized a)) (t : RunNmi.RepRoundTrip w e sig i a d c o r) :
      Frame (Resume.StableByte w) a.cpu.external d.cpu.external :=
    SlotModel.enteredFrame ready.cpu.world ⟨ready.precise.dma,ready.precise.ready⟩
      t.trip.enter t.uniformEnter.1
  refine ⟨⟨h,h.skip⟩,?_,?_⟩
  · cases h with
    | ordinary hit => exact outside hit.cur
    | enter cur _ _ => exact outside cur
    | leave _ _ t => rw [t.trip.delivery.rip]; decide
  cases h with
  | ordinary hit =>
    intro p hp
    have stable := Inputs.stable hit.ready.cpu.world (BudgetBytes.input hp)
    refine (hit.svc.frame p stable.2).trans (hit.frame p ?_)
    intro bad
    have := Wipe.bounds bad
    unfold BudgetBytes Window at hp
    omega
  | enter _ ready t =>
    exact (entry ready t).mono fun _ hp =>
      Inputs.stable ready.cpu.world (BudgetBytes.input hp)
  | leave _ ready t =>
    exact (SlotModel.leavingFrame (entry ready t) t.trip).mono fun _ hp =>
      Inputs.stable ready.cpu.world (BudgetBytes.input hp)

def Remaining (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (n i : Nat) (b : PlatformState) (Q : View → Prop) : Resume.Assertion Nat :=
  fun m k a => Early.GuardCursor w e Q m k a ∧ (0 < n → m = 0 → ¬ Resume.Pending a) ∧
    ∀ stop, Wipe.Timing sig k (Resume.Pending a) m stop →
      Wipe.Timing sig i (Resume.Pending b) n stop

theorem nextPC :
    Resume.Normal e sig (Early.Kept (Guarded w e sig)) (Resume.Eligible sig)
      (Remaining w e sig n i b Q) (fun m l => m = l+1) (fun m => m = 0) := by
  rintro m k a ⟨cur,_,time⟩ more blocked
  obtain ⟨l,c,o,mv,edge,pair,next,carry⟩ := Early.guardNormal cur more blocked
  have raised := cur.1.raise (sig k)
  have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
    fun hit => blocked ⟨hit,raised.cpu.free,raised.cpu.run.movss⟩
  refine ⟨l,c,o,mv,edge,pair,⟨next,fun _ _ hit => clear (carry hit),?_⟩,carry⟩
  intro stop t
  apply time
  rw [mv]
  exact .ordinary clear carry t

theorem pausePC (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (Early.Kept (Guarded w e sig)) (Resume.Eligible sig)
      (Remaining w e sig n i b Q) (fun m => m = 0) := by
  rintro m k a ⟨⟨h,x,cert,hx,fr⟩,_,time⟩ more go
  have ip : inText a.cpu.RIP ∧ OutsideEntry a.cpu.RIP := by
    cases cert with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have eq : a.cpu.RIP = pc := hx.pc.trans hpc
      rw [eq]
      exact ⟨site.original.bytes.1,site.skip,site.rx⟩
  obtain ⟨d,c,o,r,t⟩ := Nmi.liveRoundTripWitness h.cpu.world he h.cpu h.context ip.1
    h.precise h.dma h.bar go
  exact ⟨_,c,Kept.detour h t ip.2 ⟨.enter h t,.enter t.trip.delivery⟩
      ⟨.leave t,.leave t.trip.restore⟩,
    ⟨⟨h.resume t,x,cert,hx.trans (Live.resumeMatches t),fr.trans t.trip.restore.frame⟩,
      fun _ done => (more done).elim,
      fun stop next => time stop (.interrupt go t.pending next (Nat.pos_of_ne_zero more))⟩,t.consumes⟩

theorem followTimed (he : EnvValid c6iMetalLayout e) (init : Early.GuardCursor w e Q n i b) :
    Resume.PlanCost e sig (Early.Kept (Guarded w e sig)) n i b (Timed w e sig n i b Q) := by
  have run : Resume.PlanCost e sig (Early.Kept (Guarded w e sig)) n i b
      (fun j c => Remaining w e sig n i b Q 0 j c) := by
    refine .segment (Inv := Remaining w e sig n i b Q) (G := Resume.Eligible sig)
      (a := n) (Next := fun m l => m = l+1) (Done := fun m => m = 0)
      ⟨init,fun pos done => (Nat.ne_of_gt pos done).elim,fun _ t => t⟩ nextPC (pausePC he)
      id (fun step => step) (fun done => done) ?_
    rintro _ _ _ rfl cur
    exact cur
  apply run.history.weaken
  rintro j c ⟨path,_,⟨pre,y,proof,mt,fr⟩,no,time⟩
  cases proof with
  | done result =>
    exact ⟨pre,fun pos => no pos rfl,time _ .done,path.map (fun _ _ _ _ _ z => z.logged.1),y,result,mt,fr⟩

theorem timed (he : EnvValid c6iMetalLayout e) (ready : Live.Ready w e b)
    (cert : Early.Guard n (view b) Q) :
    Resume.PlanCost e sig (Early.Kept (Guarded w e sig)) n i b (Timed w e sig n i b Q) :=
  followTimed he ⟨ready,_,cert,.refl _,.refl _⟩

end Kernel.Proofs.Direct.NetRun.Early.Install

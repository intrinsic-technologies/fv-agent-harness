import Kernel.Proofs.EntryRestoreHandoffStart
import Kernel.Proofs.RegistryPCGuard
import Kernel.Proofs.RegistryPCPaging

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore
open X86 X86.Machine X86.Helpers X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Rep NicExec Kernel.Proofs.Registry

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i k n : Nat} {Q : View → Prop} {o : StepObs}

theorem Rep.Wipe.Checked.skip {j : Wipe} (h : Wipe.Checked w e sig j k a c o) : PC.skip a := by
  have atPc {i a} (cur : Wipe.Cursor j i a) : PC.skip a := by
    unfold PC.skip
    rw [cur.ip]
    cases j <;> decide
  cases h with
  | ordinary hit => exact atPc hit.cur
  | enter h _ _ => exact atPc h
  | leave _ _ t =>
    unfold PC.skip
    rw [t.trip.delivery.rip]
    decide

namespace Handoff

private def Remaining (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (n i : Nat) (b : PlatformState) (Q : View → Prop) : Resume.Assertion Nat :=
  fun m k a => PC.GuardCursor w e Q m k a ∧ (0 < n → m = 0 → ¬ Resume.Pending a) ∧
    ∀ stop, Wipe.Timing sig k (Resume.Pending a) m stop →
      Wipe.Timing sig i (Resume.Pending b) n stop

private theorem nextPC :
    Resume.Normal e sig (PC.protect (Guarded w e sig)) (Resume.Eligible sig)
      (Remaining w e sig n i b Q) (fun m l => m = l+1) (fun m => m = 0) := by
  rintro m k a ⟨cur,_,time⟩ more blocked
  obtain ⟨l,c,o,mv,edge,pair,next,carry⟩ := PC.guardNormal cur more blocked
  have raised := cur.1.raise (sig k)
  have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
    fun hit => blocked ⟨hit,raised.cpu.free,raised.cpu.run.movss⟩
  refine ⟨l,c,o,mv,edge,pair,⟨next,fun _ _ hit => clear (carry hit),?_⟩,carry⟩
  intro stop t
  apply time
  rw [mv]
  exact .ordinary clear carry t

private theorem pausePC (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (PC.protect (Guarded w e sig)) (Resume.Eligible sig)
      (Remaining w e sig n i b Q) (fun m => m = 0) := by
  rintro m k a ⟨⟨h,x,cert,hx,fr⟩,_,time⟩ more go
  have no : PC.skip a := fun eq => cert.cert.next more (hx.pc.symm.trans eq)
  have ip : inText a.cpu.RIP := by
    cases cert with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have eq : a.cpu.RIP = pc := hx.pc.trans hpc
      rw [eq]
      exact site.original.bytes.1
  obtain ⟨d,c,o,r,t⟩ := Nmi.liveRoundTripWitness h.cpu.world he h.cpu h.context ip
    h.precise h.dma h.bar go
  exact ⟨_,c,PC.detour t.trip no ⟨.enter h t,.enter t.trip.delivery⟩
      ⟨.leave t,.leave t.trip.restore⟩,
    ⟨⟨h.resume t,x,cert,hx.trans (Live.resumeMatches t),fr.trans t.trip.restore.frame⟩,
      fun _ done => (more done).elim,
      fun stop next => time stop (.interrupt go t.pending next (Nat.pos_of_ne_zero more))⟩,t.consumes⟩

theorem followFromPC (he : EnvValid c6iMetalLayout e) (init : PC.GuardCursor w e Q n i b) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) n i b (Timed w e sig n i b Q) := by
  have run : Resume.PlanCost e sig (PC.protect (Guarded w e sig)) n i b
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
    exact ⟨pre,fun pos => no pos rfl,time _ .done,path.map (fun _ _ _ _ _ z => z.1),y,result,mt,fr⟩

theorem followPC (he : EnvValid c6iMetalLayout e) (ready : Live.Ready w e b)
    (cert : PC.Guard n (view b) Q) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) n i b (Timed w e sig n i b Q) :=
  followFromPC he ⟨ready,_,cert,.refl _,.refl _⟩

registry_pc EntryRestore.Handoff.prepare
registry_pc Borrow.page_base

theorem enter (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b) (mb : Mapped b)
    (pc : b.cpu.RIP = 0x208158) (sp : b.cpu.GPR[4] = 0x123ffd0)
    (di : b.cpu.GPR[7] = Wipe.page.linear) :
    Resume.PlanCost e sig (PC.protect (EntryCheck w e sig)) 516 i b (Entered w e sig i b) := by
  have cert := PC.Checked.EntryRestore.Handoff.prepare (x := view b) pc sp
  apply ((followPC (i := i) (sig := sig) he h cert).map (Q := PC.protect (EntryCheck w e sig))
    (fun _ _ _ _ _ g => ⟨.inl g.1,g.2⟩)).bind (m := 513)
  intro k a ha
  have pre := before ha mb di
  apply ((Wipe.plan (k := k) (sig := sig) he pre.ready pre.cur).map
    (Q := PC.protect (EntryCheck w e sig)) (fun _ _ _ _ _ g => ⟨.inr g,g.skip⟩)).bind (m := 1)
  intro l d wipe
  have tail := PC.Checked.Borrow.page_base (x := view d) wipe.1.ip
  exact ((followPC he wipe.1.ready tail).map (Q := PC.protect (EntryCheck w e sig))
    (fun _ _ _ _ _ g => ⟨.inl g.1,g.2⟩)).weaken (fun last => rewind pre wipe last)

end Handoff
end Kernel.Proofs.Direct.EntryRestore

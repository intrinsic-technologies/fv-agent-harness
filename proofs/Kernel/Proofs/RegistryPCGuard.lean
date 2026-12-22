import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.RegistryPC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Direct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {n : Nat} {x : View} {Q : View → Prop}

open Direct.NicExec

def GuardCursor (w : InitialWorld) (e : PlatformEnv) (Q : View → Prop) :
    Resume.Assertion Nat :=
  fun n _ b => Live.Ready w e b ∧ ∃ x, PC.Guard n x Q ∧ Matches x (view b) ∧
    Frame (Resume.StableByte w) x.ram b.cpu.external

theorem guardNormal :
    Resume.Normal e sig (protect (Guarded w e sig)) (Resume.Eligible sig) (GuardCursor w e Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨h,x,proof,hx,fr⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site ip guard safe cont =>
    have raised := h.raise (sig i)
    have clear : ¬ Resume.Pending (raiseSignal (sig i) b) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    obtain ⟨c,o,step,post,carry⟩ :=
      Live.measure h site.original (hx.pc.trans ip) (site.original.stable hx guard).1 clear
    exact ⟨n,c,o,rfl,step.edge,⟨guardedIssue site.original step hx guard safe,
        fun eq => site.skip ((hx.pc.trans ip).symm.trans eq)⟩,
      ⟨post,_,cont (reading e sig op i b),step.resultFrom site.original hx guard,
        stableResult site.original step hx guard fr⟩,carry⟩

theorem guardPauses (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (protect (Guarded w e sig)) (Resume.Eligible sig) (GuardCursor w e Q)
      (fun n => n = 0) := by
  rintro n i b ⟨h,x,proof,hx,fr⟩ more go
  have no : skip b := fun eq => proof.cert.next more (hx.pc.symm.trans eq)
  have ip : inText b.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : b.cpu.RIP = pc := hx.pc.trans hpc
      rw [atSite]
      exact site.original.bytes.1
  obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness h.cpu.world he h.cpu h.context ip
    h.precise h.dma h.bar go
  exact ⟨_,c,detour trip.trip no ⟨.enter h trip,.enter trip.trip.delivery⟩
    ⟨.leave trip,.leave trip.trip.restore⟩,
    ⟨h.resume trip,x,proof,hx.trans (Live.resumeMatches trip),fr.trans trip.trip.restore.frame⟩,
    trip.consumes⟩

theorem followGuard (he : EnvValid c6iMetalLayout e) (ready : Live.Ready w e b)
    (cert : PC.Guard n (view b) Q) :
    Resume.PlanCost e sig (protect (Guarded w e sig)) n i b
      (fun _ c => Live.Ready w e c ∧ ∃ y, Q y ∧ Matches y (view c) ∧
        Frame (Resume.StableByte w) y.ram c.cpu.external) := by
  have start : GuardCursor w e Q n i b := ⟨ready,_,cert,.refl _,.refl _⟩
  refine .segment (Inv := GuardCursor w e Q) (G := Resume.Eligible sig) (Next := fun n m => n = m+1)
    (Done := fun n => n = 0) start guardNormal (guardPauses he) id
    (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,y,fin,matchY,fr⟩
  cases fin with
  | done result => exact ⟨post,y,result,matchY,fr⟩

end Kernel.Proofs.Registry.PC

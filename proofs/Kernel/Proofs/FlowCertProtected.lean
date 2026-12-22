import Kernel.Proofs.FlowCertGuardFollow
import Kernel.Proofs.RegistryPCFlow
import Kernel.Proofs.NicExecGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {op : Form}
variable {sig : SignalSchedule} {i n : Nat} {stage : Phase w} {x : View} {Q : View → Prop}

def ProtectedCursor (stage : Phase w) (e : PlatformEnv) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => Live.Ready w e b ∧ stage.pre b ∧ DmaBacked b.cpu.external ∧
    ∃ x, PC.GuardPath n x Q ∧ Matches x (view b) ∧ Frame stage.kept x.ram b.cpu.external

theorem protectedNormal :
    Resume.Normal e sig (PC.protect (Guarded w e sig)) (Resume.Eligible sig) (ProtectedCursor stage e Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨h,pre,back,x,proof,hx,frame⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard cont =>
    have raised := h.raise (sig i)
    have clear : ¬ Resume.Pending (raiseSignal (sig i) b) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    have atSite : b.cpu.RIP = pc := hx.pc.trans hpc
    have localOp : Local op := by
      intro u v m g
      exact site.original.base.elim (fun s => s.stable m g) (fun s => s.stable m g)
    obtain ⟨guard',eq⟩ := localOp hx guard
    obtain ⟨c,o,sample,edge,step,post,next,back',res,kept,carry⟩ :=
      advance (op := op) (stage := stage) h pre back clear (atSite.symm ▸ site.original.base) guard'
    rw [eq] at res kept
    have journal := site.original.log hpc guard raised
      ((raised_fields (sig i) b).2.2.2.2.1.symm ▸ back) clear
      (by rw [view_raise]; exact hx)
    have path := (PC.GuardPath.issue site hpc guard cont).guarded.path
    refine ⟨n,c,o,rfl,edge,⟨⟨⟨step,h.cpu.core.priv,
      .ordinary h back clear path hx⟩,journal⟩,fun eq => site.skip (atSite.symm.trans eq)⟩,
      ⟨post,next,back',_,cont sample,(hx.apply _).trans res,?_⟩,carry⟩
    exact (Write.pair (z := (op.eval x sample).write) frame).trans kept

theorem protectedPauses (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (PC.protect (Guarded w e sig)) (Resume.Eligible sig) (ProtectedCursor stage e Q)
      (fun n => n = 0) := by
  rintro n i b ⟨h,pre,back,x,proof,hx,frame⟩ more go
  have no : PC.skip b := fun eq => proof.next more (hx.pc.symm.trans eq)
  have ip : inText b.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ =>
      have atSite : b.cpu.RIP = pc := hx.pc.trans hpc
      rw [atSite]
      exact site.original.base.elim (fun s => s.bytes.1) (fun s => s.bytes.1)
  obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness h.cpu.world he h.cpu h.context ip
    h.precise h.dma h.bar go
  obtain ⟨_,next,back',kept⟩ := phasePause (stage := stage) h pre back trip
  have ring : d.cpu.CPL = 0 := by rw [trip.enter.cpu]; exact trip.raised.core.priv
  exact ⟨_,c,PC.detour trip.trip no
    ⟨⟨.enter trip,h.cpu.core.priv,.enter trip⟩,NicExec.SafeJournal.enter trip.trip.delivery⟩
    ⟨⟨.leave trip,ring,.leave trip⟩,NicExec.SafeJournal.leave trip.trip.restore⟩,
    ⟨h.resume trip,next,back',x,proof,hx.trans (Live.resumeMatches trip),
    frame.trans kept⟩,trip.consumes⟩

theorem followProtected (stage : Phase w) (he : EnvValid c6iMetalLayout e)
    (h : Live.Ready w e b) (pre : stage.pre b) (back : DmaBacked b.cpu.external)
    (proof : PC.GuardPath n (view b) Q) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) n i b
      (fun _ c => Live.Ready w e c ∧ stage.pre c ∧ DmaBacked c.cpu.external ∧
        ∃ y, Q y ∧ Matches y (view c) ∧ Frame stage.kept y.ram c.cpu.external) := by
  have start : ProtectedCursor stage e Q n i b := ⟨h,pre,back,_,proof,.refl _,Frame.refl _⟩
  refine .segment (Inv := ProtectedCursor stage e Q) (G := Resume.Eligible sig) (Next := fun n m => n = m+1)
    (Done := fun n => n = 0) start protectedNormal (protectedPauses he) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,next,back',y,fin,matchY,kept⟩
  cases fin with
  | done result => exact ⟨post,next,back',y,result,matchY,kept⟩

end Kernel.Proofs.Direct.FlowCert

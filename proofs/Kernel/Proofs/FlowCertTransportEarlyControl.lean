import Kernel.Proofs.FlowCertTransportEarlyFlow
import Kernel.Proofs.NicBarControlFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open FlowCert
open NicBar
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {stage : Phase w} {Q R : View → Prop}

def ControlCursorKept (stage : Phase w) (e : PlatformEnv) (Q R : View → Prop) :
    Resume.Assertion Nat :=
  fun n i b => ControlCursor stage e Q n i b ∧ FlowCursor stage e R n i b

theorem controlNormalKept :
    Resume.Normal e sig (Kept (ControlChecked w e sig)) (Resume.Eligible sig)
      (ControlCursorKept stage e Q R) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨ctrl,prog⟩ more blocked
  obtain ⟨m,c,o,eq,edge,check,post,carry⟩ := controlNormal ctrl more blocked
  obtain ⟨l,d,r,eq',step,seen,next,_⟩ := flowNormal prog more blocked
  obtain rfl := Nat.succ.inj (eq.symm.trans eq')
  obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (edge.symm.trans step)
  exact ⟨_,_,_,eq,edge,seen.relabel check,⟨post,next⟩,carry⟩

theorem controlPausesKept (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (Kept (ControlChecked w e sig)) (Resume.Eligible sig)
      (ControlCursorKept stage e Q R) (fun n => n = 0) := by
  rintro n i b ⟨⟨h,pre,back,x,proof,hx,frame⟩,_,_,_,y,prog,hy,mem⟩ more go
  have no : OutsideEntry b.cpu.RIP := by
    cases prog with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ =>
      rw [show b.cpu.RIP = pc from hy.pc.trans hpc]
      exact site.outside
  have ip : inText b.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ =>
      have atSite : b.cpu.RIP = pc := hx.pc.trans hpc
      rw [atSite]
      exact site.guard.base.elim (fun s => s.bytes.1) (fun s => s.bytes.1)
  obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness h.cpu.world he h.cpu h.context ip
    h.precise h.dma h.bar go
  obtain ⟨_,after,back',kept⟩ := phasePause (stage := stage) h pre back trip
  have ring : d.cpu.CPL = 0 := by rw [trip.enter.cpu]; exact trip.raised.core.priv
  have det : Resume.Detour e sig (Kept (ControlChecked w e sig)) i b (i+2) c :=
    Kept.detour (P := ControlChecked w e sig) h trip no
      ⟨⟨⟨.enter trip,h.cpu.core.priv,.enter trip⟩,NicExec.SafeJournal.enter trip.trip.delivery⟩,
        ControlQuiet.ofQuiet (.enter h trip)⟩
      ⟨⟨⟨.leave trip,ring,.leave trip⟩,NicExec.SafeJournal.leave trip.trip.restore⟩,
        ControlQuiet.ofQuiet (.leave trip)⟩
  exact ⟨_,c,det,
    ⟨⟨h.resume trip,after,back',x,proof,hx.trans (Live.resumeMatches trip),frame.trans kept⟩,
      h.resume trip,after,back',y,prog,hy.trans (Live.resumeMatches trip),mem.trans kept⟩,
    trip.consumes⟩

theorem followControlKept (stage : Phase w) (he : EnvValid c6iMetalLayout e)
    (h : Live.Ready w e b) (pre : stage.pre b) (back : DmaBacked b.cpu.external)
    (proof : ControlPath n (view b) Q) (prog : GuardPath n (view b) R) :
    Resume.PlanCost e sig (Kept (ControlChecked w e sig)) n i b
      (fun _ c => (∃ z, R z ∧ Matches z (view c)) ∧
        Live.Ready w e c ∧ stage.pre c ∧ DmaBacked c.cpu.external ∧
        ∃ y, Q y ∧ Matches y (view c) ∧ Frame stage.kept y.ram c.cpu.external) := by
  have init : ControlCursorKept stage e Q R n i b :=
    ⟨⟨h,pre,back,_,proof,.refl _,Frame.refl _⟩,h,pre,back,_,prog,.refl _,Frame.refl _⟩
  refine .segment (Inv := ControlCursorKept stage e Q R) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0)
    init controlNormalKept (controlPausesKept he) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨⟨post,after,back',y,fin,matchY,kept⟩,_,_,_,z,exit,matchZ,_⟩
  cases fin with
  | done result =>
    cases exit with
    | done out => exact ⟨⟨z,out,matchZ⟩,post,after,back',y,result,matchY,kept⟩

end Kernel.Proofs.Direct.NetRun.Early

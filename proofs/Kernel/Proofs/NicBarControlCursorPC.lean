import Kernel.Proofs.NicBarControlFollow
import Kernel.Proofs.NicBarRxLoop
import Kernel.Proofs.FlowCertProtected
import Kernel.Proofs.RegistryPCFlowSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

registry_mixed NicBar.Rx.fill
end Kernel.Proofs.Registry.PC

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry FlowCert
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}
  {sig : SignalSchedule} {i n : Nat} {stage : Phase w} {Q R : View → Prop}

def ControlCursorPC (stage : Phase w) (e : PlatformEnv) (Q R : View → Prop) :
    Resume.Assertion Nat :=
  fun n i b => ControlCursor stage e Q n i b ∧ ProtectedCursor stage e R n i b

theorem controlNormalPC :
    Resume.Normal e sig (PC.protect (ControlChecked w e sig)) (Resume.Eligible sig)
      (ControlCursorPC stage e Q R) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨ctrl,prog⟩ more blocked
  obtain ⟨m,c,o,eq,edge,check,post,carry⟩ := controlNormal ctrl more blocked
  obtain ⟨l,d,r,eq',step,seen,next,_⟩ := protectedNormal prog more blocked
  obtain rfl := Nat.succ.inj (eq.symm.trans eq')
  obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (edge.symm.trans step)
  exact ⟨_,_,_,eq,edge,⟨check,seen.2⟩,⟨post,next⟩,carry⟩

theorem controlPausesPC (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (PC.protect (ControlChecked w e sig)) (Resume.Eligible sig)
      (ControlCursorPC stage e Q R) (fun n => n = 0) := by
  rintro n i b ⟨⟨h,pre,back,x,proof,hx,frame⟩,_,_,_,y,prog,hy,mem⟩ more go
  have no : PC.skip b := fun eq => prog.next more (hy.pc.symm.trans eq)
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
  have det : Resume.Detour e sig (PC.protect (ControlChecked w e sig)) i b (i+2) c :=
    PC.detour trip.trip no
      ⟨⟨⟨.enter trip,h.cpu.core.priv,.enter trip⟩,NicExec.SafeJournal.enter trip.trip.delivery⟩,
        ControlQuiet.ofQuiet (.enter h trip)⟩
      ⟨⟨⟨.leave trip,ring,.leave trip⟩,NicExec.SafeJournal.leave trip.trip.restore⟩,
        ControlQuiet.ofQuiet (.leave trip)⟩
  exact ⟨_,c,det,
    ⟨⟨h.resume trip,after,back',x,proof,hx.trans (Live.resumeMatches trip),frame.trans kept⟩,
      h.resume trip,after,back',y,prog,hy.trans (Live.resumeMatches trip),mem.trans kept⟩,
    trip.consumes⟩

theorem followControlBoth (stage : Phase w) (he : EnvValid c6iMetalLayout e)
    (h : Live.Ready w e b) (pre : stage.pre b) (back : DmaBacked b.cpu.external)
    (proof : ControlPath n (view b) Q) (prog : PC.GuardPath n (view b) R) :
    Resume.PlanCost e sig (PC.protect (ControlChecked w e sig)) n i b
      (fun _ c => (∃ z, R z ∧ Matches z (view c)) ∧
        Live.Ready w e c ∧ stage.pre c ∧ DmaBacked c.cpu.external ∧
        ∃ y, Q y ∧ Matches y (view c) ∧ Frame stage.kept y.ram c.cpu.external) := by
  have init : ControlCursorPC stage e Q R n i b :=
    ⟨⟨h,pre,back,_,proof,.refl _,Frame.refl _⟩,h,pre,back,_,prog,.refl _,Frame.refl _⟩
  refine .segment (Inv := ControlCursorPC stage e Q R) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0)
    init controlNormalPC (controlPausesPC he) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨⟨post,after,back',y,fin,matchY,kept⟩,_,_,_,z,exit,matchZ,_⟩
  cases fin with
  | done result =>
    cases exit with
    | done out => exact ⟨⟨z,out,matchZ⟩,post,after,back',y,result,matchY,kept⟩

theorem followControlPC (stage : Phase w) (he : EnvValid c6iMetalLayout e)
    (h : Live.Ready w e b) (pre : stage.pre b) (back : DmaBacked b.cpu.external)
    (proof : ControlPath n (view b) Q) (prog : PC.GuardPath n (view b) R) :
    Resume.PlanCost e sig (PC.protect (ControlChecked w e sig)) n i b
      (fun _ c => Live.Ready w e c ∧ stage.pre c ∧ DmaBacked c.cpu.external ∧
        ∃ y, Q y ∧ Matches y (view c) ∧ Frame stage.kept y.ram c.cpu.external) :=
  (followControlBoth (i := i) (sig := sig) stage he h pre back proof prog).weaken
    (fun h => h.2)

end Kernel.Proofs.Direct.NicBar

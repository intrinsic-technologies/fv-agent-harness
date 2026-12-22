import Kernel.Proofs.NicExecQueueReentry
import Kernel.Proofs.NicExecPostRx
import Kernel.Proofs.ColdGuardPagingNicWords
import Kernel.Proofs.BootContinuationToReport
import Kernel.Proofs.NicExecBeforePost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j n : Nat} {r : Regs} {ret prior : Addr} {cmd : ByteArray}

def callerKept (w : InitialWorld) (p : Addr) :=
  Resume.StableByte w p ∧ ¬ Window 0x123fde8 0x1b8 p

structure CallerSpan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  fields : StringStep x y
  path : Span e sig (PC.protect (Guarded w e sig)) i x j y
  frame : Frame (callerKept w) x.cpu.external y.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem callerOutside {p : Addr} (hp : callerKept w p) :
    Resume.StableByte w p ∧ Outside p ∧ FlowCert.submitOutside p := by
  refine ⟨hp.1,?_⟩
  have off := hp.2
  unfold Window at off
  unfold Outside FlowCert.submitOutside Window
  omega

theorem CallerSpan.fixed (h : CallerSpan w e sig i x j y) :
    Frame (nicFixed w) x.cpu.external y.cpu.external := by
  apply h.frame.mono
  intro p hp
  refine ⟨hp.1,?_⟩
  have off := hp.2.2.1
  unfold Window at off ⊢
  omega

theorem CallerSpan.report (h : CallerSpan w e sig i x j y)
    {k : Nat} (prev : BootPair.BeforeReport w e sig b k i x) (ready : NicBar.Ready w e y) :
    BootPair.BeforeReport w e sig b k j y :=
  prev.through (h.path.map fun _ _ _ _ _ q => q.1.1.beforeConsole) ready.toReady h.fixed

theorem CallerSpan.controls (h : CallerSpan w e sig i x j y) (hw : valid w) :
    Frame BootPair.ResetWords.area x.cpu.external y.cpu.external := by
  apply h.frame.mono
  intro p hp
  refine ⟨Inputs.stable hw (.inl (BootPair.ResetWords.workspace hp)),?_⟩
  unfold BootPair.ResetWords.area Window at hp
  unfold Window
  omega

theorem CallerSpan.tail (h : CallerSpan w e sig i x j y) (hw : valid w) :
    memLoad y.cpu.external 0x62a9e0 16 = memLoad x.cpu.external 0x62a9e0 16 := by
  apply (h.controls hw).load
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  simp only [BitVec.reduceToNat] at lo hi
  exact .inr (.inl (by unfold Window; omega))

theorem CallerSpan.ingress (h : CallerSpan w e sig i x j y)
    (pre : BeforePost e sig b i x) (zero : RunService.ClearCq x.cpu.external) :
    BeforePost e sig b j y ∧ RunService.ClearCq y.cpu.external := by
  obtain ⟨after,fr⟩ := pre.guarded (w := w) (h.path.map fun _ _ _ _ _ q => q.1)
  exact ⟨after,zero.frame fr⟩

theorem CallerSpan.history (h : CallerSpan w e sig i x j y) (hb : Booted pin w e b)
    (tx : EgressRun.BeforeTx e sig b i x) (mac : EgressRun.Adopted w e sig b i) :
    NicBar.RxHistory w e sig b i x j y :=
  h.path.fold (NicBar.RxHistory w e sig b i x) ⟨tx,mac,rfl,fun _ lo hi => by omega⟩
    (fun _ _ _ _ prev edge q => historyGuard prev hb edge q.1)

theorem CallerSpan.control (h : CallerSpan w e sig i x j y)
    (events : NicBar.EventState 0 false x) :
    NicBar.ControlRun 0 false e sig i x j y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits :=
  events.throughQuiet (w := w) (h.path.map fun _ _ _ _ _ q => q.1.1)

theorem reentry (plan : Resume.PlanCost e sig (PC.protect (Guarded w e sig)) n i x
    (fun _ y => StringStep x y ∧ Reentered w e r prior cmd ret x y)) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) n i x (fun j y =>
      CallerSpan w e sig i x j y ∧ Reentered w e r prior cmd ret x y) := by
  apply plan.history.weaken
  rintro j y ⟨path,_,fields,call⟩
  exact ⟨⟨fields,path,call.frame.mono fun _ hp => callerOutside hp⟩,call⟩

theorem returnFailure (plan : Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 11 i x
    (fun _ y => StringStep x y ∧ ∃ z, FlowCert.SubmitResult w e r ret 0 x z ∧
      Advance w e 0x208ed0 z y)) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 11 i x (fun j y =>
      CallerSpan w e sig i x j y ∧ ∃ z, FlowCert.SubmitResult w e r ret 0 x z ∧
        Advance w e 0x208ed0 z y) := by
  apply plan.history.weaken
  rintro j y ⟨path,_,fields,z,result,failed⟩
  exact ⟨⟨fields,path,(result.frame.trans failed.frame).mono fun _ hp => hp.1⟩,z,result,failed⟩

end Kernel.Proofs.Direct.NicExec.Queue

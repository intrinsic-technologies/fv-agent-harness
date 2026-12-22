import Kernel.Proofs.RegistryPCWipeInput
import Kernel.Proofs.NicAdminMacRecorded

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.Wipe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Direct Direct.KeyHandoff
open Direct.NicAdmin.Mac (Continuing)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {model z a b c : PlatformState} {s i j k : Nat} {o : StepObs}

theorem mac (h : WipeCheck w e sig i a c o) :
    RunMac.BeforeStore e (raiseSignal (sig i) a) ∧ o.mmioWrites = [] := by
  refine ⟨?_,h.tracked.quiet.2.2⟩
  rcases h with check | ret
  · cases check with
    | store store =>
      obtain ⟨_,iss,_⟩ := store.actual
      apply RunMac.BeforeStore.high (.realizes iss.uniform.1 iss.raw)
      intro p v hit
      have hp := (InterruptFrame.inside p).mp (store.stored hit).2.1
      omega
    | enter _ trip => exact .enter trip
    | leave trip => exact .leave trip
  · have quiet : NicExec.Quiet w e sig i a c o := .issue ip208c85 ret
    apply RunMac.BeforeStore.high (RunMac.quiet quiet).replay
    rw [retStores ret]
    intro _ _ hit
    cases hit

theorem installMac (h : Console.Payload.AtScrub w e sig model s z j b up i a)
    (pre : Continuing w e sig model s) (hist : MacLog.At w e sig model s) :
    Continuing w e sig model i ∧ MacLog.At w e sig model i ∧
    ∀ t, s ≤ t → t < i → MacLog.Checks w e sig model t := by
  have hw := h.done.ready.cpu.world
  obtain ⟨mode,mid,first⟩ := pre.handoff hw hist h.entryCovered h.start h.entry
  obtain ⟨cov,atJ,_⟩ := h.entry.traced h.start h.entryCovered
  obtain ⟨last,after,rest⟩ := mode.through hw mid cov atJ h.path (fun step => step.1.1.1.mac)
  exact ⟨last,after,fun t lo hi => (Nat.lt_or_ge t j).elim (first t lo) fun ge => rest t ge hi⟩

theorem logged (hb : Booted pin w e model)
    (input : LoaderBoundary.ScrubInput w e sig model s z up i a)
    (seg : UserInstr.Segments z.cpu) (past : Console.PreUser (traceWith e sig model) s)
    (logs : Journals e sig model s) (sys : UserState.System z.cpu)
    (dbg : z.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (dev : DmaRun.BootDevice e sig model up s z)
    (pre : Continuing w e sig model s) (hist : MacLog.At w e sig model s) :
    Resume.PrefixPlan e sig (fun t x y r =>
      Assembly.Tick w e sig model t x y r ∧ MacLog.Checks w e sig model t) i a
      (fun k c => i + 249 ≤ k ∧ BootPair.FirstVisit (Launched w e sig model up z i a) k c ∧
        Continuing w e sig model k ∧ MacLog.At w e sig model k) := by
  obtain ⟨_,_,install⟩ := input.install
  obtain ⟨mode,now,_⟩ := installMac install pre hist
  obtain ⟨caller,pc,system,ctl,io⟩ := prepared hb input seg past logs sys dbg dev
  have plan := wipePlan (sig := sig) (i := i) hb.2.1 caller.ready pc caller.sp caller.ret
  have first := mode.prefix hb.1 now caller.covered caller.state plan.history.toPrefix mac
  apply (first.map (Q := fun t x y r =>
    Assembly.Tick w e sig model t x y r ∧ MacLog.Checks w e sig model t)
    (fun _ _ _ _ _ h => ⟨tick h.1,h.2⟩)).bind
  rintro j b ⟨⟨_,lo,done⟩,mid,atJ⟩
  obtain ⟨sched,devJ,next⟩ := afterReturn hb caller input.tables system ctl io done
  have last := mid.prefix hb.1 atJ sched.covered sched.state next.history.toPrefix
    NicAdmin.Mac.firstStep
  apply (last.map (Q := fun t x y r =>
    Assembly.Tick w e sig model t x y r ∧ MacLog.Checks w e sig model t)
    (fun _ _ _ _ _ h => ⟨h.1.tick,h.2⟩)).weaken
  rintro k c ⟨⟨path,hi,slot,entry⟩,final,atK⟩
  exact ⟨by omega,⟨slot,j,b,done,devJ,sched,path,entry,keep done input.frame,
    files done entry input.files⟩,final,atK⟩

end Kernel.Proofs.Registry.Wipe

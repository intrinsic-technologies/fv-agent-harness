import Kernel.Proofs.NicExecDirectionPost
import Kernel.Proofs.FlowCertSubmitPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i k j : Nat} {r : Regs}

structure PostedRss (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (r : Regs) (i : Nat) (x : PlatformState)
    (j : Nat) (y : PlatformState) : Prop where
  fields : StringStep x y
  control : NicBar.ControlRun 0 false e sig i x j y
  credits : y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits
  history : NicBar.RxHistory w e sig b i x j y
  cut : ∃ k z, Span e sig (PC.protect (Guarded w e sig)) i x k z ∧
    FlowCert.SubmitResult w e r 0x209134 1 x z ∧ AtLink w e sig b k z j y

theorem PostedRss.sp (h : PostedRss w e sig b r i x j y) : y.cpu.GPR[4] = 0x123fe90 := by
  obtain ⟨_,_,_,done,post⟩ := h.cut
  exact post.sp.trans done.sp

theorem PostedRss.bp (h : PostedRss w e sig b r i x j y) : y.cpu.GPR[5] = r[5] := by
  obtain ⟨_,_,_,done,post⟩ := h.cut
  exact post.bp.trans done.bp

theorem PostedRss.txFrame (h : PostedRss w e sig b r i x j y) :
    Frame (Window 0x62a9e4 4) x.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,done,post⟩ := h.cut
  refine (done.frame.mono ?_).trans post.txFrame
  intro p hp
  refine (counterProtected done.ready.cpu.world ?_).1
  unfold Window at *
  omega

theorem PostedRss.frequency (h : PostedRss w e sig b r i x j y) :
    NanoTime.mhz y.cpu.external = NanoTime.mhz x.cpu.external := by
  obtain ⟨_,_,_,done,post⟩ := h.cut
  refine post.frequency.trans (NanoTime.freq_frame (done.frame.mono ?_))
  intro p hp
  exact Inputs.stable done.ready.cpu.world (by grind [Inputs])

theorem postAfterRss (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b)
    (history : Span e sig (PC.protect (Guarded w e sig)) i x k z)
    (fields : StringStep x z) (done : FlowCert.SubmitResult w e r 0x209134 1 x z)
    (base : r[14] = 0xa8000040) (counters : Counters x.cpu.external)
    (prep : RunService.Preparing e sig b i x) (events : NicBar.EventState 0 false x)
    (tx : EgressRun.BeforeTx e sig b i x) (mac : EgressRun.Adopted w e sig b i) :
    Resume.PlanCost e sig (PC.protect (AdminCheck w e sig)) 551 k z
      (PostedRss w e sig b r i x) := by
  have quiet : Span e sig (Quiet w e sig) i x k z := history.map fun _ _ _ _ _ q => q.1.1
  obtain ⟨control,credits⟩ := events.throughQuiet quiet
  have words := counters.frame (done.frame.mono fun _ hp => (counterProtected hb.1 hp).1)
  have traced := history.fold (NicBar.RxHistory w e sig b i x)
    ⟨tx,mac,rfl,fun _ lo hi => by omega⟩
    (fun _ _ _ _ prev edge q => historyGuard prev hb edge q.1)
  have ok : z.cpu.GPR[0].setWidth 32 ≠ 0 := by rw [done.ax]; decide
  apply (postRxPC he hb done.ready done.pc ok (done.r14.trans base) words
    (prep.through quiet).1 control.state traced.tx traced.mac).weaken
  rintro j y ⟨df,post⟩
  refine ⟨fields.trans df,control.trans post.control,post.credits.trans credits,
    ⟨post.history.tx,post.history.mac,post.history.flag.trans traced.flag,?_⟩,k,z,history,done,post⟩
  intro t lo hi
  rcases Nat.lt_or_ge t k with left | right
  · exact traced.steps t lo left
  · exact post.history.steps t right hi

end Kernel.Proofs.Direct.NicExec.Queue

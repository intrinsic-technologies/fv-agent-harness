import Kernel.Proofs.NicBarLinkPublish
import Kernel.Proofs.NicBarLinkRss
import Kernel.Proofs.NicExecOnline
import Kernel.Proofs.NicExecDirectionWait

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkDrain
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {start d h i j k : Nat} {up : Bool} {r : Regs}

def Route (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (r : Regs) (k : Nat) (z : PlatformState)
    (j : Nat) (y : PlatformState) : Prop :=
  (z.cpu.RIP = 0x208ed0 ∧ NicExec.AtWait w e z y ∧ NicExec.ThroughReset w e sig k z j y ∧
    Span e sig (PC.protect (NicExec.StopStep w e sig)) k z j y) ∨
  (z.cpu.RIP = 0x209407 ∧ ∃ n a, Online w e sig b k z n a ∧
    NicExec.AtReport w e sig b a r true 5 j y ∧ RunService.Initialized e sig b j y ∧
    RxHistory w e sig b n a j y ∧ Span e sig (PC.protect (NicExec.Guarded w e sig)) n a j y)

structure Finished (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (r : Regs) (start d i : Nat) (x : PlatformState)
    (j : Nat) (y : PlatformState) : Prop where
  fields : StringStep x y
  cut : ∃ k z, Checked w e sig b start d i x k z ∧
    Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x k z ∧
    RxHistory w e sig b i x k z ∧ FlagZero (traceWith e sig b) k ∧
    Route w e sig b r k z j y

theorem Checked.route (out : Checked w e sig b start d i x k z)
    (hb : Booted pin w e b) (rx : RunService.BootRx e sig b i x)
    (tx : EgressRun.BeforeTx e sig b i x) (queues : Queues x)
    (hist : RxHistory w e sig b i x k z) (zero : FlagZero (traceWith e sig b) k)
    (sp : x.cpu.GPR[4] = 0x123fe90) (saved : NicExec.Saved r x.cpu.external)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (PC.protect (Assembly.Tick w e sig b)) k z
      (fun j y => StringStep z y ∧ Route w e sig b r k z j y) := by
  have stk := (out.keep 4 (by decide) (by decide)).trans sp
  rcases out.result with failure|⟨ok,_⟩
  · have flag := zero k (Nat.le_refl _)
    rw [hist.tx.state] at flag
    have down : memLoad z.cpu.external 0x62a9d8 32 = 0 :=
      (NicExec.flagLoad _).trans (congrArg UInt32.toBitVec flag)
    have wait := NicExec.toWaitPC (i := k) (sig := sig) hb.2.1 out.ready hist.tx.idle failure stk down
    apply (wait.history.plan.map (Q := PC.protect (Assembly.Tick w e sig b))
      (fun _ _ _ _ _ s => ⟨.nicShutdown (.inl s.1),s.2⟩)).weaken
    rintro _ _ ⟨path,_,fields,atWait,log⟩
    exact ⟨fields,.inl ⟨failure,atWait,log,path⟩⟩
  obtain ⟨q,t,l,sample⟩ := out.sample hb rx tx queues ok
  apply (sample.publish hb out.ready.toReady ok hist.mac zero).plan.bind
  intro n a online
  obtain ⟨sp',saved',bound'⟩ := online.caller stk (out.caller saved) (by rw [out.tail]; exact bound)
  have report := NicExec.initializedReport hb.2.1 hb online.init online.mac online.out.ready
    online.out.rip sp' online.status saved' bound'
  apply (report.history.plan.map (Q := PC.protect (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ s => ⟨.nicGuarded s.1,s.2⟩)).weaken
  rintro _ _ ⟨path,_,fields,atReport,init,after⟩
  exact ⟨online.fields.trans fields,.inr ⟨ok,n,a,online,atReport,init,after,path⟩⟩

theorem finish (hb : Booted pin w e b) (pre : Begin w e sig b start d h up i x)
    (tx : EgressRun.BeforeTx e sig b i x) (queues : Queues x)
    (mac : EgressRun.Adopted w e sig b i) (zero : FlagZero (traceWith e sig b) i)
    (sp : x.cpu.GPR[4] = 0x123fe90) (saved : NicExec.Saved r x.cpu.external)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (PC.protect (Assembly.Tick w e sig b)) i x
      (Finished w e sig b r start d i x) := by
  apply (LinkPoll.ticks b (plan hb.2.1 pre)).bind
  rintro k z ⟨out,path⟩
  obtain ⟨hist,off⟩ := out.history hb tx mac zero path
  apply (out.route hb pre.rx tx queues hist off sp saved bound).weaken
  rintro j y ⟨fields,route⟩
  exact ⟨out.string.trans fields,k,z,out,path,hist,off,route⟩

end Kernel.Proofs.Direct.NicBar.LinkDrain

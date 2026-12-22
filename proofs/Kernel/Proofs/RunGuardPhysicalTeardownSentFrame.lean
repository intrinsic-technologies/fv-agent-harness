import Kernel.Proofs.RunGuardPhysicalTeardownRetire
import Kernel.Proofs.NicBarNetTxSentAt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardPhysicalTeardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open EgressRun RunService
open SlotModel.NetRow (SentAt)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j h r p : Nat} {o : StepObs}
  {f : ByteArray} {live : List RxCompletion}

variable {A B : Prop} {l : Nat}

structure SentTrack (A : Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j p : Nat) (f : ByteArray) (k : Nat) (x : PlatformState) : Prop
    extends Track A w e sig b j p f k x where
  submission : Submitted w (traceWith e sig b) (obsWith e sig b) j p f k

theorem SentTrack.step (old : SentTrack A w e sig b j p f k x)
    (hb : Booted pin w e b) (edge : Edge e sig k x y o) (priv : x.cpu.CPL = 0)
    (safe : Preserves e sig k x y o) (silent : Tx.txDoorbellWrites o = [])
    (source : ∃ m, retiredMemory e (raiseSignal (sig k) x) = some m ∧ Frame Source x.cpu.external m)
    (prepare : ∀ (m : Ram), retiredMemory e (raiseSignal (sig k) x) = some m →
      barEvents x.nic.cfg m = o.mmioWrites → ∀ i : Ena.Input,
      Phase B (prepared x.nic.cfg x.nic.dev m i).nic p (Tx.emittedCount (obsWith e sig b) k)) :
    SentTrack B w e sig b j p f (k+1) y ∧ SentAt w e sig b k ∧
    RunIngress.ServiceAt e (steppedWith e sig b k) := by
  obtain ⟨post,service,emission⟩ := old.toTrack.retire hb edge safe silent source prepare
  refine ⟨⟨post,old.submission.advance (by rw [post.actual]; exact post.wire)⟩,?_,service⟩
  intro hit
  obtain ⟨rank,sent⟩ := emission hit
  have kernel : (traceWith e sig b k).cpu.CPL = 0 := by rw [old.actual]; exact priv
  exact ⟨j,p,f,old.submission,rank.symm,sent,fun user =>
    absurd (kernel.symm.trans user) (by decide)⟩

end Kernel.Proofs.Direct.RunGuardPhysicalTeardown

import Kernel.Proofs.EgressRunCqBoot
import Kernel.Proofs.NicAdminSubmitPoll

namespace Kernel.Proofs.Direct.EgressRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicAdmin.Submit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i j k h : Nat} {cmd : ByteArray}

theorem BootCq.kept (src : BootCq e sig b i x) (next : BeforeTx e sig b j y)
    (fr : Frame CqBytes x.cpu.external y.cpu.external) (le : i ≤ j) : BootCq e sig b j y :=
  ⟨next,fun prior => ((src.ring (prior.mono le)).frame fr).same (next.idle.2.2.1.trans src.tx.idle.2.2.1.symm)⟩

variable [Kernel.Proofs.NetworkConfig]

theorem BootCq.preAq (src : BootCq e sig b i x) (hb : Booted pin w e b)
    (path : Span e sig (PC.protect (FlowCert.PreAq w e sig)) i x j y)
    (fr : Frame CqBytes x.cpu.external y.cpu.external) : BootCq e sig b j y := by
  have le := path.fold (fun t _ => i ≤ t) (Nat.le_refl _) (fun _ _ _ _ lo _ _ => Nat.le_succ_of_le lo)
  refine src.kept (src.tx.span hb (path.map ?_)) fr le
  intro l a c o _ step
  unfold QuietTx Tx.txDoorbellWrites
  rw [step.1.live.quiet.2.2]
  rfl

theorem BootCq.aqBell (src : BootCq e sig b i x) (hb : Booted pin w e b)
    (sent : Sent w e sig h cmd i x j y) : BootCq e sig b j y := by
  obtain ⟨_,_,_,rfl,f⟩ := sent.last
  have pre := src.quiet hb (f.pauses.map fun _ _ _ _ _ g => g.1)
  refine pre.edge hb f.issued.edge ?_ (.bar f.issued (by decide))
  unfold QuietTx Tx.txDoorbellWrites
  rw [f.event]
  rfl

theorem BootCq.adminPoll (src : BootCq e sig b i x) (hb : Booted pin w e b)
    (path : Span e sig (PC.protect (PollEdge w e sig)) i x j y) : BootCq e sig b j y := by
  apply src.through hb path
  intro l a c o dma step
  refine ⟨?_,?_⟩
  · unfold QuietTx Tx.txDoorbellWrites
    rw [step.1.pre.live.quiet.2.2]
    rfl
  obtain ⟨m,ret,fr⟩ := step.1.cpu
  refine ⟨m,ret,fr.mono ?_⟩
  intro p hp
  left
  rw [dma]
  exact cq_dma hp

theorem BootCq.adminSent (src : BootCq e sig b i x) (hb : Booted pin w e b)
    (path : Span e sig (PC.protect (FlowCert.PreAq w e sig)) i x k z)
    (fr : Frame CqBytes x.cpu.external z.cpu.external)
    (sent : Sent w e sig h cmd k z j y) : BootCq e sig b j y :=
  (src.preAq hb path fr).aqBell hb sent

end Kernel.Proofs.Direct.EgressRun

import Kernel.Proofs.EgressRunMac
import Kernel.Proofs.NicAdminHistory
import Kernel.Proofs.LiveSampleWitness
import Kernel.Proofs.ByteMoves

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open MacLog
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {o : StepObs} {k n : Nat} {i : Fin 6}

omit [Kernel.Proofs.NetworkConfig] in
theorem before_admin (prev : NicAdmin.History w e sig b k a) (edge : Edge e sig k a c o)
    (check : NicAdmin.AdminEdge e sig k a c o) : BeforeIO a c o := by
  obtain ⟨tx,rx,tx',rx',sent,received,bell⟩ := prev.silent edge check
  exact ⟨tx,rx,tx',rx',sent,received,bell⟩

structure CopyPhase (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k n : Nat) : Prop where
  cursor : MacCursor w e sig b k n
  admin : NicAdmin.History w e sig b k (traceWith e sig b k)
  prior : Prior w (traceWith e sig b) k
  unicast : w.deviceMac.isValidUnicast = true
  kernel : PreUser (traceWith e sig b) k

theorem CopyPhase.start (admin : NicAdmin.History w e sig b k (traceWith e sig b k))
    (two : (traceWith e sig b k).nic.dev.adminHead = 2)
    (clean : (traceWith e sig b k).nic.dev.ctrl.failed = false)
    (unicast : w.deviceMac.isValidUnicast = true)
    (kernel : PreUser (traceWith e sig b) k)
    (pre : MacLog.At w e sig b k)
    (off : ramReadU32 (traceWith e sig b k).cpu.external flag = 0)
    (fresh : ∀ i, ¬ Seen w (stores e sig b) k i) :
    CopyPhase w e sig b k 0 :=
  ⟨.start pre off fresh,admin,admin.prior two clean,unicast,kernel⟩

abbrev AdminStep (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k : Nat) :=
  NicAdmin.AdminEdge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)

private theorem extend {m : Nat} (pre : CopyPhase w e sig b k n)
    (admin : AdminStep e sig b k) (priv : (traceWith e sig b (k+1)).cpu.CPL ≠ 3)
    (out : Checks w e sig b k ∧ MacCursor w e sig b (k+1) m) :
    Checks w e sig b k ∧ CopyPhase w e sig b (k+1) m :=
  ⟨out.1,out.2,pre.admin.edge out.1.success admin,pre.prior.mono (Nat.le_succ _),
    pre.unicast,pre.kernel.succ priv⟩

abbrev copyOp := Form.store8 1 (.base 0 (.d32 0x62a9cc))

theorem CopyPhase.store (pre : CopyPhase w e sig b k i.val)
    (cpu : Live.Witness w e sig 0x209a79 copyOp k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (head : (traceWith e sig b k).nic.dev.adminHead < 3)
    (free : (traceWith e sig b k).nic.dev.ctrl.adminTail = none)
    (priv : (traceWith e sig b (k+1)).cpu.CPL ≠ 3)
    (rax : (view (traceWith e sig b k)).reg 0 = BitVec.ofNat 64 i.val - 6#64)
    (cl : ((view (traceWith e sig b k)).reg 1).setWidth 8 = (byte w i).toBitVec) :
    Checks w e sig b k ∧ CopyPhase w e sig b (k+1) (i.val+1) := by
  have admin : AdminStep e sig b k :=
    ⟨head,.inl cpu.tracked.quiet.2.2,.inl free,
      .inl ⟨cpu.tracked.quiet.2.2,by rw [(raised_fields _ _).1,free]⟩⟩
  obtain ⟨t,issued,step,_⟩ := cpu.issued
  apply extend pre admin priv
  refine pre.cursor.store cpu.ready.cpu.world (before_admin pre.admin cpu.edge admin)
    cpu.ready.cpu.core.priv pre.unicast pre.prior pre.kernel step issued.raw ?_
  change Write.store ((view (traceWith e sig b k)).reg 0 + 0x62a9cc#64)
    (((view (traceWith e sig b k)).reg 1).setWidth 8) = _
  rw [rax,cl]

theorem CopyPhase.finish (pre : CopyPhase w e sig b k 6) :
    Adopted w e sig b k ∧ ramReadBytes (traceWith e sig b k).cpu.external slot 6 =
      w.deviceMac.toBytes :=
  ⟨pre.cursor.finish,(pre.cursor.history.complete pre.cursor.complete).2⟩

end Kernel.Proofs.Direct.EgressRun

import Kernel.Proofs.ProcessPipeCallSlotFrame
import Kernel.Proofs.SysTransitionWriteParkReturn
import Kernel.Proofs.UserImageRunActual
import Kernel.Proofs.ProcessRunCallReads
import Kernel.Proofs.VisitWriteFreshAnswer

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {j l n : Nat} {sp ret : Addr} {i : Fin 16}
  {x y : View} {D : Addr → Prop}

private theorem shortResult (small : n ≤ 4096) (h : bump n = kBlock) : False := by
  have eq := congrArg BitVec.toNat h
  rw [show (bump n).toNat = n from addr_nat (by omega),
      show kBlock.toNat = 2^62 from rfl] at eq
  omega

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem readStopped (st : SysRead.Stack sp) (res : SysRead.Post i sp ret x y)
    (block : y.regs[0] = kBlock) (v : Fin 16) :
    Frame (UserState.Reads v) x.ram y.ram := by
  cases res.effect with
  | stopped out =>
    refine out.frame.mono fun p hp => ?_
    have := hp.bounds
    have lo := st.lo
    have hi := st.hi
    unfold SysRead.stable Window
    omega
  | @regular j _ _ _ out =>
    exact (shortResult (SysRead.actual_le x j) (out.back.result.symm.trans block)).elim
  | @pipe _ p _ _ _ _ out =>
    exact (shortResult (SysRead.amount_le x p) (out.back.result.symm.trans block)).elim

theorem readBlocked (hw : valid w) (st : SysRead.Stack sp)
    (res : HighCert.TrapResult D w e a (SysRead.Post i sp ret (view a)) c)
    (block : c.cpu.GPR[0] = kBlock) (v : Fin 16) :
    Frame (UserState.Reads v) a.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,_,_,z,out,rel,stable⟩ := res
  change (view c).regs[0] = kBlock at block
  rw [rel.regs] at block
  exact (readStopped st out block v).trans (UserImage.reads_frame hw stable v)

theorem replyReads (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (path : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) j a l c)
    (saved : y.ram = memStore (view a).ram (SysTransition.raxCell i) (view a).regs[0])
    (ok : Matches y (view c)) (v : Fin 16) :
    Frame (UserState.Reads v) a.cpu.external c.cpu.external := by
  apply SlotModel.ProcessRun.fork_low_reads he hw (path.map fun _ _ _ _ _ h => h.1.kernel)
  refine Frame.trans (m' := y.ram) ?_ (ok.mem.mono fun _ hp => Inputs.tables hp)
  rw [saved]
  have ra := SysTransition.rax_nat i
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro q hq lo hi
  unfold BootPT.area at hq
  omega

end Kernel.Proofs.Direct.ProcessPipeCall

import Kernel.Proofs.FileHistoryReadSpec
import Kernel.Proofs.ProcessFilesReadPhysical
import Kernel.Proofs.ProcessSwitchReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FileHistory

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open ProcessFiles
open ProcessView.Files (File Inode Description)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t n : Nat} {ip : Addr}
  {o : Description} {u : Inode}

private theorem delivered (ans : SelectedAt w e sig b j i ip o t c)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (held : File (Checked.Execution.traceWith e sig b j) i
      (Checked.Execution.traceWith e sig b j).cpu.GPR[7].toNat o u)
    (ok : 0 ≤ c.cpu.GPR[0].toInt) :
    ReadData (Checked.Execution.traceWith e sig b j) c i o u := by
  obtain ⟨_,_,_,h,arr,_,_,_,_,_,_,_,z,result,mt,_⟩ := ans
  have eq : c.cpu.GPR[0] = z.regs[0] := congrArg (·[0]) mt.regs
  rw [eq] at ok
  rcases result.2 with ⟨_,post,deliver⟩ | ⟨_,dir⟩
  case inr =>
    rw [dir.back.result] at ok
    exact False.elim ((by decide : ¬ 0 ≤ SlotModel.SysRead.eisdir.toInt) ok)
  rcases readOutcome post with ⟨neg,_⟩ | ⟨_,ax,adv⟩
  · omega
  have initial : Frame c6iMetalLayout.ramfsPool.contains
      (Checked.Execution.traceWith e sig b j).cpu.external
      (Checked.Execution.traceWith e sig b (j+1)).cpu.external :=
    ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp)))
  have tree : UserState.Tree h.cpu.external i := by
    obtain ⟨_,_,pre,src,hist,rd,kc,_,_,_,_,_,fresh,hd,rel⟩ := arr
    obtain ⟨_,_,_,_,res,_⟩ :=
      RunGuardCold.Fresh.readEntry call ent.src pre src hist rd kc fresh hd rel
    exact res.tree
  have count := SlotModel.SysRead.actual_le (view h) o
  unfold ReadData
  rw [eq, ax, bump, addr_nat (by omega)]
  exact ⟨readLengthAt arr.scalar arr.records held,
    readBytesAt arr.scalar arr.records (initial.trans arr.pool) held
      ent.src.resources.tables.boot.fs tree adv mt (deliver ok)⟩

theorem readDispatch : ReadDispatch := by
  intro w e sig b i j t o u hb cov
  dsimp only
  intro call num held app ok
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen ok
  rw [pre] at held
  obtain ⟨m,le,applied,ans⟩ := fileReadResult ent issued held (by rw [← pre]; exact num)
    app.order (.inr seen)
  have same := ProcessFiles.unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  rw [pre,sim.state cov]
  exact delivered ans ent issued held ok

theorem readReturns
    (tail : ∀ {w e sig b}, Booted pin w e b → ProcessSwitch.AnswerReturns w e sig b) :
    ReadReturns := by
  intro w e sig b i j l o u hb cov
  dsimp only
  intro call num held next
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono next.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt next.order))
  rw [pre] at held
  have user := next.stop.1
  rw [sim.state cov] at user
  exact ProcessSwitch.fileReturned (tail hb) issued cov next
    (readReady ent issued held (by rw [← pre]; exact num) next.order user)

end Kernel.Proofs.Direct.FileHistory

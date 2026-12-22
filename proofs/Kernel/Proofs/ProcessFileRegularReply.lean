import Kernel.Proofs.ProcessFileRegularResult
import Kernel.Proofs.ProcessFileRegularFrame
import Kernel.Proofs.ProcessFilesSaved

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall raxCell)
open SlotModel.SysSeek (ReadByte onReads storeFrame preserved)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {P : Ram → Prop} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {i : Fin 16} {j l m n : Nat} {ip r v : Addr} {x y : View}

theorem Tables.replyFrame : ReplyFrame Tables := by
  intro i a b fr old
  exact old.frame (fr.mono fun _ hp => onReads i hp)

theorem reply (mt : Matches x (view c)) (actual : Matches y (view d))
    (store : y.ram = memStore x.ram (raxCell i) v) :
    Frame (preserved i) c.cpu.external d.cpu.external := by
  intro p hp
  have first := mt.mem p hp.1
  have last := actual.mem p hp.1
  rw [store] at last
  exact last.trans (((storeFrame i x.ram v) p hp.2).trans first.symm)

variable [Kernel.Proofs.NetworkConfig]

theorem answered (frame : ReplyFrame P) (schedule : AfterAnswer P)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (cov : CoveredPrefix e sig b l) (next : NextUser (traceWith e sig b) j l)
    (lo : j < m) (hi : m ≤ l)
    (post : RunGuardCold.Altered.Post w e sig b j i ip r 1 m d)
    (res : Assembly.Slice.UserResources w d) (old : P c.cpu.external)
    (mt : Matches x (view c)) (actual : Matches y (view d))
    (store : y.ram = memStore x.ram (raxCell i) v) :
    P (traceWith e sig b l).cpu.external := by
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have pk : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 m d :=
    ⟨ent.here,ent.src,chk,call,post⟩
  exact schedule ent (pk.ready (by decide) res) cov next lo hi (frame (reply mt actual store) old)

end Kernel.Proofs.Direct.ProcessFiles.Regular

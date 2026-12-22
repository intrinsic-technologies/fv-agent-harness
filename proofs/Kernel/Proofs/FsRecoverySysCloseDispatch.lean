import Kernel.Proofs.FsRecoverySysCloseReply
import Kernel.Proofs.SysTransitionAnswer

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat same_entry)
open Kernel.Proofs.Direct.FsRecovery.Inode (saved)
open Kernel.Proofs.Direct.FsRun (Balanced Ends RuntimeTables poolWords)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n : Ram} {i q : Fin 16} {d f : Fin 32} {j : Fin 128}
  {s bp bx dest ksz : Addr} {words nk : Nat} {x y z : View}

open Kernel.Proofs.Direct.Schedule (cell procTF procTF_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition
  (Fresh AnswerWords AtSchedule stateCell raxCell GuardBytes)
open Kernel.Proofs.Direct.FsRun (Records TableBytes)
variable {w : Kernel.Spec.World.InitialWorld} {u v : View}

def model (y : View) : View :=
  {y with ram := SysTransition.pushed y, regs := Vector.set y.regs 6 (SysTransition.saved y 0x248)}

theorem handler_frame (fresh : Fresh i u y) (h : SysTransition.Handler y 5 0x200cae x) :
    Frame Records y.ram x.ram := by
  rw [h.mem,SysTransition.pushed,fresh.spAt]
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
  intro p hp lo hi
  change 0x123ff10 ≤ p.toNat at lo
  exact Nat.not_le_of_lt (Nat.lt_trans hp.2 (by decide)) lo

theorem saved_words (fresh : Fresh i u y) (h : SysTransition.Handler y 5 0x200cae x)
    (done : Exit x i 0x123ff18 0x200cae poolWords v) :
    AnswerWords i u (result x i) (memStore v.ram (raxCell i) (result x i)) := by
  apply SysTransition.answer_write
  intro k hk
  have fr : Frame (Window (procTF i).toNat 176) y.ram v.ram := by
    apply Frame.trans (m' := x.ram)
    · apply (handler_frame fresh h).mono
      intro p hp
      unfold Window at hp
      rw [procTF_nat] at hp
      unfold Records
      omega
    · apply (done.proc room).mono
      intro p hp
      unfold Window at hp
      rw [procTF_nat] at hp
      exact ⟨i,by unfold Window; omega⟩
  apply (fresh.words k hk).frame fr
  intro j hj
  have := procTF_nat i
  have ck : (cell (procTF i) k).toNat = (procTF i).toNat + 8*k := addr_sum _ _ (by omega)
  unfold Window
  rw [addr_sum _ _ (by omega)]
  omega

theorem guards (fresh : Fresh i u y) (h : SysTransition.Handler y 5 0x200cae x)
    (done : Exit x i 0x123ff18 0x200cae poolWords v) :
    Frame GuardBytes u.ram (memStore v.ram (raxCell i) (result x i)) := by
  have ra := SysTransition.rax_nat i
  refine Frame.afterWrite _ _ _ (fresh.guards.trans ?_) (by omega) ?_
  · apply Frame.trans (m' := x.ram)
    · apply (handler_frame fresh h).mono
      rintro p (cur | ⟨q,field⟩)
      · unfold Records; unfold Window at cur; omega
      · unfold Records; unfold Window at field; omega
    · apply (done.frame room).mono
      rintro p (cur | ⟨q,field⟩)
      · unfold Window at cur
        exact fixed_low room (by unfold OutsideTable; omega) (by omega)
      · unfold Window at field
        exact fixed_low room (by unfold OutsideTable; omega) (by omega)
  · rintro p (cur | ⟨q,field⟩) lo hi
    · unfold Window at cur; omega
    · unfold Window at field; omega

structure Dispatched (w : Kernel.Spec.World.InitialWorld) (i : Fin 16) (u y z : View) : Prop
    extends AtSchedule z where
  tables : RuntimeTables w z.ram
  guards : Frame GuardBytes u.ram z.ram
  execution : ∃ x v, SysTransition.Handler y 5 0x200cae x ∧ x.regs[6] = u.regs[7] ∧
    Exit x i 0x123ff18 0x200cae poolWords v ∧ z.ram = memStore v.ram (raxCell i) (result x i) ∧
    AnswerWords i u (result x i) z.ram

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose

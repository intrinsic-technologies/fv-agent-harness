import Kernel.Proofs.ProcessFilesPool
import Kernel.Proofs.FamilyForkPrepPark
import Kernel.Proofs.FamilyForkSuccessState
import Kernel.Proofs.FamilyForkTameIntervals

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.ProcessRun (copyRam call_frame aboveFork)
open SlotModel.ProcessRun.Family (FStep PrepP ForkReply ForkPoint)
open SlotModel.ProcessRun.ExecPre (pool_stable)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b d : PlatformState} {p c : Fin 16} {k l : Nat} {rs : Regs} {x z : View}

theorem forkSpanPool (hw : valid w) (h : Span e sig (FStep w e sig) k a l b) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external b.cpu.external :=
  h.fold (fun _ y => Frame c6iMetalLayout.ramfsPool.contains a.cpu.external y.cpu.external)
    (.refl _) fun _ _ _ _ fr _ step =>
      fr.trans ((SlotModel.ClockRow.checkedOutside step.altered.kernel).mono fun _ hp => poolOutside hw hp)

theorem forkPrepPool (hw : valid w) (h : Span e sig (PrepP w e sig p) k a l b) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external b.cpu.external := by
  refine h.fold (fun _ y => Frame c6iMetalLayout.ramfsPool.contains a.cpu.external y.cpu.external)
    (.refl _) ?_
  intro t m n o fr edge step
  rcases step with step | save
  · exact fr.trans ((SlotModel.ClockRow.checkedOutside step.altered.kernel).mono fun _ hp => poolOutside hw hp)
  apply fr.trans
  refine save.1.2.2.1.mono ?_
  intro q hq
  refine ⟨pool_stable hw hq,?_⟩
  intro inside
  have lo : 0x100000000 ≤ q.toNat := hq.1
  have := SlotModel.SysTransition.region_nat p inside
  omega

theorem forkReplyPool (hw : valid w) (point : ForkPoint w e z d)
    (reply : ForkReply rs p c x z) :
    Frame c6iMetalLayout.ramfsPool.contains x.ram d.cpu.external := by
  obtain ⟨y,eq,v,post,result⟩ := reply
  refine Frame.trans (m' := z.ram) ?_ (point.stable.mono fun _ hp => pool_stable hw hp)
  intro q hq
  have bound : 0x100000000 ≤ q.toNat ∧ q.toNat < 47 * 2^30 := hq
  have high : aboveFork q := by unfold aboveFork; omega
  have above : peek z.ram q = peek v.ram q := by
    rcases result with ⟨_,_,ok⟩ | ⟨_,_,bad⟩
    · exact ok.high q high
    rw [bad.ram]
  have outside : Direct.UserImage.outside c q := by
    have lt := (SlotInit.bounds c 3 (by decide)).2
    have sb := (c6iMetalLayout_slotBounds c).1
    refine ⟨?_,?_,?_,?_⟩
    · unfold Direct.UserImage.scratch Window
      omega
    · unfold Direct.UserMap.leaves Window
      omega
    · intro overlap
      have := overlap.1
      omega
    · rw [Direct.UserImage.counter_nat]
      unfold Window
      omega
  refine above.trans ((post.frame q outside).trans ?_)
  rw [eq]
  exact call_frame _ _ q (by unfold SlotModel.ProcessRun.awayCall Window; omega)

theorem forkNoMem (bad : ¬ Direct.UserImage.acceptable (copyRam x.ram) p c)
    (point : ForkPoint w e z d) (reply : ForkReply rs p c x z) :
    Frame FsRun.TableBytes x.ram d.cpu.external ∧ d.cpu.GPR[0].toInt < 0 := by
  obtain ⟨y,eq,v,post,result⟩ := reply
  rcases result with ⟨ok,_,_⟩ | ⟨_,_,ret⟩
  · rw [eq] at ok
    exact (bad ok).elim
  rcases post.result with ⟨ok,_⟩ | ⟨_,_,fr⟩
  · rw [eq] at ok
    exact (bad ok).elim
  refine ⟨?_,?_⟩
  · intro q hq
    have low := hq.records
    refine (point.same.direct.mem q low.input).trans ?_
    rw [ret.ram]
    refine (fr q ?_).trans ?_
    · unfold FsRun.Records at low
      unfold Direct.UserImage.scratch Window
      omega
    rw [eq]
    exact call_frame _ _ q (by
      unfold FsRun.Records at low
      unfold SlotModel.ProcessRun.awayCall Window
      omega)
  · change (view d).regs[0].toInt < 0
    rw [point.same.direct.regs,ret.ax]
    decide

end Kernel.Proofs.Direct.ProcessFiles

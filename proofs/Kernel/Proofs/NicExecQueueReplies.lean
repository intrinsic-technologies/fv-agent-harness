import Kernel.Proofs.NicExecQueuePages
import Kernel.Proofs.NicAdminSubmitReturned

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicAdmin.Submit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 280000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i h t : Nat} {r regs : Regs} {ret base : Addr} {cmd : ByteArray}

theorem Command.returned (q : Command w e h cmd ret base x)
    (back : CallReturned w e 0x123fde8 0x123ff60 0x123fed8 0x209f53 h x y) :
    (∃ r, FlowCert.SubmitResume w e cmd r ret y ∧ r[5] = 0x123ffd0 ∧ r[14] = base) ∧
    (y.cpu.GPR[0].setWidth 32 ≠ 0 → FlowCert.QueueCopy h y.cpu.external y.cpu.external) := by
  have keep : ∀ p, Inputs p → NicAdmin.Protected w p := by
    intro p hp
    have hw := back.ready.cpu.world
    exact ⟨Inputs.stable hw hp,NicBar.regionOutside hw p (.inl (.inr (.inr hp)))⟩
  refine ⟨q.resume back.ready back.pc back.sp back.keep (back.frame.mono ?_)
    (back.frame.mono ?_),?_⟩
  · intro p hp
    rcases hp with rfl | rfl | rfl
    all_goals exact ⟨keep _ (.inl (by unfold Workspace; decide)),by unfold preserved Window; decide⟩
  · intro p hp
    unfold Window at hp
    refine ⟨keep p (.inl (by unfold Workspace; omega)),?_,⟨?_,?_⟩,?_,?_⟩
    · change ¬ Window 0x123fd88 96 p
      unfold Window
      omega
    · change ¬ Window 0x123ff60 2 p
      unfold Window
      omega
    · intro eq
      subst p
      exact (by decide : ¬ (0x123fe70 ≤ (0x123ff60 + 3 : Addr).toNat ∧
        (0x123ff60 + 3 : Addr).toNat < 0x123fe70 + 32)) hp
    · change ¬ Window 0x123fed8 64 p
      unfold Window
      omega
    · unfold Window
      omega
  · intro ax n hn
    have copy := (back.ok ax).2 n hn
    unfold bump at copy ⊢
    rw [BitVec.ofNat_add,BitVec.ofNat_add]
    exact copy

theorem Command.afterTxCq (q : Command w e 5 FlowCert.txCqBytes 0x208f91 base x)
    (back : CallReturned w e 0x123fde8 0x123ff60 0x123fed8 0x209f53 5 x y)
    (hb : Booted pin w e b) (start : AtCaller w e sig b t regs 6 i y)
    (ax : y.cpu.GPR[0].setWidth 32 ≠ 0) (reply : FlowCert.CqReply 5 0 y.cpu.external) :
    Resume.PlanCost e sig (Assembly.Tick w e sig b) 52 i y
      (Entered w e sig b t regs 6 FlowCert.txSqBytes 0x209028 base i y) := by
  obtain ⟨⟨_,done,bp,rfl⟩,copy⟩ := q.returned back
  exact txSqCommand hb start done bp ax reply (copy ax)

theorem Command.afterTxSq (q : Command w e 6 FlowCert.txSqBytes 0x209028 base x)
    (back : CallReturned w e 0x123fde8 0x123ff60 0x123fed8 0x209f53 6 x y)
    (hb : Booted pin w e b) (start : AtCaller w e sig b t regs 7 i y)
    (ax : y.cpu.GPR[0].setWidth 32 ≠ 0) (reply : FlowCert.SqReply 6 0x1040 y.cpu.external) :
    Resume.PlanCost e sig (Assembly.Tick w e sig b) 47 i y
      (Entered w e sig b t regs 7 FlowCert.rxCqBytes 0x20909d base i y) := by
  obtain ⟨⟨_,done,bp,rfl⟩,copy⟩ := q.returned back
  exact rxCqCommand hb start done bp ax reply (copy ax)

theorem Command.afterRxCq (q : Command w e 7 FlowCert.rxCqBytes 0x20909d base x)
    (back : CallReturned w e 0x123fde8 0x123ff60 0x123fed8 0x209f53 7 x y)
    (hb : Booted pin w e b) (start : AtCaller w e sig b t regs 8 i y)
    (ax : y.cpu.GPR[0].setWidth 32 ≠ 0) (reply : FlowCert.CqReply 7 1 y.cpu.external) :
    Resume.PlanCost e sig (Assembly.Tick w e sig b) 52 i y
      (Entered w e sig b t regs 8 FlowCert.rxSqBytes 0x209134 base i y) := by
  obtain ⟨⟨_,done,bp,rfl⟩,copy⟩ := q.returned back
  exact rxSqCommand hb start done bp ax reply (copy ax)

end Kernel.Proofs.Direct.NicExec.Queue

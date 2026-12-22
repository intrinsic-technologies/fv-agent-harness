import Kernel.Proofs.EgressRunHistory
import Kernel.Proofs.RunMacAdmin
import Kernel.Proofs.NicExecFlagPlan
import Kernel.Proofs.NicExecReportJoin

namespace Kernel.Proofs.Direct.EgressRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k j : Nat} {o : StepObs} {pc next : Addr} {v : BitVec 32}

structure AfterStore (e : PlatformEnv) (a : PlatformState) : Prop where
  cpu : MacLog.Replays e a
  protect : MacLog.Protected (storesAt e a)
  skip : MacLog.Untouched (storesAt e a)

theorem AfterStore.ofBefore (h : RunMac.BeforeStore e a) : AfterStore e a :=
  ⟨h.cpu,h.protect,h.skip.bytes⟩

variable [Kernel.Proofs.NetworkConfig]

theorem AfterStore.guarded (h : NicExec.Guarded w e sig k a c o) :
    AfterStore e (raiseSignal (sig k) a) :=
  .ofBefore (.ordinary h)

theorem AfterStore.flow (h : FlowCert.Guarded w e sig k a c o) :
    AfterStore e (raiseSignal (sig k) a) :=
  .ofBefore (.flow h)

theorem AfterStore.bar (h : NicBar.Checked w e sig k a c o) :
    AfterStore e (raiseSignal (sig k) a) :=
  .ofBefore (.bar h)

theorem AfterStore.poll (h : NicAdmin.LoadCheck w e sig k a c o) :
    AfterStore e (raiseSignal (sig k) a) :=
  .ofBefore (.poll h)

theorem AfterStore.witness (h : NicExec.FlagWitness w e sig pc v k a c o) :
    AfterStore e (raiseSignal (sig k) a) := by
  refine ⟨h.replay,?_,h.mac⟩
  rw [h.journal]
  intro i u mem
  obtain ⟨l,hl,addr,_⟩ := (BusMemory.entry_iff _ _ _ _).mp mem
  have eq := congrArg BitVec.toNat addr
  change (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 l).toNat =
    (BitVec.ofNat 64 0x20c3c0 + BitVec.ofNat 64 i.val).toNat at eq
  rw [← BitVec.ofNat_add,← BitVec.ofNat_add,addr_nat (by omega),addr_nat (by omega)] at eq
  omega

theorem AfterStore.flag (h : NicExec.FlagStep w e sig pc v k a c o) :
    AfterStore e (raiseSignal (sig k) a) := by
  rcases h with irq | wr
  · exact .bar (w := w) (c := c) (o := o) (.inl irq)
  · exact .witness wr

theorem AfterStore.clear (h : NicExec.ClearStep w e sig k a c o) :
    AfterStore e (raiseSignal (sig k) a) :=
  ⟨(RunMac.quiet h.1).replay,(RunMac.quiet h.1).protected,h.noMac⟩

theorem AfterStore.stop (h : NicExec.StopStep w e sig k a c o) :
    AfterStore e (raiseSignal (sig k) a) :=
  h.elim AfterStore.clear AfterStore.bar

theorem Adopted.through {K : Check} (pre : Adopted w e sig b k) (hw : valid w)
    (cov : CoveredPrefix e sig b k) (atK : traceWith e sig b k = a)
    (path : Span e sig K k a j c)
    (clean : ∀ {i x y z}, K i x y z → AfterStore e (raiseSignal (sig i) x)) :
    Adopted w e sig b j ∧ ∀ l, k ≤ l → l < j → MacLog.Checks w e sig b l := by
  refine (path.fold (fun n x => CoveredPrefix e sig b n ∧ traceWith e sig b n = x ∧
      Adopted w e sig b n ∧ ∀ l, k ≤ l → l < n → MacLog.Checks w e sig b l)
    ⟨cov,atK,pre,by intros; omega⟩ ?_).2.2
  rintro i x y z ⟨prefixOk,atI,prior,checks⟩ edge step
  obtain ⟨extended,atNext,_⟩ := edge.actual atI prefixOk
  have cpu := clean step
  subst x
  obtain ⟨now,adopt⟩ := prior.step hw cpu.cpu cpu.protect cpu.skip
  refine ⟨extended,atNext,adopt,?_⟩
  intro l lo hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq | lt
  · exact eq.symm ▸ now
  · exact checks l lo lt

end Kernel.Proofs.Direct.EgressRun

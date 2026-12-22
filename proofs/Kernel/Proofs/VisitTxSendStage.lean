import Kernel.Proofs.ProcessRingsNetwork
import Kernel.Proofs.VisitTxSendPool
import Kernel.Proofs.HighCopyIngressNetRxChecked
import Kernel.Proofs.HighCopyIngressNetRxEffects
import Kernel.Proofs.NicBarNetTxIo

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.StackOnly.HighCert (NoRxVisit)
open Direct.RunIngress (CopyRead PairedAll)
open Direct.NetRun.DenialVisit (PassiveBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k h p : Nat} {o : StepObs} {x : View}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem Pool.readSafe (pool : Pool D J) : CopyRead w e sig b k D := by
  intro q _ hit
  have lo := (pool.read _ hit).1
  rintro (⟨_,_,hi⟩ | ⟨stack,_⟩ | ⟨_,hi,_⟩)
  · change q.toNat < 0x1620000 at hi
    omega
  · change _ ∧ q.toNat < 0x1209000 at stack
    omega
  · change q.toNat < 0x1606000 at hi
    omega

section
variable (pool : Pool D J) (step : NoRxVisit D J w e sig k a c o)
include pool step

theorem Pool.words : RxWords a c := by
  refine ⟨step.1.trace.priv,step.1.trace.root,(pool.frame step).mono ?_⟩
  intro q hq
  have := PassiveBytes.bounds hq
  exact ⟨by omega,by omega⟩

theorem Pool.strong (hm : restricted w a.cpu.external)
    (active : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some 0) :
    Assembly.Slice.StrongTick w e sig b k a c o := by
  refine ⟨⟨rxSecureTick step.1.kernel step.2.1 hm active,
    .quiet (pool.before step) step.1.trace.trace.quiet.1.2.2⟩,?_⟩
  exact PairedAll.any (.inl (.inr (.inr (.inr (.inr ⟨_,_,step.1.kernel.kernel,pool.readSafe⟩)))))

end

theorem Pool.guard (pool : Pool D J)
    (step : NoRxVisit D J w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (ledger : Direct.NetRun.Ledger w e sig b k)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 34)
    (up : ¬ Tx.nicOffline FsRun.lm (traceWith e sig b k))
    (sent : SentAt w e sig b k)
    (serviceAt : RunIngress.ServiceAt e (steppedWith e sig b k)) : Direct.NetRun.GuardStep w e sig b k := by
  have fr := (pool.words step).admin
  have budget := Direct.NetRun.budget_eq (fr.mono fun _ h => .inl h)
  have area : Inside (Window 0x62a9e0 2) 0x62a9e0 2 := ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  have count := (fr.mono fun _ h => .inr h).load (a := 0x62a9e0) (n := 16) (area.sub 0 2 (by decide))
  have flag := lowFlag (pool.frame step)
  have rows : SysTransition.NoRowChange (traceWith e sig b k) (traceWith e sig b (k+1)) := by
    refine .high step.1.kernel.kernel ((pool.frame step).mono ?_) (.inr ?_)
    · intro q row
      have := row.bounds
      unfold Low
      omega
    intro q v mem row
    have := row.bounds
    have := pool.high step q v mem
    omega
  exact guardTxIo ledger step.1.trace.priv.1 step.2.2 req step.1.trace.trace.quiet.1.2.2
    budget.1 budget.2 ⟨fun off => flag.symm.trans off,fun off => flag.trans off⟩ count
    (fun off => (up off).elim) (pool.stores step req) sent serviceAt rows.actual

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx

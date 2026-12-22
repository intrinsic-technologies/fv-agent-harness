import Kernel.Proofs.SysCallTxCompleteReady
import Kernel.Proofs.SysCallTxCompleteProbe

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {b : PlatformState} {pc : Addr} {op : Form} {Q : View → Prop}

theorem seg (handler : KernelHandler w e sig) (ready : HighCert.Ready w e b)
    (state : KernelState b) (proof : Kernel.Proofs.Registry.PC.Avoid.Cert TxP n (view b) Q) :
    Resume.PlanCost e sig (TxTick w e sig) n k b (fun _ c => HighCert.Ready w e c ∧
      KernelState c ∧ Kept b c ∧ DataKept b c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  refine ((Kernel.Proofs.Registry.PC.Avoid.follow (i := k) (sig := sig) (fun _ hp => TxP.input hp)
    handler ready.toReady state proof (.refl _)).history.map (Q := TxTick w e sig)
    (fun _ _ _ _ _ s => .inl s)).weaken ?_
  rintro j c ⟨path,_,rd,kc,kp,dk,_,y,hy,mt⟩
  exact ⟨readyAfter ready rd kp (path.map fun _ _ _ _ _ s => s.1.kernel),kc,kp,dk,y,hy,mt⟩

theorem probeSeg (site : HighCert.Site (fun _ => True) pc op) (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e b) (state : KernelState b) (ip : b.cpu.RIP = pc)
    (g : ∀ a : PlatformState, HighCert.Ready w e a → (view a).regs = (view b).regs →
      op.guard (view a))
    (none : ∀ x s, (op.eval x s).write = .none) :
    Resume.PlanCost e sig (TxTick w e sig) 1 k b (fun _ c => HighCert.Ready w e c ∧
      KernelState c ∧ Kept b c ∧ DataKept b c ∧ ∃ a s,
        Direct.HighCert.Matches (fun _ => False) (view b) (view a) ∧
        Direct.HighCert.Matches (fun _ => False) ((op.eval (view a) s).apply (view a)) (view c)) := by
  refine HighCert.afterPausesKernel handler ready state (ip ▸ site.bytes.1)
    (fun _ _ _ _ _ p => .inr (.inl p)) ?_
  intro j a _ _ ha sa kept data mt _ clear
  have ipa : a.cpu.RIP = pc := mt.pc.trans ip
  obtain ⟨c,o,t⟩ := sample site ha clear ipa (g a ha mt.regs) (fun s => none _ s)
  obtain ⟨rc,kc,dc,cs,ss,carry⟩ := t.after
  have kst : KernelState c := ⟨by rw [cs]; exact sa.cs,by rw [ss]; exact sa.ss,dc.segments sa.data⟩
  exact ⟨c,o,t.edge,.inr (.inr ⟨pc,op,t⟩),⟨rc,kst,kept.trans kc,data.trans dc,a,_,mt,t.result⟩,carry⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete

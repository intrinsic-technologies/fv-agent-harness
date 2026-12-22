import Kernel.Proofs.BootContinuationDevice
import Kernel.Proofs.FlowCertPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open FlowCert

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {e : PlatformEnv} {y : PlatformState}
  {q : BusCpu} {sig : SignalSchedule} {k : Nat} {op : Form} {pc : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem DeviceInput.dmaBacked [Bindings] (h : DeviceInput w y q) (back : DmaBacked y.cpu.external) :
    DmaBacked q.external.ram :=
  fun p hp => h.backed p (declared_nic (.inl hp)) (back p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem DeclaredWrite.ofDma {d : Write} (hd : DmaWrite d) : DeclaredWrite w d := by
  cases d with
  | none => exact False.elim hd
  | @store n a v =>
    change Inside Dma a (n/8) at hd
    exact fun i hi => declared_nic (.inl (hd.byte i hi))

theorem DeviceIssue.dmaStore (ready : CpuBoundary w e y) (clear : ¬ Resume.Pending y)
    (back : DmaBacked y.cpu.external) (site : DmaSite pc op)
    (ip : y.cpu.RIP = pc) (guard : op.guard (view y)) : DeviceIssue w y op.book := by
  intro _
  let sample := sampleAt (input e y) op.bytes.length y.tsc
  have allowed : DmaWrite (op.eval (view y) sample).write := by
    letI : Bindings := bindAt e y
    exact (site.checked (input e y) (ready.cpuInput clear) back (ip.symm ▸ site.bytes) guard sample).1
  refine ⟨_,DeclaredWrite.ofDma allowed,?_⟩
  intro inst q h _
  obtain ⟨g,eq⟩ := site.stable h.viewEq guard
  have rip : q.RIP = pc := h.viewEq.pc.trans ip
  rw [← eq sample]
  exact (site.checked q h.cpu (h.dmaBacked back) (rip.symm ▸ site.bytes) g sample).2

theorem ModelReplay.dmaStore (ready : CpuBoundary w e y)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) y))
    (back : DmaBacked y.cpu.external) (site : DmaSite pc op)
    (ip : y.cpu.RIP = pc) (guard : op.guard (view y)) : ModelReplay w e sig k y := by
  intro s source start model J x h
  have raised := view_raise (sig k) y
  have b : DmaBacked (raiseSignal (sig k) y).cpu.external := by
    rw [(raised_fields (sig k) y).2.2.2.2.1]
    exact back
  exact (h.rel.raise _).device h.suffix (ready.raise _) clear site.trace
    (DeviceIssue.dmaStore (ready.raise _) clear b site ((congrArg View.pc raised).trans ip)
      (raised.symm ▸ guard))

theorem ModelReplay.dmaCursor {n : Nat} {x : View} {Q : View → Prop}
    (ready : CpuBoundary w e y) (ctx : Nmi.ContextAt e y)
    (back : DmaBacked y.cpu.external) (cert : DmaCert (n+1) x Q)
    (h : Matches x (view y)) : ModelReplay w e sig k y := by
  by_cases pending : Resume.Pending (raiseSignal (sig k) y)
  · exact deliver ready ctx pending
  cases cert with
  | issue which pc g _ =>
    rcases which with regular | dma
    · exact site ready pending regular (h.pc.trans pc) (regular.stable h g).1
    · exact dmaStore ready pending back dma (h.pc.trans pc) (dma.stable h g).1

end Kernel.Proofs.Direct.BootPair

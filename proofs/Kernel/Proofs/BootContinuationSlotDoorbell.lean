import Kernel.Proofs.BootContinuationSlotBar
import Kernel.Proofs.BootContinuationSlotSite
import Kernel.Proofs.NicBarSlot

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {w : InitialWorld} {e : PlatformEnv} {y : PlatformState}
  {sig : SignalSchedule} {k off : Nat} {pc next : Addr} {r : BitVec 5} {src : BitVec 3}

theorem SlotMapAt.tables (h : NicBar.Tables y.cpu.external y.cpu.CR3) : SlotMapAt y := by
  intro m fr inst t machine root ram l sup access kind addr
  exact (h.frame fr).mapping inst machine root ram sup access kind addr

theorem BarStore.ofSlotSite (site : NicBar.SlotSite pc next r off src)
    (ip : y.cpu.RIP = pc) (base : (view y).reg r = NicBar.ptr off) :
    BarStore e y (next.toNat - pc.toNat) (NicBar.effect next off (.reg src) (view y)) := by
  letI : Bindings := bindAt e y
  intro q cpu maps back rip gpr flags
  have reg : (project q).reg r = NicBar.ptr off := by
    simp only [View.reg,project,gpr]
    exact base
  have eq : NicBar.effect next off (.reg src) (project q) =
      NicBar.effect next off (.reg src) (view y) := by
    simp only [NicBar.effect,NicBar.Source.value,View.reg,project,view,gpr,flags]
  rw [← eq]
  exact site.raw cpu maps back (rip.trans ip) reg

variable [Kernel.Proofs.NetworkConfig]

theorem ModelReplay.slotDoorbell (ready : SlotModel.Ready w e y)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) y))
    (tables : NicBar.Tables y.cpu.external y.cpu.CR3) (backed : NicBar.Backed y.cpu.external)
    (site : NicBar.SlotSite pc next r off src) (ip : y.cpu.RIP = pc)
    (base : (view y).reg r = NicBar.ptr off) : ModelReplay w e sig k y := by
  intro s source start model J x ctx
  let a := raiseSignal (sig k) y
  obtain ⟨_,_,_,_,mem,rip,_,cr3,_⟩ := raised_fields (sig k) y
  have tb : NicBar.Tables a.cpu.external a.cpu.CR3 := by
    rw [show a.cpu.external = y.cpu.external from mem,show a.cpu.CR3 = y.cpu.CR3 from cr3]
    exact tables
  exact slotBar ready.world site.word
    ⟨(ready.raise _).cpuInput clear,SlotMapAt.tables tb,mem.symm ▸ backed⟩
    (BarStore.ofSlotSite site (rip.trans ip) (by rw [view_raise]; exact base)) ctx

end Kernel.Proofs.Direct.BootPair

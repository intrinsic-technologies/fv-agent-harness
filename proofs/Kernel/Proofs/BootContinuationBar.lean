import Kernel.Proofs.BootContinuationDevice
import Kernel.Proofs.NicBarRaw

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {y : PlatformState}
  {q : BusCpu} {sig : SignalSchedule} {k : Nat} {pc next base a : Addr}
  {r : BitVec 5} {off : Nat} {src : NicBar.Source}

omit [Kernel.Proofs.NetworkConfig] in
theorem barDeclared (hw : valid w) (lo : 0xa8000000 ≤ a.toNat) (hi : a.toNat < 0xa8002000) :
    DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w a := by
  apply mmioDeclared
  unfold MmioMemory
  rw [nic_addr hw]
  exact .inl ⟨lo,hi⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem DeviceInput.bar [Bindings] (h : DeviceInput w y q) (hw : valid w)
    (back : NicBar.Backed y.cpu.external) : NicBar.Backed q.external.ram :=
  fun p lo hi => h.backed p (barDeclared hw lo hi) (back p lo hi)

omit [Kernel.Proofs.NetworkConfig] in
theorem DeclaredWrite.bar (hw : valid w) (word : NicBar.Word a) (v : BitVec 32) :
    DeclaredWrite w (.store a v) := by
  intro i hi
  have := word.lo
  have := word.hi
  apply barDeclared hw <;> rw [addr_sum _ _ (by omega)] <;> omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem barEffect {x z : View} (h : Matches x z) :
    NicBar.effect next off src z = NicBar.effect next off src x := by
  cases src <;> simp only [NicBar.effect,NicBar.Source.value,View.reg,h.regs,h.flags]

omit [Kernel.Proofs.NetworkConfig] in
theorem DeviceIssue.barStore (hw : valid w) (root : y.cpu.CR3 = 0x1a00000)
    (boot : BootPT.Ready y.cpu.external) (slots : UcWalk.Slots y.cpu.external)
    (back : NicBar.Backed y.cpu.external) (site : NicBar.At pc next r base off src)
    (ip : y.cpu.RIP = pc) (reg : (view y).reg r = base) :
    DeviceIssue w y (record (next.toNat - pc.toNat) .store) := by
  intro _
  refine ⟨NicBar.effect next off src (view y),DeclaredWrite.bar hw site.word _,?_⟩
  intro inst q h _
  have eq : (project q).reg r = base := by
    unfold View.reg at reg ⊢
    rw [h.viewEq.regs,reg]
  have raw := site.raw h.cpu (h.root.trans root) (h.boot boot) (h.slots slots)
    (h.bar hw back) (h.viewEq.pc.trans ip) eq
  rw [barEffect h.viewEq] at raw
  exact raw

theorem ModelReplay.barStore (ready : CpuBoundary w e y)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) y))
    (root : y.cpu.CR3 = 0x1a00000) (boot : BootPT.Ready y.cpu.external)
    (slots : UcWalk.Slots y.cpu.external) (back : NicBar.Backed y.cpu.external)
    (site : NicBar.At pc next r base off src)
    (ip : y.cpu.RIP = pc) (reg : (view y).reg r = base) : ModelReplay w e sig k y := by
  obtain ⟨_,_,_,_,mem,rip,_,cr3,_⟩ := raised_fields (sig k) y
  exact recorded (ready.raise _) clear (DeviceIssue.barStore ready.world (cr3.trans root)
    (mem.symm ▸ boot) (mem.symm ▸ slots) (mem.symm ▸ back) site (rip.trans ip)
    (by rw [view_raise]; exact reg))

end Kernel.Proofs.Direct.BootPair

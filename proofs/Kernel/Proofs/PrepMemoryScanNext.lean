import Kernel.Proofs.PrepMemoryScanZero

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan PrepMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x : View} {m : Ram}
variable {i : Nat}

theorem bump_eight (i : Nat) : bump (8*i) + 8#64 = bump (8*(i+1)) := by
  rw [Nat.mul_succ,← bump_add]
  rfl

theorem next_test (h : l.Valid w e m) (hi : i < l.sources.length) :
    (if condHolds 4 (cmpSpec (bump (8*l.sources.length)) (bump (8*(i+1)))) then
       (0x20aaea : Addr) else 0x20a9f1) =
    (if i+1 = l.sources.length then 0x20aaea else 0x20a9f1) := by
  have cnt := PrepMap.count h
  have eq : bump (8*l.sources.length) = bump (8*(i+1)) ↔ i+1 = l.sources.length := by
    rw [bump,bump,addr_eq,addr_nat (by omega),addr_nat (by omega)]
    omega
  simp only [PrepParams.cmp_je,beq_iff_eq,eq]

structure Cursor (w : InitialWorld) (l : Loader) (e : PlatformEnv) (m : Ram)
    (i : Nat) (x : View) : Prop where
  pc : x.pc = (if i = l.sources.length then 0x20aaea else 0x20a9f1)
  regs : ScanRegs l i x
  state : ScanState w l e m i x.ram

theorem scan_next (hi : i < l.sources.length) (h : ScannedOne w l e m i x) :
    PrepCert.Cert w l 4 x (Cursor w l e m (i+1)) := by
  have regs := h.regs
  apply PrepCert.Cert.atPc h.pc
  prep_step ip20a9e1 with [regs.index,bump_next]
  prep_step ip20a9e4 with [regs.offset,bump_eight]
  prep_step ip20a9e8 with [regs.dx]
  prep_jcc_near ip20a9eb to 0x20aaea else 0x20a9f1
  dsimp only
  rw [StatusFlags.ofRFLAGS_store]
  refine .done ⟨?_,⟨?_,?_,?_,?_,?_,?_,?_⟩,h.state⟩
  · exact next_test h.state.loader hi
  · simpa using regs.sp
  · simpa using regs.bp
  · simpa using regs.cx
  · simpa using regs.dx
  · simp
  · simp
  · simpa using regs.si

end Kernel.Proofs.Direct.PrepMemory

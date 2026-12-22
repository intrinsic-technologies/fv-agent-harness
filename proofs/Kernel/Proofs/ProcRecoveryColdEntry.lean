import Kernel.Proofs.ProcRecoveryColdPaths
import Kernel.Proofs.UserCopyRunBootStack

namespace Kernel.Proofs.Direct.ProcRecovery.Cold
open X86.Machine NicExec LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem Validate.save {s ret src info : Addr} {x : View}
    (h : ProcRecovery.Validate.Caller s ret src info x) :
    GuardCert 7 x (UserCopy.Pushed 0x205f00 (s+104) x) := by
  have := h.low
  have := h.high
  exact UserCopy.Boot.saveAt ProcRecovery.Validate.pushes h.pc
    (by simpa [BitVec.add_assoc] using h.sp) h.saved (by have pos : (s+104).toNat = s.toNat+104 := addr_sum s 104 (by omega); omega)

theorem Load.save {i : Fin 16} {s src info : Addr} {x : View}
    (h : ProcRecovery.Load.Caller i s src info x) :
    GuardCert 7 x (UserCopy.Pushed 0x2062b0 (s-40) x) := by
  have := h.low
  have pos : (s-40).toNat = s.toNat-40 := h.below 40 (by decide)
  exact UserCopy.Boot.saveAt ProcRecovery.Load.pushes h.pc (by rw [h.sp]; bv_omega)
    h.saved (by omega)

elf_guard Validate.prepare
elf_guard Load.enter
boundary_direction ProcRecovery.Cold.Validate.prepare
boundary_direction ProcRecovery.Cold.Load.enter

end Kernel.Proofs.Direct.ProcRecovery.Cold

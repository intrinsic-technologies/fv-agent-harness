import Kernel.Proofs.HighCopyChunks
import Kernel.Proofs.NanoTimeRequest
import Kernel.Proofs.UserStateRegion

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {u : Fin 16} {s ret tick p : Addr} {x y z : View}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i : Nat} {v : UInt8} {b c : PlatformState} {o : StepObs}

def StoreAt (u : Fin 16) (x : View) (tick p : Addr) (v : UInt8) :=
  ∃ k < 16, userByteAddress x.ram u ((destination x).toNat+k) true p ∧ v = fieldByte x tick k

theorem slot_public (hw : valid w) (hp : (c6iMetalLayout.slotRange u).contains p) :
    ¬ w.inPayload 3 p := by
  have high := (UserState.slot_high hp).1
  have := (key_length hw).2.1
  rw [payload_iff hw]
  omega

theorem Request.log (r : Request u s ret x tick z)
    (log : Direct.HighCopy.RxLog z.ram u (destination x) (s+16) 16 p v) :
    StoreAt u x tick p v := by
  obtain ⟨k,hk,addr,byte⟩ := log
  refine ⟨k,hk,?_,Option.some.inj (byte.symm.trans (r.buffer.2.1 k hk))⟩
  have fr : Frame (c6iMetalLayout.slotTables u).contains z.ram x.ram := by
    intro q hq
    have area := (UserState.PageReads.slot hq).1
    have hi := r.stack.hi
    exact (r.frame q ⟨Direct.Inputs.tables area,by unfold BootPT.area at area; unfold Window; omega⟩).symm
  have walk : walkUserVa x.ram (c6iMetalLayout.slotPml4 u) ((destination x).toNat+k) =
      walkUserVa z.ram (c6iMetalLayout.slotPml4 u) ((destination x).toNat+k) :=
    (r.image.slots u).holds.walk_frame fr _ _ _ _
  unfold userByteAddress
  rw [walk]
  exact addr

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys

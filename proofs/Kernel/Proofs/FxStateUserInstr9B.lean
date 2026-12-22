import Kernel.Proofs.FxStateUserInstrRegs
import Kernel.Proofs.UserInstrLive

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j : Nat} {keep : Bool}

theorem Opcode.fxWait (op : Opcode i s false c ip 0x9b n j keep)
    (d : DecoderState inst i s) : PathReplay i s := by
  have h := d.ready
  have mode := d.mode
  have env := d.hardware.machine.env
  have cr := d.hardware.machine.cr0
  cases lock : c.lock_prefix_present
  · by_cases es : fswES s.FP87_Status = 0
    · refine Fx.replay op h mode (Fx.waitOut (afterFetches s j) (BitVec.add ip 1#64))
        (SafeFlags.refl _) (Canonical.next (op.low d) (k := 1) (by decide)) id ?_
      intro z v
      rw [Fx.wait_decode op mode env cr v,lock,ite_eq_left es]
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
    · exact Fx.mf_replay op h mode env cr lock es
  · apply FullReplay.path
    apply op.ud h
    intro z v
    rw [Fx.wait_decode op mode env cr v,lock]
    rfl

end Kernel.Proofs.Direct.UserInstr

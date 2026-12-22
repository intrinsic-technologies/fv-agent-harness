import Kernel.Proofs.PrepCopySimdDecode
import Kernel.Proofs.PrepPciSimdFeatures
import Kernel.Proofs.UserInstrImmByte

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr}
  {c : Instruction_Context} {x : BitVec 8} {n j k : Nat} {keep : Bool}

theorem extraMod (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (member : x = 0xd6 ∨ x = 0xe6 ∨ x = 0xe7) :
    PathReplay i s ∨ ∃ b k, Fx.ModByte i s ip j k b := by
  obtain ⟨r,k,fault,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  cases r with
  | ok b => exact .inr ⟨b,k,read⟩
  | error e =>
    refine .inl (op.fetchError d k (fault e rfl) ?_)
    intro z v
    change (Decode_Legacy_1 ip c).run _ = _
    rcases member with rfl | rfl | rfl
    · rw [decodeLegacy1_run_of_opcodeD6 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
      apply congrArg some
      unfold Decode_Legacy_1_Opcode_D6
      spec_bind_rfl
      exact specM_bind_run_error _ _ (read z v)
    · rw [decodeLegacy1_run_of_opcodeE6 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
      apply congrArg some
      unfold Decode_Legacy_1_Opcode_E6
      spec_bind_rfl
      exact specM_bind_run_error _ _ (read z v)
    · rw [decodeLegacy1_run_of_opcodeE7 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
      apply congrArg some
      unfold Decode_Legacy_1_Opcode_E7
      spec_bind_rfl
      exact specM_bind_run_error _ _ (read z v)

theorem sse2_step {op : Opcode i s true c ip x n j keep} (d : DecoderState inst i s)
    {f : Bool → Fx.Action Unit} (cont : FxMove.Selected op k (f true)) :
    FxMove.Selected op k (CPUID_SSE2 >>= f) :=
  FxMove.Selected.step true (fun z _ =>
    readCPUIDFeature_run (Fx.sse2 d.hardware.machine.env (afterFetches z k))) cont

end Kernel.Proofs.Direct.UserInstr.Packed

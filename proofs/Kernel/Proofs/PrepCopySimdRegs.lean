import Kernel.Proofs.PrepCopySimdDecode
import Kernel.Proofs.PrepCopySimdTags
import Kernel.Proofs.PrepPciSimdFeatures
import X86Proofs.Instructions.Xorps.Form

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

namespace FxMove
variable {op : Opcode i s true c ip x n j keep}

theorem Selected.sse (d : DecoderState inst i s)
    {f : Bool → Fx.Action Unit} (cont : Selected op k (f true)) :
    Selected op k (CPUID_SSE >>= f) := by
  refine Selected.step true ?_ cont
  intro z _
  unfold CPUID_SSE
  exact readCPUIDFeature_run (Fx.sse d.hardware.machine.env _)

theorem Selected.sse2 (d : DecoderState inst i s)
    {f : Bool → Fx.Action Unit} (cont : Selected op k (f true)) :
    Selected op k (CPUID_SSE2 >>= f) := by
  refine Selected.step true ?_ cont
  intro z _
  unfold CPUID_SSE2
  exact readCPUIDFeature_run (Fx.sse2 d.hardware.machine.env _)

theorem rm_eq (op : Opcode i s true c ip x n j keep)
    {m : BitVec 2} (hm : m = 3) (rm : BitVec 3) :
    Calculate_RM m rm c = .ok (gprNumber c.rex_b4 c.rex_b3 rm) := by
  subst m
  exact calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1

theorem Selected.rm {m : BitVec 2} {rm : BitVec 3} (hm : m = 3)
    {f : BitVec 5 → Fx.Action Unit} (cont : Selected op k (f (gprNumber c.rex_b4 c.rex_b3 rm))) :
    Selected op k (liftM (Calculate_RM m rm c) >>= f) :=
  Selected.lift (rm_eq op hm rm) cont

open scoped X86.Runtime.Syntax in
theorem write (op : Opcode i s true c ip x n j keep) (r : BitVec 5) (v : BitVec 128) :
    Fx.Uniform (Write_XMM (size := 128) r v (c.vex_prefix_present or c.evex_prefix_present)) := by
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  exact Fx.Uniform.writeXMM r v

end FxMove
end Kernel.Proofs.Direct.UserInstr

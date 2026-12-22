import Kernel.Proofs.PrepMsrState
import Kernel.Proofs.PrepMsrRegisters

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepMsr
open X86Proofs

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

inductive Regular : Form → Prop where
  | clearA : Regular (Form.xor32 0xc0)
  | clearD : Regular (Form.xor32 0xd2)
  | setA (v) : Regular (Form.imm32 0xb8 v)
  | setC (v) : Regular (Form.imm32 0xb9 v)
  | setD (v) : Regular (Form.imm32 0xba v)
  | lstar : Regular (Form.signed32 0x48 0xc0 0x207070)
  | copy : Regular (Form.move 0x48 0xc2)
  | high : Regular (Form.shr64 0x48 0xea 32)
  | fp : Regular (Form.signed32 0x48 0xc7 0x20c040)

abbrev Stable := X86.State Unit

def Upper (r : Registers) := ∀ i : Fin 32, 16 ≤ i.val → r[i] = 0

structure Prepared (r : Registers) (z : Stable) : Prop where
  state : ∃ cpu, z = beforeFx cpu
  upper : Upper r
  rsp : r[4] = 0x1240000
  image : r[7] = 0x20c040

inductive Sequence : Nat → Addr → Registers → Stable → Prop where
  | stop {r z} : Prepared r z → Sequence 0 0x200335 r z
  | setup {k pc next op f r z} : Setup pc next op f → Regular op →
      Sequence k next (f r) z → Sequence (k+1) pc r z
  | control {k pc n guard put r z} : Control pc n guard put → guard r →
      Sequence k (pc + BitVec.ofNat 64 n) r (Control.update put z) → Sequence (k+1) pc r z

omit [Kernel.Proofs.NetworkConfig] in
private theorem upper_set (r : Registers) (i : Nat) (bound : i < 16) (v : Addr) (h : Upper r) :
    Upper (Vector.set r i v (by omega)) := by
  intro j hj
  change (Vector.set r i v (by omega))[j.val] = 0
  rw [Vector.getElem_set_ne _ _ (by omega)]
  exact h j hj

omit [Kernel.Proofs.NetworkConfig] in
theorem sequence {cpu : Cpu} (r : Registers) (rsp : r[4] = 0x1240000) (upper : Upper r) :
    Sequence 22 0x2002e6 r (beforeMsr cpu) := by
  refine .setup ip2002e6 .clearA ?_
  refine .control .debug (by simp) ?_
  refine .setup ip2002eb (.setC _) ?_
  refine .setup ip2002f0 .clearA ?_
  refine .setup ip2002f2 (.setD _) ?_
  refine .control (.msr .star) ?_ ?_
  · simp [operands] <;> rfl
  refine .setup ip2002f9 (.setC _) ?_
  refine .setup ip2002fe .lstar ?_
  refine .setup ip200305 .copy ?_
  refine .setup ip200308 .high ?_
  refine .control (.msr .lstar) ?_ ?_
  · simp [operands] <;> rfl
  refine .setup ip20030e (.setC _) ?_
  refine .setup ip200313 (.setA _) ?_
  refine .setup ip200318 .clearD ?_
  refine .control (.msr .fmask) ?_ ?_
  · simp [operands] <;> rfl
  refine .setup ip20031c (.setC _) ?_
  refine .setup ip200321 .clearA ?_
  refine .setup ip200323 .clearD ?_
  refine .control (.msr .fs) ?_ ?_
  · simp [operands] <;> rfl
  refine .setup ip200327 (.setC _) ?_
  refine .control (.msr .gs) ?_ ?_
  · simp [operands] <;> rfl
  refine .setup ip20032e .fp ?_
  refine .stop ⟨⟨cpu,rfl⟩,?_,?_,?_⟩
  · repeat' refine upper_set _ _ (by decide) _ ?_
    exact upper
  · simp [rsp]
  · simp

end Kernel.Proofs.Direct.PrepMsr

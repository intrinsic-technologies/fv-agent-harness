import Kernel.Proofs.UserInstrLive

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 220000

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr}
  {c : Instruction_Context} {x : BitVec 8} {n j : Nat} {keep : Bool}

theorem mmx (d : DecoderState inst i s) (k : Nat) :
    ∃ mm, ∀ z, Prefix.Variant i s z →
      Prelude.ReportsCPUFeature inst.processor (afterFetches z k) CPUID_MMX_Encoding mm := by
  obtain ⟨mm,h⟩ := (features d.hardware.machine.env s).mmx
  exact ⟨mm,fun _ v => reportsCPUFeature_of_sameControls (v.same k) h⟩

theorem mmxDisabled (op : Opcode i s true c ip x n j keep) (k : Nat)
    (run : ∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
      some ((Unimplemented_Feature "disabled decoder capability: CPUID_MMX" false true).run
        (afterFetches z k))) : PathReplay i s := by
  refine FullReplay.path (.gap (msg := "unimplemented feature: disabled decoder capability: CPUID_MMX")
    (by decide +kernel) k ?_)
  exact fun z v => op.error v (run z v)

end Kernel.Proofs.Direct.UserInstr.Fx

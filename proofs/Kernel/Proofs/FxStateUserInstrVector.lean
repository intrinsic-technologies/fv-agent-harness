import Kernel.Proofs.FxStateUserInstrStack

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 230000
set_option backward.isDefEq.lazyWhnfCore false

theorem Uniform.readMMX (r : BitVec 3) : Uniform (Read_MMX r) :=
  Uniform.read (fun s => readMMX_run s r) (fun _ _ => rfl)

theorem Uniform.writeMMX (r : BitVec 3) (v : BitVec 64) : Uniform (Write_MMX r v) :=
  Uniform.effect (fun s => writeMMX_run s r v)
    (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)

theorem Uniform.readXMM (r : BitVec 5) (size : Int) (lo : 0 ≤ size) (hi : size ≤ 128) :
    Uniform (Read_XMM r size) := by
  intro s h
  refine ⟨_,_,.done (s.ZMM[xmmIndex r].setWidth size.toNat) (.refl s),?_⟩
  intro z
  exact readXMM_run (overlay s z) r size lo hi (h.mode.of_cs_lma_eq rfl rfl)

theorem Uniform.writeXMM (r : BitVec 5) (v : BitVec 128) :
    Uniform (Write_XMM (size := 128) r v false) := by
  intro s h
  refine ⟨_,_,.done () (t := {s with
    ZMM := Vector.set s.ZMM (xmmIndex r) (xmmMerge v s.ZMM[xmmIndex r])})
    ⟨rfl,rfl,.refl _,id⟩,?_⟩
  intro z
  exact writeXMM128_run (overlay s z) r v (h.mode.of_cs_lma_eq rfl rfl)

theorem Uniform.writeXMM64 (r : BitVec 5) (v : BitVec 64) :
    Uniform (Write_XMM (size := 64) r v false) := by
  intro s h
  refine ⟨_,_,.done () (t := {s with
    ZMM := Vector.set s.ZMM (xmmIndex r) (xmmMerge (v.setWidth 128) s.ZMM[xmmIndex r])})
    ⟨rfl,rfl,.refl _,id⟩,?_⟩
  intro z
  exact writeXMM64_run (overlay s z) r v (h.mode.of_cs_lma_eq rfl rfl)

end Kernel.Proofs.Direct.UserInstr.Fx

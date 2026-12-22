import Kernel.Proofs.FlowCertAdminTails
import Kernel.Proofs.FlowCertGuardOps

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem pathTail209de6 {x : View} {i : Nat} (pc : x.pc = 0x209de6)
    (idx : x.regs[1] = bump i) (hi : i < 16) :
    GuardPath 3 x (CountedTail 1 (i+1) 16 0x209de0 0x209def x) := by
  apply GuardPath.atPc pc
  path_reg ip209de6 with [idx,bump_next]
  path_direct ip209de9
  path_branch ip209ded to 0x209de0 else 0x209def
  apply GuardPath.done
  refine ⟨bump_branch (limit := 16) (i+1) hi (by decide) _ _,?_,?_,rfl,rfl⟩
  · intro j hj keep
    have ne : 1 ≠ j := fun eq => keep (by simp [eq])
    simp [ne]
  · simp

theorem pathTail209fb7 {x : View} {i : Nat} (pc : x.pc = 0x209fb7)
    (idx : x.regs[1] = bump i) (hi : i < 128) :
    GuardPath 3 x (CountedTail 1 (i+1) 128 0x209fb0 0x209fc3 x) := by
  apply GuardPath.atPc pc
  path_reg ip209fb7 with [idx,bump_next]
  path_reg ip209fba with [idx,bump_next]
  path_branch ip209fc1 to 0x209fb0 else 0x209fc3
  apply GuardPath.done
  refine ⟨bump_branch (limit := 128) (i+1) hi (by decide) _ _,?_,?_,rfl,rfl⟩
  · intro j hj keep
    have ne : 1 ≠ j := fun eq => keep (by simp [eq])
    simp [ne]
  · simp

end Kernel.Proofs.Direct.FlowCert

import Kernel.Proofs.FsRecoveryClearBody

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {x : View} {i : Fin 16} {d : Fin 32} {execOnly : Bool}
  {s bp bx r14 dest : Addr}

theorem limit_branch (d : Fin 32) (execOnly : Bool) :
    (if condHolds 4#4 (cmpSpec (Direct.bump (d.val+1)) 32#64)
      then endPc execOnly else loopPc execOnly) = loopHead execOnly (d.val+1) := by
  have aux (f : StatusFlags) :
      (if condHolds 4#4 f then endPc execOnly else loopPc execOnly) =
      (if condHolds 5 f then loopPc execOnly else endPc execOnly) := by
    change (if f.ZF then _ else _) = (if !f.ZF then _ else _)
    cases f.ZF <;> rfl
  rw [aux]
  exact bump_branch (limit := 32) _ d.isLt (by decide) _ _

structure Advanced (x : View) (execOnly : Bool) (n : Nat) (y : View) : Prop where
  pc : y.pc = loopHead execOnly (n+1)
  idx : y.regs[14] = Direct.bump (n+1)
  keep : KeepsRegs [14] x.regs y.regs
  ram : y.ram = x.ram

theorem advance (pc : x.pc = nextPc execOnly) (idx : x.regs[14] = Direct.bump d.val) :
    Cert 3 x (Advanced x execOnly d.val) := by
  cases execOnly
  · apply Cert.atPc (pc := 0x2022d0) pc
    slot_step ip2022d0 with [idx,bump_next]
    slot_step ip2022d3 with []
    refine Cert.jcc ip2022d7 0x202303 0x2022d9 (by decide +kernel) rfl (by decide) rfl ?_
    all_goals try direct_normalize
    apply Cert.done
    refine ⟨limit_branch d false,?_,?_,rfl⟩
    · simp
    · intro k hk free
      have ne : 14 ≠ k := fun h => free (by simp [h])
      simp [ne]
  · apply Cert.atPc (pc := 0x202320) pc
    slot_step ip202320 with [idx,bump_next]
    slot_step ip202323 with []
    refine Cert.jcc ip202327 0x20235e 0x202329 (by decide +kernel) rfl (by decide) rfl ?_
    all_goals try direct_normalize
    apply Cert.done
    refine ⟨limit_branch d true,?_,?_,rfl⟩
    · simp
    · intro k hk free
      have ne : 14 ≠ k := fun h => free (by simp [h])
      simp [ne]

theorem after_call (pc : x.pc = backPc execOnly) :
    Cert 1 x (fun y => y.pc = nextPc execOnly ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  cases execOnly
  · refine Cert.jump ip202301 0x2022d0 (by decide +kernel) (by decide) pc ?_
    exact .done ⟨rfl,rfl,rfl⟩
  · refine Cert.jump ip20235c 0x202320 (by decide +kernel) (by decide) pc ?_
    exact .done ⟨rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close

import Kernel.Proofs.Relative

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem Inside.plus {n k : Nat} {a : Addr} {P : Addr → Prop}
    (ha : a.toNat + k + n ≤ 2^30) (lo : 0x100000 ≤ a.toNat)
    (range : ∀ p : Addr, a.toNat + k ≤ p.toNat → p.toNat < a.toNat + k + n → P p) :
    Inside P (a + BitVec.ofNat 64 k) n := by
  unfold Inside
  rw [addr_sum _ _ (by omega)]
  exact ⟨ha,by omega,range⟩

theorem Inside.plusRight {n k : Nat} {a : Addr} {P : Addr → Prop}
    (ha : a.toNat + k + n ≤ 2^30) (lo : 0x100000 ≤ a.toNat)
    (range : ∀ p : Addr, a.toNat + k ≤ p.toNat → p.toNat < a.toNat + k + n → P p) :
    Inside P (BitVec.ofNat 64 k + a) n := by
  rw [BitVec.add_comm]
  exact Inside.plus ha lo range

theorem Inside.returnPc {pc : Addr} {m : Ram} {a : Addr}
    (read : memLoad m a 64 = pc) (ok : pc.toNat < 2^30) : (memLoad m a 64).toNat < 2^30 :=
  read.symm ▸ ok

macro "direct_bounds" : tactic => `(tactic|
  (first
     | (apply Inside.plusRight; all_goals simp [Inputs,Workspace,InitialArg,inData,BootPT.area,inBSS,ModuleInput] <;> intros <;> omega)
     | (apply Inside.plus; all_goals simp [Inputs,Workspace,InitialArg,inData,BootPT.area,inBSS,ModuleInput] <;> intros <;> omega)
     | (simp [Inside,Workspace,Inputs,InitialArg,inData,BootPT.area,inBSS,ModuleInput]; intros; omega)))

macro "direct_guard " "[" args:term,* "]" : tactic => `(tactic|
  (try simp only [$[$args:term],*]
   first
    | with_reducible assumption
    | direct_bounds
    | assumption
    | (apply And.intro
       · direct_bounds
       · first | (apply Inside.returnPc; · assumption
                  decide)
               | decide)))

end Kernel.Proofs.Direct

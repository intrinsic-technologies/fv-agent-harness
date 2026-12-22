import Kernel.Proofs.LoaderBoundarySites
import Kernel.Proofs.LoaderBoundarySlot
import Kernel.Proofs.PrepMapRegs
import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace LoaderBoundary

structure Allocated (next : Addr) (x y : View) : Prop where
  pc : y.pc = next
  ax : y.regs[0] = (memLoad x.ram 0x20d1f4 32).setWidth 64
  cx : y.regs[1] = (memLoad x.ram 0x20d1f4 32 + 1).setWidth 64
  rest : ∀ j : Nat, ∀ h : j < 32, j ≠ 0 → j ≠ 1 → y.regs[j] = x.regs[j]
  flags : y.flags = x.flags
  ram : y.ram = memStore x.ram 0x20d1f4 (memLoad x.ram 0x20d1f4 32 + 1)

theorem Allocated.bound {x y : View} {pc : Addr} (h : Allocated pc x y)
    (pre : PidBound x.ram) (guard : (memLoad x.ram 0x20d1f4 32).toNat ≤ 0x7ffffffe) :
    PidBound y.ram := by
  rw [h.ram]
  exact pre.increment guard

theorem counter : Inside Direct.Inputs 0x20d1f4 4 :=
  nextPid.mono fun _ => Workspace.input

theorem ip200e28 : Direct.Site 0x200e28 (Direct.Form.load32 0 (.rip 0xc3c6)) :=
  ⟨Direct.Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip200e2e : Direct.Site 0x200e2e (PrepMap.lea32 1 (.base 0 (.d8 1))) :=
  ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem inc32 (v : BitVec 32) : (v.setWidth 64 + 1).setWidth 32 = v + 1 := by
  rw [BitVec.setWidth_add _ _ (by decide)]
  simp

theorem allocate {x : View} (ip : x.pc = 0x200e28) : Cert 3 x (Allocated 0x200e37 x) := by
  apply Cert.atPc ip
  refine .issue (.ofDirect ip200e28) rfl counter fun _ => ?_
  refine .issue (.ofDirect ip200e2e) rfl trivial fun _ => ?_
  refine .issue ip200e31 rfl nextPid fun _ => .done ?_
  direct_regs [Direct.Form.load32,PrepMap.lea32,leaSpec,Form.store32,inc32]
  refine ⟨rfl,by simp,by simp; exact congrArg (BitVec.setWidth 64) (inc32 _),?_,rfl,
    congrArg (memStore x.ram 0x20d1f4) (inc32 (memLoad x.ram 0x20d1f4 32))⟩
  intro j hj h0 h1
  simp [Ne.symm h0,Ne.symm h1]

end LoaderBoundary

namespace SlotModel
open scoped Kernel.Proofs.Direct.Schedule.SlotMem LeafMem

slot_rule PrepMap.lea32_ok

namespace LoaderBoundary
open Direct.LoaderBoundary (Allocated PidBound inc32 counter)

theorem ip2014e1 : Site 0x2014e1 (Form.load32 0 (.rip 0xbd0d)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2014e7 : Site 0x2014e7 (Direct.PrepMap.lea32 1 (.base 0 (.d8 1))) :=
  ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem allocate {x : View} (ip : x.pc = 0x2014e1) (bound : PidBound x.ram)
    (guard : (memLoad x.ram 0x20d1f4 32).toNat ≤ 0x7ffffffe) :
    Cert 3 x (fun y => Allocated 0x2014f0 x y ∧ PidBound y.ram) := by
  suffices c : Cert 3 x (Allocated 0x2014f0 x) from
    c.weaken fun _ h => ⟨h,h.bound bound guard⟩
  apply Cert.atPc ip
  refine .issue ip2014e1 rfl counter fun _ => ?_
  refine .issue ip2014e7 rfl trivial fun _ => ?_
  refine .issue ip2014ea rfl nextPid fun _ => .done ?_
  direct_regs [Form.load32,Direct.PrepMap.lea32,leaSpec,Form.store32,inc32]
  refine ⟨rfl,by simp,by simp; exact congrArg (BitVec.setWidth 64) (inc32 _),?_,rfl,
    congrArg (memStore x.ram 0x20d1f4) (inc32 (memLoad x.ram 0x20d1f4 32))⟩
  intro j hj h0 h1
  simp [Ne.symm h0,Ne.symm h1]

end LoaderBoundary
end SlotModel
end Kernel.Proofs.Direct

import Kernel.Proofs.NicExecGuard
import Kernel.Proofs.WordCompare

namespace Kernel.Proofs.Direct.Borrow
open X86Proofs NicExec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem guard_cmpRip {n : Nat} {Q : View → Prop} {x : View} {pc : Addr}
    {d : BitVec 32} {v : BitVec 8} (site : Site pc (WordCompare.imm8 (.rip d) v))
    (a next : Addr) (value : BitVec 16)
    (hd : pc + 8 + d.signExtend 64 = a) (hf : pc + 8 = next) (hv : v.signExtend 16 = value)
    (ip : x.pc = pc) (safe : Inside Inputs a 2)
    (cont : GuardCert n {x with pc := next, flags :=
      (cmpSpec (memLoad x.ram a 16) value).store x.flags} Q) : GuardCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) (fun _ => ?_)
  · change Inside Inputs (x.pc + 8 + d.signExtend 64) 2
    rw [ip,hd]
    exact safe
  · change GuardCert n {x with pc := x.pc + 8, flags :=
      (cmpSpec (memLoad x.ram (x.pc + 8 + d.signExtend 64) 16) (v.signExtend 16)).store x.flags} Q
    rw [ip,hd,hf,hv]
    exact cont

theorem guard_cmp208ef0 {n : Nat} {Q : View → Prop} {x : View} (ip : x.pc = 0x208ef0)
    (cont : GuardCert n {x with pc := 0x208ef8, flags :=
      (cmpSpec (memLoad x.ram 0x62a9e0 16) 1).store x.flags} Q) : GuardCert (n+1) x Q :=
  guard_cmpRip WordCompare.ip208ef0 0x62a9e0 0x208ef8 1 (by decide +kernel) rfl rfl
    ip (by direct_bounds) cont

structure OnlinePost (x y : View) : Prop where
  pc : y.pc = 0x208c08
  ram : y.ram = x.ram
  ax : y.regs[0] = if x.regs[0].setWidth 32 = 0 then 0 else 0xffffffff
  keep : KeepsRegs [0] x.regs y.regs

end Kernel.Proofs.Direct.Borrow

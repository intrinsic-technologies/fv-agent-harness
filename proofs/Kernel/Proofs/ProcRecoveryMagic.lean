import Kernel.Proofs.PrepParamsRules
import Kernel.Proofs.BranchNear
import Kernel.Proofs.Loop
import X86Proofs.Program.ReadWrite.LoadFlags

namespace Kernel.Proofs.Direct.ProcRecovery.Magic
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def cmpByte (am : AddrMode) (v : UInt8) : Form where
  bytes := 0x80 :: am.modrm 7 :: (am.tail ++ [v])
  book := record (3 + am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (3 + am.tail.length)) 1
  eval x _ :=
    let len := 3 + am.tail.length
    let val := memLoad x.ram (x.ea am len) 8
    ⟨x.pc + BitVec.ofNat 64 len,x.regs,(cmpSpec val (v.toBitVec.signExtend 8)).store x.flags,.none⟩

theorem cmpByte_ok (am : AddrMode) (v : UInt8) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (cmpByte am v) := by
  intro inst _ _ s h _ hc g
  let k := 3 + am.tail.length
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 1 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 1 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 8 guard.1
  have len : (cmpByte am v).bytes.length = k := by simp [cmpByte,k]; omega
  have step := IRQ.Library.X86Proofs.cmp_m8_imm8_step s h.armed [] (by simp) (by decide)
    rfl rfl rfl am hv (AddrContext.legacy s.DS am hx hb).toSeg v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (h.readable guard)
  let out := fun t : BusCpu => cmpSpec (memLoad t.external (am.addrAt s k) 8)
    (v.toBitVec.signExtend 8)
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_loadFlags s k out 0
    (BitVec.add s.RIP (BitVec.ofNat 64 k)),advancePC h.armed.ready _,rfl,?_,rfl,.memory "load"⟩
  change (out s).store s.RFLAGS = _
  unfold out
  rw [rd,ea]
  rfl

theorem cmpByte_local (am : AddrMode) (v : UInt8) : Local (cmpByte am v) := by
  apply Form.local_of_mem
  intro x m fr g
  refine ⟨g,fun sample => ?_⟩
  let k := 3 + am.tail.length
  have rd := fr.load (a := x.ea am k) (n := 8) g
  change Effect.mk (x.pc + BitVec.ofNat 64 k) x.regs
    ((cmpSpec (memLoad m (x.ea am k) 8) (v.toBitVec.signExtend 8)).store x.flags) .none = _
  rw [rd]
  rfl

structure Pair (pc a next : Addr) (v : BitVec 8) : Prop where
  run : ∀ {x : View}, x.pc = pc → Cert 2 x (fun y =>
    y.pc = (if memLoad x.ram a 8 = v then next else 0x206198) ∧
    y.regs = x.regs ∧ y.ram = x.ram)

theorem pair {pc a mid next : Addr} {disp jump : BitVec 32} {v : UInt8}
    (cmp : Site pc (cmpByte (.rip disp) v)) (jne : Site mid (Form.jcc32 5 jump))
    (ea : pc+7+disp.signExtend 64 = a) (afterCmp : pc+7 = mid)
    (dest : mid+6+jump.signExtend 64 = 0x206198) (fall : mid+6 = next)
    (inp : Inside Inputs a 1) : Pair pc a next v.toBitVec := by
  constructor
  intro x ip
  refine Cert.issue cmp ip ?_ fun _ => ?_
  · change Inside Inputs (x.pc+7+disp.signExtend 64) 1
    rw [ip,ea]; exact inp
  change Cert 1 ⟨x.pc+7,x.regs,(cmpSpec (memLoad x.ram
    (x.pc+7+disp.signExtend 64) 8) (v.toBitVec.signExtend 8)).store x.flags,x.ram⟩ _
  rw [ip,ea,afterCmp]
  refine Cert.jcc32 jne 0x206198 next dest fall (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  have ne (b c : BitVec 8) : condHolds 5#4 (cmpSpec b c) = !(b == c) := neq_branch b c
  simp [ne]

end Kernel.Proofs.Direct.ProcRecovery.Magic

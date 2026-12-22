import Kernel.Proofs.UserFaultPCRule

namespace Kernel.Proofs.Registry.PC.Fault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct Direct.SlotModel Direct.SlotModel.TrapLanding
open Direct.LoaderBoundary (Avoids AvoidCert)
open UserFault
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem skipCode {pc : Addr} {b : UInt8} {rest : List UInt8} (enc : Encoded pc (b :: rest))
    (hb : b ≠ 0x55) : (pc == 0x202310) = false := by
  cases h : pc == 0x202310
  · rfl
  · exfalso
    have eq : pc = 0x202310 := beq_iff_eq.mp h
    subst eq
    have first := congrArg List.head? enc.2.2
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons] at first
    simp only [List.head?_cons,Option.some.injEq] at first
    exact hb (first.symm.trans (by decide +kernel))

theorem Land.SlotModel.TrapLanding.Debug.Logged.push {x : View} {ip : Addr}
    (site : Trap.Site ip (Trap.Form.push 0x50)) (pc : x.pc = ip) (sp : x.regs[4] = 0x121ffd8) :
    AvoidCert Inputs (PC.Site Debug.Logged.Site) 1 x (fun y => y = Debug.pushed x) := by
  have ok : (ip == 0x202310) = false := skipCode site.bytes (by decide)
  refine AvoidCert.issue (PC.stamp _ _ _ (Debug.Logged.ist site (fun _ => rfl)) ok) ?_ ?_
    (fun _ => ?_) (fun _ => ?_)
  case refine_1 => first | rfl | (direct_regs [sp,pc]; done)
  all_goals try direct_regs [Trap.Form.push,Trap.Form.pop,Trap.Form.load64,Trap.Form.test8,
     Trap.Form.cmpMem64Reg,Trap.Form.cmpMem8,Trap.Form.andMem64Imm32,shortReg,sp,pc]
  · ist_guard
  · exact Debug.Logged.write 0x121ffd0 _ (by decide) (by decide)
  apply AvoidCert.done
  simp [Debug.pushed,Debug.scratch,View.put,pc]

end Kernel.Proofs.Registry.PC.Fault

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Protection
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform UserFault
open Direct.LoaderBoundary (AvoidCert Avoids)
open Debug.Logged (standard)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem _root_.Kernel.Proofs.Registry.PC.Fault.Land.SlotModel.TrapLanding.Protection.push {x : View} {ip : Addr} {imm : BitVec 8} {a : Addr}
    (ins : Encoded ip (Form.pushImm8 imm).bytes)
    (pc : x.pc = ip) (ptr : x.sp - 8 = a)
    (area : Inside Workspace a 8)
    (log : ∀ u : Addr, Avoids SlotModel.LoaderBoundary.Protected (Write.store a u).journal) :
    AvoidCert SlotModel.LoaderBoundary.Protected (Registry.PC.Site Debug.Logged.Site) 1 x (fun y => y =
      ⟨x.pc+2,x.put 4 a,x.flags,memStore x.ram a (imm.signExtend 64)⟩) := by
  have ok : (ip == 0x202310) = false := Registry.PC.Fault.skipCode ins (by decide)
  refine AvoidCert.issue (Registry.PC.stamp _ _ _ (Debug.Logged.standard (pushSite ins) (fun _ => rfl)) ok)
    pc ?_ ?_ fun _ => ?_
  · change Inside Workspace (x.sp - 8) 8
    rw [ptr]
    exact area
  · intro _
    change Avoids _ (Write.store (x.sp-8) (imm.signExtend 64)).journal
    rw [ptr]
    exact log _
  apply AvoidCert.done
  simp only [Form.pushImm8,Effect.apply,Write.ram,ptr]
  all_goals rfl

theorem _root_.Kernel.Proofs.Registry.PC.Fault.Land.SlotModel.TrapLanding.Protection.number {x : View} {v : Int} {h : Hardware v}
    (c : Code v h) (pc : x.pc = pushPc v h) (sp : x.regs[4] = 0x123ffd0) :
    AvoidCert SlotModel.LoaderBoundary.Protected (Registry.PC.Site Debug.Logged.Site) 2 x
      (fun y => y = header x (vector v)) := by
  have jumpSite : SlotModel.Site (pushPc v h + 2) (Form.jmp32 (rel (pushPc v h))) :=
    ⟨Form.jmp32_ok _,Form.jmp32_local _,c.jump,by intro s t; rfl⟩
  have ok : (pushPc v h + 2 == 0x202310) = false := Registry.PC.Fault.skipCode c.jump (by decide)
  have ptr : x.sp - 8 = 0x123ffc8 := by
    change x.regs[4] - 8 = _
    rw [sp]
    rfl
  apply (Kernel.Proofs.Registry.PC.Fault.Land.SlotModel.TrapLanding.Protection.push c.push pc ptr (by slot_guard []) (fun _ =>
    SlotModel.LoaderBoundary.protectedStore (by decide) (by decide) (by decide) (by decide))).bind (k := 1)
  rintro _ rfl
  refine AvoidCert.jump (Registry.PC.stamp _ _ _ (Debug.Logged.standard jumpSite (fun _ => rfl)) ok) 0x207470
    c.dest (by decide) (congrArg (fun a : Addr => a + 2) pc) (.done ?_)
  rw [c.word]
  all_goals rfl

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Protection

namespace Kernel.Proofs.Registry.PC.Fault
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

fault_mx SlotModel.FaultDispatch.Journal.dispatch
landing_pc SlotModel.TrapLanding.Protection.user

end Kernel.Proofs.Registry.PC.Fault

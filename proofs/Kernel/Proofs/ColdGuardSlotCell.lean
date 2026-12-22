import Kernel.Proofs.ColdGuardSlotRules
import Kernel.Proofs.SlotContents

namespace Kernel.Proofs.Direct.ColdGuard.SlotInit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.SlotInit
open NicExec (GuardCert SafeJournal)
open SlotMap (cell cell_geometry)
set_option autoImplicit false

theorem writeCell {n : Nat} {Q : View → Prop} {x : View} {pc : Addr}
    {rex : UInt8} {r : BitVec 3} {am : AddrMode}
    (site : Site pc (Form.store64 rex r am))
    (s : Fin 16) (p : Nat) (hp : p < 67) (i : Fin 512) (ip : x.pc = pc)
    (dst : x.ea am (3+am.tail.length) = cell s p i)
    (cont : GuardCert n ⟨x.pc + BitVec.ofNat 64 (3+am.tail.length),x.regs,x.flags,
      memStore x.ram (cell s p i) (x.reg (Form.operandReg rex r))⟩ Q) :
    GuardCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => ?_) (fun _ => ?_)
  · change Inside Workspace (x.ea am (3+am.tail.length)) 8
    rw [dst]
    exact cell_valid s hp i
  · change SafeJournal (Write.store (x.ea am (3+am.tail.length))
      (x.reg (Form.operandReg rex r))).journal
    rw [dst]
    obtain ⟨eq,upper⟩ := cell_geometry s hp i
    have lower := (BootPT.slot_bounds s).1
    apply SafeJournal.store <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega
  · change GuardCert n ⟨x.pc + BitVec.ofNat 64 (3+am.tail.length),x.regs,x.flags,
      memStore x.ram (x.ea am (3+am.tail.length)) (x.reg (Form.operandReg rex r))⟩ Q
    rw [dst]
    exact cont

end Kernel.Proofs.Direct.ColdGuard.SlotInit

import Kernel.Proofs.BranchNear

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000

irq_rule X86Proofs.jmp_rel8_step
irq_rule X86Proofs.jmp_rel32_step

def Form.jump (len : Nat) (bs : List UInt8) (delta : Addr) : Form where
  bytes := bs
  book := record len .pure (fun _ => true)
  guard x := (x.pc + BitVec.ofNat 64 len + delta).toNat < 2^30
  eval x _ := ⟨x.pc + BitVec.ofNat 64 len + delta,x.regs,x.flags,.none⟩

theorem Cert.jump {n : Nat} {Q : View → Prop} {x : View} {pc : Addr}
    {len : Nat} {bs : List UInt8} {delta : Addr}
    (site : Site pc (Form.jump len bs delta)) (dest : Addr)
    (hd : pc + BitVec.ofNat 64 len + delta = dest) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (cont : Cert n {x with pc := dest} Q) : Cert (n+1) x Q := by
  refine .issue site ip ?_ fun _ => ?_
  · change (x.pc + BitVec.ofNat 64 len + delta).toNat < 2^30
    rw [ip,hd]; exact low
  · change Cert n {x with pc := x.pc + BitVec.ofNat 64 len + delta} Q
    rw [ip,hd]; exact cont

namespace Form

def jmp8 (d : BitVec 8) : Form :=
  jump 2 (0xeb :: immBytes 8 d) (d.signExtend 64)

theorem jmp8_ok (d : BitVec 8) : Verified (jmp8 d) := by
  intro inst _ _ s h _ hc g
  have step := IRQ.Library.X86Proofs.jmp_rel8_step s h.armed d (encodedAt h hc) hc.low g
  exact ⟨trivial,_,step,rfl,rfl,rfl,rfl,rfl,rfl,.same⟩

theorem jmp8_local (d : BitVec 8) : Local (jmp8 d) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def jmp32 (d : BitVec 32) : Form :=
  jump 5 (0xe9 :: immBytes 32 d) (d.signExtend 64)

theorem jmp32_ok (d : BitVec 32) : Verified (jmp32 d) := by
  intro inst _ _ s h _ hc g
  have step := IRQ.Library.X86Proofs.jmp_rel32_step s h.armed d (encodedAt h hc) hc.low g
  exact ⟨trivial,_,step,rfl,rfl,rfl,rfl,rfl,rfl,.same⟩

theorem jmp32_local (d : BitVec 32) : Local (jmp32 d) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

end Form

macro "direct_jump " site:term:max " to " target:term:max : tactic =>
  `(tactic| (refine Cert.jump $site $target (by decide +kernel) (by decide) rfl ?_))

end Kernel.Proofs.Direct

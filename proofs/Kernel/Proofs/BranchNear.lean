import Kernel.Proofs.DirectBytes

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

irq_rule X86Proofs.jcc_rel32_step

namespace Form
def jcc32 (cc : BitVec 4) (disp : BitVec 32) : Form where
  bytes := 0x0f :: jccOpcode32 cc :: immBytes 32 disp
  book := record 6 .pure (fun f => condHolds cc (StatusFlags.ofRFLAGS f))
  guard x := condHolds cc (StatusFlags.ofRFLAGS x.flags) = true →
    (x.pc+6+disp.signExtend 64).toNat < 2^30
  eval x _ := ⟨if condHolds cc (StatusFlags.ofRFLAGS x.flags) then
      x.pc+6+disp.signExtend 64 else x.pc+6,x.regs,x.flags,.none⟩

theorem taken32 (s : BusCpu) (h : IRQ.Quiet s) (yes : Bool) (p q : Addr) :
    Realizes s (afterStep s 6 fun t => branchState t yes p q)
      ⟨if yes then q else p,s.GPR,s.RFLAGS,.none⟩ := by
  cases yes
  · exact ⟨rfl,advancePC h p,rfl,rfl,rfl,.same⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,.same⟩

theorem book_branch32 (s : BusCpu) (cc : BitVec 4) (d : BitVec 32) :
    residue (afterStep s 6 fun t => branchState t (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS))
      (BitVec.add s.RIP 6#64) (BitVec.add (BitVec.add s.RIP 6#64) (d.signExtend 64))) = (jcc32 cc d).book (eraseBus s) := by
  change _ = residue {afterFetches (beforeFetch (eraseBus s)) 7 with
    Branch_Taken := condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS), Next_IP := BitVec.add s.RIP 6#64}
  cases condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) <;> rfl

theorem jcc32_ok (cc : BitVec 4) (disp : BitVec 32) : Verified (jcc32 cc disp) := by
  intro inst _ _ s h _ hc g
  have a := h.armed
  have step := IRQ.Library.X86Proofs.jcc_rel32_step s a cc disp
    (encodedAt h hc) hc.low g
  exact ⟨trivial,_,step,book_branch32 s cc disp,taken32 _ a.ready _ _ _⟩

theorem jcc32_local (cc disp) : Local (jcc32 cc disp) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)
end Form

theorem Cert.jcc32 {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {c : BitVec 4} {d : BitVec 32}
    (site : Site pc (Form.jcc32 c d)) (dest fall : Addr)
    (hd : pc+6+d.signExtend 64 = dest) (hf : pc+6 = fall) (low : dest.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : Cert n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then dest else fall} Q) :
    Cert (n+1) x Q := by
  refine .issue site ip ?_ fun _ => ?_
  · change _ → (x.pc + 6 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · change Cert n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then
        x.pc + 6 + d.signExtend 64 else x.pc+6} Q
    rw [ip,hd,hf]; exact cont

macro "direct_jcc32 " site:term:max " to " target:term:max " else " fall:term:max : tactic =>
  `(tactic| (refine Cert.jcc32 $site $target $fall (by decide +kernel) (by decide) (by decide) rfl ?_
             all_goals try direct_normalize))

end Kernel.Proofs.Direct

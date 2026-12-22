import Harness.Proofs.VmHugeScanEntry

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

open Kernel.Spec.PageTable

variable {j c : Nat}

theorem hugeScanProbe (o : Ordinary r) (h : Here r l root 0x20b9e0) (room : Room sp 104)
    (tr : Trail r k l (localStack sp)) (s : HugeScanRegs r k l slot sp ret j n c)
    (data : HugeMapData r k root slot j) :
    Walk r k (l+39) root 0x20b9f0 (localStack sp) ∧ HugeScanRegs r k (l+39) slot sp ret j n c ∧
    R r (l+39) 0 = hugeBit (M r k) slot (hugeVaAt j) := by
  have a : Put r l root 0x20b9e7 6 (R r l 3 + 0xffffffffffe00000) :=
    put h.bank (Channel.lea64Step o h.dest 0x48 (by decide) 6 (.base 3 (.d32 0xffe00000))
      (by decide) rfl rfl bytes20b9e0)
  have cur : R r (l+1) 6 = hugeVaAt j := by
    rw [a.val,s.bx,←hugeVaSucc,BitVec.add_assoc,show (0x200000:Word) + 0xffffffffffe00000 = 0 from by decide]
    exact BitVec.add_zero _
  have fr := s.frame.move a.trail (a.other 4 (by decide)) (a.other 5 (by decide))
  have b := fr.arg o a.atEnd bytes20b9e7
  have ps : R r (l+2) 4 - 8 = down sp 96 := by
    rw [b.other 4 (by decide),fr.ptr]
    exact downSub sp 88 8
  have pass : Pushed r (l+2) root 0x207880 (down sp 96) 0x20b9f0 :=
    call o b.atEnd.dest ps (room.push b.atEnd.bank 96 (by decide)) 0xffffbe90 bytes20b9eb (by decide)
  have e := pushed b.atEnd.bank pass
  have bot := room.lo
  have hi := room.hi
  have p := room.downNat 96 (by decide)
  have q := room.downNat 104 (by decide)
  have pre := (a.trail.trans b.trail).before e.trail
  have full := tr.trans (pre.widen (by unfold area localStack; omega))
  have da := (data.low full (by unfold localStack; omega)).1
  have va : R r (l+3) 6 = hugeVaAt j := by rw [e.other 6 (by decide),b.other 6 (by decide),cur]
  have win := hugeInRange data.lt
  have entry := hugeVaIndex (Nat.le_trans (Nat.le_of_lt data.lt) (Hybrid.hugePages_le slot))
  have lookup := user_huge_mapped_regs o e.atEnd e.ptr e.top (room.more 96 (by decide)) (by decide)
    (by rw [e.other 7 (by decide),b.val]) da.row (by
      intro _
      rw [va,entry]
      exact ⟨da.rd.lo,by have := da.rd.hi; omega,fun v lt => da.rd.live v (by omega)⟩)
  rw [va,ite_eq_left win] at lookup
  obtain ⟨t,regs⟩ := lookup
  have push : down (down sp 96) 8 = down sp 104 := downSub sp 96 8
  rw [push] at t
  have above : Above (M r (l+39)) (M r l) (down sp 88) := by
    intro x lo lim
    apply (pre.join t.trail).byte x (.inl lim)
    have := room.downNat 88 (by decide)
    unfold area
    omega
  have ptr : R r (l+39) 4 = down sp 88 := by
    rw [t.rsp,←show down sp 88 - 8 = down sp 96 from downSub sp 88 8]
    exact BitVec.sub_add_cancel _ _
  have eq (x : BitVec 5) (hx : callee x) (ne : x ≠ 4) : R r (l+39) x = R r l x := by
    have x6 : x ≠ 6 := fun e => absurd (e ▸ hx : callee 6) (by unfold callee; decide)
    have x7 : x ≠ 7 := fun e => absurd (e ▸ hx : callee 7) (by unfold callee; decide)
    rw [regs x hx ne,e.other x ne,b.other x x7,a.other x x6]

  refine ⟨⟨t.atEnd,full.trans (t.trail.widen (by unfold area localStack; omega))⟩,
    ⟨s.frame.advance (room.weaken (by decide)) above ptr ?_,?_,?_,?_,?_⟩,
    t.answer.trans (hugeBitSame full (by omega) slot data.lt)⟩
  · exact eq 5 (by unfold callee; decide) (by decide)
  · exact (eq 3 (by unfold callee; decide) (by decide)).trans s.bx
  · exact (eq 14 (by unfold callee; decide) (by decide)).trans s.count
  · exact (eq 13 (by unfold callee; decide) (by decide)).trans s.size
  · exact (eq 15 (by unfold callee; decide) (by decide)).trans s.stop

end VmClock
end JobChannel.HTTPS.Agent.Low

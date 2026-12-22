import Harness.Proofs.ProcessTransportInitPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
local notation "Fr" => Launch.Machine.Frame

variable {s a b c d e t : Slot.CPU} {i j l len : Nat} {ra : Word}

structure Tail (s t : Slot.CPU) (len : Nat) (ra : Word) : Prop where
  path : Steps s t
  frame : Fr t 0x82 1 [ra]
  stack : stackPtr t = stackPtr s
  saved : Kept s t
  arg : gpr t 7 = gpr s 7
  zero : gpr t 6 = 0
  count : gpr t 2 = BitVec.ofNat 64 len
  writes : Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat

theorem body (p : Fr s i 1 [ra]) (first : Pushed s a j (gpr s 5))
    (ma : b.external = a.external) (ga : gpr b = setReg (gpr a) 5 (gpr a 4))
    (mb : c.external = b.external) (gb : gpr c = setReg (gpr b) 2 (BitVec.ofNat 64 len))
    (mc : d.external = c.external) (gc : gpr d = setReg (gpr c) 6 0)
    (pop : Restored d e 5 (gpr s 5)) (last : Fr t 0x82 0 [ra])
    (me : t.external = e.external) (ge : gpr t = gpr e)
    (path : Steps s t) : Tail s t len ra := by
  have sp : stackPtr d = stackPtr a := by
    change gpr d 4 = _
    rw [gc,gb,ga]
    rfl
  have stack : stackPtr t = stackPtr s := by
    rw [show stackPtr t = stackPtr e from congrFun ge 4,pop.rsp,sp,first.sp]
    exact BitVec.sub_add_cancel (stackPtr s) 8
  have same : t.external = a.external := me.trans (pop.mem.trans (mc.trans (mb.trans ma)))
  have ch := (Clock.pushedFrame p first).2.2
  have delta : Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat :=
    ch.then (.still same)
  refine ⟨path,⟨last.mapped,last.wide,last.ready,last.rip,
    p.bank.next stack delta (Nat.le_refl _)⟩,stack,?_,?_,?_,?_,delta⟩
  · intro k kept
    by_cases eq : k = 5
    · subst k
      rw [ge,pop.set]
    have dist : ∀ x ∈ preserved, x ≠ (5 : Reg) →
        x ∉ ([4,5] : List Reg) ∧ x ≠ 6 ∧ x ≠ 2 ∧ x ∉ ([4] : List Reg) := by decide
    obtain ⟨ne,six,two,four⟩ := dist k kept eq
    rw [ge,pop.keep k ne,gc,gb,ga]
    simpa only [setReg,ite_eq_right six,ite_eq_right two,ite_eq_right eq] using
      first.keep k four
  · rw [ge,pop.keep 7 (by decide),gc,gb,ga]
    exact first.keep 7 (by decide)
  · rw [ge,pop.keep 6 (by decide),gc]
    rfl
  · rw [ge,pop.keep 2 (by decide),gc,gb]
    rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Init

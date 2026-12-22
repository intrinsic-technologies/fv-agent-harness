import Harness.Proofs.VmScanFrame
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

variable {j c u : Nat}

theorem scanRestore (o : Ordinary r) (h : Here r l root 0x20b8db)
    (f : ScanFrame r k l slot sp ret) :
    Walk r l (l+5) root (if (R r l 12).setWidth 8 = 0 then 0x20ba75 else 0x20b8f0) noWrite ∧
    MmapFrame r k (l+5) slot sp ret ∧ R r (l+5) 0 = R r l 0 ∧ R r (l+5) 12 = 0 ∧
    R r (l+5) 13 = R r k 2 ∧ R r (l+5) 14 = R r k 6 := by
  obtain ⟨test,hz⟩ := testScanLimit o h.dest bytes20b8db
  have a : Keep r l root 0x20b8de := keep h.bank test
  have room := f.room
  have p := room.downNat 60 (by decide)
  have bot := room.lo
  have hi := room.hi
  obtain ⟨b,bf⟩ := scanLoadLen (a := down sp 80) o a.atEnd (by
    rw [a.regs,f.bp]; simp only [down,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (room.more 80 (by decide)).loc
  have f1 := f.move a.trail (a.regs 4) (a.regs 5)
  have f2 := f1.move b.trail (b.other 4 (by decide)) (b.other 5 (by decide))
  obtain ⟨c,cf⟩ := scanLoadAddr (a := down sp 72) o b.atEnd (by
    rw [f2.bp]; simp only [down,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (room.more 72 (by decide)).loc
  have f3 := f2.move c.trail (c.other 4 (by decide)) (c.other 5 (by decide))
  obtain ⟨d,df⟩ := scanLoadMode (a := down sp 60) o c.atEnd (by
    rw [f3.bp]; simp only [down,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (.inr (by have := room.floor; omega))
  have flag : cc (stage r (l+4)) 4 = decide ((R r l 12).setWidth 8 = 0) := by
    rw [cc,df,cf,bf,←cc]; exact hz
  have e : Keep r (l+4) root (if (R r l 12).setWidth 8 = 0 then 0x20ba75 else 0x20b8f0) := by
    by_cases ok : (R r l 12).setWidth 8 = 0
    · rw [ite_eq_left ok]
      exact keep d.atEnd.bank (cond32 o d.atEnd.dest 4 0x185 true (flag.trans (decide_eq_true ok))
        bytes20b8ea (by decide))
    · rw [ite_eq_right ok]
      exact keep d.atEnd.bank (cond32 o d.atEnd.dest 4 0x185 false (flag.trans (decide_eq_false ok))
        bytes20b8ea (by decide))
  have tr := (((a.trail.trans b.trail).trans c.trail).trans d.trail).trans e.trail
  refine ⟨⟨e.atEnd,tr⟩,f3.toMmapFrame.move (d.trail.trans e.trail) ?_ ?_,?_,?_,?_,?_⟩
  · rw [e.regs,d.other 4 (by decide)]
  · rw [e.regs,d.other 5 (by decide)]
  · rw [e.regs,d.other 0 (by decide),c.other 0 (by decide),b.other 0 (by decide),a.regs]
  · rw [e.regs,d.val,f3.mode]; rfl
  · rw [e.regs,d.other 13 (by decide),c.other 13 (by decide),b.val,f1.len]
  · rw [e.regs,d.other 14 (by decide),c.val,f2.addr]

theorem scanProbe (o : Ordinary r) (h : Here r l root p) (room : Room sp 104)
    (tr : Trail r k l (localStack sp)) (s : ScanFrame r k l slot sp ret)
    (cur : R r l 3 = vaAt j) (data : MapData r k root slot j)
    (dis : BitVec 32) (b0 : Slice p [0x48,0x8b,0x7d,0xd0]) (b1 : Slice (p+4) [0x48,0x89,0xde])
    (part : Slice (p+4+3) (encodeCallRel32 dis))
    (target : branchTarget (p+4+3) 5 (dis.signExtend 64) = 0x205370)
    (low : (p+4+3+5).toNat < 2^32) :
    Walk r k (l+29) root (p+4+3+5) (localStack sp) ∧ ScanFrame r k (l+29) slot sp ret ∧
    R r (l+29) 0 = presentBit (M r k) slot (vaAt j) ∧
    (∀ x, callee x → x ≠ 4 → R r (l+29) x = R r l x) := by
  have b := s.toMmapFrame.arg o h b0
  have d : Put r (l+1) root (p+4+3) 6 (R r (l+1) 3) :=
    put b.atEnd.bank (Channel.mov64RRStep o b.atEnd.dest 0x48 0xde (by decide) rfl b1)
  have ps : R r (l+2) 4 - 8 = down sp 96 := by
    rw [d.other 4 (by decide),b.other 4 (by decide),s.ptr]
    exact downSub sp 88 8
  have pass : Pushed r (l+2) root 0x205370 (down sp 96) (p+4+3+5) := by
    rw [←target]
    exact call o d.atEnd.dest ps (room.push d.atEnd.bank 96 (by decide)) dis part (by rw [target]; decide)
  have e := pushed d.atEnd.bank pass
  have bot := room.lo
  have hi := room.hi
  have p := room.downNat 96 (by decide)
  have q := room.downNat 104 (by decide)
  have pre := (b.trail.trans d.trail).before e.trail
  have full := tr.trans (pre.widen (by unfold area localStack; omega))
  have da := (data.low full (by unfold localStack; omega)).1
  have va : R r (l+3) 6 = vaAt j := by rw [e.other 6 (by decide),d.val,b.other 3 (by decide),cur]
  obtain ⟨win,entry⟩ := entryAtPage slot data.lt
  have lookup := user_page_mapped_regs o e.atEnd e.ptr e.top (room.more 96 (by decide)) low
    (by rw [e.other 7 (by decide),d.other 7 (by decide),b.val]) da.row (by
      intro _
      rw [va,entry]
      exact ⟨da.rd.lo,by have := da.rd.hi; omega,fun v lt => da.rd.live v (by omega)⟩)
  rw [va,ite_eq_left win] at lookup
  obtain ⟨t,regs⟩ := lookup
  have push : down (down sp 96) 8 = down sp 104 := downSub sp 96 8
  rw [push] at t
  have above : Above (M r (l+29)) (M r l) (down sp 88) := by
    intro x lo lim
    apply (pre.join t.trail).byte x (.inl lim)
    have := room.downNat 88 (by decide)
    unfold area
    omega
  have ptr : R r (l+29) 4 = down sp 88 := by
    rw [t.rsp,←show down sp 88 - 8 = down sp 96 from downSub sp 88 8]
    exact BitVec.sub_add_cancel _ _
  have eq (x : BitVec 5) (hx : callee x) (ne : x ≠ 4) : R r (l+29) x = R r l x := by
    have x6 : x ≠ 6 := fun e => absurd (e ▸ hx : callee 6) (by unfold callee; decide)
    have x7 : x ≠ 7 := fun e => absurd (e ▸ hx : callee 7) (by unfold callee; decide)
    rw [regs x hx ne,e.other x ne,d.other x x6,b.other x x7]
  exact ⟨⟨t.atEnd,full.trans (t.trail.widen (by unfold area localStack; omega))⟩,
    s.advance above ptr (eq 5 (by unfold callee; decide) (by decide)),
    t.answer.trans (presentSame full (by omega) slot data.lt),eq⟩

end VmClock
end JobChannel.HTTPS.Agent.Low

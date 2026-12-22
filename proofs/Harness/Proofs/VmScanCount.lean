import Harness.Proofs.VmScanProbe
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

variable {j c : Nat}

theorem scanCount (o : Ordinary r) (h : Here r l root p)
    (count : R r l 13 = num (4096*c)) (size : R r l 15 = num (4096*n))
    (bd : c ≤ n) (hi : n ≤ 512) (d : BitVec 8) (b0 : Slice p [0x4d,0x39,0xfd])
    (b1 : Slice (p+3) (0x75 :: immBytes 8 d)) (dst : branchTarget (p+3) 2 (d.signExtend 64) = q)
    (low : q.toNat < 2^32) :
    Walk r l (l+2) root (if c = n then p+3+2 else q) noWrite ∧
      ∀ x, R r (l+2) x = R r l x := by
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o h.dest 0x4d 0xfd (by decide) rfl b0
  have g : Keep r l root (p+3) := keep h.bank cmp
  have found : cc (stage r (l+1)) 4 = decide (c = n) := by
    change flags _ = cmpSpec (R r l 13) (R r l 15) at hf
    rw [cc,hf,condHolds_4,cmpSpec_ZF,count,size,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,
      ←BitVec.toNat_inj,Transfer.wordNat (by omega),Transfer.wordNat (by omega)]
    omega
  have flag : cc (stage r (l+1)) 5 = !decide (c = n) := by
    rw [cc,condHolds_5,←condHolds_4,←cc,found]
  have t : Keep r (l+1) root (if c = n then p+3+2 else q) := by
    by_cases ok : c = n
    · rw [ite_eq_left ok]
      exact keep g.atEnd.bank (cond8 o g.atEnd.dest 5 d false (by rw [flag,decide_eq_true ok]; rfl)
        b1 (by rw [dst]; exact low))
    · rw [ite_eq_right ok,←dst]
      exact keep g.atEnd.bank (cond8 o g.atEnd.dest 5 d true (by rw [flag,decide_eq_false ok]; rfl)
        b1 (by rw [dst]; exact low))
  exact ⟨⟨t.atEnd,g.trail.trans t.trail⟩,fun x => (t.regs x).trans (g.regs x)⟩

theorem scanFirst (o : Ordinary r) (h : Here r l root 0x20b83c)
    (ax : R r l 0 = presentBit (M r k) slot (vaAt 8192))
    (size : R r l 15 = num (4096*n)) (pos : 0 < n) (hi : n ≤ 512) :
    let count := nextCount (M r k) slot 8192 0
    Walk r l (l+6) root (if count = n then 0x20b84e else 0x20b853) noWrite ∧
      R r (l+6) 13 = num (4096*count) ∧ ∀ x, x ≠ 13 → R r (l+6) x = R r l x := by
  dsimp only
  have a : Put r l root 0x20b83f 13 0 := put h.bank
    (Channel.xor32SelfRexStep o h.dest 0x45 0xed (by decide) rfl rfl bytes20b83c)
  obtain ⟨test,hz⟩ := Channel.test32SelfStep o a.atEnd.dest 0xc0 rfl rfl bytes20b83f
  have b : Keep r (l+1) root 0x20b841 := keep a.atEnd.bank test
  change cc _ 4 = decide ((R r (l+1) 0).setWidth 32 = 0) at hz
  rw [a.other 0 (by decide),ax] at hz
  obtain ⟨c,_⟩ := scanFirstFree o b.atEnd (decide (freeAt (M r k) slot 8192)) hz
  have d := firstPageBytes o c.atEnd
  have count : R r (l+4) 13 = num (4096 * nextCount (M r k) slot 8192 0) := by
    rw [d.val,c.val,b.regs,a.val,nextCount]
    by_cases free : freeAt (M r k) slot 8192
    · rw [decide_eq_true free,ite_eq_left free]; rfl
    · rw [decide_eq_false free,ite_eq_right free]; rfl
  have regs (x : BitVec 5) (ne : x ≠ 13) : R r (l+4) x = R r l x := by
    rw [d.other x ne,c.other x ne,b.regs,a.other x ne]
  obtain ⟨t,eq⟩ := scanCount (q := 0x20b853) o d.atEnd count ((regs 15 (by decide)).trans size)
    (by unfold nextCount; split <;> omega) hi 5 bytes20b849 bytes20b84c (by decide) (by decide)
  exact ⟨⟨t.atEnd,(((a.trail.trans b.trail).trans c.trail).trans d.trail).trans t.trail⟩,
    (eq 13).trans count,fun x ne => (eq x).trans (regs x ne)⟩

theorem scanCheck (o : Ordinary r) (h : Here r l root 0x20b87c)
    (ax : R r l 0 = presentBit (M r k) slot (vaAt j))
    (prior : R r l 13 = num (4096*c)) (size : R r l 15 = num (4096*n))
    (lt : c < n) (hi : n ≤ 512) :
    let count := nextCount (M r k) slot j c
    Walk r l (l+6) root (if count = n then 0x20b893 else 0x20b860) noWrite ∧
      R r (l+6) 13 = num (4096*count) ∧ ∀ x, x ≠ 13 → x ≠ 0 → R r (l+6) x = R r l x := by
  dsimp only
  have a : Put r l root 0x20b883 13 (R r l 13 + 4096) := put h.bank
    (hugeAddImm o h.dest 0x49 0xc5 4096 (by decide) rfl rfl bytes20b87c)
  obtain ⟨test,hz⟩ := Channel.test32SelfStep o a.atEnd.dest 0xc0 rfl rfl bytes20b883
  have b : Keep r (l+1) root 0x20b885 := keep a.atEnd.bank test
  obtain ⟨mov,fl⟩ := hugeMov32 o b.atEnd.dest 0xb8 (by unfold MovImmOpcode; decide) 0 bytes20b885
  have e : Put r (l+2) root 0x20b88a 0 0 := put b.atEnd.bank mov
  have f : Put r (l+3) root 0x20b88e 13
      (if cc (stage r (l+3)) 5 then R r (l+3) 0 else R r (l+3) 13) :=
    put e.atEnd.bank (hugeCmov o e.atEnd.dest 5 0x4c 0xe8 (by decide) rfl bytes20b88a)
  have zero : cc (stage r (l+3)) 5 = !decide (freeAt (M r k) slot j) := by
    change cc _ 4 = decide ((R r (l+1) 0).setWidth 32 = 0) at hz
    change flags _ = flags _ at fl
    rw [cc,fl,condHolds_5,←condHolds_4,←cc,hz,a.other 0 (by decide),ax]; rfl
  have count : R r (l+4) 13 = num (4096 * nextCount (M r k) slot j c) := by
    rw [f.val,zero,e.val,e.other 13 (by decide),b.regs,a.val,prior,nextCount]
    by_cases ok : freeAt (M r k) slot j
    · rw [decide_eq_true ok,ite_eq_right (by decide),ite_eq_left ok]
      change num _ + num 4096 = _
      rw [Transfer.num_add]; exact congrArg num (by omega)
    · rw [decide_eq_false ok,ite_eq_right ok]; rfl
  have regs (x : BitVec 5) (ne : x ≠ 13) (nz : x ≠ 0) : R r (l+4) x = R r l x := by
    rw [f.other x ne,e.other x nz,b.regs,a.other x ne]
  obtain ⟨t,eq⟩ := scanCount (q := 0x20b860) o f.atEnd count ((regs 15 (by decide) (by decide)).trans size)
    (by unfold nextCount; split <;> omega) hi 0xcd bytes20b88e bytes20b891 (by decide) (by decide)
  exact ⟨⟨t.atEnd,(((a.trail.trans b.trail).trans e.trail).trans f.trail).trans t.trail⟩,
    (eq 13).trans count,fun x ne nz => (eq x).trans (regs x ne nz)⟩

end VmClock
end JobChannel.HTTPS.Agent.Low

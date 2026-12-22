import Harness.Proofs.ProbeTable
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
open Pipes
variable {r : KernelRun} {k l n i : Nat} {root buf sp ret va e : Word}
variable {who : Fin 16} {mem mem' : Ram} {live : Present}
open HybridBytes
open _root_.JobChannel.Harness (chunkMax)
variable {pos stop : Nat} {write : Bool} {p q : Word}
theorem alignedIndexOfBounds (lo : 0x100000000 ≤ pos) (hi : pos < 0x104000000) :
    (num (pos / 4096 * 4096) + 0xffffffff00000000) >>> 9 = num (page pos * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
    wordNat (by omega), page, wordNat (by unfold startVA; omega)]
  change ((pos / 4096 * 4096 + 0xffffffff00000000) % 2 ^ 64) / 2 ^ 9 =
    (pos - 2 ^ 32) / 4096 * 8
  omega

theorem loopAgainOfBounds {stop : Nat} (hi : pos < 0x104000000) (bound : stop < 2 ^ 64) :
    decide ((num (following pos)).toNat < (num stop).toNat) =
      decide (following pos < stop) := by
  rw [wordNat (by unfold following; omega), wordNat bound]

theorem pte_in_remote (who : Fin 16) {idx : Nat} (hi : idx < pages) :
    ∀ b < 4, remoteByte (pte (homeOf who) idx + BitVec.ofNat 64 b) := by
  intro b hb
  have pr := ptRange who
  unfold pages at hi
  have hp : (pte (homeOf who) idx).toNat = ((homeOf who).root + 3) * 4096 + idx * 8 := by
    rw [pte, RingThree.word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ba : (pte (homeOf who) idx + BitVec.ofNat 64 b).toNat = (pte (homeOf who) idx).toNat + b := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact .inl ⟨by omega, by omega⟩

theorem pteBacked_move (who : Fin 16) {idx : Nat} (hi : idx < pages)
    (eq : High mem' mem) (rd : Backed mem (pte (homeOf who) idx) 4) :
    Backed mem' (pte (homeOf who) idx) 4 :=
  ⟨rd.lo, rd.hi, fun b hb => by rw [eq _ (pte_in_remote who hi b hb)]; exact rd.live b hb⟩

theorem pteHasPerm_move (who : Fin 16) {idx : Nat} (hi : idx < pages)
    (eq : High mem' mem) :
    pteHasPerm mem' who idx write = pteHasPerm mem who idx write := by
  unfold pteHasPerm
  congr 2
  apply memLoad_congr
  intro b hb
  simp only [memByte, PhysicalMemory.read]
  rw [eq _ (pte_in_remote who hi b hb)]

theorem addZero (x : Word) : x + 0 = x := by simp

theorem ptePerm_test32 (v : BitVec 32) (write : Bool) :
    decide (needMask write &&& ~~~v = 0) = ((v &&& needMask write) == needMask write) :=
  maskTest32 _ _

theorem baseTest (o : Ordinary r) (h : Reached r k root 0x207d80)
    (si : reg (stage r k) 6 = num (pos/4096*4096))
    (r8 : reg (stage r k) 8 = 0xffffffff00000000)
    (cx : (reg (stage r k) 1).setWidth 32 = needMask write)
    (di : reg (stage r k) 7 = ptBase who)
    (low : 0x100000000 ≤ pos) (high : pos < 0x104000000)
    (rd : Backed (r.state k).cpu.external (pte (homeOf who) (page pos)) 4) :
    Block r k 5 root 0x207d92 [9] ∧
    cc (stage r (k+5)) 4 = pteHasPerm (r.state k).cpu.external who (page pos) write := by
  have a := op207d80 o h
  have b := op207d84 o a.dest
  have ix : reg (stage r (k+2)) 9 = num (page pos * 8) := by
    rw [b.val,a.val,si,r8,BitVec.shiftLeft_zero,addZero,alignedIndexOfBounds low high]
  have addr : reg (stage r (k+2)) 7 + (reg (stage r (k+2)) 9 <<< 0) + 0 =
      pte (homeOf who) (page pos) := by
    rw [ix,BitVec.shiftLeft_zero,addZero,b.other 7 (by decide),a.other 7 (by decide),di,ptAddress]
  have held := (a.still.trans b.still).high.ram
  have bound : page pos < pages := by unfold page startVA pages; omega
  have c := op207d88 o b.dest (by rw [addr]; exact pteBacked_move _ bound held rd)
  have d := op207d8c o c.dest
  obtain ⟨t,z⟩ := op207d8f o d.dest
  refine ⟨⟨((a.still.trans b.still).trans (c.still.trans d.still)).trans t.still,t.dest,?_⟩,?_⟩
  · intro j ne
    have neq : j ≠ 9 := fun eq => ne (by rw [eq]; decide)
    rw [t.regs j,d.other j neq,c.other j neq,b.other j neq,a.other j neq]
  · rw [z,lo,lo,d.other 1 (by decide),c.other 1 (by decide),b.other 1 (by decide),
      a.other 1 (by decide),cx,d.val,trim32,lo,c.val,trim32,addr,ptePerm_test32]
    exact pteHasPerm_move who bound held

theorem baseNext (o : Ordinary r) (h : Reached r k root 0x207d92)
    (ok : cc (stage r k) 4 = true) (si : reg (stage r k) 6 = num (pos/4096*4096))
    (dx : reg (stage r k) 2 = num stop)
    (high : pos < 0x104000000) (bd : stop < 2^64) :
    Block r k 4 root (if following pos < stop then 0x207d80 else 0x207da4) [6] ∧
      reg (stage r (k+4)) 6 = num (following pos) := by
  have j := cond32 o h 5 0xee false (by rw [ccNotZero,ok]; rfl) b207d92 (by decide)
  have a := op207d98 o j.dest
  obtain ⟨t,f⟩ := op207d9f o a.dest
  have step : reg (stage r (k+2)) 6 = num (following pos) := by
    rw [a.val,j.regs 6,si,nextPage]
  have flag : cc (stage r (k+3)) 2 = decide (following pos < stop) := by
    rw [ccBelow f,step,a.other 2 (by decide),j.regs 2,dx,loopAgainOfBounds high bd]
  have next := cond8 o t.dest 2 0xdc _ flag b207da2 (by decide)
  refine ⟨⟨(j.still.trans a.still).trans (t.still.trans next.still),?_,?_⟩,?_⟩
  · simpa only [decide_eq_true_eq] using (show Reached r (k+4) root
      (if decide (following pos < stop) then 0x207d80 else 0x207da4) from next.dest)
  · intro i ni
    rw [next.regs i,t.regs i,a.other i (fun eq => ni (by rw [eq]; decide)),j.regs i]
  · rw [next.regs 6,t.regs 6,step]

theorem mappedPerm (hit : IsMapped live pos)
    (s : Sparse (homeOf who) live mem) (write : Bool) :
    pteHasPerm mem who (page pos) write = true := by
  rw [pteHasPerm,low32,leafValue hit s,←ptePerm_test32]
  have mask : needMask write &&& 7 = needMask write := by cases write <;> rfl
  rw [←mask,BitVec.and_assoc,BitVec.and_comm 7,pagePerm]
  cases write <;> rfl

theorem checkWalk (o : Ordinary r) (h : Reached r k root 0x207d80)
    (si : reg (stage r k) 6 = pageStart buf)
    (dx : reg (stage r k) 2 = num (buf.toNat+n)) (r8 : reg (stage r k) 8 = 0xffffffff00000000)
    (cx : (reg (stage r k) 1).setWidth 32 = needMask write)
    (di : reg (stage r k) 7 = ptBase who)
    (sp : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external) :
    Block r k (9 * visits buf n) root 0x207da4 [6,9] := by
  refine walk sp pos cap h 6 si ?_
  intro l i reached same keep mapped cursor
  have here := keptTables same sparse
  obtain ⟨test,flags⟩ := baseTest o reached cursor ((keep 8 (by decide)).trans r8)
    (write := write) (by rw [keep 1 (by decide),cx]) ((keep 7 (by decide)).trans di)
    mapped.1 mapped.2.1 (firstFour (leafRead mapped here))
  obtain ⟨next,step⟩ := baseNext o test.dest (flags.trans (mappedPerm mapped here _))
    ((test.kept 6 (by decide)).trans cursor)
    ((test.kept 2 (by decide)).trans ((keep 2 (by decide)).trans dx))
    mapped.2.1 (no_wrap sp pos)
  refine ⟨⟨test.still.trans next.still,next.dest,?_⟩,step⟩
  intro j ne
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  exact (next.kept j (by simpa using ne.1)).trans (test.kept j (by simpa using ne.2))

end Transfer
end JobChannel.HTTPS.Agent.Low

import Harness.Proofs.HighHttpParts

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Secure (globalEnd)
open ToolsArgs (CStringAt)

variable {s t u : Slot.CPU} {i j k n : Nat} {h : Fields} {xs ys : Bytes} {ans : Option Nat}

structure MeasuredFieldCert (s t : Slot.CPU) (j off : Nat) (ans : Option Nat) : Prop where
  run : LocalPath s t j 24
  kept : Kept s t
  output : slot64 t 88 = slot64 s 88
  result : dword t 0 = passedSize ans
  size : ∀ n, ans = some n → (slot32 t off).toNat = n ∧ n ≤ bodyMax

theorem MeasuredFieldCert.pending (r : MeasuredFieldCert s t j k ans) (q : FrameAt s i)
    (a : Pending s n h) : Pending t n h :=
  ⟨⟨r.output.trans a.slots.output,(r.run.slot q 64).2.trans a.slots.length,
    (r.run.slot q 72).1.trans a.slots.identity,(r.run.slot q 44).1.trans a.slots.chunked,
    (r.run.slot q 48).1.trans a.slots.json,(r.run.slot q 52).1.trans a.slots.counted⟩,
    (r.run.slot q 68).1.trans a.index,a.ptr.move r.kept,a.valid⟩

private theorem checkedEqual (ordinary : HighLines.EqualWalk) {ra : Word}
    (entry : Saved s 0x2261 1 [ra]) (limit : ra.toNat < memoryLimit Slot.Mem)
    (safe : SafeReturn ra) (a : CStringAt s (gpr s 7) xs) (b : CStringAt s (gpr s 6) ys)
    (left : (gpr s 7).toNat + xs.length + 9 ≤ (stackPtr s).toNat)
    (right : (gpr s 6).toNat + ys.length + 9 ≤ (stackPtr s).toNat)
    (room : Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat) (away : HighLines.SafePC ra) :
    ∃ u, Passage s u ∧ ReadyToStep u ∧ u.RIP = ra ∧ stackPtr u = stackPtr s + 8 ∧
      Kept s u ∧ gpr u 0 = boolWord (equal xs ys) ∧
      Binary.Change s u ((stackPtr s).toNat - 8) (stackPtr s).toNat := by
  by_cases guard : Guard
  · obtain ⟨u,path,result⟩ := guard.1 entry limit safe a b left right room away
    exact ⟨u,.fixed path,result⟩
  · obtain ⟨u,path,result⟩ := ordinary entry limit safe a b left right
    exact ⟨u,⟨path,fun h => (guard h).elim⟩,result⟩

private theorem checkedSize (ordinary : HighLines.SizeWalk) {ra : Word}
    (entry : Saved s 0x229e 7 [ra]) (limit : ra.toNat < memoryLimit Slot.Mem)
    (safe : SafeReturn ra) (src : CStringAt s (gpr s 7) xs)
    (low : (gpr s 7).toNat + xs.length + 57 ≤ (stackPtr s).toNat)
    (pos : 0 < (dword s 6).toNat) (write : DataWritable s (gpr s 2) 4)
    (high : (stackPtr s).toNat + 8 ≤ (gpr s 2).toNat)
    (room : Launch.Machine.srcEnd + 56 ≤ (stackPtr s).toNat) (away : HighLines.SafePC ra) :
    ∃ u, Passage s u ∧ SizeReturn s u ra (sizeOfField xs (dword s 6).toNat) := by
  by_cases guard : Guard
  · obtain ⟨u,path,result⟩ := guard.2 entry limit safe src low pos write high room away
    exact ⟨u,.fixed path,result⟩
  · obtain ⟨u,path,result⟩ := ordinary entry limit safe src low pos write high
    exact ⟨u,⟨path,fun h => (guard h).elim⟩,result⟩

theorem equalFromCert (eqWalk : HighLines.EqualWalk) (p : FrameAt s i) (push : Pushed s t 0x2261 (pcAt j))
    (cert : CertStep s t) (safe : SafeReturn (pcAt j))
    (limit : (pcAt j).toNat < 0x100100000) (lhs : CStringAt s (gpr s 7) xs)
    (rhs : CStringAt s (gpr s 6) ys)
    (left : (gpr s 7).toNat + xs.length + 1 ≤ globalEnd)
    (right : (gpr s 6).toNat + ys.length + 1 ≤ globalEnd)
    (away : ProtectedOffset j := by decide) :
    ∃ u, LocalPath s u j 0 ∧ Kept s u ∧ gpr u 0 = boolWord (equal xs ys) := by
  obtain ⟨q,_,_,dist⟩ := p.point.push push
  have entry : Saved t 0x2261 1 [pcAt j] :=
    ⟨q.mapped,q.wide,q.ready,q.rip,q.bank.free.fewer (by decide),q.bank.used⟩
  have ch := Binary.store push.mem (Nat.le_trans p.point.bank.room.low MemoryLayout.limit_le)
  rw [← push.sp] at ch
  have top := q.high
  have bound := Nat.le_of_lt (stackPtr t).isLt
  have a := moveString lhs ch left q.top bound
  have b := moveString rhs ch right q.top bound
  obtain ⟨u,walk,ready,ip,sp,kept,out,delta⟩ := checkedEqual eqWalk entry
    (Nat.lt_of_lt_of_le limit q.wide) safe (by rw [push.keep 7 (by decide)]; exact a)
    (by rw [push.keep 6 (by decide)]; exact b)
    (by rw [push.keep 7 (by decide)]; omega) (by rw [push.keep 6 (by decide)]; omega)
    (by change globalEnd + 8 ≤ _; omega) away
  have full : Binary.Change s u globalEnd (stackPtr s).toNat :=
    (ch.expand q.top (by change (stackPtr t).toNat + 8 ≤ _; omega)).then
      (delta.expand (by omega) (by omega))
  have k := thenKept (singleKept push.keep) kept
  have here : At u j := ⟨p.point.toFrame.next full (by decide),ready,q.wide,ip⟩
  have rsp : stackPtr u = stackPtr s := by rw [sp,push.sp,pushAddr,BitVec.sub_add_cancel]
  have body := CertWalk.forget (zone := SiteScope.all) walk.cert
  exact ⟨u,⟨⟨(walk_one push.step).join body,p.next here full (by decide) rsp (k 5 (by decide)),
    rsp,k 5 (by decide),full⟩,
    (Passage.fixed (HighLines.stackStep cert push.rip ch q.top)).join walk⟩,k,out⟩

theorem sizeFromCert (sizeWalk : HighLines.SizeWalk) (p : FrameAt s i) (push : Pushed s t 0x229e (pcAt j))
    (cert : CertStep s t) (safe : SafeReturn (pcAt j))
    (limit : (pcAt j).toNat < 0x100100000) (src : CStringAt s (gpr s 7) xs)
    (fit : (gpr s 7).toNat + xs.length + 1 ≤ globalEnd)
    (pos : 0 < (dword s 6).toNat)
    (off : Nat) (addr : gpr s 2 = slotAddr s off) (place : off = 76 ∨ off = 80 := by decide)
    (away : ProtectedOffset j := by decide) :
    ∃ u, MeasuredFieldCert s u j off (sizeOfField xs (dword s 6).toNat) := by
  obtain ⟨q,_,_,dist⟩ := p.point.push push
  have entry : Saved t 0x229e 7 [pcAt j] :=
    ⟨q.mapped,q.wide,q.ready,q.rip,q.bank.free.fewer (by decide),q.bank.used⟩
  have ch := Binary.store push.mem (Nat.le_trans p.point.bank.room.low MemoryLayout.limit_le)
  rw [← push.sp] at ch
  have top := q.high
  have bound := Nat.le_of_lt (stackPtr t).isLt
  have a := moveString src ch fit q.top bound
  have cell := p.addr off (by omega)
  have cap := p.high
  have ptr : gpr t 2 = slotAddr s off := (push.keep 2 (by decide)).trans addr
  have w := ch.write (p.write off 4 (by decide) (by omega) (by omega))
  have radix : dword t 6 = dword s 6 := by rw [dword,push.keep 6 (by decide)]; rfl
  obtain ⟨u,walk,r⟩ := checkedSize sizeWalk entry (Nat.lt_of_lt_of_le limit q.wide) safe
    (by rw [push.keep 7 (by decide)]; exact a) (by rw [push.keep 7 (by decide)]; omega)
    (by rw [radix]; exact pos) (by rw [ptr]; exact w) (by rw [ptr]; omega)
    (by change globalEnd + 56 ≤ _; omega) away
  rw [radix] at r
  obtain ⟨v,d,store⟩ := r.patch
  rw [ptr] at store
  have scratch : Binary.Change s v globalEnd (stackPtr s).toNat :=
    (ch.expand q.top (by change (stackPtr t).toNat + 8 ≤ _; omega)).then
      (d.expand (by omega) (by omega))
  have write := store.change (d.write w)
  have full : Binary.Change s u globalEnd ((stackPtr s).toNat+24) :=
    (scratch.expand (Nat.le_refl _) (by omega)).then (write.expand (by omega) (by omega))
  have k := thenKept (singleKept push.keep) r.saved
  have here : At u j := ⟨p.point.toFrame.next full (by decide),r.ready,q.wide,r.target⟩
  have rsp : stackPtr u = stackPtr s := by rw [r.sp,push.sp,pushAddr,BitVec.sub_add_cancel]
  refine ⟨u,⟨⟨(walk_one push.step).join r.walk,p.next here full (by decide) rsp (k 5 (by decide)),
    rsp,k 5 (by decide),full⟩,
    (Passage.fixed (HighLines.stackStep cert push.rip ch q.top)).join walk⟩,k,?_,by rw [dword,r.eax,Http.Cpu.low32],?_⟩
  · have out := p.addr 88 (by decide)
    have same : slotAddr u 88 = slotAddr s 88 := by rw [slotAddr,k 5 (by decide)]; rfl
    rw [slot64,same,loadBefore write _ _ (by change (slotAddr s 88).toNat + 8 ≤ _; omega)
      (Nat.le_of_lt (slotAddr s off).isLt),
      loadAbove scratch _ _ (by omega) (by change (slotAddr s 88).toNat + 8 ≤ _; omega)]
    rfl
  · intro n eq
    rw [eq] at store
    rw [slot32,slotAddr,k 5 (by decide)]
    exact store.2

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp

import Harness.Proofs.ScheduledSeries

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Low Startup Startup.Window Low.Transfer Low.Dispatch Low.Trap Low.Sched
open Low.Exchange
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Window Frames Waits Single HoldsBytes actor fd baseLow sampleAt sent taken Tape)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart)
open _root_.JobChannel.HTTPS.Agent.Low (used)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

private theorem candidate_self_hit (a : Slot) : candidate (some a) 15 = a := by
  have all : ∀ x : Slot, candidate (some x) 15 = x := by decide +kernel
  exact all a

private theorem candidate_self_miss (a : Slot) (j : Nat) (hj : j < 15) :
    candidate (some a) j ≠ a := by
  have all : ∀ x : Slot, ∀ t : Slot, t.val < 15 → candidate (some x) t.val ≠ x := by decide +kernel
  exact all a ⟨j, by omega⟩ hj

private theorem selfPlan {r : KernelRun} {k : Nat} (a : Slot)
    (stateA : D r k (field a 688) 32 = 1)
    (others : ∀ s : Slot, s ≠ a → D r k (field s 688) 32 ≠ 1 ∧ D r k (field s 688) 32 ≠ 2) :
    Plan r k (some a) 15 a none := by
  refine ⟨by decide, candidate_self_hit a, ?_, stateA⟩
  intro j hj
  have hs := others (candidate (some a) j) (candidate_self_miss a j hj)
  exact ⟨hs.1, fun blk => absurd blk hs.2⟩

structure WriteEntry (r : KernelRun) (k n0 : Nat) (d : Harness.Pipe)
    (oldFpu : Option Slot) (liveW : Present) (bufW askedW : Word) (data : List UInt8) : Prop where
  reached : Reached r (k+n0) (c6iMetalLayout.slotPml4 (actor d true)) 0x207070
  bank : Bank r (k+n0)
  userRspWr : Writable (M r (k+n0)) userRspAddr 8
  highBank : HighBank r (k+n0)
  mapped : Direct.Mapped r (k+n0) (c6iMetalLayout.slotPml4 (actor d true))
  sysretHW : SysretHW (stage r (k+n0))
  window : Window r k n0 d
  wireW : PipeMapped (M r (k+n0)) d true
  bulkW : BulkRow (actor d true) (M r (k+n0))
  sparseW : Sparse (homeOf (actor d true)) liveW (M r (k+n0))
  spanW : Span liveW bufW.toNat data.length
  srcBytes : HoldsBytes (M r (k+n0)) (userAt (homeOf (actor d true)) bufW) data
  roots : Roots r (k+n0) (some (actor d true))
  owner : D r (k+n0) 0x20d1f8 32 = key oldFpu
  stateW : D r (k+n0) (field (actor d true) 688) 32 = 1
  otherSlots : ∀ s : Slot, s ≠ actor d true →
    D r (k+n0) (field s 688) 32 ≠ 1 ∧ D r (k+n0) (field s 688) 32 ≠ 2
  modeW : D r (k+n0) (field (actor d true) 716) 32 = 0
  writerRip : (reg (stage r (k+n0)) 1).toNat < 2^47
  reqNr : reg (stage r (k+n0)) 0 = 1
  reqFd : reg (stage r (k+n0)) 7 = num (fd d true).val
  reqBuf : reg (stage r (k+n0)) 6 = bufW
  reqCount : reg (stage r (k+n0)) 2 = askedW
  askedPos : askedW ≠ 0
  askedLen : amount askedW = data.length
  hasRoom : used r (k+n0) d + data.length ≤ 4096
  readerAlive : (sampleAt r (k+n0) d).buffer.reader = true

structure WriteResult (r : KernelRun) (k n0 pub t2 : Nat) (d : Harness.Pipe)
    (data : List UInt8) : Prop where
  cuts : n0 ≤ pub ∧ pub < t2
  covered : r.Covered (k+t2)
  quiet : ∀ j, k + n0 ≤ j → j < k + t2 → NoIssue r j
  cpl3 : (stage r (k+t2)).CPL = 3
  cr3 : (stage r (k+t2)).CR3 = c6iMetalLayout.slotPml4 (actor d true)
  rip : (stage r (k+t2)).RIP = reg (stage r (k+n0)) 1
  rsp : reg (stage r (k+t2)) 4 = reg (stage r (k+n0)) 4
  rax : reg (stage r (k+t2)) 0 = num data.length
  rdx : reg (stage r (k+t2)) 2 = reg (stage r (k+n0)) 2
  rbx : reg (stage r (k+t2)) 3 = reg (stage r (k+n0)) 3
  rbp : reg (stage r (k+t2)) 5 = reg (stage r (k+n0)) 5
  rsi : reg (stage r (k+t2)) 6 = reg (stage r (k+n0)) 6
  rdi : reg (stage r (k+t2)) 7 = reg (stage r (k+n0)) 7
  r8 : reg (stage r (k+t2)) 8 = reg (stage r (k+n0)) 8
  r9 : reg (stage r (k+t2)) 9 = reg (stage r (k+n0)) 9
  r10 : reg (stage r (k+t2)) 10 = reg (stage r (k+n0)) 10
  r12 : reg (stage r (k+t2)) 12 = reg (stage r (k+n0)) 12
  r13 : reg (stage r (k+t2)) 13 = reg (stage r (k+n0)) 13
  r14 : reg (stage r (k+t2)) 14 = reg (stage r (k+n0)) 14
  r15 : reg (stage r (k+t2)) 15 = reg (stage r (k+n0)) 15
  flatCS : FlatCode64 (stage r (k+t2)).CS
  posLen : 0 < data.length
  capLen : data.length ≤ 4096
  highPreserved : High (M r (k+t2)) (M r (k+n0))
  single : Single r k n0 pub t2 (.send d data)
  window : Window r k t2 d

theorem scheduledPipeWrite {r : KernelRun} {k n0 : Nat} {d : Harness.Pipe}
    {oldFpu : Option Slot} {liveW : Present} {bufW askedW : Word} {data : List UInt8}
    (o : Ordinary r) (hw : Hardware r)
    (e : WriteEntry r k n0 d oldFpu liveW bufW askedW data) :
    ∃ pub t2, WriteResult r k n0 pub t2 d data := by
  let writer := actor d true
  have offTablesTrap : ∀ x : Word, TableBytes c6iMetalLayout x → ¬ TrapEntryMask x :=
    fun x hx hm => TrapEntryMask.offRemote hm (.inl hx)
  have offPipeTrap : ∀ x : Word, 0x212960 ≤ x.toNat → x.toNat < 0x62a980 → ¬ TrapEntryMask x :=
    fun x _ h2 hm => TrapEntryMask.offLow hm h2
  have offProcTrap : ∀ x : Word, 0x20d1f0 ≤ x.toNat → x.toNat < 0x210b10 → ¬ TrapEntryMask x :=
    fun x _ h2 hm => TrapEntryMask.offLow hm (by omega)
  obtain ⟨ent1, flE1, rdiE1, rspE1, wordsE1, _⟩ :=
    syscallEntry o e.reached e.userRspWr (bankStackBacked e.bank)
  have bankE1 : Bank r (k+(n0+27)) := by
    rw [show k + (n0 + 27) = k + n0 + 27 by omega]; exact bankFlow e.bank flE1 offTablesTrap
  have highBankE1 : HighBank r (k+(n0+27)) := by
    rw [show k + (n0 + 27) = k + n0 + 27 by omega]; exact e.highBank.flow flE1 offTablesTrap
  have mapE1 : Direct.Mapped r (k+(n0+27)) (c6iMetalLayout.slotPml4 writer) := by
    rw [show k + (n0 + 27) = k + n0 + 27 by omega]; exact flE1.mapped e.mapped offTablesTrap
  have wE1 : Window r k (n0+27) d :=
    flowWindowGeneral (by simpa [Nat.add_assoc] using flE1) offPipeTrap e.window
  have wtE1 : Waits r k n0 (n0+27) :=
    flowWaitsGeneral (by simpa [Nat.add_assoc] using flE1) offPipeTrap e.window.frames
  have flE1Eq (a0 : Word) (nb : Nat) (hlo : 0x20d1f0 ≤ a0.toNat) (hhi : a0.toNat + nb / 8 ≤ 0x210b10) :
      D r (k+(n0+27)) a0 nb = D r (k+n0) a0 nb := by
    apply memLoad_congr; intro j hj
    have ba := Pipes.small_add (a := a0) (i := j) (by omega)
    simp only [memByte, PhysicalMemory.read]
    rw [show k + (n0 + 27) = k + n0 + 27 by omega]
    exact congrArg (fun o : Option UInt8 => o.getD 0)
      (flE1.frame _ (.inl (by omega)) (offProcTrap _ (by omega) (by omega)))
  have wireWE1 : PipeMapped (M r (k+(n0+27))) d true := by
    refine mappedAgree e.wireW (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
    · have ha := descriptorAt_in_fds d true j hj; unfold area at ha; rw [fieldNat _ (by decide)] at ha
      rw [show k + (n0 + 27) = k + n0 + 27 by omega]
      exact flE1.frame _ (.inl (by omega)) (offProcTrap _ (by omega) (by omega))
    · have ho := openAt_in_files d true j hj
      rw [show k + (n0 + 27) = k + n0 + 27 by omega]
      exact flE1.frame _ (.inl (by omega)) (fun hm => TrapEntryMask.offLow hm (by omega))
    · have hp := peerAt_bounds d true hj
      rw [show k + (n0 + 27) = k + n0 + 27 by omega]
      exact flE1.frame _ (.inl (by omega)) (fun hm => TrapEntryMask.offLow hm (by omega))
  have bulkWE1 : BulkRow writer (M r (k+(n0+27))) :=
    bulkRowAgree e.bulkW fun x h1 h2 => by
      rw [show k + (n0 + 27) = k + n0 + 27 by omega]
      exact flE1.frame x (.inl (by omega)) (fun hm => hm.elim (fun hs => by have := hs.1; omega) (fun hu => by omega))
  have sparseWE1 : Sparse (homeOf writer) liveW (M r (k+(n0+27))) :=
    sparseOfTables e.sparseW fun x hx => by
      rw [show k + (n0 + 27) = k + n0 + 27 by omega]
      exact flE1.frame x (.inr (.inl hx)) (offTablesTrap x hx)
  have srcBytesE1 : HoldsBytes (M r (k+(n0+27))) (userAt (homeOf writer) bufW) data := by
    intro j hj
    obtain ⟨hlo, hval⟩ := e.srcBytes j hj
    refine ⟨hlo, ?_⟩
    rw [show k + (n0 + 27) = k + n0 + 27 by omega,
      flE1.frame _ (.inr (.inr hlo)) (fun hm => TrapEntryMask.offRemote hm (.inr hlo))]
    exact hval
  have tfE1 (j : Nat) (hj : j < 22) :
      D r (k+(n0+27)) (kstackTf + num (8 * j)) 64 = (entryTf r (k+n0))[j]'(by simp [entryTf]; exact hj) := by
    have c := wordsGet wordsE1 (by simp [entryTf]; decide) (show j < (entryTf r (k+n0)).length by simp [entryTf]; exact hj)
    rw [show k + (n0 + 27) = k + n0 + 27 by omega]
    exact c.value
  have routeWE1 : decision r (k+(n0+27)) d true askedW = .copy data.length := by
    have hEqU : used r (k+(n0+27)) d = used r (k+n0) d := by
      unfold used sampleAt Pipes.sample Harness.Ring.used; dsimp only
      have hcv := Pipes.countVal d; have bd := baseLow d; have hlo : 0x212960 ≤ (Pipes.base d).toNat := by cases d <;> decide
      exact congrArg UInt32.toNat (Pipes.word_congr fun j hj => by
        have ba := Pipes.small_add (a := Pipes.base d + 16) (i := j) (by omega)
        rw [show k + (n0 + 27) = k + n0 + 27 by omega]
        exact congrArg (fun o : Option UInt8 => o.getD 0) (flE1.frame _ (.inl (by omega)) (offPipeTrap _ (by omega) (by omega))))
    have hEqR : (sampleAt r (k+(n0+27)) d).buffer.reader = true := by
      have eqR : (sampleAt r (k+(n0+27)) d).buffer.reader = (sampleAt r (k+n0) d).buffer.reader := by
        unfold sampleAt Pipes.sample Harness.Ring.reader; dsimp only
        have bd := baseLow d; have hlo : 0x212960 ≤ (Pipes.base d).toNat := by cases d <;> decide
        have h4 : (Pipes.base d + 4).toNat = (Pipes.base d).toNat + 4 :=
          Pipes.small_add (a := Pipes.base d) (i := 4) (by omega)
        exact congrArg (· != 0) (Pipes.word_congr fun j hj => by
          have ba := Pipes.small_add (a := Pipes.base d + 4) (i := j) (by omega)
          rw [show k + (n0 + 27) = k + n0 + 27 by omega]
          exact congrArg (fun o : Option UInt8 => o.getD 0) (flE1.frame _ (.inl (by omega)) (offPipeTrap _ (by omega) (by omega))))
      exact eqR.trans e.readerAlive
    have hFit : (sampleAt r (k+(n0+27)) d).buffer.used + data.length ≤ 4096 := by
      change used r (k+(n0+27)) d + data.length ≤ 4096
      rw [hEqU]; exact e.hasRoom
    unfold decision choose
    dsimp only
    simp only [↓reduceIte, hEqR, e.askedPos, e.askedLen, hFit]
  let uW := afterWrite (n0 + 27 + 156) (copyCost bufW data.length)
  let pub := logSend uW data.length
  let m1 := pub + 20
  obtain ⟨posLen, capLen, entD1, wD1, singW, flD1raw, rdiD1, rspD1, raxWD1, stWD1, copiedWD1⟩ :=
    dispatchWriteComplete (data := data) o
      (by simpa [Nat.add_assoc] using ent1) wE1 wireWE1
      (by simpa [Nat.add_assoc] using rdiE1)
      ⟨bankCurSlotBacked bankE1, curSlot_of_key writer ((flE1Eq 0x20d1f0 32 (by decide) (by decide)).trans e.roots.current)⟩
      (bankTfBacked bankE1) (bankProcTfWritable bankE1 writer)
      ⟨(bankStateWritable bankE1 writer).toBacked, by rw [stateAddr_eq_field writer]; exact (flE1Eq _ 32 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)).trans e.stateW⟩
      (by rw [show k + (n0 + 27) = k + n0 + 27 by omega, rspE1]; decide)
      ((tfE1 14 (by decide)).trans e.reqNr)
      ((tfE1 9 (by decide)).trans e.reqFd)
      ((tfE1 10 (by decide)).trans e.reqBuf)
      ((tfE1 11 (by decide)).trans e.reqCount)
      routeWE1 mapE1 bulkWE1 sparseWE1 e.spanW srcBytesE1
  have flD1 : Flow r (k+(n0+27)) (k+m1) (DispatchWriteMask 0x123ff48 writer d) := by
    rw [show k + (n0 + 27) = k + n0 + 27 by omega, rspE1] at flD1raw; exact flD1raw
  have rspD1' : reg (stage r (k+m1)) 4 = 0x123ff48 := by
    rw [show k + (n0 + 27) = k + n0 + 27 by omega, rspE1] at rspD1; exact rspD1
  have offTablesD1 : ∀ x : Word, TableBytes c6iMetalLayout x → ¬ DispatchWriteMask 0x123ff48 writer d x := by
    rintro x hx ((hs | hp) | hr)
    · have := hs.2; have := tableBytes_bounds hx; have : (0x123ff48 : Word).toNat = 0x123ff48 := rfl; omega
    · exact hp.offRemote (.inl hx)
    · have := region_disjoint_low hr; have := tableBytes_bounds hx; omega
  have bankD1 : Bank r (k+m1) := bankFlow bankE1 flD1 offTablesD1
  have flT1a : Flow r (k+n0) (k+m1) (fun x => TrapEntryMask x ∨ DispatchWriteMask 0x123ff48 writer d x) :=
    (by simpa [Nat.add_assoc] using flE1 : Flow r (k+n0) (k+(n0+27)) TrapEntryMask).join flD1
  have offOtherD1 (a0 : Word) (nb : Nat)
      (hlo : 0x20d1f0 ≤ a0.toNat) (hhi : a0.toNat + nb / 8 ≤ 0x210b10)
      (hdisj : a0.toNat + nb / 8 ≤ (tfBase writer).toNat ∨ (tfBase writer).toNat + 180 ≤ a0.toNat) :
      D r (k+m1) a0 nb = D r (k+n0) a0 nb := by
    apply memLoad_congr; intro j hj
    have ba := Pipes.small_add (a := a0) (i := j) (by omega)
    simp only [memByte, PhysicalMemory.read]
    exact congrArg (fun o : Option UInt8 => o.getD 0) (flT1a.frame _ (.inl (by omega)) (by
      rintro (ht | ((hs | hp) | hr))
      · exact offProcTrap _ (by omega) (by omega) ht
      · have := hs.1; omega
      · have h1 := hp.1; have h2 := hp.2; omega
      · have := region_disjoint_low hr; omega))
  have slotDisjW (s : Slot) (hne : s ≠ writer) (off nb : Nat) (hhi : off + nb / 8 ≤ 912) :
      (field s off).toNat + nb / 8 ≤ (tfBase writer).toNat ∨
      (tfBase writer).toNat + 180 ≤ (field s off).toNat := by
    have hf := fieldNat s (show off ≤ 912 by omega)
    have htf := tfBase_val writer
    have hneVal : s.val ≠ writer.val := fun eq => hne (Fin.ext eq)
    omega
  have rootsD1 : Roots r (k+m1) (some writer) := by
    refine ⟨(offOtherD1 0x20d1f0 32 (by decide) (by decide) (.inl (by have := tfBase_val writer; have : (0x20d1f0 : Word).toNat = 0x20d1f0 := rfl; omega))).trans e.roots.current,
      (offOtherD1 (field writer 728) 64 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)
        (.inr (by rw [fieldNat _ (by decide), tfBase_val]; omega))).trans e.roots.prev,
      (offOtherD1 (field 0 728) 64 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)
        (by rw [fieldNat _ (by decide), tfBase_val]; by_cases h0 : writer.val = 0 <;> omega)).trans e.roots.service⟩
  have ownerD1 : D r (k+m1) 0x20d1f8 32 = key oldFpu :=
    (offOtherD1 0x20d1f8 32 (by decide) (by decide) (.inl (by have := tfBase_val writer; have : (0x20d1f8 : Word).toNat = 0x20d1f8 := rfl; omega))).trans e.owner
  have stateWD1 : D r (k+m1) (field writer 688) 32 = 1 := by
    rw [←stateAddr_eq_field writer]; exact stWD1
  have modeWD1 : D r (k+m1) (field writer 716) 32 = 0 :=
    (offOtherD1 _ 32 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)
      (.inr (by rw [fieldNat _ (by decide), tfBase_val]; omega))).trans e.modeW
  have othersD1 : ∀ s : Slot, s ≠ writer →
      D r (k+m1) (field s 688) 32 ≠ 1 ∧ D r (k+m1) (field s 688) 32 ≠ 2 := fun s hne => by
    rw [offOtherD1 _ 32 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)
      (slotDisjW s hne 688 32 (by decide))]
    exact e.otherSlots s hne
  have hereD1 : Here r (k+m1) (rootOf (some writer)) 0x201f30 := ⟨entD1.dest, bankD1⟩
  have topD1 : Contains (M r (k+m1)) 0x123ff48 0x2070b2 := by
    have := entD1.stack.words.first; rwa [rspD1'] at this
  obtain ⟨l1Abs, load1⟩ := scheduleAndLoad o hw hereD1 rspD1' room_kstack topD1 (by decide)
    rdiD1 dest_kstack rootsD1 ownerD1 rootsD1.prev (selfPlan writer stateWD1 othersD1)
  obtain ⟨dL1, hdL1⟩ := Nat.exists_eq_add_of_le load1.trail.order
  let l1 := m1 + dL1
  have hl1Abs : l1Abs = k + l1 := by omega
  subst hl1Abs
  have jmp1 := syscallReturnJmp o load1.atEnd.dest
  have rspJ1 : reg (stage r (k+l1+1)) 4 = kstackTf :=
    (jmp1.regs 4).trans (load1.ptr.trans (by decide))
  have raxJ1 : reg (stage r (k+l1+1)) 0 = 0 := by
    have hm : reg (stage r (k+l1)) 0 = _ := load1.mode
    rw [jmp1.regs 0, hm, modeWD1]; rfl
  have bankJ1 : Bank r (k+l1+1) := load1.atEnd.bank.same jmp1.below jmp1.high.ram
  have keptT1 : KeptControls (stage r (k+n0)) (stage r (k+l1+1)) :=
    ((KeptControls.ofFixed flT1a.fixed).trans load1.trail.ctrl).trans (KeptControls.ofFixed jmp1.high.fixed)
  have hwJ1 : SysretHW (stage r (k+l1+1)) := sysretHWOfKept e.sysretHW keptT1
  have tfW_J1 (j : Nat) (hj : j < 22) :
      memLoad (r.state (k+l1+1)).cpu.external (kstackTf + num (8 * j)) 64 =
      if j = 14 then num data.length else (entryTf r (k+n0))[j]'(by simp [entryTf]; exact hj) := by
    have h1 : D r (k+l1+1) (kstackTf + num (8 * j)) 64 = D r (k+l1) (kstackTf + num (8 * j)) 64 := by
      apply memLoad_congr; intro b hb
      have hk : kstackTf.toNat = 0x123ff50 := rfl
      have hpos : (kstackTf + num (8 * j)).toNat = 0x123ff50 + 8 * j := by
        unfold num; rw [Pipes.small_add (by omega), hk]
      have ba := Pipes.small_add (a := kstackTf + num (8 * j)) (i := b) (by omega)
      simp only [memByte, PhysicalMemory.read]
      rw [jmp1.below _ (by omega)]
    have h2 : D r (k+l1) (kstackTf + num (8 * j)) 64 = D r (k+m1) (row writer j) 64 := by
      have hi := load1.entryImage j hj
      simpa [plus, num] using hi
    change D r (k+l1+1) (kstackTf + num (8 * j)) 64 = _
    rw [h1, h2, ←tfWord_eq_row writer hj]
    by_cases h14 : j = 14
    · subst h14; rw [ite_eq_left rfl]; exact raxWD1
    · rw [ite_eq_right h14]; exact (copiedWD1 j hj h14).trans (tfE1 j hj)
  obtain ⟨land1, ripT1, rspT1, raxT1, rbxT1, _, rdxT1, rsiT1, rdiT1, rbpT1, r8T1, r9T1, r10T1, _, r12T1, r13T1, r14T1, r15T1, _, _⟩ :=
    trapExitSysretq o jmp1.dest rspJ1 raxJ1 (bankStackBacked bankJ1) hwJ1
      (by rw [tfW_J1 18 (by decide)]; rfl)
      (by rw [tfW_J1 21 (by decide)]; rfl)
      (by rw [tfW_J1 17 (by decide)]; exact e.writerRip)
  let t2 := l1 + 32
  have ht2Eq : k + l1 + 1 + 31 = k + t2 := by omega
  have offRemoteT1a : ∀ x : Word, remoteByte x → ¬ (TrapEntryMask x ∨ DispatchWriteMask 0x123ff48 writer d x) := by
    rintro x hx (ht | ((hs | hp) | hr))
    · exact TrapEntryMask.offRemote ht hx
    · have := hs.2; have : (0x123ff48 : Word).toNat = 0x123ff48 := rfl
      rcases hx with htb | hhi
      · have := tableBytes_bounds htb; omega
      · omega
    · exact hp.offRemote hx
    · have := region_disjoint_low hr
      rcases hx with htb | hhi
      · have := tableBytes_bounds htb; omega
      · omega
  have highT2 : High (M r (k+t2)) (M r (k+n0)) := by
    intro x hx
    have h1 : (M r (k+t2))[x]? = (M r (k+l1+1))[x]? := by
      rw [←ht2Eq]; exact land1.frame x (.inr hx) id
    have h2 : (M r (k+l1+1))[x]? = (M r (k+l1))[x]? := jmp1.high.ram x hx
    have h3 : (M r (k+l1))[x]? = (M r (k+m1))[x]? := load1.preserves.untouched rfl x hx
    have h4 : (M r (k+m1))[x]? = (M r (k+n0))[x]? := flT1a.frame x (.inr hx) (offRemoteT1a x hx)
    exact ((h1.trans h2).trans h3).trans h4
  have offPriv : ∀ y, privateData y → y < 0x212960 ∨ 0x1200000 ≤ y := fun y hy => by
    rcases privateBounds hy with h1 | h2
    · exact .inr h1.1
    · exact .inl (by omega)
  have load1Priv : Trail r (k+m1) (k+l1) privateData :=
    load1.trail.widen fun y hy => by
      rcases possibleSchedule (room_kstack.weaken (by decide)) dest_kstack hy with hp | ⟨bad, _⟩
      · exact hp
      · cases bad
  have wL1 : Window r k l1 d := trailWindow load1Priv offPriv wD1
  have wtL1 : Waits r k m1 l1 := trailWaits load1Priv offPriv wD1.frames
  have wJ1 : Window r k (l1+1) d := wL1.move (t := l1+1) (by simpa [Nat.add_assoc] using jmp1.still)
  have wtJ1 : Waits r k l1 (l1+1) := Waits.plain wL1.frames (by simpa [Nat.add_assoc] using jmp1.still)
  have land1' : UserLanded r (k+(l1+1)) (k+t2) (c6iMetalLayout.slotPml4 writer) NoMask := by
    simpa [t2, rootOf, Nat.add_assoc] using land1
  have wT2 : Window r k t2 d := userLandedWindow land1' wJ1
  have wtTail : Waits r k m1 t2 :=
    (wtL1.trans wtJ1).trans (userLandedWaits land1' wJ1.frames)
  have singFull : Single r k n0 pub t2 (.send d data) :=
    ⟨(Single.prepend wtE1 singW).event, singW.tail.trans wtTail⟩
  have quietAll : ∀ j, k + n0 ≤ j → j < k + t2 → NoIssue r j := by
    intro j hlo hhi
    by_cases h1 : j < k + m1
    · exact flT1a.quiet j hlo h1
    · by_cases h2 : j < k + l1
      · exact load1.trail.quiet j (by omega) h2
      · by_cases h3 : j < k + (l1 + 1)
        · have hj : j = k + l1 := by omega
          subst hj; exact jmp1.quiet
        · exact land1'.quiet j (by omega) hhi
  refine ⟨pub, t2, ⟨singFull.event.order, by unfold m1 at *; omega⟩, land1'.covered, quietAll,
    by rw [←ht2Eq]; exact land1.cpl3,
    by rw [←ht2Eq]; exact land1.cr3,
    by rw [←ht2Eq, ripT1]; exact tfW_J1 17 (by decide),
    by rw [←ht2Eq, rspT1]; exact tfW_J1 20 (by decide),
    by rw [←ht2Eq, raxT1]; exact tfW_J1 14 (by decide),
    by rw [←ht2Eq, rdxT1]; exact tfW_J1 11 (by decide),
    by rw [←ht2Eq, rbxT1]; exact tfW_J1 13 (by decide),
    by rw [←ht2Eq, rbpT1]; exact tfW_J1 8 (by decide),
    by rw [←ht2Eq, rsiT1]; exact tfW_J1 10 (by decide),
    by rw [←ht2Eq, rdiT1]; exact tfW_J1 9 (by decide),
    by rw [←ht2Eq, r8T1]; exact tfW_J1 7 (by decide),
    by rw [←ht2Eq, r9T1]; exact tfW_J1 6 (by decide),
    by rw [←ht2Eq, r10T1]; exact tfW_J1 5 (by decide),
    by rw [←ht2Eq, r12T1]; exact tfW_J1 3 (by decide),
    by rw [←ht2Eq, r13T1]; exact tfW_J1 2 (by decide),
    by rw [←ht2Eq, r14T1]; exact tfW_J1 1 (by decide),
    by rw [←ht2Eq, r15T1]; exact tfW_J1 0 (by decide),
    by rw [←ht2Eq]; exact land1.flatCS,
    posLen, capLen, highT2, singFull, wT2⟩

private theorem actor_write_eq_two {d : Harness.Pipe} (hwr : d.writes = true) :
    Pipes.actor d true = 2 := by
  cases d <;> simp_all [Harness.Pipe.writes, Pipes.actor]

private theorem fd_write_eq_pipe {d : Harness.Pipe} (hwr : d.writes = true) :
    (Pipes.fd d true).val = d.fd := by
  cases d <;> first | exact absurd hwr (by decide) | decide

theorem writeRegsKept {r : KernelRun} {k n0 pub t2 : Nat}
    {d : Harness.Pipe} {data : List UInt8}
    (wr : WriteResult r k n0 pub t2 d data) :
    ∀ j : BitVec 5, j.toNat < 16 → j ≠ 0 → j ≠ 1 → j ≠ 11 →
      Low.reg (Low.stage r (k+t2)) j = Low.reg (Low.stage r (k+n0)) j := by
  intro j hj h0 h1 h11
  have hval : j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨
      j.toNat = 7 ∨ j.toNat = 8 ∨ j.toNat = 9 ∨ j.toNat = 10 ∨ j.toNat = 12 ∨
      j.toNat = 13 ∨ j.toNat = 14 ∨ j.toNat = 15 := by
    have n0 : j.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq e)
    have n1 : j.toNat ≠ 1 := fun e => h1 (BitVec.eq_of_toNat_eq e)
    have n11 : j.toNat ≠ 11 := fun e => h11 (BitVec.eq_of_toNat_eq e)
    omega
  rcases hval with h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [show j = 2 from BitVec.eq_of_toNat_eq h]; exact wr.rdx
  · rw [show j = 3 from BitVec.eq_of_toNat_eq h]; exact wr.rbx
  · rw [show j = 4 from BitVec.eq_of_toNat_eq h]; exact wr.rsp
  · rw [show j = 5 from BitVec.eq_of_toNat_eq h]; exact wr.rbp
  · rw [show j = 6 from BitVec.eq_of_toNat_eq h]; exact wr.rsi
  · rw [show j = 7 from BitVec.eq_of_toNat_eq h]; exact wr.rdi
  · rw [show j = 8 from BitVec.eq_of_toNat_eq h]; exact wr.r8
  · rw [show j = 9 from BitVec.eq_of_toNat_eq h]; exact wr.r9
  · rw [show j = 10 from BitVec.eq_of_toNat_eq h]; exact wr.r10
  · rw [show j = 12 from BitVec.eq_of_toNat_eq h]; exact wr.r12
  · rw [show j = 13 from BitVec.eq_of_toNat_eq h]; exact wr.r13
  · rw [show j = 14 from BitVec.eq_of_toNat_eq h]; exact wr.r14
  · rw [show j = 15 from BitVec.eq_of_toNat_eq h]; exact wr.r15

private theorem copied_of_num_w {s : Core.CPU} {n : Nat}
    (pos : 0 < n) (cap : n ≤ 4096) (fit : n ≤ (JobChannel.Gate.gpr s 2).toNat) :
    JobChannel.CoreTransfer.copied s (Low.num n) = n := by
  unfold JobChannel.CoreTransfer.copied Low.num
  have h1 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hlt, ite_eq_left (by omega)]
  rw [h1, ite_eq_left ⟨by omega, by simpa using fit⟩]
  rfl

theorem writeCoreReturn {r : KernelRun} {k n0 pub t2 : Nat}
    {d : Harness.Pipe} {bufW : Word} {data : List UInt8} {log : Tape}
    {s t : Core.CPU}
    (hwr : d.writes = true)
    (wr : WriteResult r k n0 pub t2 d data)
    (tape : SingleTape log n0 pub t2 (.send d data))
    (spanS : Startup.Window.Span JobChannel.Controller.Slot2.pages bufW.toNat data.length)
    (srcBytes : HoldsBytes (M r (k+n0)) (userAt (homeOf (actor d true)) bufW) data)
    (regsS : ∀ j : BitVec 5, j.toNat < 16 → JobChannel.Gate.gpr s j = Low.reg (Low.stage r (k+n0)) j)
    (regsT : ∀ j : BitVec 5, j.toNat < 16 → JobChannel.Gate.gpr t j = Low.reg (Low.stage r (k+t2)) j)
    (ramS : s.external = Startup.Window.virtual Core.home JobChannel.Controller.Slot2.pages (M r (k+n0)))
    (ramT : t.external = Startup.Window.virtual Core.home JobChannel.Controller.Slot2.pages (M r (k+t2)))
    (reqFd : Low.reg (Low.stage r (k+n0)) 7 = Low.num (Pipes.fd d true).val)
    (reqBuf : Low.reg (Low.stage r (k+n0)) 6 = bufW)
    (reqCnt : (Low.reg (Low.stage r (k+n0)) 2).toNat = data.length)
    (hereT : JobChannel.CoreTransfer.Here t (JobChannel.CoreTransfer.sysOff d + 2))
    (hiRegs : ∀ j : BitVec 5, 16 ≤ j.toNat → JobChannel.Gate.gpr t j = JobChannel.Gate.gpr s j) :
    Core.Return d s t (Low.num data.length) data ∧
    Core.Contact log n0 t2 d data := by
  have hAct : Pipes.actor d true = 2 := actor_write_eq_two hwr
  have hHome : homeOf (Pipes.actor d true) = Core.home := by rw [hAct]; rfl
  have hBufS : JobChannel.Gate.gpr s 6 = bufW := (regsS 6 (by decide)).trans reqBuf
  have hCntS : (JobChannel.Gate.gpr s 2).toNat = data.length :=
    (congrArg BitVec.toNat (regsS 2 (by decide))).trans reqCnt
  have hResumes : JobChannel.CoreTransfer.Resumes d s t (Low.num data.length) := by
    refine ⟨hereT, (regsT 0 (by decide)).trans wr.rax, ?_⟩
    intro j hj
    by_cases hlt : j.toNat < 16
    · rw [regsT j hlt, regsS j hlt]
      apply writeRegsKept wr j hlt
      · intro e; apply hj; simp [e]
      · intro e; apply hj; simp [e]
      · intro e; apply hj; simp [e]
    · exact hiRegs j (by omega)
  have hSameRead : ∀ x : Word,
      X86.Machine.PhysicalMemory.read t.external x = X86.Machine.PhysicalMemory.read s.external x := by
    intro x
    rw [ramT, ramS]
    cases htr : (Startup.Window.view Core.home JobChannel.Controller.Slot2.pages).vaToPa x with
    | none => simp [X86.Machine.PhysicalMemory.read, htr]
    | some pa =>
      rw [Harness.Proofs.KernelSupport.LifterPaging.mapped_read _ htr, Harness.Proofs.KernelSupport.LifterPaging.mapped_read _ htr]
      obtain ⟨hxm, hpaEq⟩ := Startup.Window.translates.mp htr
      have hpaNat : pa.toNat = Core.home.data * 4096 + (x.toNat - Startup.Window.startVA) := by
        rw [←hpaEq]; exact Low.Transfer.userNat Core.home hxm
      have hbase : Core.home.data * 4096 = (c6iMetalLayout.slotBase 2).toNat :=
        (Low.Transfer.layouts 2).2.2.2.1
      have h232 : 2^32 ≤ (c6iMetalLayout.slotBase 2).toNat :=
        (by decide +kernel : ∀ s : Slot, 2^32 ≤ (c6iMetalLayout.slotBase s).toNat) 2
      have hlo := hxm.1
      exact wr.highPreserved pa (.inr (by omega))
  have hChange : JobChannel.Broker.Linked.Binary.Change s t 0 0 := by
    refine ⟨?_, fun x _ => hSameRead x⟩
    intro ty a n hAcc
    refine ⟨hAcc.1, fun i hi => ?_⟩
    change (X86.Machine.PhysicalMemory.read t.external (a + BitVec.ofNat 64 i)).isSome = true
    rw [hSameRead]; exact hAcc.2 i hi
  have hWB : JobChannel.Controller.Outbox.WriteBack d s t (Low.num data.length) :=
    ⟨hResumes, hChange⟩
  have hResSrc : JobChannel.CoreTransfer.Resident s.external (JobChannel.Gate.gpr s 6) data := by
    rw [hBufS, ramS]
    intro i hi
    have hmap := Startup.Window.reaches_byte Core.home spanS hi
    unfold JobChannel.CoreTransfer.bump
    rw [Harness.Proofs.KernelSupport.LifterPaging.mapped_read _ hmap]
    have hs := (srcBytes i hi).2
    simpa only [←hHome, userAt, Low.num] using hs
  have hOffer : Core.Offer d s (Low.num data.length) data := by
    refine ⟨(copied_of_num_w wr.posLen wr.capLen (by omega)).symm, fun _ => ?_⟩
    have hfd : (JobChannel.Gate.gpr s 7).toNat = d.fd := by
      rw [regsS 7 (by decide), reqFd, ←fd_write_eq_pipe hwr]
      unfold Low.num
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cases d <;> decide)]
    exact ⟨hfd, hCntS, wr.capLen, hResSrc⟩
  have hPacket : Core.packet d data = .send d data := by simp [Core.packet, hwr]
  have hContact : Core.Contact log n0 t2 d data :=
    singleContact (hPacket.symm ▸ wr.single) (hPacket.symm ▸ tape)
  exact ⟨Core.Return.send hwr hWB hOffer, hContact⟩

end JobChannel.HTTPS.Agent

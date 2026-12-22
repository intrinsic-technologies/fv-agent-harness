import Harness.Proofs.PipeFlow

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open X86Proofs.VM Loop
namespace Dispatch
open Startup Startup.Window Transfer
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above Area Region Window Frames Waits Single base baseLow sampleAt HoldsBytes actor process fd)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
variable {l u : Nat} {mem mem' : Ram} {sp ret tfPtr buf asked : Word}
variable {d : Harness.Pipe} {live : Present} {len : Nat}

def DispatchWriteMask (sp : Word) (slot : Fin 16) (d : Harness.Pipe) (x : Word) : Prop :=
  DispatchMask sp slot x ∨ Region d x

private theorem flowBacked {P : Word → Prop} (fl : Flow r k l P)
    (rd : Backed (r.state k).cpu.external a n) (hi : a.toNat + n ≤ 0x1600000) :
    Backed (r.state l).cpu.external a n := by
  refine ⟨rd.lo, rd.hi, fun j hj => ?_⟩
  have ba := Pipes.small_add (a := a) (i := j) (by omega)
  exact fl.live _ (.inl (by omega)) (rd.live j hj)

private theorem flowWritable {P : Word → Prop} (fl : Flow r k l P)
    (wr : Writable (r.state k).cpu.external a n) (hi : a.toNat + n ≤ 0x1600000) :
    Writable (r.state l).cpu.external a n :=
  ⟨flowBacked fl wr.toBacked hi, wr.safe⟩

private theorem flowMemLoadEq {P : Word → Prop} (fl : Flow r k l P)
    (hi : a.toNat + n / 8 ≤ 0x1600000)
    (off : ∀ j < n / 8, ¬ P (a + BitVec.ofNat 64 j)) :
    memLoad (r.state l).cpu.external a n = memLoad (r.state k).cpu.external a n := by
  apply memLoad_congr; intro j hj
  have ba := Pipes.small_add (a := a) (i := j) (by omega)
  simp only [memByte, PhysicalMemory.read]
  rw [fl.frame _ (.inl (by omega)) (off j hj)]

private theorem stackPart_mono {sp1 sp2 : Word} (le : sp1.toNat ≤ sp2.toNat) :
    ∀ x, StackPart sp1 x → StackPart sp2 x :=
  fun _ h => ⟨h.1, Nat.lt_of_lt_of_le h.2 le⟩

private theorem sub48Le (spLo : 0x1200000 ≤ sp.toNat) (spHi : sp.toNat ≤ 0x1600000) :
    (sp - 48).toNat + 8 ≤ sp.toNat ∧ (sp - 48).toNat ≤ (sp - 40).toNat := by
  have h48 : (sp - 48).toNat = sp.toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (by change 48 ≤ sp.toNat; omega)]; rfl
  have h40 : (sp - 40).toNat = sp.toNat - 40 := by
    rw [BitVec.toNat_sub_of_le (by change 40 ≤ sp.toNat; omega)]; rfl
  omega

private theorem flowSampleFields {P : Word → Prop} (fl : Flow r k l P)
    (off : ∀ x : Word, 0x212960 ≤ x.toNat → x.toNat < 0x1200000 → ¬ P x) :
    (sampleAt r l d).buffer.used = (sampleAt r k d).buffer.used ∧
    (sampleAt r l d).buffer.reader = (sampleAt r k d).buffer.reader ∧
    (sampleAt r l d).buffer.writer = (sampleAt r k d).buffer.writer ∧
    (∀ i < chunkMax, (sampleAt r l d).buffer.atIndex i = (sampleAt r k d).buffer.atIndex i) := by
  have hbase : 0x212960 ≤ (base d).toNat := by cases d <;> decide
  have bd := baseLow d
  have eqWord (a0 : Word) (hlo : 0x212960 ≤ a0.toNat) (hhi : a0.toNat + 4 ≤ 0x1200000) :
      ramReadU32 (r.state l).cpu.external a0 = ramReadU32 (r.state k).cpu.external a0 := by
    refine Pipes.word_congr fun j hj => ?_
    have ba := Pipes.small_add (a := a0) (i := j) (by omega)
    exact congrArg (fun o : Option UInt8 => o.getD 0)
      (fl.frame _ (.inl (by omega)) (off _ (by omega) (by omega)))
  have e4 := eqWord (base d + 4) (by cases d <;> decide) (by cases d <;> decide)
  have e8 := eqWord (base d + 8) (by cases d <;> decide) (by cases d <;> decide)
  have e16 := eqWord (base d + 16) (by cases d <;> decide) (by cases d <;> decide)
  refine ⟨congrArg UInt32.toNat e16, congrArg (· != 0) e4, congrArg (· != 0) e8, fun i hi => ?_⟩
  have cv := Pipes.cellVal d hi
  unfold chunkMax at hi
  exact congrArg (fun o : Option UInt8 => o.getD 0)
    (fl.frame _ (.inl (by omega)) (off _ (by omega) (by omega)))

private theorem flowDecision {P : Word → Prop} {wr : Bool} (fl : Flow r k l P)
    (off : ∀ x : Word, 0x212960 ≤ x.toNat → x.toNat < 0x1200000 → ¬ P x) :
    decision r l d wr asked = decision r k d wr asked := by
  obtain ⟨hu, hr, hw, _⟩ := flowSampleFields (d := d) fl off
  unfold decision
  simp only [hu, hr, hw]

private theorem flowPeek {P : Word → Prop} (fl : Flow r (k+n) (k+l) P)
    (wt : Waits r k n l)
    (off : ∀ x : Word, 0x212960 ≤ x.toNat → x.toNat < 0x1200000 → ¬ P x) (len : Nat) :
    (Pipes.current r k l d).peek len = (Pipes.current r k n d).peek len := by
  obtain ⟨_, _, _, ha⟩ := flowSampleFields (d := d) fl off
  unfold Harness.Ring.peek Harness.Ring.index Pipes.current Pipes.Journal.view
  rw [wt.same d]
  apply congrArg List.ofFn
  funext j
  exact ha _ (Nat.mod_lt _ (by decide))

private theorem flowHoldsBytes {P : Word → Prop} {who : Fin 16} {data : List UInt8}
    (fl : Flow r k l P) (h : HoldsBytes (r.state k).cpu.external (userAt (homeOf who) buf) data)
    (off : ∀ x : Word, remoteByte x → ¬ P x) :
    HoldsBytes (r.state l).cpu.external (userAt (homeOf who) buf) data := by
  intro i hi
  have ⟨hlo, hval⟩ := h i hi
  refine ⟨hlo, ?_⟩
  rw [fl.frame _ (.inr (.inr hlo)) (off _ (.inr hlo))]
  exact hval

private theorem singleAppend {evt : Pipes.Transfer} {t u v : Nat}
    (s : Single r k n t u evt) (w : Waits r k u v) : Single r k n t v evt :=
  ⟨s.event, s.tail.trans w⟩

private theorem len_ne_kBlock {n : Nat} (hle : n ≤ 4096) : num n ≠ kBlock := by
  intro eq
  have h := congrArg BitVec.toNat eq
  have h1 : (num n).toNat = n := by unfold num; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : kBlock.toNat = 0x4000000000000000 := by decide
  omega

theorem dispatchParkedRead (o : Ordinary r)
    (a : Entering r (k+n) root 0x200c70 ret 25)
    (w : Window r k n d)
    (wire : Mapped (r.state (k+n)).cpu.external d false)
    (rdi : reg (stage r (k+n)) 7 = tfPtr)
    (curSlot : Backed (r.state (k+n)).cpu.external curSlotAddr 4 ∧
      ramReadU32 (r.state (k+n)).cpu.external curSlotAddr = (actor d false).val.toUInt32)
    (src : TfBacked (r.state (k+n)).cpu.external tfPtr)
    (dst : ProcTfWritable (r.state (k+n)).cpu.external (actor d false))
    (stWr : Writable (r.state (k+n)).cpu.external (stateAddr (actor d false)) 4 ∧
      memLoad (r.state (k+n)).cpu.external (stateAddr (actor d false)) 32 = 1)
    (disj : (reg (stage r (k+n)) 4).toNat ≤ tfPtr.toNat)
    (tfNr : memLoad (r.state (k+n)).cpu.external (tfPtr + num (8 * 14)) 64 = 0)
    (tfFd : memLoad (r.state (k+n)).cpu.external (tfPtr + num (8 * 9)) 64 = num (fd d false).val)
    (tfAddr : memLoad (r.state (k+n)).cpu.external (tfPtr + num (8 * 10)) 64 = buf)
    (tfCount : memLoad (r.state (k+n)).cpu.external (tfPtr + num (8 * 11)) 64 = asked)
    (pos : asked ≠ 0)
    (empty : used r (k+n) d = 0)
    (writerAlive : (sampleAt r (k+n) d).buffer.writer = true) :
    let sp := reg (stage r (k+n)) 4
    let who := actor d false
    Entering r (k+(n+224)) root 0x201f30 ret 21 ∧
    Window r k (n+224) d ∧
    Waits r k n (n+224) ∧
    Flow r (k+n) (k+(n+224)) (DispatchMask sp who) ∧
    reg (stage r (k+(n+224))) 7 = tfPtr ∧
    reg (stage r (k+(n+224))) 4 = sp ∧
    memLoad (r.state (k+(n+224))).cpu.external (stateAddr who) 32 = 2 ∧
    (∀ i < 22, memLoad (r.state (k+(n+224))).cpu.external (tfWord who i) 64 =
      memLoad (r.state (k+n)).cpu.external (tfPtr + num (8 * i)) 64) := by
  dsimp only
  let sp := reg (stage r (k+n)) 4
  let who := actor d false
  have spLo : 0x1200000 ≤ sp.toNat := a.stack.words.first.lo
  have spHi : sp.toNat ≤ 0x1600000 := by
    have := a.stack.words.first.hi; change sp.toNat + 8 ≤ 0x1600000 at this; omega
  have sl := who.isLt
  have fb : (tfBase who).toNat = 0x20d410 + who.val * 0x390 := tfBase_val who
  have sb : (stateAddr who).toNat = 0x20d4c0 + who.val * 0x390 := stateAddr_val who
  have a25 : Entering r (k+n) root 0x200c70 ret (18 + 7) := a
  obtain ⟨ent135, sp135, rdi135, rbx135, _, r15_135, saved135, fl135, copied135⟩ :=
    dispatchEnter o a25 rdi curSlot src dst disj
  have fl135D : Flow r (k+n) (k+n+135) (DispatchMask sp who) := fl135.allow fun _ => TfMask.toDispatch
  have h48 := sub48Le spLo spHi
  have wire135 : Mapped (r.state (k+n+135)).cpu.external d false := flowMapped fl135D wire
  have offPipe135 : ∀ x : Word, 0x212960 ≤ x.toNat → x.toNat < 0x1200000 → ¬ DispatchMask sp who x := by
    rintro x h1 h2 (hs | hp)
    · have := hs.1; omega
    · have := hp.bounds; omega
  have wt135 : Waits r k n (n+135) :=
    flowWaits (by simpa [Nat.add_assoc] using fl135D) w.frames
  have w135 : Window r k (n+135) d :=
    flowWindow (by simpa [Nat.add_assoc] using fl135D) w
  have tfRd135 (i : Nat) (hi : i < 22) : Backed (r.state (k+n+135)).cpu.external (tfWord who i) 8 := by
    have wi := tfWord_val who hi
    exact flowBacked fl135D (dst i hi).toBacked (by omega)
  have ent135' : Entering r (k+n+135) root 0x208280 0x200cae (12 + pushes false) := ent135
  obtain ⟨sys156, keep156, ov156, hi156, fl156raw⟩ := doSyscallToPipe (d := d) (wr := false)
    (addr := buf) (asked := asked) o ent135' wire135 rdi135
    ⟨tfRd135 14 (by decide), (copied135 14 (by decide)).trans tfNr⟩
    ⟨tfRd135 9 (by decide), (copied135 9 (by decide)).trans tfFd⟩
    ⟨tfRd135 10 (by decide), (copied135 10 (by decide)).trans tfAddr⟩
    ⟨tfRd135 11 (by decide), (copied135 11 (by decide)).trans tfCount⟩
  have fl156 : Flow r (k+n+135) (k+n+156) (StackPart (sp - 48)) := by
    rwa [sp135] at fl156raw
  have fl156D : Flow r (k+(n+135)) (k+(n+156)) (DispatchMask (sp - 48) who) := by
    rw [show k + (n + 135) = k + n + 135 by omega, show k + (n + 156) = k + n + 156 by omega]
    exact fl156.allow fun _ => Or.inl
  have wt156 : Waits r k (n+135) (n+156) := flowWaits fl156D w135.frames
  have w156 : Window r k (n+156) d := flowWindow fl156D w135
  have flTo156D : Flow r (k+n) (k+n+156) (DispatchMask sp who) :=
    fl135D.trans (fl156.allow fun _ hs => .inl (stackPart_mono (sp1 := sp - 48) (sp2 := sp) (by omega) _ hs))
  obtain ⟨hu156, _, hw156, _⟩ := flowSampleFields (d := d) flTo156D offPipe135
  have empty156 : used r (k+n+156) d = 0 := hu156.trans empty
  have writer156 : (sampleAt r (k+n+156) d).buffer.writer = true := hw156.trans writerAlive
  have q208 := sys156.emptyRead o pos (by simpa [Nat.add_assoc] using w156.area) empty156
  have fl208raw := emptyReadFlow sys156 o pos (by simpa [Nat.add_assoc] using w156.area) empty156
  have sp156 : reg (stage r (k+n+156)) 4 = sp - 48 := (keep156 4 (by decide)).trans sp135
  have fl208 : Flow r (k+n+156) (k+n+208) (StackPart (sp - 48)) := by
    rwa [sp156] at fl208raw
  have fl135_208 : Flow r (k+n+135) (k+n+208) (StackPart (sp - 48)) := fl156.trans fl208
  have flTo208 : Flow r (k+n) (k+n+208) (DispatchMask sp who) :=
    fl135D.trans (fl135_208.allow fun _ hs => .inl (stackPart_mono (by omega) _ hs))
  have fl208D : Flow r (k+(n+156)) (k+(n+208)) (DispatchMask (sp - 48) who) := by
    rw [show k + (n + 156) = k + n + 156 by omega, show k + (n + 208) = k + n + 208 by omega]
    exact fl208.allow fun _ => Or.inl
  have wt208 : Waits r k (n+156) (n+208) := flowWaits fl208D w156.frames
  have w208 : Window r k (n+208) d := flowWindow fl208D w156
  have hDest208 : Reached r (k+n+208) root 0x200cae := q208.dest
  have r15_208 : reg (stage r (k+n+208)) 15 = num (who.val * 0x390) :=
    (q208.saved 15 (by decide) (by decide)).trans ((keep156 15 (by decide)).trans r15_135)
  have rbx208 : reg (stage r (k+n+208)) 3 = tfPtr :=
    (q208.saved 3 (by decide) (by decide)).trans ((keep156 3 (by decide)).trans rbx135)
  have rsp208 : reg (stage r (k+n+208)) 4 = sp - 40 := by
    rw [q208.ptr, sp156]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have rax208 : reg (stage r (k+n+208)) 0 = kBlock := by
    rw [q208.answer, writer156]; rfl
  have saved208 : Words (r.state (k+n+208)).cpu.external (sp - 40) (dispatchSaved r (k+n) ret) :=
    saved135.above (fun y ylo yhi => fl135_208.frame y (.inl yhi) (fun hs => by
      have := hs.2; change (sp - 40).toNat ≤ y.toNat at ylo; omega))
  have space208 : Space (r.state (k+n+208)).cpu.external (sp - 40) 16 := by
    have cell48 : Cell (r.state (k+n+135)).cpu.external (sp - 48) := by
      have := ent135.stack.words.first.toCell; rwa [sp135] at this
    have sp135Free : Space (r.state (k+n+135)).cpu.external (sp - 48) 19 := by
      have := ent135.stack.free; rwa [sp135] at this
    have c48 : Cell (r.state (k+n+208)).cpu.external (sp - 48) := flowCell fl135_208 cell48
    have f15 : Space (r.state (k+n+208)).cpu.external (sp - 48) 15 :=
      flowSpace fl135_208 (sp135Free.limit (by omega))
    have e48 : sp - 40 - 8 = sp - 48 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    exact ⟨e48 ▸ c48, e48 ▸ f15⟩
  have stVal208 : memLoad (r.state (k+n+208)).cpu.external (stateAddr who) 32 = 1 := by
    have eq1 : memLoad (r.state (k+n+208)).cpu.external (stateAddr who) 32 =
        memLoad (r.state (k+n+135)).cpu.external (stateAddr who) 32 :=
      flowMemLoadEq fl135_208 (by omega) (fun j hj hs => by
        have ba := Pipes.small_add (a := stateAddr who) (i := j) (by omega); have := hs.1; omega)
    have eq2 : memLoad (r.state (k+n+135)).cpu.external (stateAddr who) 32 =
        memLoad (r.state (k+n)).cpu.external (stateAddr who) 32 :=
      flowMemLoadEq fl135 (by omega) (fun j hj hmask => by
        have ba := Pipes.small_add (a := stateAddr who) (i := j) (by omega)
        rcases hmask with hs | htf
        · have := hs.1; omega
        · have h2 : (stateAddr who + BitVec.ofNat 64 j).toNat < (tfBase who).toNat + 176 := htf.2
          omega)
    exact (eq1.trans eq2).trans stWr.2
  have nrVal208 : memLoad (r.state (k+n+208)).cpu.external (tfWord who 14) 64 = 0 := by
    have w14 := tfWord_val who (i := 14) (by decide)
    have eq1 : memLoad (r.state (k+n+208)).cpu.external (tfWord who 14) 64 =
        memLoad (r.state (k+n+135)).cpu.external (tfWord who 14) 64 :=
      flowMemLoadEq fl135_208 (by omega) (fun j hj hs => by
        have ba := Pipes.small_add (a := tfWord who 14) (i := j) (by omega); have := hs.1; omega)
    exact (eq1.trans (copied135 14 (by decide))).trans tfNr
  have w14 := tfWord_val who (i := 14) (by decide)
  obtain ⟨ent224, fl224, rdi224, rsp224, _, _, _, _, stIs2, keepTf224⟩ :=
    dispatchExitParked o hDest208 r15_208 rbx208 rsp208 rax208 saved208 space208 a.low
      ⟨flowWritable flTo208 stWr.1 (by omega), stVal208⟩
      ⟨flowBacked flTo208 (dst 14 (by decide)).toBacked (by omega), by rw [nrVal208]; decide⟩
  have fl224D : Flow r (k+(n+208)) (k+(n+224)) (DispatchMask sp who) := by
    rw [show k + (n + 208) = k + n + 208 by omega, show k + (n + 224) = k + n + 208 + 16 by omega]
    exact fl224.allow fun _ => Or.inr
  have wt224 : Waits r k (n+208) (n+224) := flowWaits fl224D w208.frames
  have w224 : Window r k (n+224) d := flowWindow fl224D w208
  have flAll : Flow r (k+n) (k+(n+224)) (DispatchMask sp who) := by
    rw [show k + (n + 224) = k + n + 208 + 16 by omega]
    exact flTo208.trans (fl224.allow fun _ => Or.inr)
  refine ⟨by simpa [Nat.add_assoc] using ent224, w224, (wt135.trans wt156).trans (wt208.trans wt224),
    flAll, by simpa [Nat.add_assoc] using rdi224,
    by rw [show k + (n + 224) = k + n + 208 + 16 by omega]; exact rsp224,
    by simpa [Nat.add_assoc] using stIs2, ?_⟩
  intro i hi
  have wi := tfWord_val who hi
  have h1 : memLoad (r.state (k+(n+224))).cpu.external (tfWord who i) 64 =
      memLoad (r.state (k+n+208)).cpu.external (tfWord who i) 64 := by
    simpa [Nat.add_assoc] using keepTf224 i hi
  have h2 : memLoad (r.state (k+n+208)).cpu.external (tfWord who i) 64 =
      memLoad (r.state (k+n+135)).cpu.external (tfWord who i) 64 :=
    flowMemLoadEq fl135_208 (by omega) (fun j hj hs => by
      have ba := Pipes.small_add (a := tfWord who i) (i := j) (by omega); have := hs.1; omega)
  exact (h1.trans h2).trans (copied135 i hi)

theorem dispatchWriteComplete {data : List UInt8} (o : Ordinary r)
    (a : Entering r (k+n) root 0x200c70 ret 23)
    (w : Window r k n d)
    (wire : Mapped (r.state (k+n)).cpu.external d true)
    (rdi : reg (stage r (k+n)) 7 = tfPtr)
    (curSlot : Backed (r.state (k+n)).cpu.external curSlotAddr 4 ∧
      ramReadU32 (r.state (k+n)).cpu.external curSlotAddr = (actor d true).val.toUInt32)
    (src : TfBacked (r.state (k+n)).cpu.external tfPtr)
    (dst : ProcTfWritable (r.state (k+n)).cpu.external (actor d true))
    (stRun : Backed (r.state (k+n)).cpu.external (stateAddr (actor d true)) 4 ∧
      memLoad (r.state (k+n)).cpu.external (stateAddr (actor d true)) 32 = 1)
    (disj : (reg (stage r (k+n)) 4).toNat ≤ tfPtr.toNat)
    (tfNr : memLoad (r.state (k+n)).cpu.external (tfPtr + num (8 * 14)) 64 = 1)
    (tfFd : memLoad (r.state (k+n)).cpu.external (tfPtr + num (8 * 9)) 64 = num (fd d true).val)
    (tfAddr : memLoad (r.state (k+n)).cpu.external (tfPtr + num (8 * 10)) 64 = buf)
    (tfCount : memLoad (r.state (k+n)).cpu.external (tfPtr + num (8 * 11)) 64 = asked)
    (route : decision r (k+n) d true asked = .copy data.length)
    (map : Direct.Mapped r (k+n) root)
    (words : BulkRow (actor d true) (r.state (k+n)).cpu.external)
    (sparse : Sparse (homeOf (actor d true)) live (r.state (k+n)).cpu.external)
    (span : Span live buf.toNat data.length)
    (srcBytes : HoldsBytes (r.state (k+n)).cpu.external (userAt (homeOf (actor d true)) buf) data) :
    let sp := reg (stage r (k+n)) 4
    let who := actor d true
    let u := afterWrite (n + 156) (copyCost buf data.length)
    let pub := logSend u data.length
    let stop := pub + 20
    0 < data.length ∧ data.length ≤ 4096 ∧
    Entering r (k+stop) root 0x201f30 ret 21 ∧
    Window r k stop d ∧
    Single r k n pub stop (.send d data) ∧
    Flow r (k+n) (k+stop) (DispatchWriteMask sp who d) ∧
    reg (stage r (k+stop)) 7 = tfPtr ∧
    reg (stage r (k+stop)) 4 = sp ∧
    memLoad (r.state (k+stop)).cpu.external (tfWord who 14) 64 = num data.length ∧
    memLoad (r.state (k+stop)).cpu.external (stateAddr who) 32 = 1 ∧
    (∀ i < 22, i ≠ 14 → memLoad (r.state (k+stop)).cpu.external (tfWord who i) 64 =
      memLoad (r.state (k+n)).cpu.external (tfPtr + num (8 * i)) 64) := by
  dsimp only
  let sp := reg (stage r (k+n)) 4
  let who := actor d true
  let u := afterWrite (n + 156) (copyCost buf data.length)
  let pub := logSend u data.length
  let mid := pub + 6
  have spLo : 0x1200000 ≤ sp.toNat := a.stack.words.first.lo
  have spHi : sp.toNat ≤ 0x1600000 := by
    have := a.stack.words.first.hi; change sp.toNat + 8 ≤ 0x1600000 at this; omega
  have sl := who.isLt
  have fb : (tfBase who).toNat = 0x20d410 + who.val * 0x390 := tfBase_val who
  have sb : (stateAddr who).toNat = 0x20d4c0 + who.val * 0x390 := stateAddr_val who
  have a23 : Entering r (k+n) root 0x200c70 ret (16 + 7) := a
  obtain ⟨ent135, sp135, rdi135, rbx135, _, r15_135, saved135, fl135, copied135⟩ :=
    dispatchEnter o a23 rdi curSlot src dst disj
  have fl135D : Flow r (k+n) (k+n+135) (DispatchMask sp who) := fl135.allow fun _ => TfMask.toDispatch
  have h48 := sub48Le spLo spHi
  have wire135 : Mapped (r.state (k+n+135)).cpu.external d true := flowMapped fl135D wire
  have offPipe135 : ∀ x : Word, 0x212960 ≤ x.toNat → x.toNat < 0x1200000 → ¬ DispatchMask sp who x := by
    rintro x h1 h2 (hs | hp)
    · have := hs.1; omega
    · have := hp.bounds; omega
  have wt135 : Waits r k n (n+135) :=
    flowWaits (by simpa [Nat.add_assoc] using fl135D) w.frames
  have w135 : Window r k (n+135) d :=
    flowWindow (by simpa [Nat.add_assoc] using fl135D) w
  have tfRd135 (i : Nat) (hi : i < 22) : Backed (r.state (k+n+135)).cpu.external (tfWord who i) 8 := by
    have wi := tfWord_val who hi
    exact flowBacked fl135D (dst i hi).toBacked (by omega)
  have ent135' : Entering r (k+n+135) root 0x208280 0x200cae (12 + pushes true) :=
    ⟨ent135.dest, ⟨ent135.stack.free.limit (by decide), ent135.stack.words⟩, ent135.low⟩
  obtain ⟨sys156, keep156, ov156, hi156, fl156raw⟩ := doSyscallToPipe (d := d) (wr := true)
    (addr := buf) (asked := asked) o ent135' wire135 rdi135
    ⟨tfRd135 14 (by decide), (copied135 14 (by decide)).trans tfNr⟩
    ⟨tfRd135 9 (by decide), (copied135 9 (by decide)).trans tfFd⟩
    ⟨tfRd135 10 (by decide), (copied135 10 (by decide)).trans tfAddr⟩
    ⟨tfRd135 11 (by decide), (copied135 11 (by decide)).trans tfCount⟩
  have fl156 : Flow r (k+n+135) (k+n+156) (StackPart (sp - 48)) := by
    rwa [sp135] at fl156raw
  have fl156D : Flow r (k+(n+135)) (k+(n+156)) (DispatchMask (sp - 48) who) := by
    rw [show k + (n + 135) = k + n + 135 by omega, show k + (n + 156) = k + n + 156 by omega]
    exact fl156.allow fun _ => Or.inl
  have flTo156 : Flow r (k+n) (k+(n+156)) (TfMask sp who) := by
    rw [show k + (n + 156) = k + n + 156 by omega]
    exact fl135.trans (fl156.allow fun _ hs => .inl (stackPart_mono (sp1 := sp - 48) (sp2 := sp) (by omega) _ hs))
  have flTo156D : Flow r (k+n) (k+(n+156)) (DispatchMask sp who) :=
    flTo156.allow fun _ => TfMask.toDispatch
  have wt156 : Waits r k (n+135) (n+156) := flowWaits fl156D w135.frames
  have w156 : Window r k (n+156) d := flowWindow fl156D w135
  have route156 : decision r (k+(n+156)) d true asked = .copy data.length :=
    (flowDecision flTo156D offPipe135).trans route
  have held156 : Held r (k+n) (k+(n+156)) := flowHeld flTo156D spHi
  have map156 : Direct.Mapped r (k+(n+156)) root := map.keep held156
  have words156 : BulkRow who (r.state (k+(n+156))).cpu.external := flowBulkRow flTo156D words
  have sparse156 : Sparse (homeOf who) live (r.state (k+(n+156))).cpu.external :=
    keptTables held156.ram sparse
  have srcBytes156 : HoldsBytes (r.state (k+(n+156))).cpu.external (userAt (homeOf who) buf) data :=
    flowHoldsBytes flTo156D srcBytes (fun x hx hm => by
      rcases hm with hs | hp
      · have := hs.2; unfold remoteByte at hx; omega
      · exact hp.offRemote hx)
  have sys156' : Syscall r (k+(n+156)) root 0x200cae d true buf asked := by
    simpa [Nat.add_assoc] using sys156
  obtain ⟨posLen, capLen, rec⟩ := Transfer.writeComplete sys156' o w156 route156
    map156 words156 sparse156 span srcBytes156
  have flWriteRaw := writeCompleteFlow sys156' o w156 route156
    map156 words156 sparse156 span srcBytes156
  have sp156 : reg (stage r (k+(n+156))) 4 = sp - 48 := by
    rw [show k + (n + 156) = k + n + 156 by omega]
    exact (keep156 4 (by decide)).trans sp135
  have flWrite : Flow r (k+(n+156)) (k+mid) (PipeWriteMask (sp - 48) d) := by
    rwa [sp156] at flWriteRaw
  have fl135_mid : Flow r (k+n+135) (k+mid) (PipeWriteMask (sp - 48) d) := by
    have fl156' : Flow r (k+n+135) (k+(n+156)) (PipeWriteMask (sp - 48) d) := by
      rw [show k + (n + 156) = k + n + 156 by omega]
      exact fl156.allow fun _ => Or.inl
    exact fl156'.trans flWrite
  have flToMid : Flow r (k+n) (k+mid) (DispatchWriteMask sp who d) :=
    (flTo156D.allow fun _ => Or.inl).trans (flWrite.allow fun _ hm => by
      rcases hm with hs | hr
      · exact .inl (.inl (stackPart_mono (by omega) _ hs))
      · exact .inr hr)
  have hDestMid : Reached r (k+mid) root 0x200cae := rec.returned.dest
  have r15_mid : reg (stage r (k+mid)) 15 = num (who.val * 0x390) := by
    refine (rec.returned.saved 15 (by decide) (by decide)).trans ?_
    rw [show k + (n + 156) = k + n + 156 by omega]
    exact (keep156 15 (by decide)).trans r15_135
  have rbxMid : reg (stage r (k+mid)) 3 = tfPtr := by
    refine (rec.returned.saved 3 (by decide) (by decide)).trans ?_
    rw [show k + (n + 156) = k + n + 156 by omega]
    exact (keep156 3 (by decide)).trans rbx135
  have rspMid : reg (stage r (k+mid)) 4 = sp - 40 := by
    rw [rec.returned.ptr, sp156]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have raxMid : reg (stage r (k+mid)) 0 = num data.length := rec.returned.answer
  have sp48Lo : 0x1200000 ≤ (sp - 48).toNat := (sp135 ▸ ent135.stack.words.first.toCell).lo
  have savedMid : Words (r.state (k+mid)).cpu.external (sp - 40) (dispatchSaved r (k+n) ret) :=
    saved135.above (fun y ylo yhi => fl135_mid.frame y (.inl yhi) (fun hm =>
      pipeWriteMask_offAbove sp48Lo hm (by change (sp - 40).toNat ≤ y.toNat at ylo; omega)))
  have spaceMid : Space (r.state (k+mid)).cpu.external (sp - 40) 16 := by
    have cell48 : Cell (r.state (k+n+135)).cpu.external (sp - 48) := by
      have := ent135.stack.words.first.toCell; rwa [sp135] at this
    have sp135Free : Space (r.state (k+n+135)).cpu.external (sp - 48) 17 := by
      have := ent135.stack.free; rwa [sp135] at this
    have c48 : Cell (r.state (k+mid)).cpu.external (sp - 48) := flowCell fl135_mid cell48
    have f15 : Space (r.state (k+mid)).cpu.external (sp - 48) 15 :=
      flowSpace fl135_mid (sp135Free.limit (by omega))
    have e48 : sp - 40 - 8 = sp - 48 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    exact ⟨e48 ▸ c48, e48 ▸ f15⟩
  have stValMid : memLoad (r.state (k+mid)).cpu.external (stateAddr who) 32 = 1 := by
    have eq1 : memLoad (r.state (k+mid)).cpu.external (stateAddr who) 32 =
        memLoad (r.state (k+n+135)).cpu.external (stateAddr who) 32 :=
      flowMemLoadEq fl135_mid (by omega) (fun j hj hm => by
        have ba := Pipes.small_add (a := stateAddr who) (i := j) (by omega)
        exact pipeWriteMask_offLow hm (by omega))
    have eq2 : memLoad (r.state (k+n+135)).cpu.external (stateAddr who) 32 =
        memLoad (r.state (k+n)).cpu.external (stateAddr who) 32 :=
      flowMemLoadEq fl135 (by omega) (fun j hj hmask => by
        have ba := Pipes.small_add (a := stateAddr who) (i := j) (by omega)
        rcases hmask with hs | htf
        · have := hs.1; omega
        · have h2 : (stateAddr who + BitVec.ofNat 64 j).toNat < (tfBase who).toNat + 176 := htf.2
          omega)
    exact (eq1.trans eq2).trans stRun.2
  have w14 := tfWord_val who (i := 14) (by decide)
  obtain ⟨entStop, flExit, rdiStop, rspStop, _, _, _, _, raxTfStop, stStop, keepTfStop⟩ :=
    dispatchExitNormal o hDestMid r15_mid rbxMid rspMid raxMid (len_ne_kBlock capLen)
      savedMid spaceMid a.low
      ⟨flowBacked flToMid stRun.1 (by omega), stValMid⟩
      (flowWritable flToMid (dst 14 (by decide)) (by omega))
  have flExitD : Flow r (k+mid) (k+(mid+14)) (DispatchMask sp who) := by
    rw [show k + (mid + 14) = k + mid + 14 by omega]
    exact flExit.allow fun _ => Or.inr
  have wtExit : Waits r k mid (mid + 14) := flowWaits flExitD rec.next.frames
  have wStop : Window r k (mid + 14) d := flowWindow flExitD rec.next
  have singAll : Single r k n pub (mid + 14) (.send d data) :=
    singleAppend (Single.prepend (wt135.trans wt156) (rec.single o)) wtExit
  have flAll : Flow r (k+n) (k+(pub+20)) (DispatchWriteMask sp who d) := by
    rw [show k + (pub + 20) = k + mid + 14 by omega]
    exact flToMid.trans (flExit.allow fun _ hp => .inl (.inr hp))
  have hStopEq : mid + 14 = pub + 20 := by omega
  refine ⟨posLen, capLen,
    by rw [show k + (pub + 20) = k + mid + 14 by omega]; exact entStop,
    hStopEq ▸ wStop, hStopEq ▸ singAll, flAll,
    by rw [show k + (pub + 20) = k + mid + 14 by omega]; exact rdiStop,
    by rw [show k + (pub + 20) = k + mid + 14 by omega]; exact rspStop,
    by rw [show k + (pub + 20) = k + mid + 14 by omega]; exact raxTfStop,
    by rw [show k + (pub + 20) = k + mid + 14 by omega]; exact stStop, ?_⟩
  intro i hi ne14
  have wi := tfWord_val who hi
  have h1 : memLoad (r.state (k+(pub+20))).cpu.external (tfWord who i) 64 =
      memLoad (r.state (k+mid)).cpu.external (tfWord who i) 64 := by
    rw [show k + (pub + 20) = k + mid + 14 by omega]
    exact keepTfStop i hi ne14
  have h2 : memLoad (r.state (k+mid)).cpu.external (tfWord who i) 64 =
      memLoad (r.state (k+n+135)).cpu.external (tfWord who i) 64 :=
    flowMemLoadEq fl135_mid (by omega) (fun j hj hm => by
      have ba := Pipes.small_add (a := tfWord who i) (i := j) (by omega)
      exact pipeWriteMask_offLow hm (by omega))
  exact (h1.trans h2).trans (copied135 i hi)

theorem doSyscallReadComplete (o : Ordinary r)
    (a : Entering r (k+n) root 0x208280 ret 19)
    (w : Window r k n d)
    (wire : Mapped (r.state (k+n)).cpu.external d false)
    (rdi : reg (stage r (k+n)) 7 = Roles.procAddr (actor d false))
    (tfNr : Backed (r.state (k+n)).cpu.external (tfWord (actor d false) 14) 8 ∧
      memLoad (r.state (k+n)).cpu.external (tfWord (actor d false) 14) 64 = 0)
    (tfFd : Backed (r.state (k+n)).cpu.external (tfWord (actor d false) 9) 8 ∧
      memLoad (r.state (k+n)).cpu.external (tfWord (actor d false) 9) 64 = num (fd d false).val)
    (tfAddr : Backed (r.state (k+n)).cpu.external (tfWord (actor d false) 10) 8 ∧
      memLoad (r.state (k+n)).cpu.external (tfWord (actor d false) 10) 64 = buf)
    (tfCount : Backed (r.state (k+n)).cpu.external (tfWord (actor d false) 11) 8 ∧
      memLoad (r.state (k+n)).cpu.external (tfWord (actor d false) 11) 64 = asked)
    (route : decision r (k+n) d false asked = .copy len)
    (ctx : CopyContext r (k+n) root (actor d false) live buf len) :
    let sp := reg (stage r (k+n)) 4
    let who := actor d false
    let u := afterRead (n + 21) (checkCost buf len) (copyCost buf len) len
    let stop := u + 19
    0 < len ∧ len ≤ 4096 ∧
    Restored r (k+n) (k+stop) root ret (num len) ∧
    Window r k stop d ∧
    Single r k n (u+7) stop (.take d ((Pipes.current r k n d).peek len)) ∧
    HoldsBytes (r.state (k+stop)).cpu.external (userAt (homeOf who) buf)
      ((Pipes.current r k n d).peek len) ∧
    Flow r (k+n) (k+stop) (PipeReadMask sp d who buf len) := by
  dsimp only
  let sp := reg (stage r (k+n)) 4
  let who := actor d false
  let u := afterRead (n + 21) (checkCost buf len) (copyCost buf len) len
  let stop := u + 19
  have a19 : Entering r (k+n) root 0x208280 ret (12 + pushes false) := a
  obtain ⟨sys21, keep21, ov21, hi21, fl21⟩ := doSyscallToPipe (d := d) (wr := false)
    (addr := buf) (asked := asked) o a19 wire rdi tfNr tfFd tfAddr tfCount
  have sp21 : reg (stage r (k+(n+21))) 4 = sp := by
    rw [show k + (n + 21) = k + n + 21 by omega]
    exact keep21 4 (by decide)
  have fl21D : Flow r (k+n) (k+(n+21)) (DispatchMask sp who) := by
    rw [show k + (n + 21) = k + n + 21 by omega]
    exact fl21.allow fun _ => Or.inl
  have wt21 : Waits r k n (n+21) := flowWaits fl21D w.frames
  have w21 : Window r k (n+21) d := flowWindow fl21D w
  have route21 : decision r (k+(n+21)) d false asked = .copy len :=
    (flowDecision (by simpa [Nat.add_assoc] using fl21) (fun x _ _ hs => by have := hs.1; omega)).trans route
  have peekEq21 : (Pipes.current r k (n+21) d).peek len = (Pipes.current r k n d).peek len :=
    flowPeek (by simpa [Nat.add_assoc] using fl21) wt21 (fun x _ _ hs => by have := hs.1; omega) len
  have held21 : Held r (k+n) (k+(n+21)) := by
    rw [show k + (n + 21) = k + n + 21 by omega]; exact hi21
  have ctx21 : CopyContext r (k+(n+21)) root who live buf len :=
    ⟨ctx.map.keep held21,
     ctx.words.move (by simpa [Nat.add_assoc] using ov21.frame),
     keptTables held21.ram ctx.sparse,
     ctx.span,
     ctx.resident.move ctx.span held21.ram⟩
  have sys21' : Syscall r (k+(n+21)) root ret d false buf asked := by
    simpa [Nat.add_assoc] using sys21
  obtain ⟨posLen, capLen, bytesStop, rec⟩ := Transfer.readComplete sys21' o w21 route21 ctx21
  have flReadRaw := readCompleteFlow sys21' o w21 route21 ctx21
  have flRead : Flow r (k+(n+21)) (k+stop) (PipeReadMask sp d who buf len) := by
    rwa [sp21] at flReadRaw
  have flAll : Flow r (k+n) (k+stop) (PipeReadMask sp d who buf len) := by
    have fl21' : Flow r (k+n) (k+(n+21)) (PipeReadMask sp d who buf len) := by
      rw [show k + (n + 21) = k + n + 21 by omega]
      exact fl21.allow fun _ => Or.inl
    exact fl21'.trans flRead
  have restAll : Restored r (k+n) (k+stop) root ret (num len) := by
    refine ⟨rec.returned.dest, ?_, rec.returned.answer, ?_⟩
    · rw [rec.returned.ptr, sp21]
    · intro j hj ne4
      refine (rec.returned.saved j hj ne4).trans ?_
      rw [show k + (n + 21) = k + n + 21 by omega]
      exact keep21 j hj
  rw [peekEq21] at bytesStop rec
  exact ⟨posLen, capLen, restAll, rec.next, Single.prepend wt21 (rec.single o), bytesStop, flAll⟩

end Dispatch
end JobChannel.HTTPS.Agent.Low

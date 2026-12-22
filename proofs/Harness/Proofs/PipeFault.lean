import Harness.Proofs.CopyFault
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
open Transfer (InvalidUserSpan)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart) in
theorem ioBad {sp : Word} {l : Nat} {who : Fin 16} {buf : Word} {n : Nat} {wr : Bool}
    (bad : InvalidUserSpan (r.state k).cpu.external who buf n wr)
    (pos : 0 < n) (fl : Flow r k l (StackPart sp)) (bound : sp.toNat ≤ 0x1600000) :
    InvalidUserSpan (r.state l).cpu.external who buf n wr :=
  bad.keep pos (Transfer.stackStatic fl).frame (Transfer.stackHigh fl bound).ram

namespace Dispatch
open Startup Startup.Window Transfer
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above Area Region Window Frames Waits base baseLow sampleAt actor process fd)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
variable {l u : Nat} {mem mem' : Ram} {sp ret tfPtr buf asked : Word}
variable {d : Harness.Pipe} {len : Nat} {slot : Fin 16}

private theorem sub8Bound (c : Cell mem (sp - 8)) : (sp - 8).toNat + 8 ≤ sp.toNat := by
  have hlo := c.lo
  have hhi := c.hi
  have hsub : (sp - 8 + 8).toNat = (sp - 8).toNat + 8 := by
    rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.sub_add_cancel] at hsub
  omega

private theorem stepDownLe {z : Word} (c : Cell mem (sp - 8)) (le : sp.toNat ≤ z.toNat) :
    (sp - 8).toNat ≤ z.toNat :=
  Nat.le_trans (by have := sub8Bound c; omega) le

private theorem sub48Le (spLo : 0x1200000 ≤ sp.toNat) (spHi : sp.toNat ≤ 0x1600000) :
    (sp - 48).toNat + 8 ≤ sp.toNat ∧ (sp - 48).toNat ≤ (sp - 40).toNat := by
  have h48 : (sp - 48).toNat = sp.toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (by change 48 ≤ sp.toNat; omega)]; rfl
  have h40 : (sp - 40).toNat = sp.toNat - 40 := by
    rw [BitVec.toNat_sub_of_le (by change 40 ≤ sp.toNat; omega)]; rfl
  omega

private theorem stackPart_mono {sp1 sp2 : Word} (le : sp1.toNat ≤ sp2.toNat) :
    ∀ x, StackPart sp1 x → StackPart sp2 x :=
  fun _ h => ⟨h.1, Nat.lt_of_lt_of_le h.2 le⟩

private theorem flowBacked {P : Word → Prop} (fl : Flow r k l P)
    (rd : Backed (r.state k).cpu.external a n) (hi : a.toNat + n ≤ 0x1600000) :
    Backed (r.state l).cpu.external a n := by
  refine ⟨rd.lo, rd.hi, fun j hj => ?_⟩
  have ba := Pipes.small_add (a := a) (i := j) (by omega)
  exact fl.live _ (.inl (by omega)) (rd.live j hj)

private theorem flowMemLoadEq {P : Word → Prop} (fl : Flow r k l P)
    (hi : a.toNat + n / 8 ≤ 0x1600000)
    (off : ∀ j < n / 8, ¬ P (a + BitVec.ofNat 64 j)) :
    memLoad (r.state l).cpu.external a n = memLoad (r.state k).cpu.external a n := by
  apply memLoad_congr; intro j hj
  have ba := Pipes.small_add (a := a) (i := j) (by omega)
  simp only [memByte, PhysicalMemory.read]
  rw [fl.frame _ (.inl (by omega)) (off j hj)]

private theorem flowSampleFields {P : Word → Prop} (fl : Flow r k l P)
    (off : ∀ x : Word, 0x212960 ≤ x.toNat → x.toNat < 0x1200000 → ¬ P x) :
    (sampleAt r l d).buffer.used = (sampleAt r k d).buffer.used ∧
    (sampleAt r l d).buffer.reader = (sampleAt r k d).buffer.reader ∧
    (sampleAt r l d).buffer.writer = (sampleAt r k d).buffer.writer := by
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
  exact ⟨congrArg UInt32.toNat e16, congrArg (· != 0) e4, congrArg (· != 0) e8⟩

theorem sysReadFault
    (h : Syscall r (k+n) root ret d false buf asked) (o : Ordinary r)
    (w : Window r k n d)
    (route : decision r (k+n) d false asked = .copy len)
    (bad : InvalidUserSpan (r.state (k+n)).cpu.external (actor d false) buf len true) :
    let ci := uaccessFaultCost (r.state (k+n)).cpu.external (actor d false) buf len true
    let stop := afterCheck n ci + 8
    0 < len ∧ len ≤ 4096 ∧
    Pipes.Receipt r k n (afterCheck n ci + 7) stop root ret 0xfffffffffffffff2 d .idle ∧
    Waits r k n stop ∧
    Window r k stop d ∧
    Flow r (k+n) (k+stop) (StackPart (reg (stage r (k+n)) 4)) := by
  obtain ⟨rfl, pos, liveU, mr0⟩ := h.workingRead o w.area w.bound route
  let sp := reg (stage r (k+n)) 4
  let who := actor d false
  let size := takeCount r (k+n) d asked
  let ci := uaccessFaultCost (r.state (k+n)).cpu.external who buf size true
  let mid := afterCheck n ci
  let stop := mid + 8
  have posN : 0 < size := by have := amount_positive pos; unfold size takeCount; omega
  have capN : size ≤ chunkMax := Nat.le_trans (Nat.min_le_right _ _) (amount_bound asked)
  have probeStep : ∀ (start : MinRead r (k+n) (k+(n+41)) root ret d buf asked)
      (call : Probe r (k+n) (k+(n+41)) root d buf asked),
      ProbeReturn r (k+(n+47)) (k+checkEnd n ci) root (reg (stage r (k+(n+41))) 4 - 8) ∧
      reg (stage r (k+checkEnd n ci)) 0 = 0xfffffffffffffff2 ∧
      Flow r (k+(n+47)) (k+checkEnd n ci) (StackPart (reg (stage r (k+(n+41))) 4 - 8)) := by
    intro start call
    have hOver : Over r (k+n) (k+(n+47)) := by
      have := start.over.trans call.over
      simpa [Nat.add_assoc] using this
    have hHeld : Held r (k+n) (k+(n+47)) := by
      have := call.high.trans start.high
      simpa [Nat.add_assoc] using this
    have bad47 : InvalidUserSpan (r.state (k+(n+47))).cpu.external who buf size true :=
      bad.keep posN hOver.frame hHeld.ram
    have cost47 : uaccessFaultCost (r.state (k+(n+47))).cpu.external who buf size true = ci :=
      uaccessFaultCost_eq posN hHeld.ram
    have inp : AtCall r (k+(n+47)) root 0x205890 0x2025eb (reg (stage r (k+(n+41))) 4 - 8)
        (Roles.procAddr who) buf (num size) 1 := by
      simpa [Nat.add_assoc, who, size, process] using call.input
    have cell47 : Cell (r.state (k+(n+47))).cpu.external (reg (stage r (k+(n+41))) 4 - 8 - 8) := by
      simpa [Nat.add_assoc] using call.space.rest.fst
    have res := uaccessOkProbeReturn o inp cell47 posN capN bad47
    rw [cost47, show k + (n + 47) + ci = k + checkEnd n ci by unfold checkEnd; omega] at res
    exact res
  have mr : MinRead r (k+n) (k+(n+41)) root ret d buf asked := by
    simpa [Nat.add_assoc] using mr0
  have prb0 := mr.probe o
  have chkRule : CheckRule r k n ci root ret d buf asked :=
    fun start call => (probeStep start call).1
  have chkAns : status r k (checkEnd n ci) = 0xfffffffffffffff2 :=
    (probeStep mr prb0).2.1
  have chkNe : status r k (checkEnd n ci) ≠ 0 := by rw [chkAns]; decide
  have rcpt : Pipes.Receipt r k n (mid + 7) stop root ret 0xfffffffffffffff2 d .idle :=
    (h.probe o w route chkRule).1 chkNe
  have fl0 : Flow r (k+n) (k+n+9) (StackPart sp) := readStartFlow (depth := 12) o h.toEntering
  have stSel : Still r (k+n+9) (k+n+25) := selectStill h o
  have stIns : Still r (k+n+25) (k+n+39) := readInspectStill h o pos w.area w.bound
  obtain ⟨b39, _⟩ := h.inspectRead o pos w.area w.bound
  rw [ite_eq_right liveU] at b39
  obtain ⟨c39, _⟩ := Loop.compare o b39.dest 0xd8 rfl (by constructor; decide; decide; kernel_rfl)
  have m39 := minSize o c39.dest (by constructor; decide; decide; kernel_rfl)
  have fl41 : Flow r (k+n) (k+(n+41)) (StackPart sp) := by
    rw [show k + (n + 41) = k + n + 41 by omega]
    exact fl0.trans (.plain ((stSel.trans stIns).trans (c39.still.trans m39.still)))
  have sp41 : reg (stage r (k+(n+41))) 4 = sp - 56 := mr.stack.ptr
  have sp56Le : (sp - 56).toNat ≤ sp.toNat := by
    have hlo : 0x1200000 ≤ sp.toNat := h.stack.words.first.lo
    rw [BitVec.toNat_sub_of_le (by change 56 ≤ sp.toNat; omega)]
    change sp.toNat - 56 ≤ sp.toNat; omega
  have sp41Le : (reg (stage r (k+(n+41))) 4).toNat ≤ sp.toNat := by rw [sp41]; exact sp56Le
  have aP := checkProc o mr.dest
  have bP := checkBuffer o aP.dest
  have cP := checkVA o bP.dest
  have fP := checkLen o cP.dest
  have gP := checkMode o fP.dest
  have prP : Still r (k+(n+41)) (k+(n+41)+5) :=
    ((aP.still.trans bP.still).trans cP.still).trans (fP.still.trans gP.still)
  have spPEq : reg (stage r (k+(n+41)+5)) 4 = reg (stage r (k+(n+41))) 4 := by
    rw [gP.other 4 (by decide), fP.other 4 (by decide), cP.other 4 (by decide),
      bP.other 4 (by decide), aP.other 4 (by decide)]
  have stepP : Pushed r (k+(n+41)+5) root 0x205890 (reg (stage r (k+(n+41))) 4 - 8) 0x2025eb :=
    call o gP.dest (by rw [spPEq]) (mr.room.transport prP.frame) 0x32a5
      (by constructor; decide; decide; kernel_rfl) (by decide)
  have fl47 : Flow r (k+n) (k+(n+47)) (StackPart sp) := by
    have flP : Flow r (k+(n+41)) (k+(n+47)) (StackPart sp) := by
      rw [show k + (n + 47) = k + (n + 41) + 5 + 1 by omega]
      exact (Flow.plain prP).trans (Flow.push stepP (Nat.le_trans (sub8Bound stepP.entry) sp41Le))
    exact fl41.trans flP
  have sp64Le : (reg (stage r (k+(n+41))) 4 - 8).toNat ≤ sp.toNat := stepDownLe mr.room sp41Le
  have flProbe : Flow r (k+(n+47)) (k+checkEnd n ci) (StackPart sp) :=
    (probeStep mr prb0).2.2.allow (stackPart_mono sp64Le)
  have prRet0 := (probeStep mr prb0).1
  have cRes := checkResume o prRet0.dest
  have flChkRes : Flow r (k+checkEnd n ci) (k+mid) (StackPart sp) := by
    have := Flow.plain (P := StackPart sp) cRes.still
    rwa [show k + checkEnd n ci + 4 = k + mid by unfold mid afterCheck checkEnd; omega] at this
  have checkedFail : Checked r (k+n) (k+mid) root 0x202686 ret d buf asked := by
    have res := mr.checked o (by simpa [Nat.add_assoc] using prRet0)
    have hTarget : checkTarget (reg (stage r (k+checkEnd n ci)) 0) = 0x202686 := by
      rw [checkTarget, decide_eq_true (show reg (stage r (k+checkEnd n ci)) 0 ≠ 0 from chkNe),
          ite_eq_left rfl]
    rw [hTarget, show k + checkEnd n ci + 4 = k + mid by unfold mid afterCheck; omega] at res
    exact res
  have unwExit := checkedFail.toPath.stack.read o checkedFail.dest
  have flExit : Flow r (k+mid) (k+stop) (StackPart sp) := by
    have := Flow.plain (P := StackPart sp) unwExit.steps
    rwa [show k + mid + 8 = k + stop by unfold stop; omega] at this
  have flAll : Flow r (k+n) (k+stop) (StackPart sp) :=
    (((fl47.trans flProbe).trans flChkRes).trans flExit)
  have wtAll : Waits r k n stop :=
    flowWaits (flAll.allow fun _ => Or.inl) (slot := who) w.frames
  exact ⟨posN, capN, rcpt, wtAll, rcpt.next, flAll⟩

theorem sysWriteFault
    (h : Syscall r (k+n) root ret d true buf asked) (o : Ordinary r)
    (w : Window r k n d)
    (route : decision r (k+n) d true asked = .copy len)
    (bad : InvalidUserSpan (r.state (k+n)).cpu.external (actor d true) buf len false) :
    let cj := copyFaultCost (r.state (k+n)).cpu.external (actor d true) buf len false
    let u := afterWrite n cj
    let stop := u + 8
    0 < len ∧ len ≤ 4096 ∧
    Pipes.Receipt r k n (u + 3) stop root ret 0xfffffffffffffff2 d .idle ∧
    Waits r k n stop ∧
    Window r k stop d ∧
    Flow r (k+n) (k+stop) (StackPart (reg (stage r (k+n)) 4)) := by
  have peer : (sampleAt r (k+n) d).buffer.reader = true := by
    unfold decision choose at route; dsimp only at route
    cases hpr : (sampleAt r (k+n) d).buffer.reader
    · simp [hpr] at route
    · rfl
  obtain ⟨rfl, pos, fit, body0⟩ := h.workingWrite o w.area route
  let sp := reg (stage r (k+n)) 4
  let who := actor d true
  let size := amount asked
  let cj := copyFaultCost (r.state (k+n)).cpu.external who buf size false
  let u := afterWrite n cj
  let stop := u + 8
  have posN : 0 < size := amount_positive pos
  have capN : size ≤ chunkMax := amount_bound asked
  have copyStep : ∀ (body : Body r (k+n) (k+(n+37)) root 0x202856 ret d true buf asked 14 (stride d))
      (callAt : AtCall r (k+(n+40)) root 0x205970 0x202863 (reg (stage r (k+(n+37))) 4 - 8)
        (process d true) 0x629980 buf (num size)),
      Pipes.FromReturn r (k+(n+40)) (k+u) root (reg (stage r (k+(n+37))) 4 - 8) 0 size ∧
      reg (stage r (k+u)) 0 = 0xfffffffffffffff2 ∧
      Flow r (k+(n+40)) (k+u) (StackPart (reg (stage r (k+(n+37))) 4 - 8)) := by
    intro body callAt
    have fc := fromCall o body.dest body.room
    have hOver : Over r (k+n) (k+(n+40)) := by
      have := body.over.trans fc.over
      simpa [Nat.add_assoc] using this
    have hHeld : Held r (k+n) (k+(n+40)) := by
      have := fc.high.trans body.high
      simpa [Nat.add_assoc] using this
    have spRoom : Space (r.state (k+(n+40))).cpu.external (reg (stage r (k+(n+37))) 4 - 8) 11 := by
      simpa [Nat.add_assoc] using fromCallSpace o body.dest body.space
    have bad40 : InvalidUserSpan (r.state (k+(n+40))).cpu.external who buf size false :=
      bad.keep posN hOver.frame hHeld.ram
    have cost40 : copyFaultCost (r.state (k+(n+40))).cpu.external who buf size false = cj :=
      copyFaultCost_eq posN hHeld.ram
    have res := fromReturnOfFault (high := 0) o callAt spRoom posN capN bad40
    rw [cost40, show k + (n + 40) + cj = k + u by unfold u afterWrite; omega] at res
    exact res
  have body : Body r (k+n) (k+(n+37)) root 0x202856 ret d true buf asked 14 (stride d) := by
    simpa [Nat.add_assoc] using body0
  have fc0 := fromCall o body.dest body.room
  have call0 : AtCall r (k+(n+40)) root 0x205970 0x202863 (reg (stage r (k+(n+37))) 4 - 8)
      (process d true) 0x629980 buf (num size) := by
    have seen := fc0.seen
    rw [body.proc, body.address, body.cap, show k + (n + 37) + 3 = k + (n + 40) by omega] at seen
    exact seen
  have wRule : WriteRule r k n cj root ret 0 d buf asked :=
    fun b c => (copyStep b c).1
  have wrAns : status r k u = 0xfffffffffffffff2 := (copyStep body call0).2.1
  have wrNe : status r k u ≠ 0 := by rw [wrAns]; decide
  have rcpt : Pipes.Receipt r k n (u + 3) stop root ret 0xfffffffffffffff2 d .idle :=
    (h.write o w route wRule).2 wrNe
  have fl0 : Flow r (k+n) (k+n+5) (StackPart sp) := writeStartFlow (depth := 12) o h.toEntering
  have stSel : Still r (k+n+5) (k+n+21) := selectStill h o
  have stIns : Still r (k+n+21) (k+n+37) := writeInspectStill h o peer pos w.area fit
  have fl37 : Flow r (k+n) (k+(n+37)) (StackPart sp) := by
    rw [show k + (n + 37) = k + n + 37 by omega]
    exact fl0.trans (.plain (stSel.trans stIns))
  have sp37 : reg (stage r (k+(n+37))) 4 = sp - 24 := body.stack.ptr
  have sp37Le : (reg (stage r (k+(n+37))) 4).toNat ≤ sp.toNat := by
    have hlo : 0x1200000 ≤ sp.toNat := h.stack.words.first.lo
    rw [sp37, BitVec.toNat_sub_of_le (by change 24 ≤ sp.toNat; omega)]
    change sp.toNat - 24 ≤ sp.toNat; omega
  have dCall := fromDst o body.dest
  have nCall := fromLen o dCall.dest
  have prCall : Still r (k+(n+37)) (k+(n+37)+2) := dCall.still.trans nCall.still
  have spCallEq : reg (stage r (k+(n+37)+2)) 4 = reg (stage r (k+(n+37))) 4 :=
    (nCall.other 4 (by decide)).trans (dCall.other 4 (by decide))
  have stepCall : Pushed r (k+(n+37)+2) root 0x205970 (reg (stage r (k+(n+37))) 4 - 8) 0x202863 :=
    call o nCall.dest (by rw [spCallEq]) (body.room.transport prCall.frame) 0x310d
      (by constructor; decide; decide; kernel_rfl) (by decide)
  have fl40 : Flow r (k+n) (k+(n+40)) (StackPart sp) := by
    have flCall : Flow r (k+(n+37)) (k+(n+40)) (StackPart sp) := by
      rw [show k + (n + 40) = k + (n + 37) + 2 + 1 by omega]
      exact (Flow.plain prCall).trans (Flow.push stepCall (Nat.le_trans (sub8Bound stepCall.entry) sp37Le))
    exact fl37.trans flCall
  have sp32Le : (reg (stage r (k+(n+37))) 4 - 8).toNat ≤ sp.toNat := stepDownLe body.room sp37Le
  have fromRet0 := (copyStep body call0).1
  have flProc : Flow r (k+(n+40)) (k+u) (StackPart sp) :=
    (copyStep body call0).2.2.allow (stackPart_mono sp32Le)
  have hRes := writeResume o fromRet0.dest
  have flRes : Flow r (k+u) (k+(u+4)) (StackPart sp) := by
    have := Flow.plain (P := StackPart sp) hRes.still
    rwa [show k + u + 4 = k + (u + 4) by omega] at this
  have wc : Pipes.WriteCall r k (n+37) root d size := body.asWrite w pos fit
  have wrFault : Pipes.WriteFault r k (n+37) (u+4) root d :=
    (wc.execute (u := u) (high := 0) o (fun _ => by
      rw [show k + (n + 37) + 3 = k + (n + 40) by omega]; exact fromRet0)).2 wrNe
  have fin := (wrFault.finish body.stack o).1
  have flExit : Flow r (k+(u+4)) (k+stop) (StackPart sp) := by
    have := Flow.plain (P := StackPart sp) fin.unwind.steps
    rwa [show k + (u + 4 + 4) = k + stop by unfold stop; omega] at this
  have flAll : Flow r (k+n) (k+stop) (StackPart sp) :=
    (((fl40.trans flProc).trans flRes).trans flExit)
  have wtAll : Waits r k n stop :=
    flowWaits (flAll.allow fun _ => Or.inl) (slot := who) w.frames
  exact ⟨posN, capN, rcpt, wtAll, rcpt.next, flAll⟩

end Dispatch
end JobChannel.HTTPS.Agent.Low

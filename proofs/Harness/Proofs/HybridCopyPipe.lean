import Harness.Proofs.HybridCopyBridge
import Harness.Proofs.PipeFlow

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.Harness (chunkMax)
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Range Moved Place virtualAt stackBelow)
variable {r : KernelRun} {k l n i j : Nat} {root buf sp ret va pa hub : Word}
variable {who : Fin 16} {mem mem' : Ram}

open Startup Startup.Window
open Pipes (Over Static Above Area Region Window Frames Waits base baseLow sampleAt HoldsBytes actor process openAt FromReturn ToReturn)
open Dispatch (PipeWriteMask storedFlow byteCopyFlow pipeSub8Bound pipeStepDownLe readStartFlow
  writeStartFlow selectStill readInspectStill writeInspectStill)
variable {asked : Word} {d : Harness.Pipe} {len : Nat}

def PipeReadMask (sp : Word) (d : Harness.Pipe) (pa : Word) (len : Nat) (x : Word) : Prop :=
  StackPart sp x ∨ Region d x ∨ ∃ j < len, x = bytes pa j

theorem pipeReadMask_offLow {x : Word} (span : Span mem who buf len true pa)
    (h : PipeReadMask sp d pa len x) (lo : x.toNat < 0x212960) : False := by
  rcases h with hs | hr | ⟨j,hj,rfl⟩
  · have := hs.1; omega
  · have := (Dispatch.region_disjoint_low hr).1; omega
  · have := (span.bounds hj).1; omega

private theorem fromMoved
    (a : AtCall r k root 0x205970 0x202863 sp (Roles.procAddr who) 0x629980 buf (num n))
    (ctx : Context r k root who buf n false pa) (cap : n ≤ chunkMax)
    (back : Pipes.Back r k l root 0x202863 sp)
    (mv : Moved r k l (bytes pa) Pipes.scratch n (StackPart sp)) :
    FromReturn r k l root sp pa n := by
  have spHi := a.cell.hi
  refine ⟨back, mv.flow.order, ?_, mv.flow.quiet, ?_, ?_, ?_⟩
  · intro i lo hi x xlo
    refine mv.flow.tick i lo hi x (by omega) ?_
    rintro (hs | ⟨j, hj, rfl⟩)
    · have := hs.1; omega
    · have := Pipes.scratchVal (Nat.lt_of_lt_of_le hj cap)
      unfold chunkMax at cap
      omega
  · intro x xlo hlive
    exact mv.flow.live x (.inl (by omega)) hlive
  · intro x hx
    refine mv.flow.frame x (.inr hx) ?_
    rintro (hs | ⟨j, hj, rfl⟩)
    · have := hs.2
      unfold remoteByte at hx
      omega
    · have := Pipes.scratchVal (Nat.lt_of_lt_of_le hj cap)
      unfold chunkMax at cap
      unfold remoteByte at hx
      omega
  · intro _ i ilt
    have lt : i < n := by rwa [Pipes.block_size] at ilt
    refine ⟨(ctx.span.bounds lt).1, ?_⟩
    have copied := mv.copied i lt
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ctx.resident i lt)
    have atDst : (r.state l).cpu.external[Pipes.scratch i]? = some b :=
      copied.trans hb
    change (r.state k).cpu.external[bytes pa i]? = some (Pipes.block r l n)[i]
    rw [hb]
    congr 1
    simp only [Pipes.block, List.getElem_ofFn, Pipes.temp, ramReadByte]
    change b = ((r.state l).cpu.external[Pipes.scratch i]?).getD 0
    rw [atDst]
    rfl

private theorem toMoved
    (area : Area (r.state k).cpu.external d)
    (ctx : Context r k root who buf n true pa) (cap : n ≤ chunkMax)
    (back : Pipes.Back r k l root 0x202643 sp)
    (mv : Moved r k l Pipes.scratch (bytes pa) n (StackPart sp)) :
    ToReturn r k l root sp pa n := by
  refine ⟨back, ⟨mv.flow.order, ?_, mv.flow.quiet⟩, ?_⟩
  · intro i lo hi x xlo
    refine mv.flow.tick i lo hi x xlo ?_
    rintro (hs | ⟨j, hj, rfl⟩)
    · have := hs.1; omega
    · have := (ctx.span.bounds hj).1; omega
  · intro _ i ilt
    have lt : i < n := by rwa [Pipes.block_size] at ilt
    refine ⟨(ctx.span.bounds lt).1, ?_⟩
    have copied := mv.copied i lt
    have hi : i < chunkMax := Nat.lt_of_lt_of_le lt cap
    have addr := Pipes.scratchVal hi
    have liveSrc : ((r.state k).cpu.external[Pipes.scratch i]?).isSome :=
      area (Pipes.scratch i) (.inr ⟨by omega, by unfold chunkMax at hi ⊢; omega⟩)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp liveSrc
    change (r.state l).cpu.external[bytes pa i]? =
      some (Pipes.block r k n)[i]
    rw [copied, hb]
    congr 1
    simp only [Pipes.block, List.getElem_ofFn, Pipes.temp, ramReadByte]
    change b = ((r.state k).cpu.external[Pipes.scratch i]?).getD 0
    rw [hb]
    rfl

theorem sys_write_pipe {data : List UInt8}
    (h : Syscall r (k+n) root ret d true buf asked) (o : Ordinary r)
    (w : Window r k n d)
    (route : decision r (k+n) d true asked = .copy data.length)
    (ctx : Context r (k+n) root (actor d true) buf data.length false pa)
    (src : HoldsBytes (r.state (k+n)).cpu.external pa data) :
    let u := afterWrite n (copyCost buf data.length)
    Flow r (k+n) (k + (logSend u data.length + 6))
      (PipeWriteMask (reg (stage r (k+n)) 4) d) ∧
      Pipes.Receipt r k n (logSend u data.length) (logSend u data.length+6)
        root ret (num data.length) d (.send d data) := by
  let sp := reg (stage r (k+n)) 4
  have peer : (sampleAt r (k+n) d).buffer.reader = true := by
    unfold decision choose at route; dsimp only at route
    cases hpr : (sampleAt r (k+n) d).buffer.reader
    · simp [hpr] at route
    · rfl
  obtain ⟨lenEq, pos, fit, body0⟩ := h.workingWrite o w.area route
  have body : Body r (k+n) (k+(n+37)) root 0x202856 ret d true buf asked 14 (stride d) := by
    simpa [Nat.add_assoc] using body0
  have posN : 0 < data.length := lenEq ▸ amount_positive pos
  have capN : data.length ≤ chunkMax := lenEq ▸ amount_bound asked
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
  have flCall : Flow r (k+(n+37)) (k+(n+40)) (StackPart sp) := by
    rw [show k + (n + 40) = k + (n + 37) + 2 + 1 by omega]
    refine (Flow.plain prCall).trans (Flow.push stepCall ?_)
    exact Nat.le_trans (pipeSub8Bound stepCall.entry) sp37Le
  have fl40 : Flow r (k+n) (k+(n+40)) (StackPart sp) := fl37.trans flCall
  have fc := fromCall o body.dest body.room
  have callAt : AtCall r (k+(n+40)) root 0x205970 0x202863 (reg (stage r (k+(n+37))) 4 - 8)
      (process d true) 0x629980 buf (num data.length) := by
    have seen := fc.seen
    rw [body.proc, body.address, body.cap, ←lenEq, show k + (n + 37) + 3 = k + (n + 40) by omega] at seen
    exact seen
  have spRoom : Space (r.state (k+(n+40))).cpu.external (reg (stage r (k+(n+37))) 4 - 8) 11 :=
    fromCallSpace o body.dest body.space
  have hOver : Over r (k+n) (k+(n+40)) := body.over.trans fc.over
  have hHeld : Held r (k+n) (k+(n+40)) := fc.high.trans body.high
  have ctx' := ctx.move (fun x _ => hOver.frame x (by omega)) hHeld
  obtain ⟨back, zero, mv⟩ := copy_from_user o callAt (by decide) spRoom ctx'
    (hOver.frame.area w.area) posN capN
  have sp32Le : (reg (stage r (k+(n+37))) 4 - 8).toNat ≤ sp.toNat :=
    pipeStepDownLe body.room sp37Le
  have flProc : Flow r (k+(n+40)) (k + afterWrite n (copyCost buf data.length)) (PipeWriteMask sp d) := by
    have flRaw := mv.flow
    rw [show k + (n + 40) + copyCost buf data.length = k + afterWrite n (copyCost buf data.length) by
      unfold afterWrite; omega] at flRaw
    refine flRaw.allow ?_
    rintro y (hs | ⟨j, hj, rfl⟩)
    · exact .inl ⟨hs.1, Nat.lt_of_lt_of_le hs.2 sp32Le⟩
    · have sv := Pipes.scratchVal (Nat.lt_of_lt_of_le hj capN)
      exact .inr (.inr ⟨by omega, by omega⟩)
  let u := afterWrite n (copyCost buf data.length)
  have fromRet : Pipes.FromReturn r (k+(n+40)) (k+u) root (reg (stage r (k+(n+37))) 4 - 8)
      pa data.length := by
    have := fromMoved callAt ctx' capN back mv
    rw [show k + (n + 40) + copyCost buf data.length = k + u by unfold u afterWrite; omega] at this
    exact this
  have wr0 : reg (stage r (k+u)) 0 = 0 := by
    have := zero
    rw [show k + (n + 40) + copyCost buf data.length = k + u by unfold u afterWrite; omega] at this
    exact this
  have hRes := writeResume o fromRet.dest
  have flRes : Flow r (k+u) (k+(u+4)) (PipeWriteMask sp d) := by
    have h4 : k + u + 4 = k + (u + 4) := by omega
    rw [←h4]; exact Flow.plain hRes.still
  have wc : Pipes.WriteCall r k (n+37) root d data.length := lenEq ▸ body.asWrite w pos fit
  have copySite := Pipes.copyFromSite (l := k+u) (high := pa) o
    wc.dest wc.room capN (fun _ => by rw [wc.count, lenEq] at *; exact fromRet)
  obtain ⟨backS, bodyS, _, _⟩ := copySite
  have readyS : Pipes.WriteReady r k (u+4) root d data.length := by
    have a0 := fromCall o wc.dest wc.room
    have firstW := a0.over.wait (t := n+37+3) wc.frames
    have winW : Window r k (n+37+3) d :=
      ⟨firstW.frames, firstW.live wc.live, wc.sync.move firstW (a0.over.frame.head d), a0.over.frame.area wc.area⟩
    obtain ⟨_, win2, used2⟩ := fromRet.window winW
    have okH := backS.dest
    rw [writeTarget, decide_eq_false (fun h => h wr0), ite_eq_right (by decide)] at okH
    have stepW := Pipes.Over.plain (l := k+u) (u := k+(u+4)) (by
      have := hRes.still; rwa [show k + u + 4 = k + (u + 4) by omega] at this)
    exact ⟨win2.over stepW,
      by have hu : (Pipes.slot r k (u+4) d).buffer.used = (Pipes.slot r k u d).buffer.used := stepW.frame.used d
         rw [hu, used2]
         have hu0 : (Pipes.slot r k (n+40) d).buffer.used = (Pipes.slot r k (n+37) d).buffer.used := a0.over.frame.used d
         rw [hu0]; exact wc.space,
      wc.pos, okH, backS.saved 3 (by decide) |>.trans wc.count, backS.saved 14 (by decide) |>.trans wc.ring⟩
  obtain ⟨loadStill, _, _, sendStart⟩ := readyS.load o
  have flLoad : Flow r (k+(u+4)) (k+(u+4+6)) (PipeWriteMask sp d) := by
    simpa [Nat.add_assoc] using Flow.plain (P := PipeWriteMask sp d) loadStill
  have loopFlow : ∀ i ≤ data.length,
      Flow r (k+(u+4+6)) (k+(u+4+6+7*i)) (PipeWriteMask sp d) := by
    intro i hi
    induction i with
    | zero => simp only [Nat.mul_zero, Nat.add_zero]; exact .refl
    | succ i ih =>
      have prev := sendStart.prefix o (by omega : i ≤ data.length)
      have hpc := prev.dest
      rw [Loop.pc, ite_eq_left (by omega : i < data.length)] at hpc
      have iter := Pipes.writeIteration o hpc prev.area prev.ring prev.tail prev.count prev.idx
        (by omega) capN
      have idxLt : ((Pipes.current r k (u+4+6) d).head + (Pipes.slot r k (u+4+6) d).buffer.used + i) % chunkMax < chunkMax :=
        Nat.mod_lt _ (by decide)
      have cVal := Pipes.cellVal d idxLt
      have bd := baseLow d
      have flIter : Flow r (k+(u+4+6+7*i)) (k+(u+4+6+7*i)+7) (PipeWriteMask sp d) :=
        byteCopyFlow (P := PipeWriteMask sp d) iter.copy (by unfold chunkMax at idxLt cVal ⊢; omega)
          (.inr (.inl (by unfold chunkMax at idxLt cVal ⊢; omega)))
      rw [show k + (u + 4 + 6 + 7 * (i + 1)) = k + (u + 4 + 6 + 7 * i) + 7 by omega]
      exact (ih (by omega)).trans flIter
  have flLoop := loopFlow data.length (Nat.le_refl _)
  have endSend := sendStart.prefix o (Nat.le_refl data.length)
  have hEndPc := endSend.dest
  rw [Loop.pc, ite_eq_right (Nat.lt_irrefl _)] at hEndPc
  have addC := JobChannel.HTTPS.Agent.Low.addCount o hEndPc
  have putC := Pipes.storeCount o addC.dest (endSend.area.move addC.below)
    ((addC.other 0 (by decide)).trans endSend.addr)
  have bd := baseLow d
  have flPub : Flow r (k+(u+4+6+7*data.length)) (k+(logSend u data.length+1)) (PipeWriteMask sp d) := by
    have flAdd : Flow r (k+(u+4+6+7*data.length)) (k+(u+4+6+7*data.length)+1) (PipeWriteMask sp d) :=
      .plain addC.still
    have flSt : Flow r (k+(u+4+6+7*data.length)+1) (k+(u+4+6+7*data.length)+1+1) (PipeWriteMask sp d) :=
      storedFlow putC (by decide) (by
        have := Pipes.countVal d; omega) (fun j hj => by
        have := Pipes.countVal d
        have ba := Pipes.small_add (a := base d + 16) (i := j) (by omega)
        exact .inr (.inl (by omega)))
    have := flAdd.trans flSt
    rwa [show k + (u + 4 + 6 + 7 * data.length) + 1 + 1 = k + (logSend u data.length + 1) by
      unfold logSend; omega] at this
  have wrOk : Pipes.WriteCallOK r k (n+37) (logSend u data.length) root d
      pa data.length :=
    (wc.execute (u := u) (high := pa) o
      (fun _ => by rw [show k + (n + 37) + 3 = k + (n + 40) by omega]; exact fromRet)).1 wr0
  have fin := wrOk.finish body.stack o
  have flTail : Flow r (k+(logSend u data.length+1)) (k+(logSend u data.length+6)) (PipeWriteMask sp d) := by
    have := Flow.plain (P := PipeWriteMask sp d) fin.unwind.steps
    rwa [show k + (logSend u data.length + 1) = k + (logSend u data.length + 1) from rfl] at this
  have sent := (body.send (u := u) (high := pa) o w pos fit (fun _ => by
    rw [show k + (n+37) + 3 = k + (n+40) by omega,←lenEq]
    exact fromRet)).1 wr0
  rw [←lenEq] at sent
  refine ⟨?_,sent.exactBytes src rfl⟩
  exact (((((fl40.allow fun _ => Or.inl).trans flProc).trans flRes).trans flLoad).trans flLoop).trans
    (flPub.trans flTail)

theorem sys_read_pipe
    (h : Syscall r (k+n) root ret d false buf asked) (o : Ordinary r)
    (w : Window r k n d)
    (route : decision r (k+n) d false asked = .copy len)
    (ctx : Context r (k+n) root (actor d false) buf len true pa) :
    let ci := checkCost buf len
    let cj := copyCost buf len
    Flow r (k+n) (k + (afterRead n ci cj len + 19))
      (PipeReadMask (reg (stage r (k+n)) 4) d pa len) ∧
      Received r k n (afterRead n ci cj len) root ret pa d len := by
  obtain ⟨rfl, pos, liveU, mr0⟩ := h.workingRead o w.area w.bound route
  let sp := reg (stage r (k+n)) 4
  let who := actor d false
  let size := takeCount r (k+n) d asked
  let ci := checkCost buf size
  let cj := copyCost buf size
  let mid := afterCheck n ci
  have mr : MinRead r (k+n) (k+(n+41)) root ret d buf asked := by
    simpa [Nat.add_assoc] using mr0
  have posN : 0 < size := by have := amount_positive pos; unfold size takeCount; omega
  have capN : size ≤ chunkMax := Nat.le_trans (Nat.min_le_right _ _) (amount_bound asked)
  have fl0 : Flow r (k+n) (k+n+9) (StackPart sp) := readStartFlow (depth := 12) o h.toEntering
  have stSel : Still r (k+n+9) (k+n+25) := selectStill h o
  have stIns : Still r (k+n+25) (k+n+39) := readInspectStill h o pos w.area w.bound
  obtain ⟨b39, cnt39⟩ := h.inspectRead o pos w.area w.bound
  rw [ite_eq_right liveU] at b39
  obtain ⟨c39, _⟩ := Loop.compare o b39.dest 0xd8 rfl (by constructor; decide; decide; kernel_rfl)
  have m39 := minSize o c39.dest (by constructor; decide; decide; kernel_rfl)
  have stMin : Still r (k+n+39) (k+n+41) := c39.still.trans m39.still
  have fl41 : Flow r (k+n) (k+(n+41)) (StackPart sp) := by
    rw [show k + (n + 41) = k + n + 41 by omega]
    exact fl0.trans (.plain ((stSel.trans stIns).trans stMin))
  have sp41 : reg (stage r (k+(n+41))) 4 = sp - 56 := mr.stack.ptr
  have sp56Le : (sp - 56).toNat ≤ sp.toNat := by
    have hlo : 0x1200000 ≤ sp.toNat := h.stack.words.first.lo
    rw [BitVec.toNat_sub_of_le (by change 56 ≤ sp.toNat; omega)]
    change sp.toNat - 56 ≤ sp.toNat; omega
  have sp41Le : (reg (stage r (k+(n+41))) 4).toNat ≤ sp.toNat := by
    rw [sp41]; exact sp56Le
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
      exact (Flow.plain prP).trans (Flow.push stepP (Nat.le_trans (pipeSub8Bound stepP.entry) sp41Le))
    exact fl41.trans flP
  have prb := mr.probe o
  have readyPages := ctx.move (fun x _ => (mr.over.trans prb.over).frame x (by omega))
    (prb.high.trans mr.high)
  have prbIn : AtCall r (k+(n+47)) root 0x205890 0x2025eb (reg (stage r (k+(n+41))) 4 - 8)
      (Roles.procAddr who) buf (num size) 1 := by
    simpa [Nat.add_assoc, who, size, process] using prb.input
  have sp64Le : (reg (stage r (k+(n+41))) 4 - 8).toNat ≤ sp.toNat := pipeStepDownLe mr.room sp41Le
  obtain ⟨probeBack,probeZero,probeFlow⟩ := uaccess_ok (d := true) o prbIn (by decide)
    prb.space.rest.fst readyPages.words readyPages.span posN capN
  have flProbe : Flow r (k+(n+47)) (k + checkEnd n ci) (StackPart sp) := by
    rw [checkEnd,←Nat.add_assoc k (n+47)]
    exact probeFlow.allow fun _ hit => ⟨hit.1,Nat.lt_of_lt_of_le hit.2 sp64Le⟩
  have chkRule : CheckRule r k n ci root ret d buf asked := by
    intro _ _
    rw [checkEnd,←Nat.add_assoc k (n+47)]
    exact ⟨probeBack,stackStatic probeFlow,stackHigh probeFlow (by have := prbIn.cell.hi; omega),
      fun _ => probeFlow.cell⟩
  have checked0 := (h.probe o w route chkRule).2 (by
    unfold status checkEnd
    rw [←Nat.add_assoc]
    exact probeZero)
  have hChkDest : Reached r (k + checkEnd n ci) root 0x2025eb := by
    rw [checkEnd,←Nat.add_assoc k (n+47)]
    exact probeBack.dest
  have cRes := checkResume o hChkDest
  have flChkRes : Flow r (k + checkEnd n ci) (k + mid) (StackPart sp) := by
    have := Flow.plain (P := StackPart sp) cRes.still
    rwa [show k + checkEnd n ci + 4 = k + mid by unfold mid afterCheck checkEnd; omega] at this
  have rc0 := checked0.asRead w pos liveU
  have ptr0 := readCountPtr o rc0.dest
  have ready0 : Pipes.ReadReady r k (mid+1) root d size := by
    have a0 := rc0.toWindow.move (t := mid+1) ptr0.still
    exact ⟨a0, Nat.le_trans rc0.ready (Nat.le_of_eq (ptr0.below.used d).symm),
      posN, ptr0.dest, (ptr0.other 3 (by decide)).trans rc0.count,
      (ptr0.other 13 (by decide)).trans rc0.ring⟩
  obtain ⟨loadSt, rStart⟩ := ready0.load o
  have flRLoad : Flow r (k + mid) (k + (mid + 4)) (StackPart sp) := by
    have := Flow.plain (P := StackPart sp) (ptr0.still.trans loadSt)
    simpa [mid, Nat.add_assoc] using this
  have rLoopFlow : ∀ i ≤ size,
      Flow r (k+(mid+4)) (k+(mid+4+7*i)) (PipeReadMask sp d pa size) := by
    intro i hi
    induction i with
    | zero => simp only [Nat.mul_zero, Nat.add_zero]; exact .refl
    | succ i ih =>
      have prev := rStart.prefix o (by omega : i ≤ size)
      have hpc := prev.dest
      rw [Loop.pc, ite_eq_left (by omega : i < size)] at hpc
      have iter := Pipes.readIteration o hpc prev.area prev.ring prev.first prev.count prev.idx
        (by omega) capN
      have ilt : i < chunkMax := Nat.lt_of_lt_of_le (by omega) capN
      have sv := Pipes.scratchVal ilt
      have flIter : Flow r (k+(mid+4+7*i)) (k+(mid+4+7*i)+7) (PipeReadMask sp d pa size) :=
        byteCopyFlow iter.copy (by unfold chunkMax at ilt; omega)
          (.inr (.inl (.inr ⟨by omega, by omega⟩)))
      rw [show k + (mid + 4 + 7 * (i + 1)) = k + (mid + 4 + 7 * i) + 7 by omega]
      exact (ih (by omega)).trans flIter
  have flRLoop : Flow r (k+(mid+4)) (k + toAt mid size) (PipeReadMask sp d pa size) := by
    simpa [toAt] using rLoopFlow size (Nat.le_refl _)
  have stg0 : Pipes.Staged r k mid (toAt mid size) root d size := rc0.toReadEntry.staged o
  have spStg : reg (stage r (k + toAt mid size)) 4 = reg (stage r (k + mid)) 4 :=
    stg0.fixed 4 (by decide) (by decide) (by decide) (by decide)
  have spMidEq : reg (stage r (k + mid)) 4 = sp - 56 := checked0.stack.ptr
  have spStgLe : (reg (stage r (k + toAt mid size)) 4).toNat ≤ sp.toNat := by
    rw [spStg, spMidEq]; exact sp56Le
  have roomStg : Cell (r.state (k + toAt mid size)).cpu.external
      (reg (stage r (k + toAt mid size)) 4 - 8) := by
    rw [spStg]; exact stg0.frame.cell checked0.room
  have tcS := toSrc o stg0.dest
  have tcP := toProc o tcS.dest
  have tcD := toDst o tcP.dest
  have tcN := toLen o tcD.dest
  have prTc : Still r (k + toAt mid size) (k + toAt mid size + 4) :=
    ((tcS.still.trans tcP.still).trans tcD.still).trans tcN.still
  have spTcEq : reg (stage r (k + toAt mid size + 4)) 4 = reg (stage r (k + toAt mid size)) 4 := by
    rw [tcN.other 4 (by decide), tcD.other 4 (by decide), tcP.other 4 (by decide), tcS.other 4 (by decide)]
  have stepTc : Pushed r (k + toAt mid size + 4) root 0x205b90
      (reg (stage r (k + toAt mid size)) 4 - 8) 0x202643 :=
    call o tcN.dest (by rw [spTcEq]) (roomStg.transport prTc.frame) 0x354d
      (by constructor; decide; decide; kernel_rfl) (by decide)
  have flToCall : Flow r (k + toAt mid size) (k + toAt mid size + 5) (PipeReadMask sp d pa size) :=
    ((Flow.plain prTc).trans (Flow.push stepTc (Nat.le_trans (pipeSub8Bound stepTc.entry) spStgLe))).allow
      fun _ => Or.inl
  have spaceAtStg : Space (r.state (k + toAt mid size)).cpu.external
      (reg (stage r (k + toAt mid size)) 4) 12 := by
    rw [spStg]; exact checked0.space.move fun _ c => stg0.frame.cell c
  have tc0 := toCall o stg0.dest roomStg
  have callAt : AtCall r (k + toAt mid size + 5) root 0x205b90 0x202643
      (reg (stage r (k + mid)) 4 - 8) (process d false) buf 0x629980 (num size) := by
    have seen := tc0.seen
    rw [spStg, stg0.fixed 15 (by decide) (by decide) (by decide) (by decide),
      stg0.fixed 14 (by decide) (by decide) (by decide) (by decide),
      stg0.count, checked0.proc, checked0.address] at seen
    exact seen
  have spRoom : Space (r.state (k + toAt mid size + 5)).cpu.external (reg (stage r (k + mid)) 4 - 8) 11 := by
    rw [←spStg]; exact toCallSpace o stg0.dest spaceAtStg
  have hHeld : Held r (k+n) (k + toAt mid size + 5) :=
    tc0.high.trans (stg0.frame.high.trans checked0.high)
  have lowStg := readStagingLow rc0.toReadEntry o
  have wordsAtCall : BulkRow who (r.state (k + toAt mid size + 5)).cpu.external :=
    ((ctx.words.move checked0.over.frame).preserve (by simpa [toAt] using lowStg)).move tc0.over.frame
  have areaAtCall : Area (r.state (k + toAt mid size + 5)).cpu.external d :=
    tc0.over.frame.area stg0.area
  have ctx' : Context r (k + toAt mid size + 5) root who buf size true pa :=
    ⟨ctx.map.keep hHeld,wordsAtCall,ctx.span.keep hHeld.ram,ctx.resident.move ctx.span hHeld.ram⟩
  obtain ⟨back, zero, mv⟩ := copy_to_user o callAt (by decide) spRoom ctx' areaAtCall posN capN
  have spMid64Le : (reg (stage r (k + mid)) 4 - 8).toNat ≤ sp.toNat :=
    pipeStepDownLe checked0.room (by rw [spMidEq]; exact sp56Le)
  let uR := afterRead n ci cj size
  have flToProc : Flow r (k + toAt mid size + 5) (k + uR) (PipeReadMask sp d pa size) := by
    have flRaw := mv.flow
    rw [show k + toAt mid size + 5 + cj = k + uR by unfold uR afterRead cj mid; omega] at flRaw
    refine flRaw.allow ?_
    rintro y (hs | ⟨j, hj, rfl⟩)
    · exact .inl ⟨hs.1, Nat.lt_of_lt_of_le hs.2 spMid64Le⟩
    · exact .inr (.inr ⟨j, hj, rfl⟩)
  have toRet : Pipes.ToReturn r (k + toAt mid size + 5) (k + uR) root
      (reg (stage r (k + mid)) 4 - 8) pa size := by
    have := toMoved areaAtCall ctx' capN back mv
    rw [show k + toAt mid size + 5 + cj = k + uR by unfold uR afterRead cj mid; omega] at this
    exact this
  have toZero : reg (stage r (k + uR)) 0 = 0 := by
    have := zero
    rw [show k + toAt mid size + 5 + cj = k + uR by unfold uR afterRead cj mid; omega] at this
    exact this
  have rRes := readResume o toRet.dest
  have flRRes : Flow r (k + uR) (k + (uR + 3)) (PipeReadMask sp d pa size) := by
    rw [show k + (uR + 3) = k + uR + 3 by omega]; exact Flow.plain rRes.still
  have rcOk := (rc0.execute (u := uR) (high := pa) o
    (fun _ _ => by simpa [toAt] using toRet)).1 toZero
  have copyToRun := Pipes.copyToSite (l := k + uR) (high := pa) o
    stg0.dest roomStg capN (fun _ => by rw [spStg]; exact toRet)
  obtain ⟨_, gapTo, _, movedTo⟩ := copyToRun
  obtain ⟨copyGap, _⟩ := movedTo toZero
  have gapTo' : Over r (k + toAt mid size) (k + (uR + 3)) := by
    simpa [Nat.add_assoc] using gapTo
  have dAt : Reached r (k + (uR + 3)) root 0x20264f := by simpa [Nat.add_assoc] using copyGap.dest
  have cAt : reg (stage r (k + (uR + 3))) 3 = num size :=
    (by simpa [Nat.add_assoc] using copyGap.count : reg (stage r (k + (uR + 3))) 3 = reg (stage r (k + toAt mid size)) 3).trans stg0.count
  have aAt : reg (stage r (k + (uR + 3))) 12 = base d + 16 :=
    (by simpa [Nat.add_assoc] using copyGap.addr : reg (stage r (k + (uR + 3))) 12 = reg (stage r (k + toAt mid size)) 12).trans stg0.addr
  have rcAt : Pipes.ReadCopied r k (uR + 3) root d size :=
    ⟨stg0.toWindow.over (t := uR + 3) gapTo',
      Nat.le_trans rc0.ready (Nat.le_of_eq ((gapTo'.frame.used d).trans stg0.used).symm),
      dAt, cAt, aAt⟩
  have getH := readHeadAgain o rcAt.dest (by rw [rcAt.addr, prevHead]) rcAt.area.stage.head.toBacked
  have addH := addHead o getH.dest
  have wrapH := wrapHead o addH.dest
  have stHead : Still r (k+(uR+3)) (k+(uR+3)+3) := getH.still.trans (addH.still.trans wrapH.still)
  have availH := rcAt.area.move stHead.frame
  have putH := Pipes.storeHead o wrapH.dest availH
    (by rw [wrapH.other 12 (by decide), addH.other 12 (by decide), getH.other 12 (by decide), rcAt.addr])
  have bd := baseLow d
  have flHead : Flow r (k+(uR+3)) (k+(uR+7)) (PipeReadMask sp d pa size) := by
    have flStH : Flow r (k+(uR+3)+3) (k+(uR+3)+3+1) (PipeReadMask sp d pa size) :=
      storedFlow putH (by decide) (by have := Pipes.headVal d; omega) (fun j hj => by
        have := Pipes.headVal d
        have ba := Pipes.small_add (a := base d + 12) (i := j) (by omega)
        exact .inr (.inl (.inl (by omega))))
    have := (Flow.plain stHead).trans flStH
    rwa [show k + (uR + 3) + 3 + 1 = k + (uR + 7) by omega] at this
  have advH := rcAt.head o
  have putRed := Pipes.storeReduced o advH.dest advH.area advH.addr
  have flRed : Flow r (k+(uR+7)) (k+(uR+8)) (PipeReadMask sp d pa size) := by
    have flStR : Flow r (k+(uR+7)) (k+(uR+7)+1) (PipeReadMask sp d pa size) :=
      storedFlow putRed (by decide) (by have := Pipes.countVal d; omega) (fun j hj => by
        have := Pipes.countVal d
        have ba := Pipes.small_add (a := base d + 16) (i := j) (by omega)
        exact .inr (.inl (.inl (by omega))))
    rwa [show k + (uR + 7) + 1 = k + (uR + 8) by omega] at flStR
  have finR := (rcOk.finish checked0.stack o).1
  have flTail : Flow r (k+(uR+8)) (k+(uR+19)) (PipeReadMask sp d pa size) := by
    have := Flow.plain (P := PipeReadMask sp d pa size) finR.unwind.steps
    rwa [show k + (uR + 3 + 4 + 1) = k + (uR + 8) by omega,
         show k + (uR + 3 + 4 + 12) = k + (uR + 19) by omega] at this
  have flPre : Flow r (k+n) (k + (mid + 4)) (PipeReadMask sp d pa size) :=
    (((fl47.trans flProbe).trans flChkRes).trans flRLoad).allow fun _ => Or.inl
  have received := (checked0.receive (u := uR) (high := pa) o w pos liveU (fun _ _ => toRet)).1 toZero
  refine ⟨?_,received⟩
  exact ((((flPre.trans flRLoop).trans flToCall).trans flToProc).trans flRRes).trans
    ((flHead.trans flRed).trans flTail)

end JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy

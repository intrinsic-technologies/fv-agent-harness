import Harness.Proofs.SyscallDispatch
import Harness.Proofs.CopyPages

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
open Pipes (Over Static Above Area Region Window Frames Waits base baseLow sampleAt HoldsBytes actor process openAt)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
variable {l u : Nat} {mem mem' : Ram} {sp ret addr buf asked : Word} {slot : Fin 16}
variable {d : Harness.Pipe} {wr : Bool} {live : Present} {len : Nat}

def PipeWriteMask (sp : Word) (d : Harness.Pipe) (x : Word) : Prop :=
  StackPart sp x ∨ Region d x

def PipeReadMask (sp : Word) (d : Harness.Pipe) (who : Fin 16) (buf : Word) (len : Nat)
    (x : Word) : Prop :=
  StackPart sp x ∨ Region d x ∨ ∃ j < len, x = userByte who buf j

theorem region_disjoint_low (h : Region d x) : 0x212960 ≤ x.toNat ∧ x.toNat < 0x62a980 := by
  have bd : 0x212960 ≤ (base d).toNat ∧ (base d).toNat + 4120 ≤ 0x216a00 := by
    cases d <;> decide
  rcases h with h1 | h2
  · omega
  · unfold chunkMax at h2; omega

theorem pipeWriteMask_offLow (h : PipeWriteMask sp d x) (lo : x.toNat < 0x212960) : False := by
  rcases h with hs | hr
  · have := hs.1; omega
  · have := (region_disjoint_low hr).1; omega

theorem pipeWriteMask_offAbove (spLo : 0x1200000 ≤ sp.toNat)
    (h : PipeWriteMask sp d x) (ge : sp.toNat ≤ x.toNat) : False := by
  rcases h with hs | hr
  · have := hs.2; omega
  · have := (region_disjoint_low hr).2; omega

theorem pipeReadMask_offLow {who : Fin 16} (spSpan : Span live buf.toNat len)
    (h : PipeReadMask sp d who buf len x) (lo : x.toNat < 0x212960) : False := by
  rcases h with hs | hr | ⟨j, hj, rfl⟩
  · have := hs.1; omega
  · have := (region_disjoint_low hr).1; omega
  · have := (userByte_bounds who spSpan hj).1; omega

theorem storedFlow {P : Word → Prop} {w : BitVec n}
    (st : Pipes.Stored r k root q p w)
    (_div : n % 8 = 0) (hi : p.toNat + n / 8 ≤ 0x1200000)
    (mask : ∀ j < n / 8, P (p + BitVec.ofNat 64 j)) :
    Flow r k (k+1) P := by
  have frameEq : ∀ x : Word, Protected x → ¬ P x →
      (r.state (k+1)).cpu.external[x]? = (r.state k).cpu.external[x]? := by
    intro x hx nP
    rcases hx with low | high
    · rw [st.result x low]
      refine memStore_getElem?_of_ne _ _ _ _ ?_
      intro j hj eq
      exact nP (eq ▸ mask j hj)
    · exact st.frame.high.ram x high
  refine ⟨Nat.le_succ _, fun j lo hiJ => by rw [show j = k by omega]; exact st.quiet,
    st.frame.high.fixed, ?_, frameEq, ?_⟩
  · intro j lo hiJ y ylo nP
    rw [show j = k by omega]
    exact frameEq y (.inl (by omega)) nP
  · intro x hx hlive
    rcases hx with low | high
    · rw [st.result x low]
      by_cases hit : ∃ j < n / 8, x = p + BitVec.ofNat 64 j
      · rcases hit with ⟨j, hj, rfl⟩
        have hlen : n / 8 ≤ 2^64 := by omega
        rw [memStore_getElem?_self_of_le _ _ _ hlen j hj]
        rfl
      · rw [memStore_getElem?_of_ne _ _ _ _ (fun j hj eq => hit ⟨j, hj, eq.symm⟩)]
        exact hlive
    · rw [st.frame.high.ram x high]; exact hlive

theorem byteCopyFlow {P : Word → Prop} {dst : Word} {b : UInt8}
    (c : Pipes.ByteCopy r k dst b) (hi : dst.toNat + 1 ≤ 0x1200000) (mask : P dst) :
    Flow r k (k+7) P := by
  have frameMid : ∀ x : Word, Protected x → ¬ P x →
      (r.state (k+4)).cpu.external[x]? = (r.state (k+3)).cpu.external[x]? := by
    intro x hx nP
    rcases hx with low | high
    · rw [c.write x low]
      refine memStore_getElem?_of_ne _ _ _ _ ?_
      intro j hj eq
      have hj0 : j = 0 := by change j < 1 at hj; omega
      subst hj0
      rw [BitVec.add_zero] at eq
      exact nP (eq ▸ mask)
    · have h1 := c.frame.high.ram x high
      have h2 := c.before.high.ram x high
      have h3 := c.after.high.ram x high
      rw [←h3, h1, ←h2]
  have flMid : Flow r (k+3) (k+4) P := by
    refine ⟨Nat.le_succ _, fun j lo hiJ => by rw [show j = k+3 by omega]; exact c.quiet,
      ?_, ?_, frameMid, ?_⟩
    · have h1 := c.frame.high.fixed
      have h2 := c.before.high.fixed
      have h3 := c.after.high.fixed
      rw [←h3, h1, ←h2]
    · intro j lo hiJ y ylo nP
      rw [show j = k+3 by omega]
      exact frameMid y (.inl (by omega)) nP
    · intro x hx hlive
      rcases hx with low | high
      · rw [c.write x low]
        by_cases eq : x = dst
        · subst eq
          have hs := memStore_getElem?_self_of_le (r.state (k+3)).cpu.external x b.toBitVec (by decide) 0 (by decide)
          rw [BitVec.add_zero] at hs
          rw [hs]; rfl
        · rw [memStore_getElem?_of_ne _ _ _ _ (fun j hj h => by
            have hj0 : j = 0 := by change j < 1 at hj; omega
            subst hj0; rw [BitVec.add_zero] at h; exact eq h.symm)]
          exact hlive
      · have h1 := c.frame.high.ram x high
        have h2 := c.before.high.ram x high
        have h3 := c.after.high.ram x high
        rw [←h3, h1, ←h2]; exact hlive
  exact ((Flow.plain c.before).trans flMid).trans (.plain c.after)

theorem pipeSub8Bound (c : Cell mem (sp - 8)) : (sp - 8).toNat + 8 ≤ sp.toNat := by
  have hlo := c.lo; have hhi := c.hi
  have hsub : (sp - 8 + 8).toNat = (sp - 8).toNat + 8 := by
    rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.sub_add_cancel] at hsub; omega

private theorem flowPushChain {z : Word} (p : Pushed r k root q (reg (stage r k) 4 - 8) a)
    (le : (reg (stage r k) 4).toNat ≤ z.toNat) :
    Flow r k (k+1) (StackPart z) :=
  Flow.push p (Nat.le_trans (pipeSub8Bound p.entry) le)

theorem pipeStepDownLe {z : Word} (c : Cell mem (sp - 8)) (le : sp.toNat ≤ z.toNat) :
    (sp - 8).toNat ≤ z.toNat :=
  Nat.le_trans (by have := pipeSub8Bound c; omega) le

theorem readStartFlow {depth : Nat} (o : Ordinary r) (a : Entering r k root 0x202520 ret (depth+7)) :
    Flow r k (k+9) (StackPart (reg (stage r k) 4)) := by
  let sp := reg (stage r k) 4
  have s0 := a.stack
  have h0 := push o a.dest rfl s0.free.fst 0x55 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have s1 := s0.push h0
  have h1 := readRbp o h0.dest
  have s2 := s1.still h1.still (h1.other 4 (by decide))
  have le2 : (reg (stage r (k+2)) 4).toNat ≤ sp.toNat := by
    rw [h1.other 4 (by decide), h0.ptr]; exact pipeStepDownLe s0.free.fst (Nat.le_refl _)
  have h2 := pushHi o h1.dest rfl s2.free.fst 0x57 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have s3 := s2.push h2
  have le3 : (reg (stage r (k+3)) 4).toNat ≤ sp.toNat := by
    rw [h2.ptr]; exact pipeStepDownLe s2.free.fst le2
  have h3 := pushHi o h2.dest rfl s3.free.fst 0x56 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have s4 := s3.push h3
  have le4 : (reg (stage r (k+4)) 4).toNat ≤ sp.toNat := by
    rw [h3.ptr]; exact pipeStepDownLe s3.free.fst le3
  have h4 := pushHi o h3.dest rfl s4.free.fst 0x55 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have s5 := s4.push h4
  have le5 : (reg (stage r (k+5)) 4).toNat ≤ sp.toNat := by
    rw [h4.ptr]; exact pipeStepDownLe s4.free.fst le4
  have h5 := pushHi o h4.dest rfl s5.free.fst 0x54 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have s6 := s5.push h5
  have le6 : (reg (stage r (k+6)) 4).toNat ≤ sp.toNat := by
    rw [h5.ptr]; exact pipeStepDownLe s5.free.fst le5
  have h6 := push o h5.dest rfl s6.free.fst 0x53 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have s7 := s6.push h6
  have le7 : (reg (stage r (k+7)) 4).toNat ≤ sp.toNat := by
    rw [h6.ptr]; exact pipeStepDownLe s6.free.fst le6
  have h7 := push o h6.dest rfl s7.free.fst 0x50 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have h8 := badFdRead o h7.dest
  exact (((((((flowPushChain h0 (Nat.le_refl _)).trans (.plain h1.still)).trans
    (flowPushChain h2 le2)).trans (flowPushChain h3 le3)).trans
    (flowPushChain h4 le4)).trans (flowPushChain h5 le5)).trans
    ((flowPushChain h6 le6).trans (flowPushChain h7 le7))).trans (.plain h8.still)

theorem writeStartFlow {depth : Nat} (o : Ordinary r) (a : Entering r k root 0x202720 ret (depth+3)) :
    Flow r k (k+5) (StackPart (reg (stage r k) 4)) := by
  let sp := reg (stage r k) 4
  have s0 := a.stack
  have h0 := push o a.dest rfl s0.free.fst 0x55 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have s1 := s0.push h0
  have h1 := writeRbp o h0.dest
  have s2 := s1.still h1.still (h1.other 4 (by decide))
  have le2 : (reg (stage r (k+2)) 4).toNat ≤ sp.toNat := by
    rw [h1.other 4 (by decide), h0.ptr]; exact pipeStepDownLe s0.free.fst (Nat.le_refl _)
  have h2 := pushHi o h1.dest rfl s2.free.fst 0x56 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have s3 := s2.push h2
  have le3 : (reg (stage r (k+3)) 4).toNat ≤ sp.toNat := by
    rw [h2.ptr]; exact pipeStepDownLe s2.free.fst le2
  have h3 := push o h2.dest rfl s3.free.fst 0x53 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have h4 := badFdWrite o h3.dest
  exact ((((flowPushChain h0 (Nat.le_refl _)).trans (.plain h1.still)).trans
    (flowPushChain h2 le2)).trans (flowPushChain h3 le3)).trans (.plain h4.still)

theorem selectStill (s : Syscall r k root ret d wr addr asked) (o : Ordinary r) :
    Still r (k + pushes wr + 2) (k + pushes wr + 18) := by
  have a : Prepared r k (k+pushes wr+2) root (site wr 0x202535 0x20272e) ret wr 12 := by
    cases wr
    · exact readStart (depth := 12) o s.toEntering
    · exact writeStart (depth := 12) o s.toEntering
  have view := s.wire.over a.over.frame
  have first := find o a.dest view
    ((a.regs 7 (by decide) (by decide) (by decide)).trans s.proc)
    ((a.regs 6 (by decide) (by decide) (by decide)).trans s.handle)
  have link := locate o first
  obtain ⟨_, cap, _, _⟩ := sizeBound o link.dest
  simpa [Nat.add_assoc] using link.still.trans cap

theorem readInspectStill (s : Syscall r k root ret d false addr asked) (o : Ordinary r)
    (pos : asked ≠ 0) (area : Area (r.state k).cpu.external d) (bound : used r k d ≤ 4096) :
    Still r (k+25) (k+39) := by
  have sel : Selected r k (k+25) root ret d false addr asked := s.select o
  have file : reg (stage r (k+25)) 12 = openAt d false := sel.file
  have a1 := loadField o sel.dest 0 (.sib 12 none 0 (.d8 4)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+25)) 12 + 4 = _; rw [file]) sel.wire.kindBytes
  have v1 : reg (stage r (k+26)) 0 = 3 := a1.val.trans (by rw [sel.wire.kind]; rfl)
  obtain ⟨b1, tb1⟩ := cmpKind o a1.dest 0xf8 1 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (k+27)) = cmpSpec (lo (stage r (k+26)) 0) 1 at tb1
  have c1 := cond32 o b1.dest 4 0xdb false (by rw [cc, tb1, lo, v1]; rfl)
    (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨e1, te1⟩ := cmpKind o c1.dest 0xf8 2 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (k+29)) = cmpSpec (lo (stage r (k+28)) 0) 2 at te1
  have f1 := cond32 o e1.dest 4 0xc9 false (by rw [cc, te1, lo, c1.regs, b1.regs, v1]; rfl)
    (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨g1, tg1⟩ := cmpKind o f1.dest 0xf8 3 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (k+31)) = cmpSpec (lo (stage r (k+30)) 0) 3 at tg1
  have z1 := cond32 o g1.dest 5 0xd6 false
    (by rw [cc, tg1, lo, f1.regs, e1.regs, c1.regs, b1.regs, v1]; rfl)
    (by constructor; decide; decide; kernel_rfl) (by decide)
  have st1 : Still r (k+25) (k+32) :=
    ((a1.still.trans b1.still).trans (c1.still.trans e1.still)).trans (f1.still.trans (g1.still.trans z1.still))
  have rt : Body r k (k+32) root 0x2025a9 ret d false addr asked 12 (openAt d false) := s.readType o
  obtain ⟨a2, f2⟩ := isEmpty1 o rt.dest (by constructor; decide; decide; kernel_rfl)
  rw [rt.count] at f2
  have b2 := cond32 o a2.dest 4 0x14e _ f2 (by constructor; decide; decide; kernel_rfl) (by decide)
  have st2 : Still r (k+32) (k+34) := a2.still.trans b2.still
  have rc : Body r k (k+34) root 0x2025b2 ret d false addr asked 12 (openAt d false) := by
    have := rt.readCount o; rwa [ite_eq_right pos] at this
  have a3 := loadField o rc.dest 0 (.sib 12 none 0 (.d8 8)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+34)) 12 + 8 = _; rw [rc.ref]) rc.wire.linkBytes
  have b3 := readStride o a3.dest (by constructor; decide; decide; kernel_rfl)
  have st3 : Still r (k+34) (k+36) := a3.still.trans b3.still
  have rr : Body r k (k+36) root 0x2025be ret d false addr asked 13 (stride d) := rc.readRing o
  have a4 := loadField o rr.dest 0 (.base 13 (.d32 0x212970)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+36)) 13 + 0x212970 = _; rw [rr.ref, countAt])
    (rr.over.frame.area area).count.toBacked
  have cnt : reg (stage r (k+37)) 0 = num (used r k d) :=
    a4.val.trans (congrArg num (rr.over.frame.used d))
  obtain ⟨b4, f4⟩ := isEmpty0 o a4.dest (by constructor; decide; decide; kernel_rfl)
  rw [cnt] at f4
  have br4 : cc (stage r (k+38)) 4 = decide (used r k d = 0) := by
    rw [f4, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨fun z => (num_small (i := used r k d) (by omega)).symm.trans (congrArg BitVec.toNat z),
      fun z => by rw [z]; rfl⟩
  have c4 := cond32 o b4.dest 4 0x136 _ br4 (by constructor; decide; decide; kernel_rfl) (by decide)
  have st4 : Still r (k+36) (k+39) := a4.still.trans (b4.still.trans c4.still)
  exact ((st1.trans st2).trans st3).trans st4

theorem emptyReadFlow (s : Syscall r k root ret d false addr asked) (o : Ordinary r)
    (pos : asked ≠ 0) (area : Area (r.state k).cpu.external d) (empty : used r k d = 0) :
    Flow r k (k+52) (StackPart (reg (stage r k) 4)) := by
  have fl0 : Flow r k (k+9) (StackPart (reg (stage r k) 4)) :=
    readStartFlow (depth := 12) o s.toEntering
  have stSel : Still r (k+9) (k+25) := selectStill s o
  have stIns : Still r (k+25) (k+39) := readInspectStill s o pos area (by omega)
  have b0 := (s.inspectRead o pos area (by omega)).1
  rw [ite_eq_left empty] at b0
  have a := clearResult o b0.dest (by constructor; decide; decide; kernel_rfl)
  have link := b0.wire.plain a.below
  obtain ⟨b, _⟩ := peerGone o a.dest (.base 13 (.d32 0x212968)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+40)) 13 + 0x212968 = base d + 8
        rw [a.other 13 (by decide), b0.ref]; cases d <;> rfl) link.peer
  have c := setStatus o b.dest
  have f := scale o c.dest
  have z : Retained r (k+43) root 0x202686 :=
    jump32 o f.dest 0xffffff6c (by constructor; decide; decide; kernel_rfl) (by decide)
  have go : Still r (k+39) (k+44) := (a.still.trans b.still).trans (c.still.trans (f.still.trans z.still))
  have pos44 : reg (stage r (k+44)) 4 = reg (stage r (k+39)) 4 := by
    rw [z.regs, f.other 4 (by decide), c.other 4 (by decide), b.regs, a.other 4 (by decide)]
  have done := (b0.toPath.step go z.dest pos44 (by intro e; cases e)).stack.read o z.dest
  exact fl0.trans (.plain (((stSel.trans stIns).trans go).trans done.steps))

theorem writeInspectStill (s : Syscall r k root ret d true addr asked) (o : Ordinary r)
    (peer : (sampleAt r k d).buffer.reader = true) (pos : asked ≠ 0)
    (area : Area (r.state k).cpu.external d) (fit : used r k d + amount asked ≤ 4096) :
    Still r (k+21) (k+37) := by
  have sel : Selected r k (k+21) root ret d true addr asked := s.select o
  have file : reg (stage r (k+21)) 14 = openAt d true := sel.file
  have a1 := loadField o sel.dest 6 (.base 14 (.d8 4)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+21)) 14 + 4 = _; rw [file]) sel.wire.kindBytes
  have v1 : reg (stage r (k+22)) 6 = 4 := a1.val.trans (by rw [sel.wire.kind]; rfl)
  have b1 := writeDefault o a1.dest
  obtain ⟨c1, tc1⟩ := cmpKind o b1.dest 0xfe 1 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (k+24)) = cmpSpec (lo (stage r (k+23)) 6) 1 at tc1
  have e1 := cond8 o c1.dest 4 0x4f false (by rw [cc, tc1, lo, b1.other 6 (by decide), v1]; rfl)
    (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨f1, tf1⟩ := cmpKind o e1.dest 0xfe 4 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (k+26)) = cmpSpec (lo (stage r (k+25)) 6) 4 at tf1
  have z1 := cond32 o f1.dest 5 0x11e false
    (by rw [cc, tf1, lo, e1.regs, c1.regs, b1.other 6 (by decide), v1]; rfl)
    (by constructor; decide; decide; kernel_rfl) (by decide)
  have st1 : Still r (k+21) (k+27) :=
    (a1.still.trans (b1.still.trans c1.still)).trans (e1.still.trans (f1.still.trans z1.still))
  have wt : Body r k (k+27) root 0x20279b ret d true addr asked 14 (openAt d true) := sel.writeType o
  have a2 := loadField o wt.dest 0 (.base 14 (.d8 8)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+27)) 14 + 8 = _; rw [wt.ref]) wt.wire.linkBytes
  have b2 := writeStride o a2.dest (by constructor; decide; decide; kernel_rfl)
  have off2 : reg (stage r (k+29)) 14 = stride d := by
    have hval : reg (stage r (k+28)) 0 = num (Pipes.index d).val := by
      have := a2.val; rw [wt.wire.channel] at this; exact this
    rw [b2.val, hval]; cases d <;> rfl
  have pr2 := a2.still.trans b2.still
  obtain ⟨c2, fl2⟩ := peerGone o b2.dest (.base 14 (.d32 0x212964)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+29)) 14 + 0x212964 = base d + 4; rw [off2]; cases d <;> rfl)
    (wt.wire.plain pr2.frame).peer
  have e2 := cond32 o c2.dest 4 0x95 _ fl2 (by constructor; decide; decide; kernel_rfl) (by decide)
  have st2 : Still r (k+27) (k+31) := pr2.trans (c2.still.trans e2.still)
  have wr0 : Body r k (k+31) root 0x2027b4 ret d true addr asked 14 (stride d) := by
    have := s.inspectWrite o; rwa [ite_eq_left peer] at this
  obtain ⟨a3, f3⟩ := isEmpty1 o wr0.dest (by constructor; decide; decide; kernel_rfl)
  rw [wr0.count] at f3
  have b3 := cond32 o a3.dest 4 0x95 _ f3 (by constructor; decide; decide; kernel_rfl) (by decide)
  have st3 : Still r (k+31) (k+33) := a3.still.trans b3.still
  have wc : Body r k (k+33) root 0x2027bd ret d true addr asked 14 (stride d) := by
    have := wr0.writeCount o; rwa [ite_eq_right pos] at this
  have a4 := ringMax o wc.dest
  have step4 := wc.over.trans (.plain a4.still)
  have us4 : used r (k+34) d = used r k d := step4.frame.used d
  have b4 := subUsed o a4.dest (step4.frame.area area) (by rw [us4]; omega)
    ((a4.other 14 (by decide)).trans wc.ref) a4.val
  obtain ⟨c4, cmp4⟩ := Loop.compare o b4.dest 0xc3 rfl (by constructor; decide; decide; kernel_rfl)
  have cond4 : cc (stage r (k+36)) 6 = true := by
    have cap := amount_bound asked
    change flags (stage r (k+36)) = cmpSpec (reg (stage r (k+35)) 3) (reg (stage r (k+35)) 0) at cmp4
    rw [cc, cmp4, belowOrEqual, b4.val, us4, b4.other 3 (by decide), a4.other 3 (by decide), wc.cap,
      num_small (i := amount asked) (by omega), num_small (i := 4096 - used r k d) (by omega)]
    exact decide_eq_true (by omega)
  have e4 := cond32 o c4.dest 6 0x84 true cond4 (by constructor; decide; decide; kernel_rfl) (by decide)
  have st4 : Still r (k+33) (k+37) := (a4.still.trans b4.still).trans (c4.still.trans e4.still)
  exact ((st1.trans st2).trans st3).trans st4

end Dispatch
end JobChannel.HTTPS.Agent.Low

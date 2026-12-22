import Harness.Proofs.ChannelOps

set_option autoImplicit false
set_option maxHeartbeats 1600000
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
open Device X86Proofs.VM Loop

namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (load32LowStep store32ImmStep)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)

variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}

private theorem b2021e0 : Slice 0x2021e0 [0x89, 0xf8] := by constructor; decide; decide; kernel_rfl
private theorem b2021e2 : Slice 0x2021e2 [0x48, 0x8d, 0x04, 0x40] := by constructor; decide; decide; kernel_rfl
private theorem b2021e6 : Slice 0x2021e6 [0x8b, 0x0c, 0xc5, 0x60, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2021ed : Slice 0x2021ed [0x85, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b2021ef : Slice 0x2021ef [0x74, 0x0e] := by constructor; decide; decide; kernel_rfl
private theorem b2021f1 : Slice 0x2021f1 [0x48, 0x8d, 0x14, 0xc5, 0x60, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2021f9 : Slice 0x2021f9 [0xff, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b2021fb : Slice 0x2021fb [0x89, 0x0a] := by constructor; decide; decide; kernel_rfl
private theorem b2021fd : Slice 0x2021fd [0x74, 0x01] := by constructor; decide; decide; kernel_rfl
private theorem b2021ff : Slice 0x2021ff [0xc3] := by constructor; decide; decide; kernel_rfl
private theorem b202200 : Slice 0x202200 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b202201 : Slice 0x202201 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b202204 : Slice 0x202204 [0x53] := by constructor; decide; decide; kernel_rfl
private theorem b202205 : Slice 0x202205 [0x50] := by constructor; decide; decide; kernel_rfl
private theorem b202206 : Slice 0x202206 [0x48, 0x8d, 0x1c, 0xc5, 0x64, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20220e : Slice 0x20220e [0x8b, 0x0c, 0xc5, 0x64, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202215 : Slice 0x202215 [0x8d, 0x51, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b202218 : Slice 0x202218 [0x83, 0xfa, 0x02] := by constructor; decide; decide; kernel_rfl
private theorem b20221b : Slice 0x20221b [0x72, 0x3e] := by constructor; decide; decide; kernel_rfl
private theorem b20221d : Slice 0x20221d [0x83, 0xf9, 0x03] := by constructor; decide; decide; kernel_rfl
private theorem b202220 : Slice 0x202220 [0x74, 0x54] := by constructor; decide; decide; kernel_rfl
private theorem b202222 : Slice 0x202222 [0x83, 0xf9, 0x04] := by constructor; decide; decide; kernel_rfl
private theorem b202225 : Slice 0x202225 [0x0f, 0x85, 0x82, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20222b : Slice 0x20222b [0x8b, 0x04, 0xc5, 0x68, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202232 : Slice 0x202232 [0x48, 0x69, 0xc0, 0x18, 0x10, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202239 : Slice 0x202239 [0x8b, 0x88, 0x68, 0x29, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20223f : Slice 0x20223f [0xff, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b202241 : Slice 0x202241 [0x89, 0x88, 0x68, 0x29, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202247 : Slice 0x202247 [0x0b, 0x88, 0x64, 0x29, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20224d : Slice 0x20224d [0x75, 0x5e] := by constructor; decide; decide; kernel_rfl
private theorem b20224f : Slice 0x20224f [0xc7, 0x80, 0x60, 0x29, 0x21, 0x00, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202259 : Slice 0x202259 [0xeb, 0x47] := by constructor; decide; decide; kernel_rfl
private theorem b202276 : Slice 0x202276 [0x8b, 0x04, 0xc5, 0x68, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20227d : Slice 0x20227d [0x48, 0x69, 0xc0, 0x18, 0x10, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202284 : Slice 0x202284 [0xff, 0x88, 0x64, 0x29, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20228a : Slice 0x20228a [0x75, 0x21] := by constructor; decide; decide; kernel_rfl
private theorem b20228c : Slice 0x20228c [0x83, 0xb8, 0x68, 0x29, 0x21, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202293 : Slice 0x202293 [0x75, 0x18] := by constructor; decide; decide; kernel_rfl
private theorem b202295 : Slice 0x202295 [0x48, 0x8d, 0x88, 0x60, 0x29, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20229c : Slice 0x20229c [0xc7, 0x01, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2022a2 : Slice 0x2022a2 [0x48, 0xc7, 0x80, 0x6c, 0x29, 0x21, 0x00, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2022ad : Slice 0x2022ad [0xc7, 0x03, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2022b3 : Slice 0x2022b3 [0x48, 0x83, 0xc4, 0x08] := by constructor; decide; decide; kernel_rfl
private theorem b2022b7 : Slice 0x2022b7 [0x5b] := by constructor; decide; decide; kernel_rfl
private theorem b2022b8 : Slice 0x2022b8 [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b2022b9 : Slice 0x2022b9 [0xc3] := by constructor; decide; decide; kernel_rfl

structure OfilePutResult (r : KernelRun) (k l : Nat) (root ret sp : Word) (P : Word → Prop) : Prop where
  dest : Reached r l root ret
  rsp : reg (stage r l) 4 = sp + 8
  callee : ∀ j, callee j → j ≠ 4 → reg (stage r l) j = reg (stage r k) j
  flow : Flow r k l P

def OfilePutPipeMask (sp : Word) (idx : Fin 128) (p : Fin 16) (x : Word) : Prop :=
  StackPart sp x ∨ OfileBytes idx x ∨ PipeBytes p x

def OfilePutMask (sp : Word) (idx : Fin 128) (x : Word) : Prop :=
  StackPart sp x ∨ OfileBytes idx x ∨ AllPipeBytes x ∨ RamfsBytes x

def OfilePutNonPipe (r : KernelRun) (root : Word) (depth : Nat) : Prop :=
  ∀ (k : Nat) (ret sp : Word) (idx : Fin 128),
    Reached r k root 0x2021e0 →
    reg (stage r k) 4 = sp →
    Contains (r.state k).cpu.external sp ret →
    Space (r.state k).cpu.external sp depth →
    ret.toNat < 2^32 →
    LiveTables (r.state k).cpu.external →
    lo (stage r k) 7 = BitVec.ofNat 32 idx.val →
    ofileRefs (r.state k).cpu.external idx = 1#32 →
    (ofileKind (r.state k).cpu.external idx = 1#32 ∨ ofileKind (r.state k).cpu.external idx = 2#32) →
    ∃ l, OfilePutResult r k l root ret sp (fun x => StackPart sp x ∨ OfileBytes idx x ∨ RamfsBytes x) ∧
      ofileRefs (r.state l).cpu.external idx = 0#32

def PipeIdxValid (m : Ram) : Prop :=
  ∀ idx : Fin 128,
    ofileRefs m idx ≠ 0#32 →
    (ofileKind m idx = 3#32 ∨ ofileKind m idx = 4#32) →
    (ofileIdx m idx).toNat < 16

theorem ofilePutPipeMask_toGeneral (sp : Word) (idx : Fin 128) (p : Fin 16) {x : Word}
    (h : OfilePutPipeMask sp idx p x) : OfilePutMask sp idx x := by
  rcases h with hs | ho | hp
  · exact .inl hs
  · exact .inr (.inl ho)
  · exact .inr (.inr (.inl (pipeBytes_toAll p hp)))

theorem ofilePutMask_offProcFd (sp : Word) (idx : Fin 128) (slot : Fin 16) (fd : Fin 32)
    (j : Nat) (hj : j < 4) : ¬ OfilePutMask sp idx (fdAddr slot fd + BitVec.ofNat 64 j) := by
  have hfd := fdAddr_bounds slot fd
  have ho := ofileAddr_bounds idx
  have ha := small_add (a := fdAddr slot fd) (i := j) (by omega)
  rintro (hs | hob | hp | hr)
  · have := hs.1; omega
  · unfold OfileBytes RangeMask at hob; omega
  · unfold AllPipeBytes at hp; omega
  · unfold RamfsBytes at hr; omega

theorem ofilePutMask_offOtherOfile (sp : Word) {i j : Fin 128} (ne : i ≠ j)
    (off : Nat) (ho : off < 24) : ¬ OfilePutMask sp i (ofileAddr j + BitVec.ofNat 64 off) := by
  have hj := ofileAddr_bounds j
  have hd := ofileAddr_disjoint ne
  have ha := small_add (a := ofileAddr j) (i := off) (by omega)
  rintro (hs | hob | hp | hr)
  · have := hs.1; omega
  · unfold OfileBytes RangeMask at hob; omega
  · unfold AllPipeBytes at hp; omega
  · unfold RamfsBytes at hr; omega

theorem ofilePutMask_offStackAbove (sp : Word) (idx : Fin 128) {a : Word}
    (ge : sp.toNat ≤ a.toNat) (lt : a.toNat < 0x1600000) (spLo : 0x1200000 ≤ sp.toNat) :
    ¬ OfilePutMask sp idx a := by
  have ho := ofileAddr_bounds idx
  rintro (hs | hob | hp | hr)
  · have := hs.2; omega
  · unfold OfileBytes RangeMask at hob; omega
  · unfold AllPipeBytes at hp; omega
  · unfold RamfsBytes at hr; omega

theorem ofilePutPipeMask_offOtherPipe (sp : Word) (idx : Fin 128) {p : Fin 16} (e : Harness.Pipe)
    (ne : bootPipe e ≠ p) {x : Word}
    (hlo : (Pipes.base e).toNat ≤ x.toNat) (hhi : x.toNat < (Pipes.base e).toNat + 4120) :
    ¬ OfilePutPipeMask sp idx p x := by
  have hbe : pipeAddr (bootPipe e) = Pipes.base e := pipeAddr_bootPipe e
  have hbp := pipeAddr_bounds (bootPipe e)
  have hd := pipeAddr_disjoint ne
  have ho := ofileAddr_bounds idx
  rw [hbe] at hbp hd
  rintro (hs | hob | hp)
  · have := hs.1; omega
  · unfold OfileBytes RangeMask at hob; omega
  · unfold PipeBytes RangeMask at hp; omega

private theorem ofileStoreMask (idx : Fin 128) (off n : Nat) (ho : off + n ≤ 24)
    (j : Nat) (hj : j < n) : OfileBytes idx (ofileAddr idx + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  have hb := ofileAddr_bounds idx
  have h1 := small_add (a := ofileAddr idx) (i := off) (by omega)
  have h2 := small_add (a := ofileAddr idx + BitVec.ofNat 64 off) (i := j) (by omega)
  unfold OfileBytes RangeMask
  omega

private theorem pipeStoreMask (p : Fin 16) (off n : Nat) (ho : off + n ≤ 4120)
    (j : Nat) (hj : j < n) : PipeBytes p (pipeAddr p + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  have hb := pipeAddr_bounds p
  have h1 := small_add (a := pipeAddr p) (i := off) (by omega)
  have h2 := small_add (a := pipeAddr p + BitVec.ofNat 64 off) (i := j) (by omega)
  unfold PipeBytes RangeMask
  omega

private structure OfileEntry (r : KernelRun) (k : Nat) (root : Word) (idx : Fin 128) : Prop where
  dest : Reached r (k + 5) root (if ofileRefs (r.state k).cpu.external idx = 0#32 then 0x2021ff else 0x2021f1)
  rax : reg (stage r (k + 5)) 0 = num idx.val + (num idx.val <<< 1) + 0
  rcx : reg (stage r (k + 5)) 1 = (ofileRefs (r.state k).cpu.external idx).setWidth 64
  keep : ∀ j, j ≠ 0 → j ≠ 1 → reg (stage r (k + 5)) j = reg (stage r k) j
  still : Still r k (k + 5)

private theorem ofile_put_entry (o : Ordinary r) (h : Reached r k root 0x2021e0)
    (live : LiveTables (r.state k).cpu.external) {idx : Fin 128}
    (harg : lo (stage r k) 7 = BitVec.ofNat 32 idx.val) :
    OfileEntry r k root idx := by
  have hi := idx.isLt
  have hb := ofileAddr_bounds idx
  have s0 := mov32RRStep o h 0xf8 rfl b2021e0
  have hra0 : reg (stage r (k + 1)) 0 = num idx.val :=
    s0.val.trans (by change (lo (stage r k) 7).setWidth 64 = _; rw [harg, ofNat32_setWidth64 (by omega)])
  have s1 := lea64Step o s0.dest 0x48 (by decide) 0 (.sib 0 (some 0) 1 .none) (by decide) rfl rfl b2021e2
  have hra1 : reg (stage r (k + 2)) 0 = num idx.val + (num idx.val <<< 1) + 0 :=
    s1.val.trans (by change reg (stage r (k + 1)) 0 + (reg (stage r (k + 1)) 0 <<< 1) + 0 = _; rw [hra0])
  have eq2 : (AddrMode.abs (some 0) 3 0x211d60).addr (stage r (k + 2)) (0x2021e6 + num (2 + 5)) =
      ofileAddr idx := by
    change (reg (stage r (k + 2)) 0 <<< 3) + (0x211d60#32).signExtend 64 = ofileAddr idx
    rw [hra1]; exact ofile_index_addr idx
  have live2 : LiveTables (r.state (k + 2)).cpu.external := live.flow (P := fun _ => False) (.plain (s0.still.trans s1.still))
  have s2 := load32LowStep o s1.dest 1 (.abs (some 0) 3 0x211d60) (by decide) rfl rfl b2021e6 eq2
    (live2.backed (by omega) (by omega))
  have hrefs2 : ofileRefs (r.state (k + 2)).cpu.external idx = ofileRefs (r.state k).cpu.external idx :=
    stillMemLoadEq (s0.still.trans s1.still) (ofileAddr idx) 32 (by omega)
  have hrcx2 : reg (stage r (k + 3)) 1 = (ofileRefs (r.state k).cpu.external idx).setWidth 64 :=
    s2.val.trans (by rw [num_word_eq_memLoad32]; exact congrArg (BitVec.setWidth 64) hrefs2)
  obtain ⟨s3, hf3⟩ := test32SelfStep o s2.dest 0xc9 rfl rfl b2021ed
  have hzf3 : cc (stage r (k + 4)) 4 = decide (ofileRefs (r.state k).cpu.external idx = 0#32) := by
    rw [hf3]; change decide ((reg (stage r (k + 3)) 1).setWidth 32 = 0#32) = _
    rw [hrcx2, lo_of_setWidth64]
  have s4 := cond8 o s3.dest 4 0x0e (decide (ofileRefs (r.state k).cpu.external idx = 0#32)) hzf3
    b2021ef (by decide)
  have hdest : Reached r (k + 5) root
      (if ofileRefs (r.state k).cpu.external idx = 0#32 then 0x2021ff else 0x2021f1) := by
    have hd := s4.dest
    by_cases hz : ofileRefs (r.state k).cpu.external idx = 0#32
    · rw [decide_eq_true hz] at hd; rw [ite_eq_left hz]; exact hd
    · rw [decide_eq_false hz] at hd; rw [ite_eq_right hz]; exact hd
  refine ⟨hdest, ?_, ?_, ?_, (((s0.still.trans s1.still).trans s2.still).trans s3.still).trans s4.still⟩
  · rw [s4.regs, s3.regs, s2.other 0 (by decide), hra1]
  · rw [s4.regs, s3.regs, hrcx2]
  · intro j j0 j1
    rw [s4.regs, s3.regs, s2.other j j1, s1.other j j0, s0.other j j0]

theorem ofile_put_zero (o : Ordinary r) (h : Reached r k root 0x2021e0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {idx : Fin 128}
    (harg : lo (stage r k) 7 = BitVec.ofNat 32 idx.val)
    (hzero : ofileRefs (r.state k).cpu.external idx = 0#32) :
    OfilePutResult r k (k + 6) root ret sp (fun _ => False) := by
  have e := ofile_put_entry o h live harg
  have hd : Reached r (k + 5) root 0x2021ff := by simpa [hzero] using e.dest
  have s5 := leave o hd ((e.keep 4 (by decide) (by decide)).trans hsp) (hret.move e.still.frame) hlow b2021ff
  exact ⟨s5.dest, s5.val, fun j hc j4 => (s5.other j j4).trans (e.keep j (by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    (by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)),
    Flow.plain (e.still.trans s5.still)⟩

private structure OfileDec (r : KernelRun) (k : Nat) (root : Word) (idx : Fin 128) : Prop where
  dest : Reached r (k + 9) root (if ofileRefs (r.state k).cpu.external idx = 1#32 then 0x202200 else 0x2021ff)
  rax : reg (stage r (k + 9)) 0 = num idx.val + (num idx.val <<< 1) + 0
  keep : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → reg (stage r (k + 9)) j = reg (stage r k) j
  flow : Flow r k (k + 9) (OfileBytes idx)
  refs : ofileRefs (r.state (k + 9)).cpu.external idx = ofileRefs (r.state k).cpu.external idx - 1
  kind : ofileKind (r.state (k + 9)).cpu.external idx = ofileKind (r.state k).cpu.external idx
  link : ofileIdx (r.state (k + 9)).cpu.external idx = ofileIdx (r.state k).cpu.external idx

private theorem ofile_put_step_dec (o : Ordinary r) (h : Reached r k root 0x2021e0)
    (live : LiveTables (r.state k).cpu.external) {idx : Fin 128}
    (harg : lo (stage r k) 7 = BitVec.ofNat 32 idx.val)
    (hpos : ofileRefs (r.state k).cpu.external idx ≠ 0#32) :
    OfileDec r k root idx := by
  have hb := ofileAddr_bounds idx
  have e := ofile_put_entry o h live harg
  have hd5 : Reached r (k + 5) root 0x2021f1 := by simpa [hpos] using e.dest
  have s5 := lea64Step o hd5 0x48 (by decide) 2 (.abs (some 0) 3 0x211d60) (by decide) rfl rfl b2021f1
  have hrdx6 : reg (stage r (k + 6)) 2 = ofileAddr idx :=
    s5.val.trans (by change (reg (stage r (k + 5)) 0 <<< 3) + (0x211d60#32).signExtend 64 = _; rw [e.rax]; exact ofile_index_addr idx)
  obtain ⟨s6, hf6⟩ := dec32Step o s5.dest 0xc9 rfl rfl b2021f9
  have hrcx7 : lo (stage r (k + 7)) 1 = ofileRefs (r.state k).cpu.external idx - 1 := by
    have hv : reg (stage r (k + 7)) 1 = (lo (stage r (k + 6)) 1 - 1).setWidth 64 := s6.val
    unfold lo; rw [hv, lo_of_setWidth64]
    unfold lo; rw [s5.other 1 (by decide), e.rcx, lo_of_setWidth64]
  have hzf7 : cc (stage r (k + 7)) 4 = decide (ofileRefs (r.state k).cpu.external idx = 1#32) := by
    rw [cc, hf6]; change condHolds 4 (decSpec _ (lo (stage r (k + 6)) 1)).2 = _
    rw [decSpec_zf]
    have hlo6 : lo (stage r (k + 6)) 1 = ofileRefs (r.state k).cpu.external idx := by
      unfold lo; rw [s5.other 1 (by decide), e.rcx, lo_of_setWidth64]
    rw [hlo6]
    by_cases h1 : ofileRefs (r.state k).cpu.external idx = 1#32
    · rw [h1]; decide
    · rw [decide_eq_false h1, decide_eq_false]
      intro hsub
      exact h1 (by have h := congrArg (· + 1) hsub; rw [BitVec.sub_add_cancel] at h; exact h.trans (by decide))
  have live7 : LiveTables (r.state (k + 7)).cpu.external :=
    live.flow (P := fun _ => False) (.plain ((e.still.trans s5.still).trans s6.still))
  have eq7 : (AddrMode.base 2 .none).addr (stage r (k + 7)) (0x2021fb + num (2 + 0)) = ofileAddr idx := by
    change reg (stage r (k + 7)) 2 + 0 = ofileAddr idx
    rw [s6.other 2 (by decide), hrdx6]; exact BitVec.add_zero _
  obtain ⟨hr8, hregs8, hfl8, hflow8, hafter8⟩ := store32LowStep (P := OfileBytes idx) o s6.dest 1
    (.base 2 .none) (by decide) rfl rfl b2021fb eq7
    (live7.writable (by omega) (by omega)) (by omega) (fun j hj => by
      have := ofileStoreMask idx 0 4 (by decide) j hj
      simpa [BitVec.add_zero] using this)
  have hzf8 : cc (stage r (k + 8)) 4 = decide (ofileRefs (r.state k).cpu.external idx = 1#32) := by
    rw [cc, hfl8]; exact hzf7
  have s8 := cond8 o hr8 4 0x01 (decide (ofileRefs (r.state k).cpu.external idx = 1#32)) hzf8
    b2021fd (by decide)
  have hd9 : Reached r (k + 9) root
      (if ofileRefs (r.state k).cpu.external idx = 1#32 then 0x202200 else 0x2021ff) := by
    have hd := s8.dest
    by_cases h1 : ofileRefs (r.state k).cpu.external idx = 1#32
    · rw [decide_eq_true h1] at hd; rw [ite_eq_left h1]; exact hd
    · rw [decide_eq_false h1] at hd; rw [ite_eq_right h1]; exact hd
  have flPre : Flow r k (k + 7) (OfileBytes idx) := Flow.plain ((e.still.trans s5.still).trans s6.still)
  have flAll : Flow r k (k + 9) (OfileBytes idx) := (flPre.trans hflow8).trans (.plain s8.still)
  have hrefs8 : ofileRefs (r.state (k + 8)).cpu.external idx = ofileRefs (r.state k).cpu.external idx - 1 := by
    unfold ofileRefs
    have := memLoad_after_store_self hafter8 (by omega) (by decide) (by decide)
    rw [this]; exact hrcx7
  have hrefs9 : ofileRefs (r.state (k + 9)).cpu.external idx = ofileRefs (r.state k).cpu.external idx - 1 := by
    unfold ofileRefs
    rw [stillMemLoadEq s8.still (ofileAddr idx) 32 (by omega)]
    exact hrefs8
  have hkind9 : ofileKind (r.state (k + 9)).cpu.external idx = ofileKind (r.state k).cpu.external idx := by
    unfold ofileKind
    rw [stillMemLoadEq s8.still (ofileAddr idx + 4) 32 (by rw [ofile4_toNat]; omega)]
    rw [memLoad_after_store_disjoint 32 hafter8 (by rw [ofile4_toNat]; omega) (by omega)
      (.inr (by rw [ofile4_toNat]; omega))]
    exact stillMemLoadEq ((e.still.trans s5.still).trans s6.still)
      (ofileAddr idx + 4) 32 (by rw [ofile4_toNat]; omega)
  have hlink9 : ofileIdx (r.state (k + 9)).cpu.external idx = ofileIdx (r.state k).cpu.external idx := by
    unfold ofileIdx
    rw [stillMemLoadEq s8.still (ofileAddr idx + 8) 32 (by rw [ofile8_toNat]; omega)]
    rw [memLoad_after_store_disjoint 32 hafter8 (by rw [ofile8_toNat]; omega) (by omega)
      (.inr (by rw [ofile8_toNat]; omega))]
    exact stillMemLoadEq ((e.still.trans s5.still).trans s6.still)
      (ofileAddr idx + 8) 32 (by rw [ofile8_toNat]; omega)
  refine ⟨hd9, ?_, ?_, flAll, hrefs9, hkind9, hlink9⟩
  · rw [s8.regs, hregs8, s6.other 0 (by decide), s5.other 0 (by decide), e.rax]
  · intro j j0 j1 j2
    rw [s8.regs, hregs8, s6.other j j1, s5.other j j2, e.keep j j0 j1]

theorem ofile_put_dec (o : Ordinary r) (h : Reached r k root 0x2021e0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {idx : Fin 128}
    (harg : lo (stage r k) 7 = BitVec.ofNat 32 idx.val)
    (hpos : ofileRefs (r.state k).cpu.external idx ≠ 0#32)
    (hgt1 : ofileRefs (r.state k).cpu.external idx ≠ 1#32) :
    OfilePutResult r k (k + 10) root ret sp (OfileBytes idx) ∧
    ofileRefs (r.state (k + 10)).cpu.external idx = ofileRefs (r.state k).cpu.external idx - 1 ∧
    ofileKind (r.state (k + 10)).cpu.external idx = ofileKind (r.state k).cpu.external idx ∧
    ofileIdx (r.state (k + 10)).cpu.external idx = ofileIdx (r.state k).cpu.external idx := by
  have hb := ofileAddr_bounds idx
  have d := ofile_put_step_dec o h live harg hpos
  have hd9 : Reached r (k + 9) root 0x2021ff := by simpa [hgt1] using d.dest
  have hret9 : Contains (r.state (k + 9)).cpu.external sp ret :=
    flowContains d.flow hret fun j hj ho => by
      have hlo := hret.lo; have hhi := hret.hi
      have ha := small_add (a := sp) (i := j) (by omega)
      unfold OfileBytes RangeMask at ho; omega
  have s9 := leave o hd9 ((d.keep 4 (by decide) (by decide) (by decide)).trans hsp) hret9 hlow b2021ff
  have fl10 : Flow r k (k + 10) (OfileBytes idx) := d.flow.trans (.plain s9.still)
  refine ⟨⟨s9.dest, s9.val, fun j hc j4 => (s9.other j j4).trans (d.keep j
      (by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)),
    fl10⟩, ?_, ?_, ?_⟩
  · unfold ofileRefs
    rw [stillMemLoadEq s9.still (ofileAddr idx) 32 (by omega)]
    exact d.refs
  · unfold ofileKind
    rw [stillMemLoadEq s9.still (ofileAddr idx + 4) 32 (by rw [ofile4_toNat]; omega)]
    exact d.kind
  · unfold ofileIdx
    rw [stillMemLoadEq s9.still (ofileAddr idx + 8) 32 (by rw [ofile8_toNat]; omega)]
    exact d.link

private structure OfileSlowStart (r : KernelRun) (k : Nat) (root ret sp : Word) (idx : Fin 128) : Prop where
  dest : Reached r (k + 18) root 0x20221d
  rax : reg (stage r (k + 18)) 0 = num idx.val + (num idx.val <<< 1) + 0
  rcx : reg (stage r (k + 18)) 1 = (ofileKind (r.state k).cpu.external idx).setWidth 64
  rbx : reg (stage r (k + 18)) 3 = ofileAddr idx + 4
  rsp : reg (stage r (k + 18)) 4 = sp - 24
  saved : Words (r.state (k + 18)).cpu.external (sp - 16)
    [reg (stage r k) 3, reg (stage r k) 5, ret]
  keepHigh : ∀ j, callee j → j ≠ 3 → j ≠ 4 → j ≠ 5 → reg (stage r (k + 18)) j = reg (stage r k) j
  flow : Flow r k (k + 18) (fun x => StackPart sp x ∨ OfileBytes idx x)
  refs : ofileRefs (r.state (k + 18)).cpu.external idx = 0#32
  link : ofileIdx (r.state (k + 18)).cpu.external idx = ofileIdx (r.state k).cpu.external idx

private theorem ofile_put_slow_start (o : Ordinary r) (h : Reached r k root 0x2021e0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp 3)
    (live : LiveTables (r.state k).cpu.external) {idx : Fin 128}
    (harg : lo (stage r k) 7 = BitVec.ofNat 32 idx.val)
    (hone : ofileRefs (r.state k).cpu.external idx = 1#32)
    (hnotFile : ofileKind (r.state k).cpu.external idx ≠ 1#32 ∧
                ofileKind (r.state k).cpu.external idx ≠ 2#32) :
    OfileSlowStart r k root ret sp idx := by
  have hb := ofileAddr_bounds idx
  have d := ofile_put_step_dec o h live harg (by rw [hone]; decide)
  have hd9 : Reached r (k + 9) root 0x202200 := by simpa [hone] using d.dest
  have hsp9 : reg (stage r (k + 9)) 4 = sp := (d.keep 4 (by decide) (by decide) (by decide)).trans hsp
  have hrbp9 : reg (stage r (k + 9)) 5 = reg (stage r k) 5 := d.keep 5 (by decide) (by decide) (by decide)
  have hrbx9 : reg (stage r (k + 9)) 3 = reg (stage r k) 3 := d.keep 3 (by decide) (by decide) (by decide)
  have hret9 : Contains (r.state (k + 9)).cpu.external sp ret :=
    flowContains d.flow hret fun j hj ho => by
      have := hret.lo; have := hret.hi; have := small_add (a := sp) (i := j) (by omega)
      unfold OfileBytes RangeMask at ho; omega
  have hsp9Space : Space (r.state (k + 9)).cpu.external sp 3 := flowSpace d.flow hspace
  have stk0 : Stack r (k + 9) 3 [ret] := by
    refine ⟨?_, ?_, True.intro⟩
    · rw [hsp9]; exact hsp9Space
    · rw [hsp9]; exact hret9
  have p0 := push o hd9 rfl stk0.free.fst 0x55 (by unfold PushOpcode; decide) b202200
  have stk1 := stk0.push p0
  have fl0 : Flow r (k + 9) (k + 10) (StackPart sp) := pushFlow p0 (by rw [hsp9]; exact Nat.le_refl _)
  have le10 : (reg (stage r (k + 10)) 4).toNat ≤ sp.toNat := by
    rw [p0.ptr, hsp9]; exact sub8_le hsp9Space.fst (Nat.le_refl _)
  have hd10 : Reached r (k + 10) root 0x202201 := p0.dest
  have p1 := mov64RRStep o hd10 0x48 0xe5 (by decide) rfl b202201
  have stk2 := stk1.still p1.still (p1.other 4 (by decide))
  have le11 : (reg (stage r (k + 11)) 4).toNat ≤ sp.toNat := by
    rw [p1.other 4 (by decide)]; exact le10
  have hd11 : Reached r (k + 11) root 0x202204 := p1.dest
  have p2 := push o hd11 rfl stk2.free.fst 0x53 (by unfold PushOpcode; decide) b202204
  have stk3 := stk2.push p2
  have fl2 : Flow r (k + 11) (k + 12) (StackPart sp) := pushFlow p2 le11
  have le12 : (reg (stage r (k + 12)) 4).toNat ≤ sp.toNat := by
    rw [p2.ptr]; exact sub8_le stk2.free.fst le11
  have hd12 : Reached r (k + 12) root 0x202205 := p2.dest
  have p3 := push o hd12 rfl stk3.free.fst 0x50 (by unfold PushOpcode; decide) b202205
  have stk4 := stk3.push p3
  have fl3 : Flow r (k + 12) (k + 13) (StackPart sp) := pushFlow p3 le12
  have flP : Flow r (k + 9) (k + 13) (StackPart sp) :=
    ((fl0.trans (.plain p1.still)).trans fl2).trans fl3
  have hrsp13 : reg (stage r (k + 13)) 4 = sp - 24 := by
    rw [p3.ptr, p2.ptr, p1.other 4 (by decide), p0.ptr, hsp9]
    apply BitVec.eq_of_toNat_eq
    have c1 := sub8Bound hsp9Space.fst
    have c2 := sub8Bound hsp9Space.rest.fst
    have c3 := sub8Bound hsp9Space.rest.rest.fst
    have hlo3 := hsp9Space.rest.rest.fst.lo
    have hhi := hret.hi
    rw [sub8_toNat (by omega), sub8_toNat (by omega), sub8_toNat (by omega),
      sub_word_toNat (by change 24 ≤ sp.toNat; omega)]
    change sp.toNat - 8 - 8 - 8 = sp.toNat - 24
    omega
  have hrax13 : reg (stage r (k + 13)) 0 = num idx.val + (num idx.val <<< 1) + 0 := by
    rw [p3.regs 0 (by decide), p2.regs 0 (by decide), p1.other 0 (by decide), p0.regs 0 (by decide), d.rax]
  have hrbx11 : reg (stage r (k + 11)) 3 = reg (stage r k) 3 := by
    rw [p1.other 3 (by decide), p0.regs 3 (by decide), hrbx9]
  have hsaved13 : Words (r.state (k + 13)).cpu.external (sp - 16)
      [reg (stage r k) 3, reg (stage r k) 5, ret] := by
    have w4 := stk4.words
    rw [hrsp13] at w4
    have hstep : sp - 24 + 8 = sp - 16 := by
      have c1 := sub8Bound hsp9Space.fst
      have c2 := sub8Bound hsp9Space.rest.fst
      have c3 := sub8Bound hsp9Space.rest.rest.fst
      have hlo3 := hsp9Space.rest.rest.fst.lo; have hhi := hret.hi
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, sub_word_toNat (by change 24 ≤ sp.toNat; omega),
        sub_word_toNat (by change 16 ≤ sp.toNat; omega)]
      change (sp.toNat - 24 + 8) % 2^64 = sp.toNat - 16
      omega
    have wr := w4.rest
    rw [hstep] at wr
    change Words (r.state (k + 13)).cpu.external (sp - 16)
      [reg (stage r (k + 11)) 3, reg (stage r (k + 9)) 5, ret] at wr
    rw [hrbx11, hrbp9] at wr
    exact wr
  have hd13 : Reached r (k + 13) root 0x202206 := p3.dest
  have s13 := lea64Step o hd13 0x48 (by decide) 3 (.abs (some 0) 3 0x211d64) (by decide) rfl rfl b202206
  have hrbx14 : reg (stage r (k + 14)) 3 = ofileAddr idx + 4 :=
    s13.val.trans (by change (reg (stage r (k + 13)) 0 <<< 3) + (0x211d64#32).signExtend 64 = _; rw [hrax13]; exact ofile_kind_addr idx)
  have eq14 : (AddrMode.abs (some 0) 3 0x211d64).addr (stage r (k + 14)) (0x20220e + num (2 + 5)) =
      ofileAddr idx + 4 := by
    change (reg (stage r (k + 14)) 0 <<< 3) + (0x211d64#32).signExtend 64 = _
    rw [s13.other 0 (by decide), hrax13]; exact ofile_kind_addr idx
  have flTo14 : Flow r k (k + 14) (fun x => StackPart sp x ∨ OfileBytes idx x) :=
    ((d.flow.allow fun _ => Or.inr).trans (flP.allow fun _ => Or.inl)).trans (.plain s13.still)
  have live14 : LiveTables (r.state (k + 14)).cpu.external := live.flow flTo14
  have hd14 : Reached r (k + 14) root 0x20220e := s13.dest
  have s14 := load32LowStep o hd14 1 (.abs (some 0) 3 0x211d64) (by decide) rfl rfl b20220e eq14
    (live14.backed (by rw [ofile4_toNat]; omega) (by rw [ofile4_toNat]; omega))
  have hkind14 : ofileKind (r.state (k + 14)).cpu.external idx = ofileKind (r.state k).cpu.external idx := by
    unfold ofileKind
    rw [flowMemLoadEq (flP.trans (.plain s13.still)) (ofileAddr idx + 4) 32
      (by rw [ofile4_toNat]; omega) (fun j hj hs => by
        have := hs.1
        have h1 := ofile4_toNat idx
        have h2 := small_add (a := ofileAddr idx + 4) (i := j) (by omega); omega)]
    exact d.kind
  have hrcx15 : reg (stage r (k + 15)) 1 = (ofileKind (r.state k).cpu.external idx).setWidth 64 :=
    s14.val.trans (by rw [num_word_eq_memLoad32]; exact congrArg (BitVec.setWidth 64) hkind14)
  have hd15 : Reached r (k + 15) root 0x202215 := s14.dest
  have s15 := lea32Step o hd15 2 (.base 1 (.d8 0xff)) (by decide) rfl rfl b202215
  have hrdx16 : lo (stage r (k + 16)) 2 = ofileKind (r.state k).cpu.external idx + 0xffffffff#32 := by
    have hv : reg (stage r (k + 16)) 2 = ((reg (stage r (k + 15)) 1 + (0xff#8).signExtend 64).setWidth 32).setWidth 64 := s15.val
    unfold lo; rw [hv, lo_of_setWidth64, hrcx15]
    apply BitVec.eq_of_toNat_eq
    have hk := (ofileKind (r.state k).cpu.external idx).isLt
    have hse : ((0xff#8).signExtend 64).toNat = 18446744073709551615 := by
      have h1 : ((0xff#8).signExtend 64).toInt = (0xff#8).toInt := BitVec.toInt_signExtend_of_le (by decide)
      have h2 : (0xff#8).toInt = -1 := by decide
      rw [h2, BitVec.toInt_eq_toNat_cond] at h1
      have hlt := ((0xff#8).signExtend 64).isLt
      by_cases hc : 2 * ((0xff#8).signExtend 64).toNat < 2^64
      · rw [ite_eq_left hc] at h1; omega
      · rw [ite_eq_right hc] at h1; omega
    have hff : (0xffffffff#32).toNat = 4294967295 := rfl
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_add,
      hse, hff, Nat.mod_eq_of_lt (by omega : (ofileKind (r.state k).cpu.external idx).toNat < 2^64)]
    by_cases hz : (ofileKind (r.state k).cpu.external idx).toNat = 0
    · rw [hz]
    · have h1 : (ofileKind (r.state k).cpu.external idx).toNat + 18446744073709551615 =
          ((ofileKind (r.state k).cpu.external idx).toNat - 1) + 2^64 := by omega
      have h2 : (ofileKind (r.state k).cpu.external idx).toNat + 4294967295 =
          ((ofileKind (r.state k).cpu.external idx).toNat - 1) + 2^32 := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : (ofileKind (r.state k).cpu.external idx).toNat - 1 < 2^64)]
  have hd16 : Reached r (k + 16) root 0x202218 := s15.dest
  obtain ⟨s16, hf16⟩ := cmp32Imm8Step o hd16 0xfa 2 rfl rfl b202218
  have hcf17 : cc (stage r (k + 17)) 2 = false := by
    rw [cc, hf16]; change condHolds 2 (cmpSpec (lo (stage r (k + 16)) 2) ((2#8).signExtend 32)) = false
    rw [hrdx16, ofile_kind_file_cond]
    exact decide_eq_false (fun h => h.elim hnotFile.1 hnotFile.2)
  have hd17 : Reached r (k + 17) root 0x20221b := s16.dest
  have s17 := cond8 o hd17 2 0x3e false hcf17 b20221b (by decide)
  have st13_18 : Still r (k + 13) (k + 18) :=
    ((s13.still.trans s14.still).trans (s15.still.trans s16.still)).trans s17.still
  have fl18 : Flow r k (k + 18) (fun x => StackPart sp x ∨ OfileBytes idx x) :=
    ((d.flow.allow fun _ => Or.inr).trans (flP.allow fun _ => Or.inl)).trans (.plain st13_18)
  refine ⟨s17.dest, ?_, ?_, ?_, ?_, hsaved13.above (.plain st13_18.frame), ?_, fl18, ?_, ?_⟩
  · rw [s17.regs, s16.regs, s15.other 0 (by decide), s14.other 0 (by decide), s13.other 0 (by decide), hrax13]
  · rw [s17.regs, s16.regs, s15.other 1 (by decide), hrcx15]
  · rw [s17.regs, s16.regs, s15.other 3 (by decide), s14.other 3 (by decide), hrbx14]
  · rw [s17.regs, s16.regs, s15.other 4 (by decide), s14.other 4 (by decide), s13.other 4 (by decide), hrsp13]
  · intro j hc j3 j4 j5
    have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have j1 : j ≠ 1 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have j2 : j ≠ 2 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [s17.regs, s16.regs, s15.other j j2, s14.other j j1, s13.other j j3,
      p3.regs j j4, p2.regs j j4, p1.other j j5, p0.regs j j4, d.keep j j0 j1 j2]
  · unfold ofileRefs
    rw [flowMemLoadEq (flP.trans (.plain st13_18)) (ofileAddr idx) 32 (by omega) (fun j hj hs => by
      have := hs.1; have := small_add (a := ofileAddr idx) (i := j) (by omega); omega)]
    change ofileRefs (r.state (k + 9)).cpu.external idx = 0#32
    rw [d.refs, hone]; rfl
  · unfold ofileIdx
    rw [flowMemLoadEq (flP.trans (.plain st13_18)) (ofileAddr idx + 8) 32
      (by rw [ofile8_toNat]; omega) (fun j hj hs => by
        have := hs.1; have h1 := ofile8_toNat idx
        have h2 := small_add (a := ofileAddr idx + 8) (i := j) (by omega); omega)]
    exact d.link

private theorem ofile_put_epilogue (o : Ordinary r) (h : Reached r k root 0x2022ad)
    (live : LiveTables (r.state k).cpu.external) {idx : Fin 128} {rbx0 rbp0 : Word}
    (hrbx : reg (stage r k) 3 = ofileAddr idx + 4)
    (hrsp : reg (stage r k) 4 = sp - 24)
    (hsp_lo : 0x1200000 + 24 ≤ sp.toNat) (hsp_hi : sp.toNat + 8 ≤ 0x1600000)
    (hsaved : Words (r.state k).cpu.external (sp - 16) [rbx0, rbp0, ret])
    (hlow : ret.toNat < 2^32) :
    Reached r (k + 5) root ret ∧
    reg (stage r (k + 5)) 4 = sp + 8 ∧
    reg (stage r (k + 5)) 3 = rbx0 ∧
    reg (stage r (k + 5)) 5 = rbp0 ∧
    (∀ j, j ≠ 3 → j ≠ 4 → j ≠ 5 → reg (stage r (k + 5)) j = reg (stage r k) j) ∧
    Flow r k (k + 5) (OfileBytes idx) ∧
    ofileKind (r.state (k + 5)).cpu.external idx = 0#32 ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 5)).cpu.external[x]? =
      (memStore (r.state k).cpu.external (ofileAddr idx + 4) 0#32)[x]?) := by
  have hb := ofileAddr_bounds idx
  have ha4 : (ofileAddr idx + 4).toNat = (ofileAddr idx).toNat + 4 := ofile4_toNat idx
  have eq0 : (AddrMode.base 3 .none).addr (stage r k) (0x2022ad + num (6 + 0)) = ofileAddr idx + 4 := by
    change reg (stage r k) 3 + 0 = ofileAddr idx + 4
    rw [hrbx]; exact BitVec.add_zero _
  obtain ⟨hr1, hregs1, hflow1, hafter1⟩ := store32ImmStep (P := OfileBytes idx) o h
    (.base 3 .none) (by decide) rfl rfl 0#32 b2022ad eq0
    (live.writable (by omega) (by omega)) (by omega)
    (fun j hj => ofileStoreMask idx 4 4 (by decide) j hj)
  have s1 := add64Imm8Step o hr1 0x48 0xc4 8 (by decide) rfl rfl b2022b3
  have hrsp2 : reg (stage r (k + 2)) 4 = sp - 16 :=
    s1.val.trans (by
      change reg (stage r (k + 1)) 4 + (8#8).signExtend 64 = sp - 16
      rw [hregs1 4, hrsp]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, sub_word_toNat (by change 24 ≤ sp.toNat; omega),
        sub_word_toNat (by change 16 ≤ sp.toNat; omega)]
      change (sp.toNat - 24 + 8) % 2^64 = sp.toNat - 16
      omega)
  have fl02 : Flow r k (k + 2) (OfileBytes idx) := hflow1.trans (.plain s1.still)
  have hsp16 : (sp - 16).toNat = sp.toNat - 16 := sub_word_toNat (by change 16 ≤ sp.toNat; omega)
  have hsp8 : (sp - 8).toNat = sp.toNat - 8 := sub_word_toNat (by change 8 ≤ sp.toNat; omega)
  have hadd16 : sp - 16 + 8 = sp - 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hsp16, hsp8]; change (sp.toNat - 16 + 8) % 2^64 = sp.toNat - 8; omega
  have hadd8 : sp - 8 + 8 = sp := BitVec.sub_add_cancel sp 8
  have hsaved2 : Words (r.state (k + 2)).cpu.external (sp - 16) [rbx0, rbp0, ret] := by
    have keepC : ∀ a w, Contains (r.state k).cpu.external a w →
        Contains (r.state (k + 2)).cpu.external a w := fun a w hc =>
      flowContains fl02 hc fun j hj ho => by
        have := hc.lo; have := hc.hi; have := small_add (a := a) (i := j) (by omega)
        unfold OfileBytes RangeMask at ho; omega
    exact ⟨keepC _ _ hsaved.1, keepC _ _ hsaved.2.1, keepC _ _ hsaved.2.2.1, True.intro⟩
  have s2 := pop o s1.dest hrsp2 hsaved2.1 0x5b (by unfold PopOpcode; decide) (by decide) b2022b7
  have hrsp3 : reg (stage r (k + 3)) 4 = sp - 8 := s2.ptr.trans hadd16
  have hrbpC3 : Contains (r.state (k + 3)).cpu.external (sp - 8) rbp0 := by
    have := hsaved2.2.1.move s2.below; rwa [hadd16] at this
  have s3 := pop o s2.dest hrsp3 hrbpC3 0x5d (by unfold PopOpcode; decide) (by decide) b2022b8
  have hrsp4 : reg (stage r (k + 4)) 4 = sp := s3.ptr.trans hadd8
  have hretC4 : Contains (r.state (k + 4)).cpu.external sp ret := by
    have := (hsaved2.2.2.1.move s2.below).move s3.below
    rw [hadd16, hadd8] at this; exact this
  have s4 := leave o s3.dest hrsp4 hretC4 hlow b2022b9
  have st15 : Still r (k + 1) (k + 5) := ((s1.still.trans s2.still).trans s3.still).trans s4.still
  refine ⟨s4.dest, s4.val, ?_, ?_, ?_, hflow1.trans (.plain st15), ?_, ?_⟩
  · exact (s4.other 3 (by decide)).trans ((s3.regs 3 (by decide) (by decide)).trans s2.val)
  · exact (s4.other 5 (by decide)).trans s3.val
  · intro j j3 j4 j5
    rw [s4.other j j4, s3.regs j j5 j4, s2.regs j j3 j4, s1.other j j4, hregs1 j]
  · unfold ofileKind
    rw [stillMemLoadEq st15 (ofileAddr idx + 4) 32 (by omega)]
    exact memLoad_after_store_self hafter1 (by omega) (by decide) (by decide)
  · intro x xlo
    rw [st15.frame x xlo, hafter1 x xlo]

theorem ofile_put_other (o : Ordinary r) (h : Reached r k root 0x2021e0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp 3) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {idx : Fin 128}
    (harg : lo (stage r k) 7 = BitVec.ofNat 32 idx.val)
    (hone : ofileRefs (r.state k).cpu.external idx = 1#32)
    (hkind : ofileKind (r.state k).cpu.external idx ≠ 1#32 ∧
             ofileKind (r.state k).cpu.external idx ≠ 2#32 ∧
             ofileKind (r.state k).cpu.external idx ≠ 3#32 ∧
             ofileKind (r.state k).cpu.external idx ≠ 4#32) :
    OfilePutResult r k (k + 27) root ret sp (fun x => StackPart sp x ∨ OfileBytes idx x) ∧
    ofileRefs (r.state (k + 27)).cpu.external idx = 0#32 ∧
    ofileKind (r.state (k + 27)).cpu.external idx = 0#32 := by
  have hb := ofileAddr_bounds idx
  have sl := ofile_put_slow_start o h hsp hret hspace live harg hone ⟨hkind.1, hkind.2.1⟩
  have hlo18 : lo (stage r (k + 18)) 1 = ofileKind (r.state k).cpu.external idx := by
    unfold lo; rw [sl.rcx, lo_of_setWidth64]
  obtain ⟨s18, hf18⟩ := cmp32Imm8Step o sl.dest 0xf9 3 rfl rfl b20221d
  have hzf19 : cc (stage r (k + 19)) 4 = false := by
    rw [cc, hf18]; change (cmpSpec (lo (stage r (k + 18)) 1) 3#32).ZF = false
    rw [hlo18, cmpSpec_ZF, beq_eq_false_iff_ne.mpr hkind.2.2.1]
  have s19 := cond8 o s18.dest 4 0x54 false hzf19 b202220 (by decide)
  obtain ⟨s20, hf20⟩ := cmp32Imm8Step o s19.dest 0xf9 4 rfl rfl b202222
  have hnz21 : cc (stage r (k + 21)) 5 = true := by
    rw [cc, hf20, condHolds_5]
    change (!(cmpSpec (lo (stage r (k + 20)) 1) 4#32).ZF) = true
    have hlo20 : lo (stage r (k + 20)) 1 = ofileKind (r.state k).cpu.external idx := by
      unfold lo; rw [s19.regs, s18.regs, sl.rcx, lo_of_setWidth64]
    rw [hlo20, cmpSpec_ZF, beq_eq_false_iff_ne.mpr hkind.2.2.2]; rfl
  have s21 := cond32 o s20.dest 5 0x82 true hnz21 b202225 (by decide)
  have st18_22 : Still r (k + 18) (k + 22) := (s18.still.trans s19.still).trans (s20.still.trans s21.still)
  have hsp_lo : 0x1200000 + 24 ≤ sp.toNat := by
    have := hspace.rest.rest.fst.lo
    have := sub8Bound hspace.fst; have := sub8Bound hspace.rest.fst; have := sub8Bound hspace.rest.rest.fst
    omega
  obtain ⟨hr27, hrsp27, hrbx27, hrbp27, hkeep27, hfl27, hkind27, hafter27⟩ :=
    ofile_put_epilogue o s21.dest (live.flow (sl.flow.trans (.plain st18_22)))
      (by rw [s21.regs, s20.regs, s19.regs, s18.regs, sl.rbx])
      (by rw [s21.regs, s20.regs, s19.regs, s18.regs, sl.rsp])
      hsp_lo hret.hi (sl.saved.above (.plain st18_22.frame)) hlow
  have flAll : Flow r k (k + 27) (fun x => StackPart sp x ∨ OfileBytes idx x) :=
    (sl.flow.trans (.plain st18_22)).trans (hfl27.allow fun _ => Or.inr)
  refine ⟨⟨hr27, hrsp27, ?_, flAll⟩, ?_, hkind27⟩
  · intro j hc j4
    by_cases j3 : j = 3
    · subst j; exact hrbx27
    by_cases j5 : j = 5
    · subst j; exact hrbp27
    rw [hkeep27 j j3 j4 j5, s21.regs, s20.regs, s19.regs, s18.regs, sl.keepHigh j hc j3 j4 j5]
  · unfold ofileRefs
    rw [memLoad_after_store_disjoint 32 hafter27 (by omega)
      (by rw [ofile4_toNat]; omega) (.inl (by rw [ofile4_toNat]; omega))]
    rw [stillMemLoadEq st18_22 (ofileAddr idx) 32 (by omega)]
    exact sl.refs

def pipeRSteps (readers writers : BitVec 32) : Nat :=
  if readers - 1 ≠ 0#32 then 29
  else if writers ≠ 0#32 then 31
  else 34

theorem ofile_put_pipe_r (o : Ordinary r) (h : Reached r k root 0x2021e0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp 3) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {idx : Fin 128} {p : Fin 16}
    (harg : lo (stage r k) 7 = BitVec.ofNat 32 idx.val)
    (hone : ofileRefs (r.state k).cpu.external idx = 1#32)
    (hkind : ofileKind (r.state k).cpu.external idx = 3#32)
    (hp : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 p.val) :
    let m0 := (r.state k).cpu.external
    let l := k + pipeRSteps (pipeReaders m0 p) (pipeWriters m0 p)
    let m' := (r.state l).cpu.external
    OfilePutResult r k l root ret sp (OfilePutPipeMask sp idx p) ∧
    ofileRefs m' idx = 0#32 ∧
    ofileKind m' idx = 0#32 ∧
    pipeReaders m' p = pipeReaders m0 p - 1 ∧
    pipeWriters m' p = pipeWriters m0 p ∧
    (if pipeReaders m0 p - 1 = 0#32 ∧ pipeWriters m0 p = 0#32 then
      pipeUsed m' p = 0#32 ∧ pipeHead m' p = 0#32 ∧ pipeCount m' p = 0#32
     else
      pipeUsed m' p = pipeUsed m0 p ∧ pipeHead m' p = pipeHead m0 p ∧ pipeCount m' p = pipeCount m0 p) ∧
    (∀ e : Harness.Pipe, bootPipe e ≠ p → ∀ j, k ≤ j → j < l → Stationary r j e) := by
  have hb := ofileAddr_bounds idx
  have hpb := pipeAddr_bounds p
  have hpLt := p.isLt
  have sl := ofile_put_slow_start o h hsp hret hspace live harg hone
    ⟨by rw [hkind]; decide, by rw [hkind]; decide⟩
  have hlo18 : lo (stage r (k + 18)) 1 = 3#32 := by
    unfold lo; rw [sl.rcx, hkind, lo_of_setWidth64]
  obtain ⟨s18, hf18⟩ := cmp32Imm8Step o sl.dest 0xf9 3 rfl rfl b20221d
  have hzf19 : cc (stage r (k + 19)) 4 = true := by
    rw [cc, hf18]; change (cmpSpec (lo (stage r (k + 18)) 1) 3#32).ZF = true
    rw [hlo18]; decide
  have s19 := cond8 o s18.dest 4 0x54 true hzf19 b202220 (by decide)
  have st18_20 : Still r (k + 18) (k + 20) := s18.still.trans s19.still
  have fl20 : Flow r k (k + 20) (fun x => StackPart sp x ∨ OfileBytes idx x) :=
    sl.flow.trans (.plain st18_20)
  have live20 : LiveTables (r.state (k + 20)).cpu.external := live.flow fl20
  have eq20 : (AddrMode.abs (some 0) 3 0x211d68).addr (stage r (k + 20)) (0x202276 + num (2 + 5)) =
      ofileAddr idx + 8 := by
    change (reg (stage r (k + 20)) 0 <<< 3) + (0x211d68#32).signExtend 64 = _
    rw [s19.regs, s18.regs, sl.rax]; exact ofile_link_addr idx
  have s20 := load32LowStep o s19.dest 0 (.abs (some 0) 3 0x211d68) (by decide) rfl rfl b202276 eq20
    (live20.backed (by rw [ofile8_toNat]; omega) (by rw [ofile8_toNat]; omega))
  have hrax21 : reg (stage r (k + 21)) 0 = num p.val := s20.val.trans (by
    rw [num_word_eq_memLoad32]
    have hlk : memLoad (r.state (k + 20)).cpu.external (ofileAddr idx + 8) 32 = BitVec.ofNat 32 p.val := by
      rw [stillMemLoadEq st18_20 (ofileAddr idx + 8) 32 (by rw [ofile8_toNat]; omega)]
      exact sl.link.trans hp
    rw [hlk, ofNat32_setWidth64 (by omega)])
  have s21 := imul64Imm32Step o s20.dest 0x48 0xc0 (by decide) rfl 0x1018 b20227d
  have hrax22 : reg (stage r (k + 22)) 0 = num (4120 * p.val) :=
    s21.val.trans (by change BitVec.ofInt 64 ((reg (stage r (k + 21)) 0).toInt * _ ) = _; rw [hrax21]; exact pipe_imul_stride p)
  have st18_22 : Still r (k + 18) (k + 22) := st18_20.trans (s20.still.trans s21.still)
  have fl22 : Flow r k (k + 22) (fun x => StackPart sp x ∨ OfileBytes idx x) :=
    sl.flow.trans (.plain st18_22)
  have live22 : LiveTables (r.state (k + 22)).cpu.external := live.flow fl22
  have offPipe22 : ∀ off, off + 4 ≤ 4120 →
      memLoad (r.state (k + 22)).cpu.external (pipeAddr p + BitVec.ofNat 64 off) 32 =
      memLoad (r.state k).cpu.external (pipeAddr p + BitVec.ofNat 64 off) 32 := fun off ho =>
    flowMemLoadEq fl22 (pipeAddr p + BitVec.ofNat 64 off) 32
      (by rw [small_add (by omega)]; omega) (fun j hj h => by
        have h1 := small_add (a := pipeAddr p) (i := off) (by omega)
        have h2 := small_add (a := pipeAddr p + BitVec.ofNat 64 off) (i := j) (by omega)
        rcases h with hs | hob
        · have := hs.1; omega
        · unfold OfileBytes RangeMask at hob; omega)
  have eq22 : (AddrMode.base 0 (.d32 0x212964)).addr (stage r (k + 22)) (0x202284 + num (2 + 4)) =
      pipeAddr p + 4 := by
    change reg (stage r (k + 22)) 0 + (0x212964#32).signExtend 64 = pipeAddr p + 4
    rw [hrax22]; exact pipe_field_addr p 4 (by decide)
  obtain ⟨hr23, hregs23, hfl23, hflow23, hafter23⟩ := decMem32Step (P := PipeBytes p) o s21.dest
    (.base 0 (.d32 0x212964)) (by decide) rfl rfl b202284 eq22
    (live22.writable (by rw [pipe4_toNat]; omega) (by rw [pipe4_toNat]; omega))
    (by rw [pipe4_toNat]; omega) (fun j hj => pipeStoreMask p 4 4 (by decide) j hj)
  have hrm22 : pipeReaders (r.state (k + 22)).cpu.external p = pipeReaders (r.state k).cpu.external p :=
    offPipe22 4 (by decide)
  have hrd23 : pipeReaders (r.state (k + 23)).cpu.external p = pipeReaders (r.state k).cpu.external p - 1 := by
    unfold pipeReaders
    rw [memLoad_after_store_self hafter23 (by rw [pipe4_toNat]; omega) (by decide) (by decide)]
    exact congrArg (· - 1) hrm22
  have hwr23 : pipeWriters (r.state (k + 23)).cpu.external p = pipeWriters (r.state k).cpu.external p := by
    unfold pipeWriters
    rw [memLoad_after_store_disjoint 32 hafter23 (by rw [pipe8_toNat]; omega)
      (by rw [pipe4_toNat]; omega) (.inr (by rw [pipe4_toNat, pipe8_toNat]; omega))]
    exact offPipe22 8 (by decide)
  have hused23 : pipeUsed (r.state (k + 23)).cpu.external p = pipeUsed (r.state k).cpu.external p := by
    unfold pipeUsed
    rw [memLoad_after_store_disjoint 32 hafter23 (by omega)
      (by rw [pipe4_toNat]; omega) (.inl (by rw [pipe4_toNat]; omega))]
    have := offPipe22 0 (by decide); rwa [BitVec.add_zero] at this
  have hhead23 : pipeHead (r.state (k + 23)).cpu.external p = pipeHead (r.state k).cpu.external p := by
    unfold pipeHead
    rw [memLoad_after_store_disjoint 32 hafter23 (by rw [pipe12_toNat]; omega)
      (by rw [pipe4_toNat]; omega) (.inr (by rw [pipe4_toNat, pipe12_toNat]; omega))]
    exact offPipe22 12 (by decide)
  have hcnt23 : pipeCount (r.state (k + 23)).cpu.external p = pipeCount (r.state k).cpu.external p := by
    unfold pipeCount
    rw [memLoad_after_store_disjoint 32 hafter23 (by rw [pipe16_toNat]; omega)
      (by rw [pipe4_toNat]; omega) (.inr (by rw [pipe4_toNat, pipe16_toNat]; omega))]
    exact offPipe22 16 (by decide)
  have hne23 : cc (stage r (k + 23)) 5 = decide (pipeReaders (r.state k).cpu.external p - 1 ≠ 0#32) := by
    rw [cc, hfl23, condHolds_5]
    have hzf : (decSpec (flags (stage r (k + 22))) (pipeReaders (r.state (k + 22)).cpu.external p)).2.ZF =
        decide (pipeReaders (r.state (k + 22)).cpu.external p - 1 = 0#32) := by
      have := decSpec_zf (flags (stage r (k + 22))) (pipeReaders (r.state (k + 22)).cpu.external p)
      rw [condHolds_4] at this; exact this
    change (!(decSpec (flags (stage r (k + 22))) (pipeReaders (r.state (k + 22)).cpu.external p)).2.ZF) = _
    rw [hzf, hrm22]
    by_cases h0 : pipeReaders (r.state k).cpu.external p - 1 = 0#32
    · rw [decide_eq_true h0, decide_eq_false (not_not_intro h0)]; rfl
    · rw [decide_eq_false h0, decide_eq_true h0]; rfl
  have s23 := cond8 o hr23 5 0x21 (decide (pipeReaders (r.state k).cpu.external p - 1 ≠ 0#32)) hne23
    b20228a (by decide)
  have fl24 : Flow r k (k + 24) (OfilePutPipeMask sp idx p) :=
    ((fl22.allow fun x hx => hx.elim Or.inl (fun h => .inr (.inl h))).trans
      (hflow23.allow fun _ => .inr ∘ Or.inr)).trans (.plain s23.still)
  have hsp_lo : 0x1200000 + 24 ≤ sp.toNat := by
    have := hspace.rest.rest.fst.lo
    have := sub8Bound hspace.fst; have := sub8Bound hspace.rest.fst; have := sub8Bound hspace.rest.rest.fst
    omega
  have keepPipeOff : ∀ {u1 u2 : Nat}, Flow r u1 u2 (OfileBytes idx) →
      ∀ off, off + 4 ≤ 4120 →
        memLoad (r.state u2).cpu.external (pipeAddr p + BitVec.ofNat 64 off) 32 =
        memLoad (r.state u1).cpu.external (pipeAddr p + BitVec.ofNat 64 off) 32 := fun fl off ho =>
    flowMemLoadEq fl (pipeAddr p + BitVec.ofNat 64 off) 32 (by rw [small_add (by omega)]; omega)
      (fun j hj hob => by
        have h1 := small_add (a := pipeAddr p) (i := off) (by omega)
        have h2 := small_add (a := pipeAddr p + BitVec.ofNat 64 off) (i := j) (by omega)
        unfold OfileBytes RangeMask at hob; omega)
  have keepSavedPipe : ∀ {u1 u2 : Nat}, Flow r u1 u2 (PipeBytes p) →
      Words (r.state u1).cpu.external (sp - 16) [reg (stage r k) 3, reg (stage r k) 5, ret] →
      Words (r.state u2).cpu.external (sp - 16) [reg (stage r k) 3, reg (stage r k) 5, ret] := by
    intro u1 u2 fl w
    have kc : ∀ a v, Contains (r.state u1).cpu.external a v → Contains (r.state u2).cpu.external a v :=
      fun a v hc => flowContains fl hc fun j hj hp => by
        have := hc.lo; have := hc.hi; have := small_add (a := a) (i := j) (by omega)
        unfold PipeBytes RangeMask at hp; omega
    exact ⟨kc _ _ w.1, kc _ _ w.2.1, kc _ _ w.2.2.1, True.intro⟩
  have hsaved24 : Words (r.state (k + 24)).cpu.external (sp - 16)
      [reg (stage r k) 3, reg (stage r k) 5, ret] :=
    (keepSavedPipe hflow23 (sl.saved.above (.plain st18_22.frame))).above (.plain s23.still.frame)
  have hrefs24 : ofileRefs (r.state (k + 24)).cpu.external idx = 0#32 := by
    unfold ofileRefs
    rw [flowMemLoadEq ((hflow23.trans (.plain s23.still))) (ofileAddr idx) 32 (by omega)
      (fun j hj hp => by have := small_add (a := ofileAddr idx) (i := j) (by omega); unfold PipeBytes RangeMask at hp; omega)]
    rw [stillMemLoadEq st18_22 (ofileAddr idx) 32 (by omega)]
    exact sl.refs
  have closeAt : ∀ (u : Nat) (hu : Reached r u root 0x2022ad)
      (flU : Flow r k u (OfilePutPipeMask sp idx p))
      (hrbxU : reg (stage r u) 3 = ofileAddr idx + 4)
      (hrspU : reg (stage r u) 4 = sp - 24)
      (hsavU : Words (r.state u).cpu.external (sp - 16) [reg (stage r k) 3, reg (stage r k) 5, ret])
      (hkeepU : ∀ j, callee j → j ≠ 3 → j ≠ 4 → j ≠ 5 → reg (stage r u) j = reg (stage r k) j)
      (hrefsU : ofileRefs (r.state u).cpu.external idx = 0#32),
      OfilePutResult r k (u + 5) root ret sp (OfilePutPipeMask sp idx p) ∧
      ofileRefs (r.state (u + 5)).cpu.external idx = 0#32 ∧
      ofileKind (r.state (u + 5)).cpu.external idx = 0#32 ∧
      pipeReaders (r.state (u + 5)).cpu.external p = pipeReaders (r.state u).cpu.external p ∧
      pipeWriters (r.state (u + 5)).cpu.external p = pipeWriters (r.state u).cpu.external p ∧
      pipeUsed (r.state (u + 5)).cpu.external p = pipeUsed (r.state u).cpu.external p ∧
      pipeHead (r.state (u + 5)).cpu.external p = pipeHead (r.state u).cpu.external p ∧
      pipeCount (r.state (u + 5)).cpu.external p = pipeCount (r.state u).cpu.external p ∧
      (∀ e : Harness.Pipe, bootPipe e ≠ p → ∀ j, k ≤ j → j < u + 5 → Stationary r j e) := by
    intro u hu flU hrbxU hrspU hsavU hkeepU hrefsU
    obtain ⟨hrE, hrspE, hrbxE, hrbpE, hkE, hflE, hkindE, hafterE⟩ :=
      ofile_put_epilogue o hu (live.flow flU) hrbxU hrspU hsp_lo hret.hi hsavU hlow
    have flEnd : Flow r k (u + 5) (OfilePutPipeMask sp idx p) :=
      flU.trans (hflE.allow fun _ => .inr ∘ Or.inl)
    refine ⟨⟨hrE, hrspE, ?_, flEnd⟩, ?_, hkindE,
      keepPipeOff hflE 4 (by decide), keepPipeOff hflE 8 (by decide),
      by unfold pipeUsed; have := keepPipeOff hflE 0 (by decide); rwa [BitVec.add_zero] at this,
      keepPipeOff hflE 12 (by decide), keepPipeOff hflE 16 (by decide),
      fun e hne => flowStationary flEnd e (fun _ h1 h2 => ofilePutPipeMask_offOtherPipe sp idx e hne h1 h2)⟩
    · intro j hc j4
      by_cases j3 : j = 3
      · subst j; exact hrbxE
      by_cases j5 : j = 5
      · subst j; exact hrbpE
      rw [hkE j j3 j4 j5, hkeepU j hc j3 j4 j5]
    · unfold ofileRefs
      rw [memLoad_after_store_disjoint 32 hafterE (by omega)
        (by rw [ofile4_toNat]; omega) (.inl (by rw [ofile4_toNat]; omega))]
      exact hrefsU
  by_cases hrem : pipeReaders (r.state k).cpu.external p - 1 ≠ 0#32
  ·
    have hsteps : pipeRSteps (pipeReaders (r.state k).cpu.external p) (pipeWriters (r.state k).cpu.external p) = 29 := by
      unfold pipeRSteps; rw [ite_eq_left hrem]
    dsimp only; rw [hsteps]
    have hd24 : Reached r (k + 24) root 0x2022ad := by
      have := s23.dest; rw [decide_eq_true hrem] at this; exact this
    obtain ⟨res, hr, hk, hrd, hwr, hus, hhd, hct, hst⟩ := closeAt (k + 24) hd24 fl24
      (by rw [s23.regs, hregs23, s21.other 3 (by decide), s20.other 3 (by decide), s19.regs, s18.regs, sl.rbx])
      (by rw [s23.regs, hregs23, s21.other 4 (by decide), s20.other 4 (by decide), s19.regs, s18.regs, sl.rsp])
      hsaved24 (fun j hc j3 j4 j5 => by
        have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rw [s23.regs, hregs23, s21.other j j0, s20.other j j0, s19.regs, s18.regs, sl.keepHigh j hc j3 j4 j5])
      hrefs24
    have hnotBoth : ¬ (pipeReaders (r.state k).cpu.external p - 1 = 0#32 ∧ pipeWriters (r.state k).cpu.external p = 0#32) :=
      fun h => hrem h.1
    rw [show k + 29 = k + 24 + 5 by omega, ite_eq_right hnotBoth]
    refine ⟨res, hr, hk, ?_, ?_, ⟨?_, ?_, ?_⟩, hst⟩
    · rw [hrd]; exact (stillMemLoadEq s23.still _ 32 (by rw [pipe4_toNat]; omega)).trans hrd23
    · rw [hwr]; exact (stillMemLoadEq s23.still _ 32 (by rw [pipe8_toNat]; omega)).trans hwr23
    · rw [hus]; exact (stillMemLoadEq s23.still _ 32 (by omega)).trans hused23
    · rw [hhd]; exact (stillMemLoadEq s23.still _ 32 (by rw [pipe12_toNat]; omega)).trans hhead23
    · rw [hct]; exact (stillMemLoadEq s23.still _ 32 (by rw [pipe16_toNat]; omega)).trans hcnt23
  ·
    have hrem0 : pipeReaders (r.state k).cpu.external p - 1 = 0#32 := Classical.byContradiction hrem
    have hd24 : Reached r (k + 24) root 0x20228c := by
      have := s23.dest; rw [decide_eq_false hrem] at this; exact this
    have hrax24 : reg (stage r (k + 24)) 0 = num (4120 * p.val) := by
      rw [s23.regs, hregs23, hrax22]
    have eq24 : (AddrMode.base 0 (.d32 0x212968)).addr (stage r (k + 24)) (0x20228c + num (3 + 4)) =
        pipeAddr p + 8 := by
      change reg (stage r (k + 24)) 0 + (0x212968#32).signExtend 64 = pipeAddr p + 8
      rw [hrax24]; exact pipe_field_addr p 8 (by decide)
    have live24 : LiveTables (r.state (k + 24)).cpu.external := live.flow fl24
    obtain ⟨s24, hf24⟩ := cmpMem32LowStep o hd24 (.base 0 (.d32 0x212968)) (by decide) rfl rfl 0#8 b20228c eq24
      (live24.backed (by rw [pipe8_toNat]; omega) (by rw [pipe8_toNat]; omega))
    have hwr24 : pipeWriters (r.state (k + 24)).cpu.external p = pipeWriters (r.state k).cpu.external p :=
      (stillMemLoadEq s23.still _ 32 (by rw [pipe8_toNat]; omega)).trans hwr23
    have hne25 : cc (stage r (k + 25)) 5 = decide (pipeWriters (r.state k).cpu.external p ≠ 0#32) := by
      rw [cc, hf24, condHolds_5, cmpSpec_ZF]
      change (!(pipeWriters (r.state (k + 24)).cpu.external p == 0#32)) = _
      rw [hwr24]; by_cases hw : pipeWriters (r.state k).cpu.external p = 0#32 <;> simp [hw]
    have s25 := cond8 o s24.dest 5 0x18 (decide (pipeWriters (r.state k).cpu.external p ≠ 0#32)) hne25
      b202293 (by decide)
    have st23_26 : Still r (k + 23) (k + 26) := (s23.still.trans s24.still).trans s25.still
    have fl26 : Flow r k (k + 26) (OfilePutPipeMask sp idx p) := fl24.trans (.plain (s24.still.trans s25.still))
    by_cases hwrNe : pipeWriters (r.state k).cpu.external p ≠ 0#32
    ·
      have hsteps : pipeRSteps (pipeReaders (r.state k).cpu.external p) (pipeWriters (r.state k).cpu.external p) = 31 := by
        unfold pipeRSteps; rw [ite_eq_right hrem, ite_eq_left hwrNe]
      dsimp only; rw [hsteps]
      have hd26 : Reached r (k + 26) root 0x2022ad := by
        have := s25.dest; rw [decide_eq_true hwrNe] at this; exact this
      obtain ⟨res, hr, hk, hrd, hwr, hus, hhd, hct, hst⟩ := closeAt (k + 26) hd26 fl26
        (by rw [s25.regs, s24.regs, s23.regs, hregs23, s21.other 3 (by decide), s20.other 3 (by decide), s19.regs, s18.regs, sl.rbx])
        (by rw [s25.regs, s24.regs, s23.regs, hregs23, s21.other 4 (by decide), s20.other 4 (by decide), s19.regs, s18.regs, sl.rsp])
        (hsaved24.above (.plain (s24.still.trans s25.still).frame))
        (fun j hc j3 j4 j5 => by
          have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          rw [s25.regs, s24.regs, s23.regs, hregs23, s21.other j j0, s20.other j j0, s19.regs, s18.regs, sl.keepHigh j hc j3 j4 j5])
        ((stillMemLoadEq (s24.still.trans s25.still) _ 32 (by omega)).trans hrefs24)
      have hnotBoth : ¬ (pipeReaders (r.state k).cpu.external p - 1 = 0#32 ∧ pipeWriters (r.state k).cpu.external p = 0#32) :=
        fun h => hwrNe h.2
      rw [show k + 31 = k + 26 + 5 by omega, ite_eq_right hnotBoth]
      refine ⟨res, hr, hk, ?_, ?_, ⟨?_, ?_, ?_⟩, hst⟩
      · rw [hrd]; exact (stillMemLoadEq st23_26 _ 32 (by rw [pipe4_toNat]; omega)).trans hrd23
      · rw [hwr]; exact (stillMemLoadEq st23_26 _ 32 (by rw [pipe8_toNat]; omega)).trans hwr23
      · rw [hus]; exact (stillMemLoadEq st23_26 _ 32 (by omega)).trans hused23
      · rw [hhd]; exact (stillMemLoadEq st23_26 _ 32 (by rw [pipe12_toNat]; omega)).trans hhead23
      · rw [hct]; exact (stillMemLoadEq st23_26 _ 32 (by rw [pipe16_toNat]; omega)).trans hcnt23
    ·
      have hwr0 : pipeWriters (r.state k).cpu.external p = 0#32 := Classical.byContradiction hwrNe
      have hsteps : pipeRSteps (pipeReaders (r.state k).cpu.external p) (pipeWriters (r.state k).cpu.external p) = 34 := by
        unfold pipeRSteps; rw [ite_eq_right hrem, ite_eq_right hwrNe]
      dsimp only; rw [hsteps]
      have hd26 : Reached r (k + 26) root 0x202295 := by
        have := s25.dest; rw [decide_eq_false hwrNe] at this; exact this
      have s26 := lea64Step o hd26 0x48 (by decide) 1 (.base 0 (.d32 0x212960)) (by decide) rfl rfl b202295
      have hrcx27 : reg (stage r (k + 27)) 1 = pipeAddr p := s26.val.trans (by
        change reg (stage r (k + 26)) 0 + (0x212960#32).signExtend 64 = _
        rw [s25.regs, s24.regs, hrax24]
        simpa [BitVec.add_zero] using pipe_field_addr p 0 (by decide))
      have live27 : LiveTables (r.state (k + 27)).cpu.external := live.flow (fl26.trans (.plain s26.still))
      have eq27 : (AddrMode.base 1 .none).addr (stage r (k + 27)) (0x20229c + num (6 + 0)) = pipeAddr p := by
        change reg (stage r (k + 27)) 1 + 0 = pipeAddr p; rw [hrcx27]; exact BitVec.add_zero _
      obtain ⟨hr28, hregs28, hflow28, hafter28⟩ := store32ImmStep (P := PipeBytes p) o s26.dest
        (.base 1 .none) (by decide) rfl rfl 0#32 b20229c eq27
        (live27.writable (by omega) (by omega)) (by omega) (fun j hj => by
          simpa [BitVec.add_zero] using pipeStoreMask p 0 4 (by decide) j hj)
      have live28 : LiveTables (r.state (k + 28)).cpu.external := live27.flow hflow28
      have eq28 : (AddrMode.base 0 (.d32 0x21296c)).addr (stage r (k + 28)) (0x2022a2 + num (7 + 4)) =
          pipeAddr p + 12 := by
        change reg (stage r (k + 28)) 0 + (0x21296c#32).signExtend 64 = pipeAddr p + 12
        rw [hregs28, s26.other 0 (by decide), s25.regs, s24.regs, hrax24]
        exact pipe_field_addr p 12 (by decide)
      obtain ⟨hr29, hregs29, hflow29, hafter29⟩ := store64Imm32Step (P := PipeBytes p) o hr28
        0x48 (by decide) (.base 0 (.d32 0x21296c)) (by decide) rfl rfl 0#32 b2022a2 eq28
        (live28.writable (by rw [pipe12_toNat]; omega) (by rw [pipe12_toNat]; omega))
        (by rw [pipe12_toNat]; omega) (fun j hj => pipeStoreMask p 12 8 (by decide) j hj)
      have fl29 : Flow r k (k + 29) (OfilePutPipeMask sp idx p) :=
        ((fl26.trans (.plain s26.still)).trans (hflow28.allow fun _ => .inr ∘ Or.inr)).trans
          (hflow29.allow fun _ => .inr ∘ Or.inr)
      have hsav29 : Words (r.state (k + 29)).cpu.external (sp - 16)
          [reg (stage r k) 3, reg (stage r k) 5, ret] :=
        keepSavedPipe hflow29 (keepSavedPipe hflow28
          (hsaved24.above (.plain ((s24.still.trans s25.still).trans s26.still).frame)))
      have hrefs29 : ofileRefs (r.state (k + 29)).cpu.external idx = 0#32 := by
        unfold ofileRefs
        rw [flowMemLoadEq (((Flow.plain ((s24.still.trans s25.still).trans s26.still)).trans hflow28).trans hflow29)
          (ofileAddr idx) 32 (by omega) (fun j hj hp => by
            have := small_add (a := ofileAddr idx) (i := j) (by omega); unfold PipeBytes RangeMask at hp; omega)]
        exact hrefs24
      obtain ⟨res, hr, hk, hrd, hwr, hus, hhd, hct, hst⟩ := closeAt (k + 29) hr29 fl29
        (by rw [hregs29, hregs28, s26.other 3 (by decide), s25.regs, s24.regs, s23.regs, hregs23,
              s21.other 3 (by decide), s20.other 3 (by decide), s19.regs, s18.regs, sl.rbx])
        (by rw [hregs29, hregs28, s26.other 4 (by decide), s25.regs, s24.regs, s23.regs, hregs23,
              s21.other 4 (by decide), s20.other 4 (by decide), s19.regs, s18.regs, sl.rsp])
        hsav29 (fun j hc j3 j4 j5 => by
          have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          have j1 : j ≠ 1 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          rw [hregs29, hregs28, s26.other j j1, s25.regs, s24.regs, s23.regs, hregs23,
            s21.other j j0, s20.other j j0, s19.regs, s18.regs, sl.keepHigh j hc j3 j4 j5])
        hrefs29
      have hboth : pipeReaders (r.state k).cpu.external p - 1 = 0#32 ∧ pipeWriters (r.state k).cpu.external p = 0#32 :=
        ⟨hrem0, hwr0⟩
      rw [show k + 34 = k + 29 + 5 by omega, ite_eq_left hboth]
      have hsplit29 := memLoad_zero64_split (r.state (k + 28)).cpu.external (pipeAddr p + 12)
      have hafter29_64 : ∀ x : Word, x.toNat < 0x1600000 →
          (r.state (k + 29)).cpu.external[x]? = (memStore (r.state (k + 28)).cpu.external (pipeAddr p + 12) 0#64)[x]? := hafter29
      have hhd29 : pipeHead (r.state (k + 29)).cpu.external p = 0#32 := by
        unfold pipeHead
        refine (memLoad_eq_of_bytes _ _ _ 32 fun i hi => hafter29_64 _ (by
          have h1 := pipe12_toNat p
          have h2 := small_add (a := pipeAddr p + 12) (i := i) (by omega); omega)).trans hsplit29.1
      have hct29 : pipeCount (r.state (k + 29)).cpu.external p = 0#32 := by
        unfold pipeCount
        have h16 : pipeAddr p + 16 = pipeAddr p + 12 + 4 := by rw [BitVec.add_assoc]; rfl
        rw [h16]
        refine (memLoad_eq_of_bytes _ _ _ 32 fun i hi => hafter29_64 _ (by
          have h1 := pipe12_toNat p
          have h2 : (pipeAddr p + 12 + 4).toNat = (pipeAddr p + 12).toNat + 4 :=
            small_add (a := pipeAddr p + 12) (i := 4) (by omega)
          have h3 := small_add (a := pipeAddr p + 12 + 4) (i := i) (by omega); omega)).trans hsplit29.2
      have hus29 : pipeUsed (r.state (k + 29)).cpu.external p = 0#32 := by
        unfold pipeUsed
        rw [memLoad_after_store_disjoint 32 hafter29_64 (by omega) (by rw [pipe12_toNat]; omega)
          (.inl (by rw [pipe12_toNat]; omega))]
        exact memLoad_after_store_self hafter28 (by omega) (by decide) (by decide)
      have hrd29 : pipeReaders (r.state (k + 29)).cpu.external p = pipeReaders (r.state k).cpu.external p - 1 := by
        unfold pipeReaders
        rw [memLoad_after_store_disjoint 32 hafter29_64 (by rw [pipe4_toNat]; omega)
          (by rw [pipe12_toNat]; omega) (.inl (by rw [pipe4_toNat, pipe12_toNat]; omega))]
        rw [memLoad_after_store_disjoint 32 hafter28 (by rw [pipe4_toNat]; omega)
          (by omega) (.inr (by rw [pipe4_toNat]; omega))]
        exact (stillMemLoadEq (st23_26.trans s26.still) _ 32 (by rw [pipe4_toNat]; omega)).trans hrd23
      have hwr29 : pipeWriters (r.state (k + 29)).cpu.external p = pipeWriters (r.state k).cpu.external p := by
        unfold pipeWriters
        rw [memLoad_after_store_disjoint 32 hafter29_64 (by rw [pipe8_toNat]; omega)
          (by rw [pipe12_toNat]; omega) (.inl (by rw [pipe8_toNat, pipe12_toNat]; omega))]
        rw [memLoad_after_store_disjoint 32 hafter28 (by rw [pipe8_toNat]; omega)
          (by omega) (.inr (by rw [pipe8_toNat]; omega))]
        exact (stillMemLoadEq (st23_26.trans s26.still) _ 32 (by rw [pipe8_toNat]; omega)).trans hwr23
      exact ⟨res, hr, hk, hrd.trans hrd29, hwr.trans hwr29, ⟨hus.trans hus29, hhd.trans hhd29, hct.trans hct29⟩, hst⟩

def pipeWSteps (readers writers : BitVec 32) : Nat :=
  if (writers - 1 ||| readers) ≠ 0#32 then 34 else 37

theorem ofile_put_pipe_w (o : Ordinary r) (h : Reached r k root 0x2021e0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp 3) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {idx : Fin 128} {p : Fin 16}
    (harg : lo (stage r k) 7 = BitVec.ofNat 32 idx.val)
    (hone : ofileRefs (r.state k).cpu.external idx = 1#32)
    (hkind : ofileKind (r.state k).cpu.external idx = 4#32)
    (hp : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 p.val) :
    let m0 := (r.state k).cpu.external
    let l := k + pipeWSteps (pipeReaders m0 p) (pipeWriters m0 p)
    let m' := (r.state l).cpu.external
    OfilePutResult r k l root ret sp (OfilePutPipeMask sp idx p) ∧
    ofileRefs m' idx = 0#32 ∧
    ofileKind m' idx = 0#32 ∧
    pipeReaders m' p = pipeReaders m0 p ∧
    pipeWriters m' p = pipeWriters m0 p - 1 ∧
    (if pipeWriters m0 p - 1 = 0#32 ∧ pipeReaders m0 p = 0#32 then
      pipeUsed m' p = 0#32 ∧ pipeHead m' p = 0#32 ∧ pipeCount m' p = 0#32
     else
      pipeUsed m' p = pipeUsed m0 p ∧ pipeHead m' p = pipeHead m0 p ∧ pipeCount m' p = pipeCount m0 p) ∧
    (∀ e : Harness.Pipe, bootPipe e ≠ p → ∀ j, k ≤ j → j < l → Stationary r j e) := by
  have hb := ofileAddr_bounds idx
  have hpb := pipeAddr_bounds p
  have hpLt := p.isLt
  have sl := ofile_put_slow_start o h hsp hret hspace live harg hone
    ⟨by rw [hkind]; decide, by rw [hkind]; decide⟩
  have hlo18 : lo (stage r (k + 18)) 1 = 4#32 := by
    unfold lo; rw [sl.rcx, hkind, lo_of_setWidth64]
  obtain ⟨s18, hf18⟩ := cmp32Imm8Step o sl.dest 0xf9 3 rfl rfl b20221d
  have hzf19 : cc (stage r (k + 19)) 4 = false := by
    rw [cc, hf18]; change (cmpSpec (lo (stage r (k + 18)) 1) 3#32).ZF = false
    rw [hlo18]; decide
  have s19 := cond8 o s18.dest 4 0x54 false hzf19 b202220 (by decide)
  obtain ⟨s20, hf20⟩ := cmp32Imm8Step o s19.dest 0xf9 4 rfl rfl b202222
  have hnz21 : cc (stage r (k + 21)) 5 = false := by
    rw [cc, hf20, condHolds_5]
    change (!(cmpSpec (lo (stage r (k + 20)) 1) 4#32).ZF) = false
    have hlo20 : lo (stage r (k + 20)) 1 = 4#32 := by
      unfold lo; rw [s19.regs, s18.regs, sl.rcx, hkind, lo_of_setWidth64]
    rw [hlo20]; decide
  have s21 := cond32 o s20.dest 5 0x82 false hnz21 b202225 (by decide)
  have st18_22 : Still r (k + 18) (k + 22) := (s18.still.trans s19.still).trans (s20.still.trans s21.still)
  have fl22 : Flow r k (k + 22) (fun x => StackPart sp x ∨ OfileBytes idx x) :=
    sl.flow.trans (.plain st18_22)
  have live22 : LiveTables (r.state (k + 22)).cpu.external := live.flow fl22
  have eq22 : (AddrMode.abs (some 0) 3 0x211d68).addr (stage r (k + 22)) (0x20222b + num (2 + 5)) =
      ofileAddr idx + 8 := by
    change (reg (stage r (k + 22)) 0 <<< 3) + (0x211d68#32).signExtend 64 = _
    rw [s21.regs, s20.regs, s19.regs, s18.regs, sl.rax]; exact ofile_link_addr idx
  have s22 := load32LowStep o s21.dest 0 (.abs (some 0) 3 0x211d68) (by decide) rfl rfl b20222b eq22
    (live22.backed (by rw [ofile8_toNat]; omega) (by rw [ofile8_toNat]; omega))
  have hrax23 : reg (stage r (k + 23)) 0 = num p.val := s22.val.trans (by
    rw [num_word_eq_memLoad32]
    have hlk : memLoad (r.state (k + 22)).cpu.external (ofileAddr idx + 8) 32 = BitVec.ofNat 32 p.val := by
      rw [stillMemLoadEq st18_22 (ofileAddr idx + 8) 32 (by rw [ofile8_toNat]; omega)]
      exact sl.link.trans hp
    rw [hlk, ofNat32_setWidth64 (by omega)])
  have s23 := imul64Imm32Step o s22.dest 0x48 0xc0 (by decide) rfl 0x1018 b202232
  have hrax24 : reg (stage r (k + 24)) 0 = num (4120 * p.val) :=
    s23.val.trans (by change BitVec.ofInt 64 ((reg (stage r (k + 23)) 0).toInt * _) = _; rw [hrax23]; exact pipe_imul_stride p)
  have st18_24 : Still r (k + 18) (k + 24) := st18_22.trans (s22.still.trans s23.still)
  have fl24 : Flow r k (k + 24) (fun x => StackPart sp x ∨ OfileBytes idx x) :=
    sl.flow.trans (.plain st18_24)
  have live24 : LiveTables (r.state (k + 24)).cpu.external := live.flow fl24
  have offPipe24 : ∀ off, off + 4 ≤ 4120 →
      memLoad (r.state (k + 24)).cpu.external (pipeAddr p + BitVec.ofNat 64 off) 32 =
      memLoad (r.state k).cpu.external (pipeAddr p + BitVec.ofNat 64 off) 32 := fun off ho =>
    flowMemLoadEq fl24 (pipeAddr p + BitVec.ofNat 64 off) 32
      (by rw [small_add (by omega)]; omega) (fun j hj h => by
        have h1 := small_add (a := pipeAddr p) (i := off) (by omega)
        have h2 := small_add (a := pipeAddr p + BitVec.ofNat 64 off) (i := j) (by omega)
        rcases h with hs | hob
        · have := hs.1; omega
        · unfold OfileBytes RangeMask at hob; omega)
  have eq24 : (AddrMode.base 0 (.d32 0x212968)).addr (stage r (k + 24)) (0x202239 + num (2 + 4)) =
      pipeAddr p + 8 := by
    change reg (stage r (k + 24)) 0 + (0x212968#32).signExtend 64 = pipeAddr p + 8
    rw [hrax24]; exact pipe_field_addr p 8 (by decide)
  have s24 := load32LowStep o s23.dest 1 (.base 0 (.d32 0x212968)) (by decide) rfl rfl b202239 eq24
    (live24.backed (by rw [pipe8_toNat]; omega) (by rw [pipe8_toNat]; omega))
  have hrcx25 : lo (stage r (k + 25)) 1 = pipeWriters (r.state k).cpu.external p := by
    have hv : reg (stage r (k + 25)) 1 = num (ramReadU32 (r.state (k + 24)).cpu.external (pipeAddr p + 8)).toNat := s24.val
    unfold lo; rw [hv, num_word_eq_memLoad32, lo_of_setWidth64]
    exact offPipe24 8 (by decide)
  obtain ⟨s25, _⟩ := dec32Step o s24.dest 0xc9 rfl rfl b20223f
  have hrcx26 : lo (stage r (k + 26)) 1 = pipeWriters (r.state k).cpu.external p - 1 := by
    have hv : reg (stage r (k + 26)) 1 = (lo (stage r (k + 25)) 1 - 1).setWidth 64 := s25.val
    unfold lo; rw [hv, lo_of_setWidth64, hrcx25]
  have st18_26 : Still r (k + 18) (k + 26) := st18_24.trans (s24.still.trans s25.still)
  have fl26 : Flow r k (k + 26) (fun x => StackPart sp x ∨ OfileBytes idx x) :=
    sl.flow.trans (.plain st18_26)
  have live26 : LiveTables (r.state (k + 26)).cpu.external := live.flow fl26
  have hrax26 : reg (stage r (k + 26)) 0 = num (4120 * p.val) := by
    rw [s25.other 0 (by decide), s24.other 0 (by decide), hrax24]
  have eq26 : (AddrMode.base 0 (.d32 0x212968)).addr (stage r (k + 26)) (0x202241 + num (2 + 4)) =
      pipeAddr p + 8 := by
    change reg (stage r (k + 26)) 0 + (0x212968#32).signExtend 64 = pipeAddr p + 8
    rw [hrax26]; exact pipe_field_addr p 8 (by decide)
  obtain ⟨hr27, hregs27, _, hflow27, hafter27⟩ := store32LowStep (P := PipeBytes p) o s25.dest 1
    (.base 0 (.d32 0x212968)) (by decide) rfl rfl b202241 eq26
    (live26.writable (by rw [pipe8_toNat]; omega) (by rw [pipe8_toNat]; omega))
    (by rw [pipe8_toNat]; omega) (fun j hj => pipeStoreMask p 8 4 (by decide) j hj)
  have hwr27 : pipeWriters (r.state (k + 27)).cpu.external p = pipeWriters (r.state k).cpu.external p - 1 := by
    unfold pipeWriters
    rw [memLoad_after_store_self hafter27 (by rw [pipe8_toNat]; omega) (by decide) (by decide)]
    exact hrcx26
  have hrd27 : pipeReaders (r.state (k + 27)).cpu.external p = pipeReaders (r.state k).cpu.external p := by
    unfold pipeReaders
    rw [memLoad_after_store_disjoint 32 hafter27 (by rw [pipe4_toNat]; omega)
      (by rw [pipe8_toNat]; omega) (.inl (by rw [pipe4_toNat, pipe8_toNat]; omega))]
    exact (stillMemLoadEq (s24.still.trans s25.still) _ 32 (by rw [pipe4_toNat]; omega)).trans (offPipe24 4 (by decide))
  have hused27 : pipeUsed (r.state (k + 27)).cpu.external p = pipeUsed (r.state k).cpu.external p := by
    unfold pipeUsed
    rw [memLoad_after_store_disjoint 32 hafter27 (by omega)
      (by rw [pipe8_toNat]; omega) (.inl (by rw [pipe8_toNat]; omega))]
    rw [stillMemLoadEq (s24.still.trans s25.still) _ 32 (by omega)]
    simpa [BitVec.add_zero] using offPipe24 0 (by decide)
  have hhead27 : pipeHead (r.state (k + 27)).cpu.external p = pipeHead (r.state k).cpu.external p := by
    unfold pipeHead
    rw [memLoad_after_store_disjoint 32 hafter27 (by rw [pipe12_toNat]; omega)
      (by rw [pipe8_toNat]; omega) (.inr (by rw [pipe8_toNat, pipe12_toNat]; omega))]
    exact (stillMemLoadEq (s24.still.trans s25.still) _ 32 (by rw [pipe12_toNat]; omega)).trans (offPipe24 12 (by decide))
  have hcnt27 : pipeCount (r.state (k + 27)).cpu.external p = pipeCount (r.state k).cpu.external p := by
    unfold pipeCount
    rw [memLoad_after_store_disjoint 32 hafter27 (by rw [pipe16_toNat]; omega)
      (by rw [pipe8_toNat]; omega) (.inr (by rw [pipe8_toNat, pipe16_toNat]; omega))]
    exact (stillMemLoadEq (s24.still.trans s25.still) _ 32 (by rw [pipe16_toNat]; omega)).trans (offPipe24 16 (by decide))
  have live27 : LiveTables (r.state (k + 27)).cpu.external := live26.flow hflow27
  have eq27 : (AddrMode.base 0 (.d32 0x212964)).addr (stage r (k + 27)) (0x202247 + num (2 + 4)) =
      pipeAddr p + 4 := by
    change reg (stage r (k + 27)) 0 + (0x212964#32).signExtend 64 = pipeAddr p + 4
    rw [hregs27, hrax26]; exact pipe_field_addr p 4 (by decide)
  obtain ⟨s27, hzf28⟩ := or32MemStep o hr27 1 (.base 0 (.d32 0x212964)) (by decide) rfl rfl b202247 eq27
    (live27.backed (by rw [pipe4_toNat]; omega) (by rw [pipe4_toNat]; omega))
  have hne28 : cc (stage r (k + 28)) 5 =
      decide ((pipeWriters (r.state k).cpu.external p - 1 ||| pipeReaders (r.state k).cpu.external p) ≠ 0#32) := by
    rw [cc, condHolds_5, ← condHolds_4, ← cc, hzf28]
    have hlo27 : lo (stage r (k + 27)) 1 = pipeWriters (r.state k).cpu.external p - 1 := by
      unfold lo; rw [hregs27 1]; exact hrcx26
    change (!(decide (lo (stage r (k + 27)) 1 ||| pipeReaders (r.state (k + 27)).cpu.external p = 0#32))) = _
    rw [hlo27, hrd27]
    by_cases h0 : (pipeWriters (r.state k).cpu.external p - 1 ||| pipeReaders (r.state k).cpu.external p) = 0#32
    · rw [decide_eq_true h0, decide_eq_false (not_not_intro h0)]; rfl
    · rw [decide_eq_false h0, decide_eq_true h0]; rfl
  have s28 := cond8 o s27.dest 5 0x5e
    (decide ((pipeWriters (r.state k).cpu.external p - 1 ||| pipeReaders (r.state k).cpu.external p) ≠ 0#32))
    hne28 b20224d (by decide)
  have fl29 : Flow r k (k + 29) (OfilePutPipeMask sp idx p) :=
    ((fl26.allow fun x hx => hx.elim Or.inl (fun h => .inr (.inl h))).trans
      (hflow27.allow fun _ => .inr ∘ Or.inr)).trans (.plain (s27.still.trans s28.still))
  have hsp_lo : 0x1200000 + 24 ≤ sp.toNat := by
    have := hspace.rest.rest.fst.lo
    have := sub8Bound hspace.fst; have := sub8Bound hspace.rest.fst; have := sub8Bound hspace.rest.rest.fst
    omega
  have keepPipeOff : ∀ {u1 u2 : Nat}, Flow r u1 u2 (OfileBytes idx) →
      ∀ off, off + 4 ≤ 4120 →
        memLoad (r.state u2).cpu.external (pipeAddr p + BitVec.ofNat 64 off) 32 =
        memLoad (r.state u1).cpu.external (pipeAddr p + BitVec.ofNat 64 off) 32 := fun fl off ho =>
    flowMemLoadEq fl (pipeAddr p + BitVec.ofNat 64 off) 32 (by rw [small_add (by omega)]; omega)
      (fun j hj hob => by
        have h1 := small_add (a := pipeAddr p) (i := off) (by omega)
        have h2 := small_add (a := pipeAddr p + BitVec.ofNat 64 off) (i := j) (by omega)
        unfold OfileBytes RangeMask at hob; omega)
  have keepSavedPipe : ∀ {u1 u2 : Nat}, Flow r u1 u2 (PipeBytes p) →
      Words (r.state u1).cpu.external (sp - 16) [reg (stage r k) 3, reg (stage r k) 5, ret] →
      Words (r.state u2).cpu.external (sp - 16) [reg (stage r k) 3, reg (stage r k) 5, ret] := by
    intro u1 u2 fl w
    have kc : ∀ a v, Contains (r.state u1).cpu.external a v → Contains (r.state u2).cpu.external a v :=
      fun a v hc => flowContains fl hc fun j hj hp => by
        have := hc.lo; have := hc.hi; have := small_add (a := a) (i := j) (by omega)
        unfold PipeBytes RangeMask at hp; omega
    exact ⟨kc _ _ w.1, kc _ _ w.2.1, kc _ _ w.2.2.1, True.intro⟩
  have hsaved29 : Words (r.state (k + 29)).cpu.external (sp - 16)
      [reg (stage r k) 3, reg (stage r k) 5, ret] :=
    (keepSavedPipe hflow27 (sl.saved.above (.plain st18_26.frame))).above (.plain (s27.still.trans s28.still).frame)
  have hrefs29 : ofileRefs (r.state (k + 29)).cpu.external idx = 0#32 := by
    unfold ofileRefs
    rw [flowMemLoadEq (hflow27.trans (.plain (s27.still.trans s28.still))) (ofileAddr idx) 32 (by omega)
      (fun j hj hp => by have := small_add (a := ofileAddr idx) (i := j) (by omega); unfold PipeBytes RangeMask at hp; omega)]
    rw [stillMemLoadEq st18_26 (ofileAddr idx) 32 (by omega)]
    exact sl.refs
  have or_eq_zero_iff (a b : BitVec 32) : (a ||| b = 0#32) ↔ (a = 0#32 ∧ b = 0#32) := by
    constructor
    · intro h
      constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
      · have := congrArg (·.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simpa using this.1
      · have := congrArg (·.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simpa using this.2
    · rintro ⟨rfl, rfl⟩; decide
  have closeAt : ∀ (u : Nat) (hu : Reached r u root 0x2022ad)
      (flU : Flow r k u (OfilePutPipeMask sp idx p))
      (hrbxU : reg (stage r u) 3 = ofileAddr idx + 4)
      (hrspU : reg (stage r u) 4 = sp - 24)
      (hsavU : Words (r.state u).cpu.external (sp - 16) [reg (stage r k) 3, reg (stage r k) 5, ret])
      (hkeepU : ∀ j, callee j → j ≠ 3 → j ≠ 4 → j ≠ 5 → reg (stage r u) j = reg (stage r k) j)
      (hrefsU : ofileRefs (r.state u).cpu.external idx = 0#32),
      OfilePutResult r k (u + 5) root ret sp (OfilePutPipeMask sp idx p) ∧
      ofileRefs (r.state (u + 5)).cpu.external idx = 0#32 ∧
      ofileKind (r.state (u + 5)).cpu.external idx = 0#32 ∧
      pipeReaders (r.state (u + 5)).cpu.external p = pipeReaders (r.state u).cpu.external p ∧
      pipeWriters (r.state (u + 5)).cpu.external p = pipeWriters (r.state u).cpu.external p ∧
      pipeUsed (r.state (u + 5)).cpu.external p = pipeUsed (r.state u).cpu.external p ∧
      pipeHead (r.state (u + 5)).cpu.external p = pipeHead (r.state u).cpu.external p ∧
      pipeCount (r.state (u + 5)).cpu.external p = pipeCount (r.state u).cpu.external p ∧
      (∀ e : Harness.Pipe, bootPipe e ≠ p → ∀ j, k ≤ j → j < u + 5 → Stationary r j e) := by
    intro u hu flU hrbxU hrspU hsavU hkeepU hrefsU
    obtain ⟨hrE, hrspE, hrbxE, hrbpE, hkE, hflE, hkindE, hafterE⟩ :=
      ofile_put_epilogue o hu (live.flow flU) hrbxU hrspU hsp_lo hret.hi hsavU hlow
    have flEnd : Flow r k (u + 5) (OfilePutPipeMask sp idx p) :=
      flU.trans (hflE.allow fun _ => .inr ∘ Or.inl)
    refine ⟨⟨hrE, hrspE, ?_, flEnd⟩, ?_, hkindE,
      keepPipeOff hflE 4 (by decide), keepPipeOff hflE 8 (by decide),
      by unfold pipeUsed; have := keepPipeOff hflE 0 (by decide); rwa [BitVec.add_zero] at this,
      keepPipeOff hflE 12 (by decide), keepPipeOff hflE 16 (by decide),
      fun e hne => flowStationary flEnd e (fun _ h1 h2 => ofilePutPipeMask_offOtherPipe sp idx e hne h1 h2)⟩
    · intro j hc j4
      by_cases j3 : j = 3
      · subst j; exact hrbxE
      by_cases j5 : j = 5
      · subst j; exact hrbpE
      rw [hkE j j3 j4 j5, hkeepU j hc j3 j4 j5]
    · unfold ofileRefs
      rw [memLoad_after_store_disjoint 32 hafterE (by omega)
        (by rw [ofile4_toNat]; omega) (.inl (by rw [ofile4_toNat]; omega))]
      exact hrefsU
  by_cases hor : (pipeWriters (r.state k).cpu.external p - 1 ||| pipeReaders (r.state k).cpu.external p) ≠ 0#32
  ·
    have hsteps : pipeWSteps (pipeReaders (r.state k).cpu.external p) (pipeWriters (r.state k).cpu.external p) = 34 := by
      unfold pipeWSteps; rw [ite_eq_left hor]
    dsimp only; rw [hsteps]
    have hd29 : Reached r (k + 29) root 0x2022ad := by
      have := s28.dest; rw [decide_eq_true hor] at this; exact this
    obtain ⟨res, hr, hk, hrd, hwr, hus, hhd, hct, hst⟩ := closeAt (k + 29) hd29 fl29
      (by rw [s28.regs, s27.other 3 (by decide), hregs27, s25.other 3 (by decide), s24.other 3 (by decide),
            s23.other 3 (by decide), s22.other 3 (by decide), s21.regs, s20.regs, s19.regs, s18.regs, sl.rbx])
      (by rw [s28.regs, s27.other 4 (by decide), hregs27, s25.other 4 (by decide), s24.other 4 (by decide),
            s23.other 4 (by decide), s22.other 4 (by decide), s21.regs, s20.regs, s19.regs, s18.regs, sl.rsp])
      hsaved29 (fun j hc j3 j4 j5 => by
        have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have j1 : j ≠ 1 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rw [s28.regs, s27.other j j1, hregs27, s25.other j j1, s24.other j j1,
          s23.other j j0, s22.other j j0, s21.regs, s20.regs, s19.regs, s18.regs, sl.keepHigh j hc j3 j4 j5])
      hrefs29
    have hnotBoth : ¬ (pipeWriters (r.state k).cpu.external p - 1 = 0#32 ∧ pipeReaders (r.state k).cpu.external p = 0#32) :=
      fun h => hor ((or_eq_zero_iff _ _).mpr h)
    rw [show k + 34 = k + 29 + 5 by omega, ite_eq_right hnotBoth]
    have st27_29 : Still r (k + 27) (k + 29) := s27.still.trans s28.still
    refine ⟨res, hr, hk, ?_, ?_, ⟨?_, ?_, ?_⟩, hst⟩
    · rw [hrd]; exact (stillMemLoadEq st27_29 _ 32 (by rw [pipe4_toNat]; omega)).trans hrd27
    · rw [hwr]; exact (stillMemLoadEq st27_29 _ 32 (by rw [pipe8_toNat]; omega)).trans hwr27
    · rw [hus]; exact (stillMemLoadEq st27_29 _ 32 (by omega)).trans hused27
    · rw [hhd]; exact (stillMemLoadEq st27_29 _ 32 (by rw [pipe12_toNat]; omega)).trans hhead27
    · rw [hct]; exact (stillMemLoadEq st27_29 _ 32 (by rw [pipe16_toNat]; omega)).trans hcnt27
  ·
    have hor0 : (pipeWriters (r.state k).cpu.external p - 1 ||| pipeReaders (r.state k).cpu.external p) = 0#32 :=
      Classical.byContradiction hor
    have hboth : pipeWriters (r.state k).cpu.external p - 1 = 0#32 ∧ pipeReaders (r.state k).cpu.external p = 0#32 :=
      (or_eq_zero_iff _ _).mp hor0
    have hsteps : pipeWSteps (pipeReaders (r.state k).cpu.external p) (pipeWriters (r.state k).cpu.external p) = 37 := by
      unfold pipeWSteps; rw [ite_eq_right hor]
    dsimp only; rw [hsteps]
    have hd29 : Reached r (k + 29) root 0x20224f := by
      have := s28.dest; rw [decide_eq_false hor] at this; exact this
    have hrax29 : reg (stage r (k + 29)) 0 = num (4120 * p.val) := by
      rw [s28.regs, s27.other 0 (by decide), hregs27, hrax26]
    have live29 : LiveTables (r.state (k + 29)).cpu.external := live.flow fl29
    have eq29 : (AddrMode.base 0 (.d32 0x212960)).addr (stage r (k + 29)) (0x20224f + num (6 + 4)) = pipeAddr p := by
      change reg (stage r (k + 29)) 0 + (0x212960#32).signExtend 64 = pipeAddr p
      rw [hrax29]; simpa [BitVec.add_zero] using pipe_field_addr p 0 (by decide)
    obtain ⟨hr30, hregs30, hflow30, hafter30⟩ := store32ImmStep (P := PipeBytes p) o hd29
      (.base 0 (.d32 0x212960)) (by decide) rfl rfl 0#32 b20224f eq29
      (live29.writable (by omega) (by omega)) (by omega) (fun j hj => by
        simpa [BitVec.add_zero] using pipeStoreMask p 0 4 (by decide) j hj)
    have s30 := jump8 o hr30 0x47 b202259 (by decide)
    have live31 : LiveTables (r.state (k + 31)).cpu.external :=
      (live29.flow hflow30).flow (P := fun _ => False) (.plain s30.still)
    have eq31 : (AddrMode.base 0 (.d32 0x21296c)).addr (stage r (k + 31)) (0x2022a2 + num (7 + 4)) =
        pipeAddr p + 12 := by
      change reg (stage r (k + 31)) 0 + (0x21296c#32).signExtend 64 = pipeAddr p + 12
      rw [s30.regs, hregs30, hrax29]; exact pipe_field_addr p 12 (by decide)
    obtain ⟨hr32, hregs32, hflow32, hafter32⟩ := store64Imm32Step (P := PipeBytes p) o s30.dest
      0x48 (by decide) (.base 0 (.d32 0x21296c)) (by decide) rfl rfl 0#32 b2022a2 eq31
      (live31.writable (by rw [pipe12_toNat]; omega) (by rw [pipe12_toNat]; omega))
      (by rw [pipe12_toNat]; omega) (fun j hj => pipeStoreMask p 12 8 (by decide) j hj)
    have fl32 : Flow r k (k + 32) (OfilePutPipeMask sp idx p) :=
      ((fl29.trans (hflow30.allow fun _ => .inr ∘ Or.inr)).trans (.plain s30.still)).trans
        (hflow32.allow fun _ => .inr ∘ Or.inr)
    have hsav32 : Words (r.state (k + 32)).cpu.external (sp - 16)
        [reg (stage r k) 3, reg (stage r k) 5, ret] :=
      keepSavedPipe hflow32 ((keepSavedPipe hflow30 hsaved29).above (.plain s30.still.frame))
    have hrefs32 : ofileRefs (r.state (k + 32)).cpu.external idx = 0#32 := by
      unfold ofileRefs
      rw [flowMemLoadEq ((hflow30.trans (.plain s30.still)).trans hflow32) (ofileAddr idx) 32 (by omega)
        (fun j hj hp => by have := small_add (a := ofileAddr idx) (i := j) (by omega); unfold PipeBytes RangeMask at hp; omega)]
      exact hrefs29
    obtain ⟨res, hr, hk, hrd, hwr, hus, hhd, hct, hst⟩ := closeAt (k + 32) hr32 fl32
      (by rw [hregs32, s30.regs, hregs30, s28.regs, s27.other 3 (by decide), hregs27,
            s25.other 3 (by decide), s24.other 3 (by decide), s23.other 3 (by decide),
            s22.other 3 (by decide), s21.regs, s20.regs, s19.regs, s18.regs, sl.rbx])
      (by rw [hregs32, s30.regs, hregs30, s28.regs, s27.other 4 (by decide), hregs27,
            s25.other 4 (by decide), s24.other 4 (by decide), s23.other 4 (by decide),
            s22.other 4 (by decide), s21.regs, s20.regs, s19.regs, s18.regs, sl.rsp])
      hsav32 (fun j hc j3 j4 j5 => by
        have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have j1 : j ≠ 1 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rw [hregs32, s30.regs, hregs30, s28.regs, s27.other j j1, hregs27,
          s25.other j j1, s24.other j j1, s23.other j j0, s22.other j j0,
          s21.regs, s20.regs, s19.regs, s18.regs, sl.keepHigh j hc j3 j4 j5])
      hrefs32
    rw [show k + 37 = k + 32 + 5 by omega, ite_eq_left hboth]
    have hsplit32 := memLoad_zero64_split (r.state (k + 31)).cpu.external (pipeAddr p + 12)
    have hafter32_64 : ∀ x : Word, x.toNat < 0x1600000 →
        (r.state (k + 32)).cpu.external[x]? = (memStore (r.state (k + 31)).cpu.external (pipeAddr p + 12) 0#64)[x]? := hafter32
    have hhd32 : pipeHead (r.state (k + 32)).cpu.external p = 0#32 := by
      unfold pipeHead
      refine (memLoad_eq_of_bytes _ _ _ 32 fun i hi => hafter32_64 _ (by
        have h1 := pipe12_toNat p
        have h2 := small_add (a := pipeAddr p + 12) (i := i) (by omega); omega)).trans hsplit32.1
    have hct32 : pipeCount (r.state (k + 32)).cpu.external p = 0#32 := by
      unfold pipeCount
      have h16 : pipeAddr p + 16 = pipeAddr p + 12 + 4 := by rw [BitVec.add_assoc]; rfl
      rw [h16]
      refine (memLoad_eq_of_bytes _ _ _ 32 fun i hi => hafter32_64 _ (by
        have h1 := pipe12_toNat p
        have h2 : (pipeAddr p + 12 + 4).toNat = (pipeAddr p + 12).toNat + 4 :=
          small_add (a := pipeAddr p + 12) (i := 4) (by omega)
        have h3 := small_add (a := pipeAddr p + 12 + 4) (i := i) (by omega); omega)).trans hsplit32.2
    have hus32 : pipeUsed (r.state (k + 32)).cpu.external p = 0#32 := by
      unfold pipeUsed
      rw [memLoad_after_store_disjoint 32 hafter32_64 (by omega) (by rw [pipe12_toNat]; omega)
        (.inl (by rw [pipe12_toNat]; omega))]
      rw [stillMemLoadEq s30.still _ 32 (by omega)]
      exact memLoad_after_store_self hafter30 (by omega) (by decide) (by decide)
    have hrd32 : pipeReaders (r.state (k + 32)).cpu.external p = pipeReaders (r.state k).cpu.external p := by
      unfold pipeReaders
      rw [memLoad_after_store_disjoint 32 hafter32_64 (by rw [pipe4_toNat]; omega)
        (by rw [pipe12_toNat]; omega) (.inl (by rw [pipe4_toNat, pipe12_toNat]; omega))]
      rw [stillMemLoadEq s30.still _ 32 (by rw [pipe4_toNat]; omega)]
      rw [memLoad_after_store_disjoint 32 hafter30 (by rw [pipe4_toNat]; omega)
        (by omega) (.inr (by rw [pipe4_toNat]; omega))]
      exact (stillMemLoadEq (s27.still.trans s28.still) _ 32 (by rw [pipe4_toNat]; omega)).trans hrd27
    have hwr32 : pipeWriters (r.state (k + 32)).cpu.external p = pipeWriters (r.state k).cpu.external p - 1 := by
      unfold pipeWriters
      rw [memLoad_after_store_disjoint 32 hafter32_64 (by rw [pipe8_toNat]; omega)
        (by rw [pipe12_toNat]; omega) (.inl (by rw [pipe8_toNat, pipe12_toNat]; omega))]
      rw [stillMemLoadEq s30.still _ 32 (by rw [pipe8_toNat]; omega)]
      rw [memLoad_after_store_disjoint 32 hafter30 (by rw [pipe8_toNat]; omega)
        (by omega) (.inr (by rw [pipe8_toNat]; omega))]
      exact (stillMemLoadEq (s27.still.trans s28.still) _ 32 (by rw [pipe8_toNat]; omega)).trans hwr27
    exact ⟨res, hr, hk, hrd.trans hrd32, hwr.trans hwr32, ⟨hus.trans hus32, hhd.trans hhd32, hct.trans hct32⟩, hst⟩

theorem ofile_put_any {depth : Nat} (hdepth : 3 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x2021e0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp depth) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {idx : Fin 128}
    (harg : lo (stage r k) 7 = BitVec.ofNat 32 idx.val)
    (hvalid : PipeIdxValid (r.state k).cpu.external)
    (hnonPipe : OfilePutNonPipe r root depth) :
    ∃ l, OfilePutResult r k l root ret sp (OfilePutMask sp idx) ∧
      PipeIdxValid (r.state l).cpu.external := by
  have hspace3 : Space (r.state k).cpu.external sp 3 := hspace.limit hdepth
  have keepOtherValid : ∀ {l : Nat} (fl : Flow r k l (OfilePutMask sp idx))
      (hself : ofileRefs (r.state l).cpu.external idx = 0#32 ∨
        (ofileKind (r.state l).cpu.external idx = ofileKind (r.state k).cpu.external idx ∧
         ofileIdx (r.state l).cpu.external idx = ofileIdx (r.state k).cpu.external idx ∧
         ofileRefs (r.state k).cpu.external idx ≠ 0#32)),
      PipeIdxValid (r.state l).cpu.external := by
    intro l fl hself j hjr hjk
    by_cases hij : idx = j
    · subst hij
      rcases hself with hz | ⟨hk, hi, hr0⟩
      · exact absurd hz hjr
      · rw [hi]; exact hvalid idx hr0 (by rwa [← hk])
    · have hjB := ofileAddr_bounds j
      have hrEq : ofileRefs (r.state l).cpu.external j = ofileRefs (r.state k).cpu.external j :=
        flowMemLoadEq fl (ofileAddr j) 32 (by omega) fun b hb => by
          have := ofilePutMask_offOtherOfile sp hij b (by omega); exact this
      have hkEq : ofileKind (r.state l).cpu.external j = ofileKind (r.state k).cpu.external j :=
        flowMemLoadEq fl (ofileAddr j + 4) 32 (by rw [ofile4_toNat]; omega) fun b hb => by
          have hadd : ofileAddr j + 4 + BitVec.ofNat 64 b = ofileAddr j + BitVec.ofNat 64 (4 + b) := by
            rw [BitVec.add_assoc, show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
          rw [hadd]; exact ofilePutMask_offOtherOfile sp hij (4 + b) (by omega)
      have hiEq : ofileIdx (r.state l).cpu.external j = ofileIdx (r.state k).cpu.external j :=
        flowMemLoadEq fl (ofileAddr j + 8) 32 (by rw [ofile8_toNat]; omega) fun b hb => by
          have hadd : ofileAddr j + 8 + BitVec.ofNat 64 b = ofileAddr j + BitVec.ofNat 64 (8 + b) := by
            rw [BitVec.add_assoc, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
          rw [hadd]; exact ofilePutMask_offOtherOfile sp hij (8 + b) (by omega)
      rw [hiEq]; exact hvalid j (hrEq ▸ hjr) (hkEq ▸ hjk)
  by_cases hz : ofileRefs (r.state k).cpu.external idx = 0#32
  · have res := ofile_put_zero o h hsp hret hlow live harg hz
    have fl : Flow r k (k + 6) (OfilePutMask sp idx) := res.flow.allow fun _ h => False.elim h
    refine ⟨k + 6, ⟨res.dest, res.rsp, res.callee, fl⟩, keepOtherValid fl (.inl ?_)⟩
    unfold ofileRefs
    rw [flowMemLoadEq res.flow (ofileAddr idx) 32 (by have := ofileAddr_bounds idx; omega) (fun _ _ h => h)]
    exact hz
  · by_cases h1 : ofileRefs (r.state k).cpu.external idx = 1#32
    · by_cases hk12 : ofileKind (r.state k).cpu.external idx = 1#32 ∨
                      ofileKind (r.state k).cpu.external idx = 2#32
      · obtain ⟨l, res, hr0⟩ := hnonPipe k ret sp idx h hsp hret hspace hlow live harg h1 hk12
        have fl : Flow r k l (OfilePutMask sp idx) :=
          res.flow.allow fun _ h => h.elim Or.inl (fun h => h.elim (.inr ∘ Or.inl) (.inr ∘ .inr ∘ Or.inr))
        exact ⟨l, ⟨res.dest, res.rsp, res.callee, fl⟩, keepOtherValid fl (.inl hr0)⟩
      · have hk1 : ofileKind (r.state k).cpu.external idx ≠ 1#32 := fun e => hk12 (.inl e)
        have hk2 : ofileKind (r.state k).cpu.external idx ≠ 2#32 := fun e => hk12 (.inr e)
        by_cases hk3 : ofileKind (r.state k).cpu.external idx = 3#32
        · have hpLt : (ofileIdx (r.state k).cpu.external idx).toNat < 16 := hvalid idx hz (.inl hk3)
          let p : Fin 16 := ⟨(ofileIdx (r.state k).cpu.external idx).toNat, hpLt⟩
          have hpEq : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 p.val := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          obtain ⟨res, hr0, _, _, _, _, _⟩ :=
            ofile_put_pipe_r o h hsp hret hspace3 hlow live harg h1 hk3 hpEq
          have fl : Flow r k _ (OfilePutMask sp idx) :=
            res.flow.allow fun _ => ofilePutPipeMask_toGeneral sp idx p
          exact ⟨_, ⟨res.dest, res.rsp, res.callee, fl⟩, keepOtherValid fl (.inl hr0)⟩
        · by_cases hk4 : ofileKind (r.state k).cpu.external idx = 4#32
          · have hpLt : (ofileIdx (r.state k).cpu.external idx).toNat < 16 := hvalid idx hz (.inr hk4)
            let p : Fin 16 := ⟨(ofileIdx (r.state k).cpu.external idx).toNat, hpLt⟩
            have hpEq : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 p.val := by
              apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            obtain ⟨res, hr0, _, _, _, _, _⟩ :=
              ofile_put_pipe_w o h hsp hret hspace3 hlow live harg h1 hk4 hpEq
            have fl : Flow r k _ (OfilePutMask sp idx) :=
              res.flow.allow fun _ => ofilePutPipeMask_toGeneral sp idx p
            exact ⟨_, ⟨res.dest, res.rsp, res.callee, fl⟩, keepOtherValid fl (.inl hr0)⟩
          · obtain ⟨res, hr0, _⟩ :=
              ofile_put_other o h hsp hret hspace3 hlow live harg h1 ⟨hk1, hk2, hk3, hk4⟩
            have fl : Flow r k (k + 27) (OfilePutMask sp idx) :=
              res.flow.allow fun _ h => h.elim Or.inl (.inr ∘ Or.inl)
            exact ⟨k + 27, ⟨res.dest, res.rsp, res.callee, fl⟩, keepOtherValid fl (.inl hr0)⟩
    · obtain ⟨res, _, hkEq, hiEq⟩ := ofile_put_dec o h hsp hret hlow live harg hz h1
      have fl : Flow r k (k + 10) (OfilePutMask sp idx) := res.flow.allow fun _ => .inr ∘ Or.inl
      exact ⟨k + 10, ⟨res.dest, res.rsp, res.callee, fl⟩, keepOtherValid fl (.inr ⟨hkEq, hiEq, hz⟩)⟩

end Channel
end JobChannel.HTTPS.Agent.Low

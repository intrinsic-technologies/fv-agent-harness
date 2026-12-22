import Harness.Proofs.FdLifecycle
import Harness.Proofs.StartupDescriptorTables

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
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (cmp64Imm8Step cmpMem64Step load32LowStep store32ImmStep)
open _root_.JobChannel.HTTPS.Agent.Low.Trap (mov64Imm32Step)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)

variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}

def HarnessActive (m : Ram) : Prop :=
  memLoad m bootHighRamAddr 64 ≠ 0#64 ∧ memLoad m bootNicMmioAddr 32 ≠ 0#32

def ForkCopyMask (sp : Word) (dst : Fin 16) (x : Word) : Prop :=
  StackPart sp x ∨ ProcFdBytes dst x ∨ AllOfileBytes x

private theorem setWidth8_mergeGPR8 (v : BitVec 8) (x : BitVec 64) :
    (mergeGPR 8 v x).setWidth 8 = v := by
  have h := X86Proofs.Refine.setWidth_mergeGPR (k := 8) (n := 8) v x (by decide) (by decide)
  rwa [BitVec.setWidth_eq] at h

private theorem harnessActive_preserved (fl : Flow r k l P)
    (off : ∀ x : Word, 0x20d000 ≤ x.toNat → x.toNat < 0x20d1f0 → ¬ P x)
    (active : HarnessActive (r.state k).cpu.external) : HarnessActive (r.state l).cpu.external := by
  have h1 : memLoad (r.state l).cpu.external bootHighRamAddr 64 =
      memLoad (r.state k).cpu.external bootHighRamAddr 64 :=
    flowMemLoadEq fl bootHighRamAddr 64 (by decide) fun j hj => by
      have ha : (bootHighRamAddr + BitVec.ofNat 64 j).toNat = 0x20d1b0 + j :=
        small_add (a := bootHighRamAddr) (i := j) (by change 0x20d1b0 + j < 0x1600000; omega)
      exact off _ (by omega) (by omega)
  have h2 : memLoad (r.state l).cpu.external bootNicMmioAddr 32 =
      memLoad (r.state k).cpu.external bootNicMmioAddr 32 :=
    flowMemLoadEq fl bootNicMmioAddr 32 (by decide) fun j hj => by
      have ha : (bootNicMmioAddr + BitVec.ofNat 64 j).toNat = 0x20d1d4 + j :=
        small_add (a := bootNicMmioAddr) (i := j) (by change 0x20d1d4 + j < 0x1600000; omega)
      exact off _ (by omega) (by omega)
  exact ⟨h1 ▸ active.1, h2 ▸ active.2⟩

private theorem pipeIdxValid_after_fdFlow {slot : Fin 16} (fl : Flow r k l (fun x => StackPart sp x ∨ ProcFdBytes slot x))
    (hv : PipeIdxValid (r.state k).cpu.external) : PipeIdxValid (r.state l).cpu.external := by
  intro idx hr hk
  have hb := ofileAddr_bounds idx
  have off : ∀ off0 : Nat, off0 + 4 ≤ 24 →
      memLoad (r.state l).cpu.external (ofileAddr idx + BitVec.ofNat 64 off0) 32 =
      memLoad (r.state k).cpu.external (ofileAddr idx + BitVec.ofNat 64 off0) 32 := fun off0 ho =>
    flowMemLoadEq fl (ofileAddr idx + BitVec.ofNat 64 off0) 32
      (by rw [small_add (by omega)]; omega) (fun b hb' h => by
        have h1 := small_add (a := ofileAddr idx) (i := off0) (by omega)
        have h2 := small_add (a := ofileAddr idx + BitVec.ofNat 64 off0) (i := b) (by omega)
        rcases h with hs | hp
        · have := hs.1; omega
        · have := procFdBytes_bounds slot hp; have := slot.isLt; omega)
  have hrEq : ofileRefs (r.state l).cpu.external idx = ofileRefs (r.state k).cpu.external idx := by
    have := off 0 (by decide); rwa [BitVec.add_zero] at this
  have hkEq : ofileKind (r.state l).cpu.external idx = ofileKind (r.state k).cpu.external idx := off 4 (by decide)
  have hiEq : ofileIdx (r.state l).cpu.external idx = ofileIdx (r.state k).cpu.external idx := off 8 (by decide)
  rw [hiEq]; exact hv idx (hrEq ▸ hr) (hkEq ▸ hk)

private theorem forkCopyMask_offOtherProcFd (sp : Word) {dst s' : Fin 16} (ne : dst ≠ s')
    (j : Fin 32) (b : Nat) (hb : b < 4) :
    ¬ ForkCopyMask sp dst (fdAddr s' j + BitVec.ofNat 64 b) := by
  have h2 := fdAddr_val s' j
  have hs1 := dst.isLt; have hs2 := s'.isLt; have hj := j.isLt
  have hne : dst.val ≠ s'.val := fun e => ne (Fin.ext e)
  have ha := small_add (a := fdAddr s' j) (i := b) (by omega)
  rintro (hs | hp | ho)
  · have := hs.1; omega
  · have := procFdBytes_bounds dst hp; omega
  · unfold AllOfileBytes at ho; omega

private theorem forkCopyMask_offBootLayout (sp : Word) (dst : Fin 16) {x : Word}
    (hlo : 0x20d000 ≤ x.toNat) (hhi : x.toNat < 0x20d1f0) : ¬ ForkCopyMask sp dst x := by
  have hs := dst.isLt
  rintro (hs' | hp | ho)
  · have := hs'.1; omega
  · have := procFdBytes_bounds dst hp; omega
  · unfold AllOfileBytes at ho; omega

private theorem forkCopyMask_offPipe (sp : Word) (dst : Fin 16) (e : Harness.Pipe) {x : Word}
    (hlo : (Pipes.base e).toNat ≤ x.toNat) (hhi : x.toNat < (Pipes.base e).toNat + 4120) :
    ¬ ForkCopyMask sp dst x := by
  have hbp := pipeAddr_bounds (bootPipe e)
  rw [pipeAddr_bootPipe e] at hbp
  have hs := dst.isLt
  rintro (hs' | hp | ho)
  · have := hs'.1; omega
  · have := procFdBytes_bounds dst hp; omega
  · unfold AllOfileBytes at ho; omega

private theorem ofileKindIdx_after_incRefs {idx0 : Fin 128} {m m' : Ram}
    (hafter : ∀ x : Word, x.toNat < 0x1600000 →
      m'[x]? = (memStore m (ofileAddr idx0) (memLoad m (ofileAddr idx0) 32 + 1))[x]?) :
    (∀ idx : Fin 128,
      ofileKind m' idx = ofileKind m idx ∧ ofileIdx m' idx = ofileIdx m idx) ∧
    (∀ idx : Fin 128, idx ≠ idx0 → ofileRefs m' idx = ofileRefs m idx) ∧
    ofileRefs m' idx0 = ofileRefs m idx0 + 1 := by
  have hb0 := ofileAddr_bounds idx0
  refine ⟨fun idx => ?_, fun idx hne => ?_, ?_⟩
  · have hb := ofileAddr_bounds idx
    have h4 := ofile4_toNat idx; have h8 := ofile8_toNat idx
    by_cases heq : idx = idx0
    · subst heq
      exact ⟨memLoad_after_store_disjoint 32 hafter (by omega) (by omega) (.inr (by omega)),
             memLoad_after_store_disjoint 32 hafter (by omega) (by omega) (.inr (by omega))⟩
    · have hd := ofileAddr_disjoint heq
      exact ⟨memLoad_after_store_disjoint 32 hafter (by omega) (by omega) (hd.elim (fun h => .inl (by omega)) (fun h => .inr (by omega))),
             memLoad_after_store_disjoint 32 hafter (by omega) (by omega) (hd.elim (fun h => .inl (by omega)) (fun h => .inr (by omega)))⟩
  · have hb := ofileAddr_bounds idx
    have hd := ofileAddr_disjoint hne
    exact memLoad_after_store_disjoint 32 hafter (by omega) (by omega) (hd.elim (fun h => .inl (by omega)) (fun h => .inr (by omega)))
  · exact memLoad_after_store_self hafter (by omega) (by decide) (by decide)

private theorem pipeIdxValid_after_incRefs {idx0 : Fin 128} {m m' : Ram}
    (hafter : ∀ x : Word, x.toNat < 0x1600000 →
      m'[x]? = (memStore m (ofileAddr idx0) (memLoad m (ofileAddr idx0) 32 + 1))[x]?)
    (hopen : ofileRefs m idx0 ≠ 0#32 ∨ (ofileKind m idx0 ≠ 3#32 ∧ ofileKind m idx0 ≠ 4#32))
    (hpv : PipeIdxValid m) : PipeIdxValid m' := by
  obtain ⟨hki, hother, _⟩ := ofileKindIdx_after_incRefs hafter
  intro idx hr hk
  rw [(hki idx).2]
  have hk0 : ofileKind m idx = 3#32 ∨ ofileKind m idx = 4#32 := by rwa [← (hki idx).1]
  by_cases heq : idx = idx0
  · subst heq
    rcases hopen with hpos | ⟨hk3, hk4⟩
    · exact hpv idx hpos hk0
    · exact hk0.elim (fun e => absurd e hk3) (fun e => absurd e hk4)
  · exact hpv idx (hother idx heq ▸ hr) hk0

private theorem ofile_after_fdStore {slot : Fin 16} {fd : Fin 32} (fl : Flow r k l (FdSlotBytes slot fd))
    (idx : Fin 128) :
    ofileRefs (r.state l).cpu.external idx = ofileRefs (r.state k).cpu.external idx ∧
    ofileKind (r.state l).cpu.external idx = ofileKind (r.state k).cpu.external idx ∧
    ofileIdx (r.state l).cpu.external idx = ofileIdx (r.state k).cpu.external idx := by
  have hb := ofileAddr_bounds idx
  have hfd := fdAddr_bounds slot fd
  have keepOff : ∀ off, off + 4 ≤ 24 →
      memLoad (r.state l).cpu.external (ofileAddr idx + BitVec.ofNat 64 off) 32 =
      memLoad (r.state k).cpu.external (ofileAddr idx + BitVec.ofNat 64 off) 32 := fun off ho =>
    flowMemLoadEq fl (ofileAddr idx + BitVec.ofNat 64 off) 32
      (by rw [small_add (by omega)]; omega) (fun b hb' hfs => by
        have h1 := small_add (a := ofileAddr idx) (i := off) (by omega)
        have h2 := small_add (a := ofileAddr idx + BitVec.ofNat 64 off) (i := b) (by omega)
        unfold FdSlotBytes RangeMask at hfs; omega)
  exact ⟨by have := keepOff 0 (by decide); rwa [BitVec.add_zero] at this,
    keepOff 4 (by decide), keepOff 8 (by decide)⟩

private theorem b208620 : Slice 0x208620 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b208621 : Slice 0x208621 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b208624 : Slice 0x208624 [0x31, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b208626 : Slice 0x208626 [0xeb, 0x1c] := by constructor; decide; decide; kernel_rfl
private theorem b208630 : Slice 0x208630 [0xc7, 0x84, 0x87, 0x08, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20863b : Slice 0x20863b [0x48, 0xff, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b20863e : Slice 0x20863e [0x48, 0x83, 0xf8, 0x20] := by constructor; decide; decide; kernel_rfl
private theorem b208642 : Slice 0x208642 [0x74, 0x34] := by constructor; decide; decide; kernel_rfl
private theorem b208644 : Slice 0x208644 [0xf6, 0x84, 0x86, 0x0a, 0x03, 0x00, 0x00, 0x02] := by constructor; decide; decide; kernel_rfl
private theorem b20864c : Slice 0x20864c [0x75, 0xe2] := by constructor; decide; decide; kernel_rfl
private theorem b20864e : Slice 0x20864e [0x8b, 0x8c, 0x86, 0x08, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b208655 : Slice 0x208655 [0x89, 0x8c, 0x87, 0x08, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20865c : Slice 0x20865c [0x0f, 0xb7, 0x8c, 0x86, 0x08, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b208664 : Slice 0x208664 [0x48, 0x85, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b208667 : Slice 0x208667 [0x74, 0xd2] := by constructor; decide; decide; kernel_rfl
private theorem b208669 : Slice 0x208669 [0xff, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b20866b : Slice 0x20866b [0x48, 0x8d, 0x0c, 0x49] := by constructor; decide; decide; kernel_rfl
private theorem b20866f : Slice 0x20866f [0xff, 0x04, 0xcd, 0x60, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b208676 : Slice 0x208676 [0xeb, 0xc3] := by constructor; decide; decide; kernel_rfl
private theorem b208678 : Slice 0x208678 [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b208679 : Slice 0x208679 [0xc3] := by constructor; decide; decide; kernel_rfl

private theorem fd_fork_copy_iter (o : Ordinary r) (h : Reached r k root 0x208644)
    {dst src : Fin 16} (hne : dst ≠ src) {fd : Fin 32}
    (hdst : reg (stage r k) 7 = Roles.procAddr dst)
    (hsrc : reg (stage r k) 6 = Roles.procAddr src)
    (hra : reg (stage r k) 0 = num fd.val)
    (live : LiveTables (r.state k).cpu.external)
    (hvalid : FdValidTable (r.state k).cpu.external src) :
    ∃ l,
      Reached r l root 0x20863b ∧
      reg (stage r l) 7 = Roles.procAddr dst ∧
      reg (stage r l) 6 = Roles.procAddr src ∧
      reg (stage r l) 0 = num fd.val ∧
      (∀ j, j ≠ 1 → reg (stage r l) j = reg (stage r k) j) ∧
      Flow r k l (fun x => FdSlotBytes dst fd x ∨ AllOfileBytes x) ∧
      (if (fdFlags (r.state k).cpu.external src fd &&& 2#8) ≠ 0#8 then
        fdOfile (r.state l).cpu.external dst fd = 0 ∧
        fdFlags (r.state l).cpu.external dst fd = 0#8 ∧
        (∀ idx : Fin 128, ofileRefs (r.state l).cpu.external idx = ofileRefs (r.state k).cpu.external idx)
       else
        fdOfile (r.state l).cpu.external dst fd = fdOfile (r.state k).cpu.external src fd ∧
        fdFlags (r.state l).cpu.external dst fd = fdFlags (r.state k).cpu.external src fd ∧
        (∀ idx : Fin 128, fdOfile (r.state k).cpu.external src fd ≠ idx.val + 1 →
          ofileRefs (r.state l).cpu.external idx = ofileRefs (r.state k).cpu.external idx)) ∧
      (∀ s' j', (s' ≠ dst ∨ j' ≠ fd) →
        fdOfile (r.state l).cpu.external s' j' = fdOfile (r.state k).cpu.external s' j' ∧
        fdFlags (r.state l).cpu.external s' j' = fdFlags (r.state k).cpu.external s' j') ∧
      (∀ idx : Fin 128,
        ofileKind (r.state l).cpu.external idx = ofileKind (r.state k).cpu.external idx ∧
        ofileIdx (r.state l).cpu.external idx = ofileIdx (r.state k).cpu.external idx) := by
  have hdstB := fdAddr_bounds dst fd
  have hsrcB := fdAddr_bounds src fd
  have hsrcFlB := fdFlagsAddr_val src fd
  have eq2 : (AddrMode.sib 6 (some 0) 2 (.d32 0x30a)).addr (stage r k) (0x208644 + num (3 + 5)) =
      fdFlagsAddr src fd := by
    change reg (stage r k) 6 + (reg (stage r k) 0 <<< 2) + (0x30a#32).signExtend 64 = fdFlagsAddr src fd
    rw [hsrc, hra]; exact fdFlags_sib_addr src fd
  obtain ⟨s2, hzf3⟩ := testMem8Imm8Step o h (.sib 6 (some 0) 2 (.d32 0x30a))
    (by decide) rfl rfl 2 b208644 eq2 (live.backed (by omega) (by omega))
  have hne3 : cc (stage r (k + 1)) 5 = decide ((fdFlags (r.state k).cpu.external src fd &&& 2#8) ≠ 0#8) := by
    rw [cc, condHolds_5, ← condHolds_4, ← cc, hzf3]
    change (!(decide ((fdFlags (r.state k).cpu.external src fd &&& 2#8) = 0#8))) = _
    by_cases h0 : (fdFlags (r.state k).cpu.external src fd &&& 2#8) = 0#8
    · rw [decide_eq_true h0, decide_eq_false (not_not_intro h0)]; rfl
    · rw [decide_eq_false h0, decide_eq_true h0]; rfl
  have s3 := cond8 o s2.dest 5 0xe2
    (decide ((fdFlags (r.state k).cpu.external src fd &&& 2#8) ≠ 0#8)) hne3 b20864c (by decide)
  have st04 : Still r k (k + 2) := s2.still.trans s3.still
  have live4 : LiveTables (r.state (k + 2)).cpu.external := live.flow (P := fun _ => False) (.plain st04)
  by_cases hkc : (fdFlags (r.state k).cpu.external src fd &&& 2#8) ≠ 0#8
  ·
    have hd4 : Reached r (k + 2) root 0x208630 := by
      have := s3.dest; rw [decide_eq_true hkc] at this; exact this
    have eq4 : (AddrMode.sib 7 (some 0) 2 (.d32 0x308)).addr (stage r (k + 2)) (0x208630 + num (6 + 5)) =
        fdAddr dst fd := by
      change reg (stage r (k + 2)) 7 + (reg (stage r (k + 2)) 0 <<< 2) + (0x308#32).signExtend 64 = fdAddr dst fd
      rw [s3.regs, s2.regs, hdst, s3.regs, s2.regs, hra]
      exact fd_sib_addr dst fd
    obtain ⟨hr5, hregs5, hflow5, hafter5⟩ := store32ImmStep (P := FdSlotBytes dst fd) o hd4
      (.sib 7 (some 0) 2 (.d32 0x308)) (by decide) rfl rfl 0#32 b208630 eq4
      (live4.writable (by omega) (by omega)) (by omega) (fun j hj => by
        simpa [BitVec.add_zero] using fdSlotStoreMask dst fd 0 4 (by decide) j hj)
    have hsplit := memLoad_after_store32_split (slot := dst) (fd := fd) 0#32 hafter5
    have fl05 : Flow r k (k + 3) (FdSlotBytes dst fd) := (Flow.plain st04).trans hflow5
    refine ⟨k + 3, hr5,
      by rw [hregs5 7, s3.regs, s2.regs, hdst],
      by rw [hregs5 6, s3.regs, s2.regs, hsrc],
      by rw [hregs5 0, s3.regs, s2.regs, hra],
      fun j _ => by rw [hregs5 j, s3.regs, s2.regs],
      fl05.allow fun _ => Or.inl, ?_, ?_, ?_⟩
    · rw [ite_eq_left hkc]
      exact ⟨hsplit.1, hsplit.2, fun idx => (ofile_after_fdStore fl05 idx).1⟩
    · intro s' j' hne'
      exact fdReadPreserved_otherFd (hne'.elim (fun h => .inl h.symm) (fun h => .inr h.symm)) fl05
    · intro idx; exact ⟨(ofile_after_fdStore fl05 idx).2.1, (ofile_after_fdStore fl05 idx).2.2⟩
  ·
    have hd4 : Reached r (k + 2) root 0x20864e := by
      have := s3.dest; rw [decide_eq_false hkc] at this; exact this
    have eq4 : (AddrMode.sib 6 (some 0) 2 (.d32 0x308)).addr (stage r (k + 2)) (0x20864e + num (2 + 5)) =
        fdAddr src fd := by
      change reg (stage r (k + 2)) 6 + (reg (stage r (k + 2)) 0 <<< 2) + (0x308#32).signExtend 64 = fdAddr src fd
      rw [s3.regs, s2.regs, hsrc, s3.regs, s2.regs, hra]
      exact fd_sib_addr src fd
    have s4 := load32LowStep o hd4 1 (.sib 6 (some 0) 2 (.d32 0x308)) (by decide) rfl rfl b20864e eq4
      (live4.backed (by omega) (by omega))
    have hrc5 : lo (stage r (k + 3)) 1 = fdWord (r.state k).cpu.external src fd := by
      have hv : reg (stage r (k + 3)) 1 = num (ramReadU32 (r.state (k + 2)).cpu.external (fdAddr src fd)).toNat := s4.val
      unfold lo; rw [hv, num_word_eq_memLoad32, lo_of_setWidth64]
      exact stillMemLoadEq st04 (fdAddr src fd) 32 (by omega)
    have live5 : LiveTables (r.state (k + 3)).cpu.external := live4.flow (P := fun _ => False) (.plain s4.still)
    have eq5 : (AddrMode.sib 7 (some 0) 2 (.d32 0x308)).addr (stage r (k + 3)) (0x208655 + num (2 + 5)) =
        fdAddr dst fd := by
      change reg (stage r (k + 3)) 7 + (reg (stage r (k + 3)) 0 <<< 2) + (0x308#32).signExtend 64 = fdAddr dst fd
      rw [s4.other 7 (by decide), s3.regs, s2.regs, hdst,
        s4.other 0 (by decide), s3.regs, s2.regs, hra]
      exact fd_sib_addr dst fd
    obtain ⟨hr6, hregs6, _, hflow6, hafter6⟩ := store32LowStep (P := FdSlotBytes dst fd) o s4.dest 1
      (.sib 7 (some 0) 2 (.d32 0x308)) (by decide) rfl rfl b208655 eq5
      (live5.writable (by omega) (by omega)) (by omega) (fun j hj => by
        simpa [BitVec.add_zero] using fdSlotStoreMask dst fd 0 4 (by decide) j hj)
    have hsplit6 := memLoad_after_store32_split (slot := dst) (fd := fd) (lo (stage r (k + 3)) 1) hafter6
    have hcopied6 : fdOfile (r.state (k + 4)).cpu.external dst fd = fdOfile (r.state k).cpu.external src fd ∧
        fdFlags (r.state (k + 4)).cpu.external dst fd = fdFlags (r.state k).cpu.external src fd := by
      have h1 := hsplit6.1; have h2 := hsplit6.2
      rw [hrc5] at h1 h2
      constructor
      · rw [h1]; unfold fdOfile fdWord; rw [memLoad16_of_32]
      · rw [h2]; unfold fdFlags fdWord; rw [fdFlagsAddr_eq, memLoad8_at2_of_32]
    have fl06 : Flow r k (k + 4) (FdSlotBytes dst fd) := ((Flow.plain (st04.trans s4.still)).trans hflow6)
    have hsrc6 : fdOfile (r.state (k + 4)).cpu.external src fd = fdOfile (r.state k).cpu.external src fd :=
      (fdReadPreserved_otherFd (s2 := src) (f2 := fd) (.inl hne) fl06).1
    have live6 : LiveTables (r.state (k + 4)).cpu.external := live5.flow hflow6
    have eq6 : (AddrMode.sib 6 (some 0) 2 (.d32 0x308)).addr (stage r (k + 4)) (0x20865c + num (3 + 5)) =
        fdAddr src fd := by
      change reg (stage r (k + 4)) 6 + (reg (stage r (k + 4)) 0 <<< 2) + (0x308#32).signExtend 64 = fdAddr src fd
      rw [hregs6 6, s4.other 6 (by decide), s3.regs, s2.regs, hsrc,
        hregs6 0, s4.other 0 (by decide), s3.regs, s2.regs, hra]
      exact fd_sib_addr src fd
    have s6 := movzwlStep o hr6 1 (.sib 6 (some 0) 2 (.d32 0x308)) (by decide) rfl rfl b20865c eq6
      (live6.backed (by omega) (by omega))
    have hrc7 : reg (stage r (k + 5)) 1 = num (fdOfile (r.state k).cpu.external src fd) := s6.val.trans (by
      apply BitVec.eq_of_toNat_eq; unfold num
      have hlt := (memLoad (r.state (k + 4)).cpu.external (fdAddr src fd) 16).isLt
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by change fdOfile (r.state k).cpu.external src fd < 2^64; have := hvalid fd; omega)]
      exact hsrc6)
    obtain ⟨s7, hzf8, _⟩ := test64SelfStep o s6.dest 0x48 0xc9 (by decide) rfl rfl b208664
    have hzf8' : cc (stage r (k + 6)) 4 = decide (fdOfile (r.state k).cpu.external src fd = 0) := by
      rw [hzf8]; change decide (reg (stage r (k + 5)) 1 = 0) = _
      rw [hrc7]; have hle := hvalid fd
      by_cases hz : fdOfile (r.state k).cpu.external src fd = 0
      · rw [hz]; decide
      · rw [decide_eq_false hz, decide_eq_false]
        intro e; apply hz
        have := congrArg BitVec.toNat e
        unfold num at this; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
    have s8 := cond8 o s7.dest 4 0xd2 (decide (fdOfile (r.state k).cpu.external src fd = 0)) hzf8' b208667 (by decide)
    have st69 : Still r (k + 4) (k + 7) := (s6.still.trans s7.still).trans s8.still
    have fl09 : Flow r k (k + 7) (FdSlotBytes dst fd) := fl06.trans (.plain st69)
    by_cases hz : fdOfile (r.state k).cpu.external src fd = 0
    · have hd9 : Reached r (k + 7) root 0x20863b := by
        have := s8.dest; rw [decide_eq_true hz] at this; exact this
      have hstDst := fdReadPreserved_still st69 dst fd
      refine ⟨k + 7, hd9,
        by rw [s8.regs, s7.regs, s6.other 7 (by decide), hregs6 7, s4.other 7 (by decide), s3.regs, s2.regs, hdst],
        by rw [s8.regs, s7.regs, s6.other 6 (by decide), hregs6 6, s4.other 6 (by decide), s3.regs, s2.regs, hsrc],
        by rw [s8.regs, s7.regs, s6.other 0 (by decide), hregs6 0, s4.other 0 (by decide), s3.regs, s2.regs, hra],
        fun j j2 => by rw [s8.regs, s7.regs, s6.other j j2, hregs6 j, s4.other j j2, s3.regs, s2.regs],
        fl09.allow fun _ => Or.inl, ?_, ?_, ?_⟩
      · rw [ite_eq_right hkc]
        exact ⟨hstDst.1.trans hcopied6.1, hstDst.2.trans hcopied6.2,
          fun idx _ => (ofile_after_fdStore fl09 idx).1⟩
      · intro s' j' hne'
        exact fdReadPreserved_otherFd (hne'.elim (fun h => .inl h.symm) (fun h => .inr h.symm)) fl09
      · intro idx; exact ⟨(ofile_after_fdStore fl09 idx).2.1, (ofile_after_fdStore fl09 idx).2.2⟩
    ·
      have hd9 : Reached r (k + 7) root 0x208669 := by
        have := s8.dest; rw [decide_eq_false hz] at this; exact this
      have hle := hvalid fd
      let idx0 : Fin 128 := ⟨fdOfile (r.state k).cpu.external src fd - 1, by omega⟩
      obtain ⟨s9, _⟩ := dec32Step o hd9 0xc9 rfl rfl b208669
      have hrc10 : reg (stage r (k + 8)) 1 = num idx0.val := s9.val.trans (by
        have hlo9 : lo (stage r (k + 7)) 1 = BitVec.ofNat 32 (idx0.val + 1) := by
          unfold lo; rw [s8.regs, s7.regs, hrc7]
          apply BitVec.eq_of_toNat_eq; unfold num
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          dsimp [idx0]; omega
        change (lo (stage r (k + 7)) 1 - 1).setWidth 64 = num idx0.val
        rw [hlo9]
        apply BitVec.eq_of_toNat_eq; unfold num
        rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega : idx0.val + 1 < 2^32),
          Nat.mod_eq_of_lt (by omega : idx0.val < 2^64)]
        have hi0 := idx0.isLt
        rw [Nat.mod_eq_of_lt (by omega : (2^32 - 1 + (idx0.val + 1)) % 2^32 < 2^64)]
        omega)
      have s10 := lea64Step o s9.dest 0x48 (by decide) 1 (.sib 1 (some 1) 1 .none) (by decide) rfl rfl b20866b
      have hrc11 : reg (stage r (k + 9)) 1 = num idx0.val + (num idx0.val <<< 1) + 0 := s10.val.trans (by
        change reg (stage r (k + 8)) 1 + (reg (stage r (k + 8)) 1 <<< 1) + 0 = _; rw [hrc10])
      have hb0 := ofileAddr_bounds idx0
      have fl0_11 : Flow r k (k + 9) (FdSlotBytes dst fd) := fl09.trans (.plain (s9.still.trans s10.still))
      have live11 : LiveTables (r.state (k + 9)).cpu.external := live.flow fl0_11
      have eq11 : (AddrMode.abs (some 1) 3 0x211d60).addr (stage r (k + 9)) (0x20866f + num (2 + 5)) =
          ofileAddr idx0 := by
        change (reg (stage r (k + 9)) 1 <<< 3) + (0x211d60#32).signExtend 64 = ofileAddr idx0
        rw [hrc11]; exact ofile_index_addr idx0
      obtain ⟨hr12, hregs12, hflow12, hafter12⟩ := incMem32Step (P := OfileBytes idx0) o s10.dest
        (.abs (some 1) 3 0x211d60) (by decide) rfl rfl b20866f eq11
        (live11.writable (by omega) (by omega)) (by omega) (fun j hj => by
          have := ofileAddr_bounds idx0; have := small_add (a := ofileAddr idx0) (i := j) (by omega)
          unfold OfileBytes RangeMask; omega)
      have s12 := jump8 o hr12 0xc3 b208676 (by decide)
      have fl11_13 : Flow r (k + 9) (k + 11) (OfileBytes idx0) := hflow12.trans (.plain s12.still)
      have flAll : Flow r k (k + 11) (fun x => FdSlotBytes dst fd x ∨ AllOfileBytes x) :=
        (fl0_11.allow fun _ => Or.inl).trans (fl11_13.allow fun _ h => .inr (ofileBytes_toAll idx0 h))
      have hfdAfterInc : ∀ s' j',
          fdOfile (r.state (k + 11)).cpu.external s' j' = fdOfile (r.state (k + 4)).cpu.external s' j' ∧
          fdFlags (r.state (k + 11)).cpu.external s' j' = fdFlags (r.state (k + 4)).cpu.external s' j' := by
        intro s' j'
        have h1 := fdReadPreserved_still (st69.trans (s9.still.trans s10.still)) s' j'
        have h2 := fdReadPreserved_of_flow (s := s') (j := j') fl11_13 (fun b hb ho => by
          have hfd' := fdAddr_bounds s' j'; have ha := small_add (a := fdAddr s' j') (i := b) (by omega)
          unfold OfileBytes RangeMask at ho; omega)
        exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
      obtain ⟨hki12, hotherRef12, _⟩ := ofileKindIdx_after_incRefs hafter12
      refine ⟨k + 11, s12.dest,
        by rw [s12.regs, hregs12 7, s10.other 7 (by decide), s9.other 7 (by decide), s8.regs, s7.regs,
              s6.other 7 (by decide), hregs6 7, s4.other 7 (by decide), s3.regs, s2.regs, hdst],
        by rw [s12.regs, hregs12 6, s10.other 6 (by decide), s9.other 6 (by decide), s8.regs, s7.regs,
              s6.other 6 (by decide), hregs6 6, s4.other 6 (by decide), s3.regs, s2.regs, hsrc],
        by rw [s12.regs, hregs12 0, s10.other 0 (by decide), s9.other 0 (by decide), s8.regs, s7.regs,
              s6.other 0 (by decide), hregs6 0, s4.other 0 (by decide), s3.regs, s2.regs, hra],
        fun j j2 => by rw [s12.regs, hregs12 j, s10.other j j2, s9.other j j2, s8.regs, s7.regs,
              s6.other j j2, hregs6 j, s4.other j j2, s3.regs, s2.regs],
        flAll, ?_, ?_, ?_⟩
      · rw [ite_eq_right hkc]
        refine ⟨(hfdAfterInc dst fd).1.trans hcopied6.1, (hfdAfterInc dst fd).2.trans hcopied6.2, ?_⟩
        intro idx hneIdx
        have hne0 : idx ≠ idx0 := fun e => hneIdx (by subst e; dsimp [idx0]; omega)
        have hbIdx := ofileAddr_bounds idx
        have hst : ofileRefs (r.state (k + 11)).cpu.external idx = ofileRefs (r.state (k + 10)).cpu.external idx :=
          stillMemLoadEq s12.still (ofileAddr idx) 32 (by omega)
        rw [hst, hotherRef12 idx hne0]
        exact (ofile_after_fdStore fl0_11 idx).1
      · intro s' j' hne'
        have h06 := fdReadPreserved_otherFd (s2 := s') (f2 := j') (hne'.elim (fun h => .inl h.symm) (fun h => .inr h.symm)) fl06
        exact ⟨(hfdAfterInc s' j').1.trans h06.1, (hfdAfterInc s' j').2.trans h06.2⟩
      · intro idx
        have hbIdx := ofileAddr_bounds idx
        exact ⟨(stillMemLoadEq s12.still (ofileAddr idx + 4) 32 (by rw [ofile4_toNat]; omega)).trans
                 ((hki12 idx).1.trans (ofile_after_fdStore fl0_11 idx).2.1),
               (stillMemLoadEq s12.still (ofileAddr idx + 8) 32 (by rw [ofile8_toNat]; omega)).trans
                 ((hki12 idx).2.trans (ofile_after_fdStore fl0_11 idx).2.2)⟩

private theorem fd_fork_copy_loop (o : Ordinary r) {dst src : Fin 16} (hne : dst ≠ src) :
    ∀ (n i : Nat) (_hi : i + (n + 1) = 32) (k : Nat),
      Reached r k root 0x208644 →
      reg (stage r k) 7 = Roles.procAddr dst →
      reg (stage r k) 6 = Roles.procAddr src →
      reg (stage r k) 0 = num i →
      LiveTables (r.state k).cpu.external →
      FdValidTable (r.state k).cpu.external src →
      ∃ l,
        Reached r l root 0x208678 ∧
        (∀ j, j ≠ 0 → j ≠ 1 → reg (stage r l) j = reg (stage r k) j) ∧
        Flow r k l (fun x => ProcFdBytes dst x ∨ AllOfileBytes x) ∧
        (∀ j : Fin 32, i ≤ j.val →
          if (fdFlags (r.state k).cpu.external src j &&& 2#8) ≠ 0#8 then
            fdOfile (r.state l).cpu.external dst j = 0 ∧ fdFlags (r.state l).cpu.external dst j = 0#8
          else
            fdOfile (r.state l).cpu.external dst j = fdOfile (r.state k).cpu.external src j ∧
            fdFlags (r.state l).cpu.external dst j = fdFlags (r.state k).cpu.external src j) ∧
        (∀ j : Fin 32, j.val < i →
          fdOfile (r.state l).cpu.external dst j = fdOfile (r.state k).cpu.external dst j ∧
          fdFlags (r.state l).cpu.external dst j = fdFlags (r.state k).cpu.external dst j) ∧
        (∀ idx : Fin 128,
          (∀ j : Fin 32, i ≤ j.val → fdOfile (r.state k).cpu.external src j = idx.val + 1 →
            (fdFlags (r.state k).cpu.external src j &&& 2#8) ≠ 0#8) →
          ofileRefs (r.state l).cpu.external idx = ofileRefs (r.state k).cpu.external idx) ∧
        (∀ idx : Fin 128,
          ofileKind (r.state l).cpu.external idx = ofileKind (r.state k).cpu.external idx ∧
          ofileIdx (r.state l).cpu.external idx = ofileIdx (r.state k).cpu.external idx) := by
  intro n
  induction n with
  | zero =>
    intro i hi k h hdst hsrc hra live hvalid
    have hilt : i < 32 := by omega
    obtain ⟨m, hm, _, _, hraM, hkeepM, flM, hselfM, hotherM, hkiM⟩ :=
      fd_fork_copy_iter o h hne (fd := ⟨i, hilt⟩) hdst hsrc hra live hvalid
    have s0 := inc64Step o hm 0x48 0xc0 (by decide) rfl rfl b20863b
    have hra' : reg (stage r (m + 1)) 0 = 32#64 := s0.val.trans (by
      change reg (stage r m) 0 + 1 = 32#64
      have hi31 : (⟨i, hilt⟩ : Fin 32).val = 31 := by dsimp; omega
      rw [hraM, hi31]; decide)
    obtain ⟨s1, hf1⟩ := cmp64Imm8Step o s0.dest 0x48 0xf8 0x20 (by decide) rfl rfl b20863e
    have hzf2 : cc (stage r (m + 2)) 4 = true := by
      rw [cc, hf1]; change (cmpSpec (reg (stage r (m + 1)) 0) 32#64).ZF = true
      rw [hra', cmpSpec_ZF]; decide
    have s2 := cond8 o s1.dest 4 0x34 true hzf2 b208642 (by decide)
    have stL : Still r m (m + 3) := (s0.still.trans s1.still).trans s2.still
    have flM' : Flow r k m (fun x => ProcFdBytes dst x ∨ AllOfileBytes x) :=
      flM.allow fun _ hx => hx.elim (fun h => .inl (fdSlotBytes_toProcFd dst ⟨i, hilt⟩ h)) Or.inr
    refine ⟨m + 3, s2.dest,
      fun j j1 j2 => by rw [s2.regs, s1.regs, s0.other j j1, hkeepM j j2],
      flM'.trans (.plain stL), ?_, ?_, ?_, ?_⟩
    · intro j hge
      have heq : j = ⟨i, hilt⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
      subst heq
      have hp := fdReadPreserved_still stL dst ⟨i, hilt⟩
      by_cases hkc : (fdFlags (r.state k).cpu.external src ⟨i, hilt⟩ &&& 2#8) ≠ 0#8
      · rw [ite_eq_left hkc] at hselfM ⊢; exact ⟨hp.1.trans hselfM.1, hp.2.trans hselfM.2.1⟩
      · rw [ite_eq_right hkc] at hselfM ⊢; exact ⟨hp.1.trans hselfM.1, hp.2.trans hselfM.2.1⟩
    · intro j hlt
      have hneJ : j ≠ ⟨i, hilt⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
      have hp := fdReadPreserved_still stL dst j
      exact ⟨hp.1.trans (hotherM dst j (.inr hneJ)).1, hp.2.trans (hotherM dst j (.inr hneJ)).2⟩
    · intro idx hall
      have hb := ofileAddr_bounds idx
      have hst : ofileRefs (r.state (m + 3)).cpu.external idx = ofileRefs (r.state m).cpu.external idx :=
        stillMemLoadEq stL (ofileAddr idx) 32 (by omega)
      rw [hst]
      by_cases hkc : (fdFlags (r.state k).cpu.external src ⟨i, hilt⟩ &&& 2#8) ≠ 0#8
      · rw [ite_eq_left hkc] at hselfM; exact hselfM.2.2 idx
      · rw [ite_eq_right hkc] at hselfM
        exact hselfM.2.2 idx (fun heq => hkc (hall ⟨i, hilt⟩ (by dsimp; omega) heq))
    · intro idx
      have hb := ofileAddr_bounds idx
      exact ⟨(stillMemLoadEq stL (ofileAddr idx + 4) 32 (by rw [ofile4_toNat]; omega)).trans (hkiM idx).1,
             (stillMemLoadEq stL (ofileAddr idx + 8) 32 (by rw [ofile8_toNat]; omega)).trans (hkiM idx).2⟩
  | succ n ih =>
    intro i hi k h hdst hsrc hra live hvalid
    have hilt : i < 32 := by omega
    obtain ⟨m, hm, hdstM, hsrcM, hraM, hkeepM, flM, hselfM, hotherM, hkiM⟩ :=
      fd_fork_copy_iter o h hne (fd := ⟨i, hilt⟩) hdst hsrc hra live hvalid
    have s0 := inc64Step o hm 0x48 0xc0 (by decide) rfl rfl b20863b
    have hra' : reg (stage r (m + 1)) 0 = num (i + 1) := s0.val.trans (by
      change reg (stage r m) 0 + 1 = num (i + 1); rw [hraM]
      apply BitVec.eq_of_toNat_eq; unfold num
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : Word).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
    obtain ⟨s1, hf1⟩ := cmp64Imm8Step o s0.dest 0x48 0xf8 0x20 (by decide) rfl rfl b20863e
    have hzf2 : cc (stage r (m + 2)) 4 = false := by
      rw [cc, hf1]; change (cmpSpec (reg (stage r (m + 1)) 0) 32#64).ZF = false
      rw [hra', cmpSpec_ZF]
      exact beq_eq_false_iff_ne.mpr (fun e => by
        have := congrArg BitVec.toNat e
        unfold num at this; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        change i + 1 = 32 at this; omega)
    have s2 := cond8 o s1.dest 4 0x34 false hzf2 b208642 (by decide)
    have stL : Still r m (m + 3) := (s0.still.trans s1.still).trans s2.still
    have flM' : Flow r k m (fun x => ProcFdBytes dst x ∨ AllOfileBytes x) :=
      flM.allow fun _ hx => hx.elim (fun h => .inl (fdSlotBytes_toProcFd dst ⟨i, hilt⟩ h)) Or.inr
    have hsrcPres : ∀ j : Fin 32,
        fdOfile (r.state (m + 3)).cpu.external src j = fdOfile (r.state k).cpu.external src j ∧
        fdFlags (r.state (m + 3)).cpu.external src j = fdFlags (r.state k).cpu.external src j := fun j =>
      let h1 := fdReadPreserved_still stL src j
      let h2 := hotherM src j (.inl hne.symm)
      ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    have hvalidNext : FdValidTable (r.state (m + 3)).cpu.external src := fun j => by
      rw [(hsrcPres j).1]; exact hvalid j
    obtain ⟨l, hl, hkeepL, flL, htailL, hkeepBelowL, hrefsL, hkiL⟩ := ih (i + 1) (by omega) (m + 3) s2.dest
      (by rw [s2.regs, s1.regs, s0.other 7 (by decide), hdstM])
      (by rw [s2.regs, s1.regs, s0.other 6 (by decide), hsrcM])
      (by rw [s2.regs, s1.regs, hra'])
      ((live.flow flM').flow (P := fun _ => False) (.plain stL)) hvalidNext
    refine ⟨l, hl,
      fun j j1 j2 => by rw [hkeepL j j1 j2, s2.regs, s1.regs, s0.other j j1, hkeepM j j2],
      (flM'.trans (.plain stL)).trans flL, ?_, ?_, ?_, ?_⟩
    · intro j hge
      by_cases heq : j.val = i
      · have hj : j = ⟨i, hilt⟩ := Fin.ext heq; subst hj
        have h1 := hkeepBelowL ⟨i, hilt⟩ (by dsimp; omega)
        have h2 := fdReadPreserved_still stL dst ⟨i, hilt⟩
        by_cases hkc : (fdFlags (r.state k).cpu.external src ⟨i, hilt⟩ &&& 2#8) ≠ 0#8
        · rw [ite_eq_left hkc] at hselfM ⊢; exact ⟨h1.1.trans (h2.1.trans hselfM.1), h1.2.trans (h2.2.trans hselfM.2.1)⟩
        · rw [ite_eq_right hkc] at hselfM ⊢; exact ⟨h1.1.trans (h2.1.trans hselfM.1), h1.2.trans (h2.2.trans hselfM.2.1)⟩
      · have htl := htailL j (by omega)
        rw [(hsrcPres j).1, (hsrcPres j).2] at htl; exact htl
    · intro j hlt
      have hneJ : j ≠ ⟨i, hilt⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
      have h1 := hkeepBelowL j (by omega)
      have h2 := fdReadPreserved_still stL dst j
      exact ⟨h1.1.trans (h2.1.trans (hotherM dst j (.inr hneJ)).1),
             h1.2.trans (h2.2.trans (hotherM dst j (.inr hneJ)).2)⟩
    · intro idx hall
      have hrefTail : ofileRefs (r.state l).cpu.external idx = ofileRefs (r.state (m + 3)).cpu.external idx :=
        hrefsL idx fun j hj hof => by
          rw [(hsrcPres j).1] at hof; rw [(hsrcPres j).2]; exact hall j (by omega) hof
      have hb := ofileAddr_bounds idx
      have hst : ofileRefs (r.state (m + 3)).cpu.external idx = ofileRefs (r.state m).cpu.external idx :=
        stillMemLoadEq stL (ofileAddr idx) 32 (by omega)
      rw [hrefTail, hst]
      by_cases hkc : (fdFlags (r.state k).cpu.external src ⟨i, hilt⟩ &&& 2#8) ≠ 0#8
      · rw [ite_eq_left hkc] at hselfM; exact hselfM.2.2 idx
      · rw [ite_eq_right hkc] at hselfM
        exact hselfM.2.2 idx (fun heq => hkc (hall ⟨i, hilt⟩ (by dsimp; omega) heq))
    · intro idx
      have hb := ofileAddr_bounds idx
      exact ⟨(hkiL idx).1.trans ((stillMemLoadEq stL (ofileAddr idx + 4) 32 (by rw [ofile4_toNat]; omega)).trans (hkiM idx).1),
             (hkiL idx).2.trans ((stillMemLoadEq stL (ofileAddr idx + 8) 32 (by rw [ofile8_toNat]; omega)).trans (hkiM idx).2)⟩

theorem fd_fork_copy (o : Ordinary r) (h : Reached r k root 0x208620)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp 1) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {dst src : Fin 16} (hne : dst ≠ src)
    (hdst : reg (stage r k) 7 = Roles.procAddr dst)
    (hsrc : reg (stage r k) 6 = Roles.procAddr src)
    (hvalid : FdValidTable (r.state k).cpu.external src) :
    ∃ l,
      OfilePutResult r k l root ret sp (ForkCopyMask sp dst) ∧
      (∀ j : Fin 32,
        if (fdFlags (r.state k).cpu.external src j &&& 2#8) ≠ 0#8 then
          fdOfile (r.state l).cpu.external dst j = 0 ∧ fdFlags (r.state l).cpu.external dst j = 0#8
        else
          fdOfile (r.state l).cpu.external dst j = fdOfile (r.state k).cpu.external src j ∧
          fdFlags (r.state l).cpu.external dst j = fdFlags (r.state k).cpu.external src j) ∧
      (∀ s' : Fin 16, s' ≠ dst → ∀ j : Fin 32,
        fdOfile (r.state l).cpu.external s' j = fdOfile (r.state k).cpu.external s' j ∧
        fdFlags (r.state l).cpu.external s' j = fdFlags (r.state k).cpu.external s' j) ∧
      (∀ idx : Fin 128,
        (∀ j : Fin 32, fdOfile (r.state k).cpu.external src j = idx.val + 1 →
          (fdFlags (r.state k).cpu.external src j &&& 2#8) ≠ 0#8) →
        ofileRefs (r.state l).cpu.external idx = ofileRefs (r.state k).cpu.external idx) ∧
      (∀ idx : Fin 128,
        ofileKind (r.state l).cpu.external idx = ofileKind (r.state k).cpu.external idx ∧
        ofileIdx (r.state l).cpu.external idx = ofileIdx (r.state k).cpu.external idx) ∧
      (HarnessActive (r.state k).cpu.external → HarnessActive (r.state l).cpu.external) ∧
      (∀ e : Harness.Pipe, ∀ j, k ≤ j → j < l → Stationary r j e) := by
  have c1 := sub8Bound hspace.fst; have hlo1 := hspace.fst.lo; have hhi := hret.hi
  have stk0 : Stack r k 1 [ret] := ⟨by rw [hsp]; exact hspace, by rw [hsp]; exact hret, True.intro⟩
  have p0 := push o h rfl stk0.free.fst 0x55 (by unfold PushOpcode; decide) b208620
  have stk1 := stk0.push p0
  have fl0 : Flow r k (k + 1) (StackPart sp) := pushFlow p0 (by rw [hsp]; exact Nat.le_refl _)
  have p1 := mov64RRStep o p0.dest 0x48 0xe5 (by decide) rfl b208621
  have stk2 := stk1.still p1.still (p1.other 4 (by decide))
  have hrsp2 : reg (stage r (k + 2)) 4 = sp - 8 := (p1.other 4 (by decide)).trans (p0.ptr.trans (by rw [hsp]))
  have fl02 : Flow r k (k + 2) (StackPart sp) := fl0.trans (.plain p1.still)
  have s7 := xor32SelfStep o p1.dest 0xc0 rfl rfl b208624
  have hra3 : reg (stage r (k + 3)) 0 = num 0 := s7.val
  have s8 := jump8 o s7.dest 0x1c b208626 (by decide)
  have st24 : Still r (k + 2) (k + 4) := s7.still.trans s8.still
  have fl04 : Flow r k (k + 4) (StackPart sp) := fl02.trans (.plain st24)
  have hrsp4 : reg (stage r (k + 4)) 4 = sp - 8 := by
    rw [s8.regs, s7.other 4 (by decide), hrsp2]
  have hsaved4 : Words (r.state (k + 4)).cpu.external (sp - 8) [reg (stage r k) 5, ret] := by
    have w2 := stk2.words; rw [hrsp2] at w2
    change Words (r.state (k + 2)).cpu.external (sp - 8) [reg (stage r k) 5, ret] at w2
    exact w2.above (.plain st24.frame)
  have hdst4 : reg (stage r (k + 4)) 7 = Roles.procAddr dst := by
    rw [s8.regs, s7.other 7 (by decide), p1.other 7 (by decide), p0.regs 7 (by decide), hdst]
  have hsrc4 : reg (stage r (k + 4)) 6 = Roles.procAddr src := by
    rw [s8.regs, s7.other 6 (by decide), p1.other 6 (by decide), p0.regs 6 (by decide), hsrc]
  have hra4 : reg (stage r (k + 4)) 0 = num 0 := by rw [s8.regs, hra3]
  have hvalid4 : FdValidTable (r.state (k + 4)).cpu.external src := fun j => by
    rw [(fdReadPreserved_stack fl04 src j).1]; exact hvalid j
  obtain ⟨m, hm, hkeepM, flLoop, hspecM, _, hrefsM, hkiM⟩ :=
    fd_fork_copy_loop o hne 31 0 (by omega) (k + 4) s8.dest hdst4 hsrc4 hra4 (live.flow fl04) hvalid4
  have hsavedM : Words (r.state m).cpu.external (sp - 8) [reg (stage r k) 5, ret] := by
    have keepC : ∀ a w, Contains (r.state (k + 4)).cpu.external a w → Contains (r.state m).cpu.external a w :=
      fun a w hc => flowContains flLoop hc fun j hj hm' => by
        have := hc.lo; have := hc.hi; have ha := small_add (a := a) (i := j) (by omega)
        rcases hm' with hp | ho
        · have := procFdBytes_bounds dst hp; have := dst.isLt; omega
        · unfold AllOfileBytes at ho; omega
    exact ⟨keepC _ _ hsaved4.1, keepC _ _ hsaved4.2.1, True.intro⟩
  have e0 := pop o hm ((hkeepM 4 (by decide) (by decide)).trans hrsp4) hsavedM.1
    0x5d (by unfold PopOpcode; decide) (by decide) b208678
  have hretE1 : Contains (r.state (m + 1)).cpu.external sp ret := by
    have hw := hsavedM.2.1.move e0.below; rwa [BitVec.sub_add_cancel] at hw
  have e1 := leave o e0.dest (e0.ptr.trans (BitVec.sub_add_cancel sp 8)) hretE1 hlow b208679
  have stE : Still r m (m + 2) := e0.still.trans e1.still
  have flAll : Flow r k (m + 2) (ForkCopyMask sp dst) :=
    ((fl04.allow fun _ => Or.inl).trans (flLoop.allow fun _ => Or.inr)).trans (.plain stE)
  refine ⟨m + 2, ⟨e1.dest, e1.val, ?_, flAll⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hc j4
    by_cases j5 : j = 5
    · subst j; exact (e1.other 5 (by decide)).trans e0.val
    have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have j1 : j ≠ 1 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [e1.other j j4, e0.regs j j5 j4, hkeepM j j0 j1, s8.regs, s7.other j j0,
      p1.other j j5, p0.regs j j4]
  · intro j
    have hpre := fdReadPreserved_stack fl04 src j
    have hpost := fdReadPreserved_still stE dst j
    have hspj := hspecM j (Nat.zero_le _)
    rw [hpre.1, hpre.2] at hspj
    by_cases hkc : (fdFlags (r.state k).cpu.external src j &&& 2#8) ≠ 0#8
    · rw [ite_eq_left hkc] at hspj ⊢; exact ⟨hpost.1.trans hspj.1, hpost.2.trans hspj.2⟩
    · rw [ite_eq_right hkc] at hspj ⊢; exact ⟨hpost.1.trans hspj.1, hpost.2.trans hspj.2⟩
  · intro s' hneS j
    exact fdReadPreserved_of_flow (s := s') (j := j) flAll (fun b hb => forkCopyMask_offOtherProcFd sp hneS.symm j b hb)
  · intro idx hall
    have hb := ofileAddr_bounds idx
    have hrefPre : ofileRefs (r.state (k + 4)).cpu.external idx = ofileRefs (r.state k).cpu.external idx :=
      flowMemLoadEq fl04 (ofileAddr idx) 32 (by omega) (fun b hb' hs => by
        have := hs.1; have := small_add (a := ofileAddr idx) (i := b) (by omega); omega)
    have hst : ofileRefs (r.state (m + 2)).cpu.external idx = ofileRefs (r.state m).cpu.external idx :=
      stillMemLoadEq stE (ofileAddr idx) 32 (by omega)
    rw [hst,
      hrefsM idx (fun j _ hof => by
        have hp := fdReadPreserved_stack fl04 src j; rw [hp.1] at hof; rw [hp.2]; exact hall j hof),
      hrefPre]
  · intro idx
    have hb := ofileAddr_bounds idx
    have hpreK : ofileKind (r.state (k + 4)).cpu.external idx = ofileKind (r.state k).cpu.external idx :=
      flowMemLoadEq fl04 (ofileAddr idx + 4) 32 (by rw [ofile4_toNat]; omega) (fun b hb' hs => by
        have := hs.1; have h1 := ofile4_toNat idx; have := small_add (a := ofileAddr idx + 4) (i := b) (by omega); omega)
    have hpreI : ofileIdx (r.state (k + 4)).cpu.external idx = ofileIdx (r.state k).cpu.external idx :=
      flowMemLoadEq fl04 (ofileAddr idx + 8) 32 (by rw [ofile8_toNat]; omega) (fun b hb' hs => by
        have := hs.1; have h1 := ofile8_toNat idx; have := small_add (a := ofileAddr idx + 8) (i := b) (by omega); omega)
    exact ⟨(stillMemLoadEq stE (ofileAddr idx + 4) 32 (by rw [ofile4_toNat]; omega)).trans ((hkiM idx).1.trans hpreK),
           (stillMemLoadEq stE (ofileAddr idx + 8) 32 (by rw [ofile8_toNat]; omega)).trans ((hkiM idx).2.trans hpreI)⟩
  · exact harnessActive_preserved flAll (fun _ h1 h2 => forkCopyMask_offBootLayout sp dst h1 h2)
  · intro e; exact flowStationary flAll e (fun _ h1 h2 => forkCopyMask_offPipe sp dst e h1 h2)

private theorem b202df0 : Slice 0x202df0 [0x48, 0xc7, 0xc0, 0xf7, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b202df7 : Slice 0x202df7 [0x48, 0x83, 0xfe, 0x1f] := by constructor; decide; decide; kernel_rfl
private theorem b202dfb : Slice 0x202dfb [0x77, 0x1d] := by constructor; decide; decide; kernel_rfl
private theorem b202dfd : Slice 0x202dfd [0xb8, 0x7f, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b202e02 : Slice 0x202e02 [0x03, 0x84, 0xb7, 0x08, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202e09 : Slice 0x202e09 [0x31, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b202e0b : Slice 0x202e0b [0x66, 0x83, 0xf8, 0x80] := by constructor; decide; decide; kernel_rfl
private theorem b202e0f : Slice 0x202e0f [0x0f, 0x93, 0xc1] := by constructor; decide; decide; kernel_rfl
private theorem b202e12 : Slice 0x202e12 [0x48, 0x8d, 0x04, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b202e16 : Slice 0x202e16 [0x48, 0x83, 0xc0, 0xf7] := by constructor; decide; decide; kernel_rfl
private theorem b202e1a : Slice 0x202e1a [0x48, 0x85, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b202e1d : Slice 0x202e1d [0x74, 0x01] := by constructor; decide; decide; kernel_rfl
private theorem b202e1f : Slice 0x202e1f [0xc3] := by constructor; decide; decide; kernel_rfl
private theorem b202e20 : Slice 0x202e20 [0x48, 0xc7, 0xc0, 0xf7, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b202e27 : Slice 0x202e27 [0x48, 0x83, 0xfa, 0x1f] := by constructor; decide; decide; kernel_rfl
private theorem b202e2b : Slice 0x202e2b [0x77, 0xf2] := by constructor; decide; decide; kernel_rfl
private theorem b202e2d : Slice 0x202e2d [0x48, 0x39, 0xd6] := by constructor; decide; decide; kernel_rfl
private theorem b202e30 : Slice 0x202e30 [0x75, 0x04] := by constructor; decide; decide; kernel_rfl
private theorem b202e32 : Slice 0x202e32 [0x48, 0x89, 0xd0] := by constructor; decide; decide; kernel_rfl
private theorem b202e35 : Slice 0x202e35 [0xc3] := by constructor; decide; decide; kernel_rfl
private theorem b202e36 : Slice 0x202e36 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b202e37 : Slice 0x202e37 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b202e3a : Slice 0x202e3a [0x41, 0x57] := by constructor; decide; decide; kernel_rfl
private theorem b202e3c : Slice 0x202e3c [0x41, 0x56] := by constructor; decide; decide; kernel_rfl
private theorem b202e3e : Slice 0x202e3e [0x41, 0x54] := by constructor; decide; decide; kernel_rfl
private theorem b202e40 : Slice 0x202e40 [0x53] := by constructor; decide; decide; kernel_rfl
private theorem b202e41 : Slice 0x202e41 [0x89, 0xf0] := by constructor; decide; decide; kernel_rfl
private theorem b202e43 : Slice 0x202e43 [0x0f, 0xb7, 0x9c, 0x87, 0x08, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202e4b : Slice 0x202e4b [0x44, 0x0f, 0xb6, 0xb4, 0x87, 0x0a, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202e54 : Slice 0x202e54 [0x89, 0xd8] := by constructor; decide; decide; kernel_rfl
private theorem b202e56 : Slice 0x202e56 [0xff, 0xc8] := by constructor; decide; decide; kernel_rfl
private theorem b202e58 : Slice 0x202e58 [0x48, 0x8d, 0x04, 0x40] := by constructor; decide; decide; kernel_rfl
private theorem b202e5c : Slice 0x202e5c [0xff, 0x04, 0xc5, 0x60, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202e63 : Slice 0x202e63 [0x0f, 0xb7, 0x84, 0x97, 0x08, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202e6b : Slice 0x202e6b [0x85, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b202e6d : Slice 0x202e6d [0x74, 0x27] := by constructor; decide; decide; kernel_rfl
private theorem b202e6f : Slice 0x202e6f [0x66, 0xc7, 0x84, 0x97, 0x08, 0x03, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202e79 : Slice 0x202e79 [0xc6, 0x84, 0x97, 0x0a, 0x03, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202e81 : Slice 0x202e81 [0xff, 0xc8] := by constructor; decide; decide; kernel_rfl
private theorem b202e83 : Slice 0x202e83 [0x49, 0x89, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b202e86 : Slice 0x202e86 [0x89, 0xc7] := by constructor; decide; decide; kernel_rfl
private theorem b202e88 : Slice 0x202e88 [0x49, 0x89, 0xd4] := by constructor; decide; decide; kernel_rfl
private theorem b202e8b : Slice 0x202e8b [0xe8, 0x50, 0xf3, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b202e90 : Slice 0x202e90 [0x4c, 0x89, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b202e93 : Slice 0x202e93 [0x4c, 0x89, 0xe2] := by constructor; decide; decide; kernel_rfl
private theorem b202e96 : Slice 0x202e96 [0x41, 0x80, 0xe6, 0x02] := by constructor; decide; decide; kernel_rfl
private theorem b202e9a : Slice 0x202e9a [0x66, 0x89, 0x9c, 0x97, 0x08, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202ea2 : Slice 0x202ea2 [0x44, 0x88, 0xb4, 0x97, 0x0a, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202eaa : Slice 0x202eaa [0x48, 0x89, 0xd0] := by constructor; decide; decide; kernel_rfl
private theorem b202ead : Slice 0x202ead [0x5b] := by constructor; decide; decide; kernel_rfl
private theorem b202eae : Slice 0x202eae [0x41, 0x5c] := by constructor; decide; decide; kernel_rfl
private theorem b202eb0 : Slice 0x202eb0 [0x41, 0x5e] := by constructor; decide; decide; kernel_rfl
private theorem b202eb2 : Slice 0x202eb2 [0x41, 0x5f] := by constructor; decide; decide; kernel_rfl
private theorem b202eb4 : Slice 0x202eb4 [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b202eb5 : Slice 0x202eb5 [0xc3] := by constructor; decide; decide; kernel_rfl

private theorem sys_dup2_validate_le31 (o : Ordinary r) (h : Reached r k root 0x202df0)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {oldfd : Fin 32}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num oldfd.val) :
    let ok := 1 ≤ fdOfile (r.state k).cpu.external slot oldfd ∧ fdOfile (r.state k).cpu.external slot oldfd ≤ 128
    Reached r (k + 12) root (if ok then 0x202e20 else 0x202e1f) ∧
    reg (stage r (k + 12)) 0 = (if ok then 0 else 0xfffffffffffffff7) ∧
    (∀ j, j ≠ 0 → j ≠ 1 → reg (stage r (k + 12)) j = reg (stage r k) j) ∧
    Still r k (k + 12) := by
  have hfLt := oldfd.isLt; have hfdB := fdAddr_bounds slot oldfd
  have s0 := mov64Imm32Step o h 0x48 0xc0 (by decide) rfl rfl 0xfffffff7#32 b202df0
  obtain ⟨s1, hf1⟩ := cmp64Imm8Step o s0.dest 0x48 0xfe 0x1f (by decide) rfl rfl b202df7
  have hja2 : cc (stage r (k + 2)) 7 = false := by
    rw [cc, hf1]; change condHolds 7 (cmpSpec (reg (stage r (k + 1)) 6) 31#64) = false
    rw [s0.other 6 (by decide), hfd, cmpSpec_ja]
    have hn : (num oldfd.val).toNat = oldfd.val := by unfold num; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by change ¬ (31 < (num oldfd.val).toNat); omega)
  have s2 := cond8 o s1.dest 7 0x1d false hja2 b202dfb (by decide)
  have s3 := mov32Imm32Step o s2.dest 0xb8 (by unfold MovImmOpcode; decide) 0xffffff7f#32 b202dfd
  have hrax4 : lo (stage r (k + 4)) 0 = 0xffffff7f#32 := by
    have hv : reg (stage r (k + 4)) 0 = (0xffffff7f#32).setWidth 64 := s3.val
    unfold lo; rw [hv, lo_of_setWidth64]
  have st04 : Still r k (k + 4) := ((s0.still.trans s1.still).trans s2.still).trans s3.still
  have live4 : LiveTables (r.state (k + 4)).cpu.external := live.flow (P := fun _ => False) (.plain st04)
  have eq4 : (AddrMode.sib 7 (some 6) 2 (.d32 0x308)).addr (stage r (k + 4)) (0x202e02 + num (2 + 5)) = fdAddr slot oldfd := by
    change reg (stage r (k + 4)) 7 + (reg (stage r (k + 4)) 6 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot oldfd
    rw [s3.other 7 (by decide), s2.regs, s1.regs, s0.other 7 (by decide), hproc,
      s3.other 6 (by decide), s2.regs, s1.regs, s0.other 6 (by decide), hfd]
    exact fd_sib_addr slot oldfd
  have s4 := add32MemStep o s3.dest 0 (.sib 7 (some 6) 2 (.d32 0x308)) (by decide) rfl rfl b202e02 eq4
    (live4.backed (by omega) (by omega))
  have hw4 : memLoad (r.state (k + 4)).cpu.external (fdAddr slot oldfd) 32 = fdWord (r.state k).cpu.external slot oldfd :=
    stillMemLoadEq st04 (fdAddr slot oldfd) 32 (by omega)
  have hrax5 : reg (stage r (k + 5)) 0 = (0xffffff7f#32 + fdWord (r.state k).cpu.external slot oldfd).setWidth 64 :=
    s4.val.trans (by change (lo (stage r (k + 4)) 0 + memLoad _ _ 32).setWidth 64 = _; rw [hrax4, hw4])
  have s5 := xor32SelfStep o s4.dest 0xc9 rfl rfl b202e09
  have hrcx6 : reg (stage r (k + 6)) 1 = 0 := s5.val
  obtain ⟨s6, hf6⟩ := cmp16Imm8Step o s5.dest 0xf8 0x80 rfl rfl b202e0b
  have hae7 : cc (stage r (k + 7)) 3 =
      decide (1 ≤ fdOfile (r.state k).cpu.external slot oldfd ∧ fdOfile (r.state k).cpu.external slot oldfd ≤ 128) := by
    rw [cc, hf6]
    change condHolds 3 (cmpSpec ((reg (stage r (k + 6)) 0).setWidth 16) ((0x80#8).signExtend 16)) = _
    rw [s5.other 0 (by decide), hrax5, BitVec.setWidth_setWidth (by decide), fd_valid_cond]
    have h16 : (fdWord (r.state k).cpu.external slot oldfd).setWidth 16 =
        memLoad (r.state k).cpu.external (fdAddr slot oldfd) 16 := (memLoad16_of_32 _ _).symm
    rw [h16]; rfl
  have s7 := setccStep o s6.dest 3 0xc1 rfl (by decide) _ hae7 b202e0f
  have hrcx8 : reg (stage r (k + 8)) 1 =
      if (1 ≤ fdOfile (r.state k).cpu.external slot oldfd ∧ fdOfile (r.state k).cpu.external slot oldfd ≤ 128)
      then 1 else 0 := by
    have hv : reg (stage r (k + 8)) 1 =
        mergeGPR 8 (if decide (1 ≤ fdOfile (r.state k).cpu.external slot oldfd ∧ fdOfile (r.state k).cpu.external slot oldfd ≤ 128) then 1#8 else 0#8) (reg (stage r (k + 7)) 1) := s7.val
    rw [hv, s6.regs, hrcx6]
    by_cases hok : 1 ≤ fdOfile (r.state k).cpu.external slot oldfd ∧ fdOfile (r.state k).cpu.external slot oldfd ≤ 128
    · rw [decide_eq_true hok, ite_eq_left hok]; decide
    · rw [decide_eq_false hok, ite_eq_right hok]; decide
  have s8 := lea64Step o s7.dest 0x48 (by decide) 0 (.sib 1 (some 1) 3 .none) (by decide) rfl rfl b202e12
  have hrax9 : reg (stage r (k + 9)) 0 =
      if (1 ≤ fdOfile (r.state k).cpu.external slot oldfd ∧ fdOfile (r.state k).cpu.external slot oldfd ≤ 128)
      then 9 else 0 := s8.val.trans (by
    change reg (stage r (k + 8)) 1 + (reg (stage r (k + 8)) 1 <<< 3) + 0 = _; rw [hrcx8]
    by_cases hok : 1 ≤ fdOfile (r.state k).cpu.external slot oldfd ∧ fdOfile (r.state k).cpu.external slot oldfd ≤ 128
    · rw [ite_eq_left hok, ite_eq_left hok]; decide
    · rw [ite_eq_right hok, ite_eq_right hok]; decide)
  have s9 := add64Imm8Step o s8.dest 0x48 0xc0 0xf7 (by decide) rfl rfl b202e16
  have hrax10 : reg (stage r (k + 10)) 0 =
      if (1 ≤ fdOfile (r.state k).cpu.external slot oldfd ∧ fdOfile (r.state k).cpu.external slot oldfd ≤ 128)
      then 0 else 0xfffffffffffffff7 := s9.val.trans (by
    change reg (stage r (k + 9)) 0 + (0xf7#8).signExtend 64 = _; rw [hrax9]
    by_cases hok : 1 ≤ fdOfile (r.state k).cpu.external slot oldfd ∧ fdOfile (r.state k).cpu.external slot oldfd ≤ 128
    · rw [ite_eq_left hok, ite_eq_left hok]; decide
    · rw [ite_eq_right hok, ite_eq_right hok]; decide)
  obtain ⟨s10, hzf11, _⟩ := test64SelfStep o s9.dest 0x48 0xc0 (by decide) rfl rfl b202e1a
  have hzf11' : cc (stage r (k + 11)) 4 =
      decide (1 ≤ fdOfile (r.state k).cpu.external slot oldfd ∧ fdOfile (r.state k).cpu.external slot oldfd ≤ 128) := by
    rw [hzf11]; change decide (reg (stage r (k + 10)) 0 = 0) = _; rw [hrax10]
    by_cases hok : 1 ≤ fdOfile (r.state k).cpu.external slot oldfd ∧ fdOfile (r.state k).cpu.external slot oldfd ≤ 128
    · rw [ite_eq_left hok, decide_eq_true hok]; decide
    · rw [ite_eq_right hok, decide_eq_false hok]; decide
  have s11 := cond8 o s10.dest 4 0x01
    (decide (1 ≤ fdOfile (r.state k).cpu.external slot oldfd ∧ fdOfile (r.state k).cpu.external slot oldfd ≤ 128))
    hzf11' b202e1d (by decide)
  have stAll : Still r k (k + 12) :=
    (((st04.trans s4.still).trans (s5.still.trans s6.still)).trans (s7.still.trans s8.still)).trans
      ((s9.still.trans s10.still).trans s11.still)
  refine ⟨?_, ?_, ?_, stAll⟩
  · have hd := s11.dest
    by_cases hok : 1 ≤ fdOfile (r.state k).cpu.external slot oldfd ∧ fdOfile (r.state k).cpu.external slot oldfd ≤ 128
    · rw [decide_eq_true hok] at hd; rw [ite_eq_left hok]; exact hd
    · rw [decide_eq_false hok] at hd; rw [ite_eq_right hok]; exact hd
  · rw [s11.regs, s10.regs, hrax10]
  · intro j j0 j1
    rw [s11.regs, s10.regs, s9.other j j0, s8.other j j0, s7.other j j1, s6.regs, s5.other j j1,
      s4.other j j0, s3.other j j0, s2.regs, s1.regs, s0.other j j0]

theorem sys_dup2_ebadf (o : Ordinary r) (h : Reached r k root 0x202df0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {slot : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hbad : 31 < (reg (stage r k) 6).toNat ∨
      ∃ oldfd : Fin 32, reg (stage r k) 6 = num oldfd.val ∧
        ((fdOfile (r.state k).cpu.external slot oldfd = 0 ∨ 128 < fdOfile (r.state k).cpu.external slot oldfd) ∨
         31 < (reg (stage r k) 2).toNat)) :
    ∃ l, SyscallResult r k l root ret sp 0xfffffffffffffff7 (fun _ => False) := by
  rcases hbad with hgt | ⟨oldfd, hfd, hbadFd | hnewGt⟩
  · have s0 := mov64Imm32Step o h 0x48 0xc0 (by decide) rfl rfl 0xfffffff7#32 b202df0
    have hrax1 : reg (stage r (k + 1)) 0 = 0xfffffffffffffff7 := s0.val
    obtain ⟨s1, hf1⟩ := cmp64Imm8Step o s0.dest 0x48 0xfe 0x1f (by decide) rfl rfl b202df7
    have hja2 : cc (stage r (k + 2)) 7 = true := by
      rw [cc, hf1]; change condHolds 7 (cmpSpec (reg (stage r (k + 1)) 6) 31#64) = true
      rw [s0.other 6 (by decide), cmpSpec_ja]; exact decide_eq_true (by change 31 < _; exact hgt)
    have s2 := cond8 o s1.dest 7 0x1d true hja2 b202dfb (by decide)
    obtain ⟨s3, hzf4, _⟩ := test64SelfStep o s2.dest 0x48 0xc0 (by decide) rfl rfl b202e1a
    have hzf4' : cc (stage r (k + 4)) 4 = false := by
      rw [hzf4]; change decide (reg (stage r (k + 3)) 0 = 0) = false; rw [s2.regs, s1.regs, hrax1]; decide
    have s4 := cond8 o s3.dest 4 0x01 false hzf4' b202e1d (by decide)
    have st05 : Still r k (k + 5) := (((s0.still.trans s1.still).trans s2.still).trans s3.still).trans s4.still
    have s5 := leave o s4.dest (by rw [s4.regs, s3.regs, s2.regs, s1.regs, s0.other 4 (by decide), hsp])
      (hret.move st05.frame) hlow b202e1f
    refine ⟨k + 6, s5.dest, s5.val, by rw [s5.other 0 (by decide), s4.regs, s3.regs, s2.regs, s1.regs, hrax1],
      fun j hc j4 => by
        have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rw [s5.other j j4, s4.regs, s3.regs, s2.regs, s1.regs, s0.other j j0],
      Flow.plain (st05.trans s5.still)⟩
  · obtain ⟨hd12, hrax12, hkeep12, st12⟩ := sys_dup2_validate_le31 o h live hproc hfd
    have hnotOk : ¬ (1 ≤ fdOfile (r.state k).cpu.external slot oldfd ∧ fdOfile (r.state k).cpu.external slot oldfd ≤ 128) := by omega
    rw [ite_eq_right hnotOk] at hd12 hrax12
    have s12 := leave o hd12 ((hkeep12 4 (by decide) (by decide)).trans hsp) (hret.move st12.frame) hlow b202e1f
    refine ⟨k + 13, s12.dest, s12.val, (s12.other 0 (by decide)).trans hrax12, fun j hc j4 => by
      have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have j1 : j ≠ 1 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (s12.other j j4).trans (hkeep12 j j0 j1), Flow.plain (st12.trans s12.still)⟩
  · obtain ⟨hd12, hrax12, hkeep12, st12⟩ := sys_dup2_validate_le31 o h live hproc hfd
    by_cases hok : 1 ≤ fdOfile (r.state k).cpu.external slot oldfd ∧ fdOfile (r.state k).cpu.external slot oldfd ≤ 128
    · rw [ite_eq_left hok] at hd12
      have s12 := mov64Imm32Step o hd12 0x48 0xc0 (by decide) rfl rfl 0xfffffff7#32 b202e20
      have hrax13 : reg (stage r (k + 13)) 0 = 0xfffffffffffffff7 := s12.val
      obtain ⟨s13, hf13⟩ := cmp64Imm8Step o s12.dest 0x48 0xfa 0x1f (by decide) rfl rfl b202e27
      have hja14 : cc (stage r (k + 14)) 7 = true := by
        rw [cc, hf13]; change condHolds 7 (cmpSpec (reg (stage r (k + 13)) 2) 31#64) = true
        rw [s12.other 2 (by decide), hkeep12 2 (by decide) (by decide), cmpSpec_ja]
        exact decide_eq_true (by change 31 < _; exact hnewGt)
      have s14 := cond8 o s13.dest 7 0xf2 true hja14 b202e2b (by decide)
      have st0_15 : Still r k (k + 15) := ((st12.trans s12.still).trans s13.still).trans s14.still
      have s15 := leave o s14.dest
        (by rw [s14.regs, s13.regs, s12.other 4 (by decide), hkeep12 4 (by decide) (by decide), hsp])
        (hret.move st0_15.frame) hlow b202e1f
      refine ⟨k + 16, s15.dest, s15.val, by rw [s15.other 0 (by decide), s14.regs, s13.regs, hrax13],
        fun j hc j4 => by
          have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          have j1 : j ≠ 1 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          rw [s15.other j j4, s14.regs, s13.regs, s12.other j j0, hkeep12 j j0 j1],
        Flow.plain (st0_15.trans s15.still)⟩
    · rw [ite_eq_right hok] at hd12 hrax12
      have s12 := leave o hd12 ((hkeep12 4 (by decide) (by decide)).trans hsp) (hret.move st12.frame) hlow b202e1f
      refine ⟨k + 13, s12.dest, s12.val, (s12.other 0 (by decide)).trans hrax12, fun j hc j4 => by
        have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have j1 : j ≠ 1 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (s12.other j j4).trans (hkeep12 j j0 j1), Flow.plain (st12.trans s12.still)⟩

theorem sys_dup2_same (o : Ordinary r) (h : Reached r k root 0x202df0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hold : reg (stage r k) 6 = num fd.val)
    (hnew : reg (stage r k) 2 = num fd.val)
    (hof : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128) :
    SyscallResult r k (k + 19) root ret sp (num fd.val) (fun _ => False) := by
  have hfLt := fd.isLt
  obtain ⟨hd12, _, hkeep12, st12⟩ := sys_dup2_validate_le31 o h live hproc hold
  rw [ite_eq_left hof] at hd12
  have s12 := mov64Imm32Step o hd12 0x48 0xc0 (by decide) rfl rfl 0xfffffff7#32 b202e20
  obtain ⟨s13, hf13⟩ := cmp64Imm8Step o s12.dest 0x48 0xfa 0x1f (by decide) rfl rfl b202e27
  have hja14 : cc (stage r (k + 14)) 7 = false := by
    rw [cc, hf13]; change condHolds 7 (cmpSpec (reg (stage r (k + 13)) 2) 31#64) = false
    rw [s12.other 2 (by decide), hkeep12 2 (by decide) (by decide), hnew, cmpSpec_ja]
    have hn : (num fd.val).toNat = fd.val := by unfold num; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by change ¬ (31 < (num fd.val).toNat); omega)
  have s14 := cond8 o s13.dest 7 0xf2 false hja14 b202e2b (by decide)
  obtain ⟨s15, hf15⟩ := cmp64RRStep o s14.dest 0x48 0xd6 (by decide) rfl b202e2d
  have hne16 : cc (stage r (k + 16)) 5 = false := by
    rw [cc, hf15, condHolds_5, cmpSpec_ZF]
    change (!(reg (stage r (k + 15)) 6 == reg (stage r (k + 15)) 2)) = false
    rw [s14.regs, s13.regs, s12.other 6 (by decide), hkeep12 6 (by decide) (by decide), hold,
      s14.regs, s13.regs, s12.other 2 (by decide), hkeep12 2 (by decide) (by decide), hnew]
    simp
  have s16 := cond8 o s15.dest 5 0x04 false hne16 b202e30 (by decide)
  have s17 := mov64RRStep o s16.dest 0x48 0xd0 (by decide) rfl b202e32
  have hrax18 : reg (stage r (k + 18)) 0 = num fd.val := s17.val.trans (by
    change reg (stage r (k + 17)) 2 = num fd.val
    rw [s16.regs, s15.regs, s14.regs, s13.regs, s12.other 2 (by decide), hkeep12 2 (by decide) (by decide), hnew])
  have st0_18 : Still r k (k + 18) :=
    ((((st12.trans s12.still).trans s13.still).trans s14.still).trans (s15.still.trans s16.still)).trans s17.still
  have s18 := leave o s17.dest
    (by rw [s17.other 4 (by decide), s16.regs, s15.regs, s14.regs, s13.regs, s12.other 4 (by decide),
          hkeep12 4 (by decide) (by decide), hsp])
    (hret.move st0_18.frame) hlow b202e35
  refine ⟨s18.dest, s18.val, (s18.other 0 (by decide)).trans hrax18, fun j hc j4 => by
    have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have j1 : j ≠ 1 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [s18.other j j4, s17.other j j0, s16.regs, s15.regs, s14.regs, s13.regs, s12.other j j0, hkeep12 j j0 j1],
    Flow.plain (st0_18.trans s18.still)⟩

private theorem keepSaved6 {u1 u2 : Nat} {w0 w1 w2 w3 w4 w5 : Word}
    (fl : Flow r u1 u2 P)
    (off : ∀ a : Word, (sp - 40).toNat ≤ a.toNat → a.toNat < 0x1600000 → ¬ P a)
    (w : Words (r.state u1).cpu.external (sp - 40) [w0, w1, w2, w3, w4, w5])
    (hlo : 0x1200000 + 40 ≤ sp.toNat) (hhi : sp.toNat + 8 ≤ 0x1600000) :
    Words (r.state u2).cpu.external (sp - 40) [w0, w1, w2, w3, w4, w5] := by
  have keepC : ∀ a v, (sp - 40).toNat ≤ a.toNat → Contains (r.state u1).cpu.external a v →
      Contains (r.state u2).cpu.external a v := fun a v hge hc =>
    flowContains fl hc fun j hj hm => by
      have := hc.hi; have ha := small_add (a := a) (i := j) (by omega)
      exact off _ (by omega) (by omega) hm
  have h40 : (sp - 40).toNat = sp.toNat - 40 := sub_word_toNat (by change 40 ≤ sp.toNat; omega)
  have h32 : (sp - 40 + 8).toNat = sp.toNat - 32 := by rw [BitVec.toNat_add, h40]; change (sp.toNat - 40 + 8) % 2^64 = sp.toNat - 32; omega
  have h24 : (sp - 40 + 8 + 8).toNat = sp.toNat - 24 := by rw [BitVec.toNat_add, h32]; change (sp.toNat - 32 + 8) % 2^64 = sp.toNat - 24; omega
  have h16 : (sp - 40 + 8 + 8 + 8).toNat = sp.toNat - 16 := by rw [BitVec.toNat_add, h24]; change (sp.toNat - 24 + 8) % 2^64 = sp.toNat - 16; omega
  have h8 : (sp - 40 + 8 + 8 + 8 + 8).toNat = sp.toNat - 8 := by rw [BitVec.toNat_add, h16]; change (sp.toNat - 16 + 8) % 2^64 = sp.toNat - 8; omega
  have h0 : (sp - 40 + 8 + 8 + 8 + 8 + 8).toNat = sp.toNat := by rw [BitVec.toNat_add, h8]; change (sp.toNat - 8 + 8) % 2^64 = sp.toNat; omega
  exact ⟨keepC _ _ (Nat.le_refl _) w.1, keepC _ _ (by omega) w.2.1, keepC _ _ (by omega) w.2.2.1,
    keepC _ _ (by omega) w.2.2.2.1, keepC _ _ (by omega) w.2.2.2.2.1,
    keepC _ _ (by omega) w.2.2.2.2.2.1, True.intro⟩

private theorem sys_dup2_epilogue (o : Ordinary r) (h : Reached r k root 0x202e96)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {newfd : Fin 32}
    {oldOfile : Nat} {oldFlags : BitVec 8} {rbx0 r12_0 r14_0 r15_0 rbp0 : Word}
    (hofLt : oldOfile < 65536)
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hnew : reg (stage r k) 2 = num newfd.val)
    (hrbx : (reg (stage r k) 3).setWidth 16 = BitVec.ofNat 16 oldOfile)
    (hr14 : (reg (stage r k) 14).setWidth 8 = oldFlags)
    (hrsp : reg (stage r k) 4 = sp - 40)
    (hsp_lo : 0x1200000 + 40 ≤ sp.toNat) (hsp_hi : sp.toNat + 8 ≤ 0x1600000)
    (hsaved : Words (r.state k).cpu.external (sp - 40) [rbx0, r12_0, r14_0, r15_0, rbp0, ret])
    (hlow : ret.toNat < 2^32) :
    Reached r (k + 10) root ret ∧
    reg (stage r (k + 10)) 4 = sp + 8 ∧
    reg (stage r (k + 10)) 0 = num newfd.val ∧
    reg (stage r (k + 10)) 3 = rbx0 ∧
    reg (stage r (k + 10)) 12 = r12_0 ∧
    reg (stage r (k + 10)) 14 = r14_0 ∧
    reg (stage r (k + 10)) 15 = r15_0 ∧
    reg (stage r (k + 10)) 5 = rbp0 ∧
    (∀ j, j ≠ 0 → j ≠ 3 → j ≠ 4 → j ≠ 5 → j ≠ 12 → j ≠ 14 → j ≠ 15 → reg (stage r (k + 10)) j = reg (stage r k) j) ∧
    Flow r k (k + 10) (FdSlotBytes slot newfd) ∧
    fdOfile (r.state (k + 10)).cpu.external slot newfd = oldOfile ∧
    fdFlags (r.state (k + 10)).cpu.external slot newfd = (oldFlags &&& 2#8) := by
  have hfdB := fdAddr_bounds slot newfd; have hflB := fdFlagsAddr_val slot newfd
  have s0 := and8Imm8RexStep o h 0x41 0xe6 2#8 (by decide) rfl rfl b202e96
  have hr14_1 : (reg (stage r (k + 1)) 14).setWidth 8 = (oldFlags &&& 2#8) := by
    have hv : reg (stage r (k + 1)) 14 = mergeGPR 8 ((reg (stage r k) 14).setWidth 8 &&& 2#8) (reg (stage r k) 14) := s0.val
    rw [hv, setWidth8_mergeGPR8, hr14]
  have live1 : LiveTables (r.state (k + 1)).cpu.external := live.flow (P := fun _ => False) (.plain s0.still)
  have eq1 : (AddrMode.sib 7 (some 2) 2 (.d32 0x308)).addr (stage r (k + 1)) (0x202e9a + num (3 + 5)) = fdAddr slot newfd := by
    change reg (stage r (k + 1)) 7 + (reg (stage r (k + 1)) 2 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot newfd
    rw [s0.other 7 (by decide), hproc, s0.other 2 (by decide), hnew]; exact fd_sib_addr slot newfd
  obtain ⟨hr2, hregs2, hflow2, hafter2⟩ := store16Step (P := FdSlotBytes slot newfd) o s0.dest 3
    (.sib 7 (some 2) 2 (.d32 0x308)) (by decide) rfl rfl b202e9a eq1
    (live1.writable (by omega) (by omega)) (by omega) (fun j hj => by
      simpa [BitVec.add_zero] using fdSlotStoreMask slot newfd 0 2 (by decide) j hj)
  have live2 : LiveTables (r.state (k + 2)).cpu.external := live1.flow hflow2
  have eq2 : (AddrMode.sib 7 (some 2) 2 (.d32 0x30a)).addr (stage r (k + 2)) (0x202ea2 + num (3 + 5)) = fdFlagsAddr slot newfd := by
    change reg (stage r (k + 2)) 7 + (reg (stage r (k + 2)) 2 <<< 2) + (0x30a#32).signExtend 64 = fdFlagsAddr slot newfd
    rw [hregs2 7, s0.other 7 (by decide), hproc, hregs2 2, s0.other 2 (by decide), hnew]
    exact fdFlags_sib_addr slot newfd
  obtain ⟨hr3, hregs3, hflow3, hafter3⟩ := store8RexStep (P := FdSlotBytes slot newfd) o hr2
    0x44 (by decide) 6 (.sib 7 (some 2) 2 (.d32 0x30a)) (by decide) rfl rfl b202ea2 eq2
    (live2.writable (by omega) (by omega)) (by omega) (fun j hj => by
      rw [fdFlagsAddr_eq]; exact fdSlotStoreMask slot newfd 2 1 (by decide) j hj)
  have hfd3 : fdOfile (r.state (k + 3)).cpu.external slot newfd = oldOfile ∧
      fdFlags (r.state (k + 3)).cpu.external slot newfd = (oldFlags &&& 2#8) := by
    constructor
    · unfold fdOfile
      rw [memLoad_after_store_disjoint 16 hafter3 (by omega) (by omega) (.inl (by omega))]
      rw [memLoad_after_store_self hafter2 (by omega) (by decide) (by decide)]
      change ((reg (stage r (k + 1)) 3).setWidth 16).toNat = oldOfile
      rw [s0.other 3 (by decide), hrbx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hofLt]
    · unfold fdFlags
      rw [memLoad_after_store_self hafter3 (by omega) (by decide) (by decide)]
      change (reg (stage r (k + 2)) 14).setWidth 8 = (oldFlags &&& 2#8)
      rw [hregs2 14, hr14_1]
  have s3 := mov64RRStep o hr3 0x48 0xd0 (by decide) rfl b202eaa
  have hrax4 : reg (stage r (k + 4)) 0 = num newfd.val := s3.val.trans (by
    change reg (stage r (k + 3)) 2 = num newfd.val
    rw [hregs3 2, hregs2 2, s0.other 2 (by decide), hnew])
  have fl04 : Flow r k (k + 4) (FdSlotBytes slot newfd) :=
    (((Flow.plain s0.still).trans hflow2).trans hflow3).trans (.plain s3.still)
  have hsaved4 : Words (r.state (k + 4)).cpu.external (sp - 40) [rbx0, r12_0, r14_0, r15_0, rbp0, ret] :=
    keepSaved6 fl04 (fun a hge _ hfs => by
      have h40 : (sp - 40).toNat = sp.toNat - 40 := sub_word_toNat (by change 40 ≤ sp.toNat; omega)
      unfold FdSlotBytes RangeMask at hfs; omega) hsaved hsp_lo hsp_hi
  have hrsp4 : reg (stage r (k + 4)) 4 = sp - 40 := by
    rw [s3.other 4 (by decide), hregs3 4, hregs2 4, s0.other 4 (by decide), hrsp]
  have h40_32 : sp - 40 + 8 = sp - 32 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, sub_word_toNat (by change 40 ≤ sp.toNat; omega),
      sub_word_toNat (by change 32 ≤ sp.toNat; omega)]; change (sp.toNat - 40 + 8) % 2^64 = sp.toNat - 32; omega
  have h32_24 : sp - 32 + 8 = sp - 24 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, sub_word_toNat (by change 32 ≤ sp.toNat; omega),
      sub_word_toNat (by change 24 ≤ sp.toNat; omega)]; change (sp.toNat - 32 + 8) % 2^64 = sp.toNat - 24; omega
  have h24_16 : sp - 24 + 8 = sp - 16 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, sub_word_toNat (by change 24 ≤ sp.toNat; omega),
      sub_word_toNat (by change 16 ≤ sp.toNat; omega)]; change (sp.toNat - 24 + 8) % 2^64 = sp.toNat - 16; omega
  have h16_8 : sp - 16 + 8 = sp - 8 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, sub_word_toNat (by change 16 ≤ sp.toNat; omega),
      sub_word_toNat (by change 8 ≤ sp.toNat; omega)]; change (sp.toNat - 16 + 8) % 2^64 = sp.toNat - 8; omega
  have h8_0 : sp - 8 + 8 = sp := BitVec.sub_add_cancel sp 8
  have e0 := pop o s3.dest hrsp4 hsaved4.1 0x5b (by unfold PopOpcode; decide) (by decide) b202ead
  have hc1 : Contains (r.state (k + 5)).cpu.external (sp - 32) r12_0 := by
    have := hsaved4.2.1.move e0.below; rwa [h40_32] at this
  have e1 := popHi o e0.dest (e0.ptr.trans h40_32) hc1 0x5c (by unfold PopOpcode; decide) (by decide) b202eae
  have hc2 : Contains (r.state (k + 6)).cpu.external (sp - 24) r14_0 := by
    have := (hsaved4.2.2.1.move e0.below).move e1.below; rw [h40_32, h32_24] at this; exact this
  have e2 := popHi o e1.dest (e1.ptr.trans h32_24) hc2 0x5e (by unfold PopOpcode; decide) (by decide) b202eb0
  have hc3 : Contains (r.state (k + 7)).cpu.external (sp - 16) r15_0 := by
    have := ((hsaved4.2.2.2.1.move e0.below).move e1.below).move e2.below; rw [h40_32, h32_24, h24_16] at this; exact this
  have e3 := popHi o e2.dest (e2.ptr.trans h24_16) hc3 0x5f (by unfold PopOpcode; decide) (by decide) b202eb2
  have hc4 : Contains (r.state (k + 8)).cpu.external (sp - 8) rbp0 := by
    have := (((hsaved4.2.2.2.2.1.move e0.below).move e1.below).move e2.below).move e3.below
    rw [h40_32, h32_24, h24_16, h16_8] at this; exact this
  have e4 := pop o e3.dest (e3.ptr.trans h16_8) hc4 0x5d (by unfold PopOpcode; decide) (by decide) b202eb4
  have hc5 : Contains (r.state (k + 9)).cpu.external sp ret := by
    have := ((((hsaved4.2.2.2.2.2.1.move e0.below).move e1.below).move e2.below).move e3.below).move e4.below
    rw [h40_32, h32_24, h24_16, h16_8, h8_0] at this; exact this
  have e5 := leave o e4.dest (e4.ptr.trans h8_0) hc5 hlow b202eb5
  have st4_10 : Still r (k + 4) (k + 10) :=
    (((e0.still.trans e1.still).trans e2.still).trans (e3.still.trans e4.still)).trans e5.still
  have hstPost := fdReadPreserved_still (s3.still.trans st4_10) slot newfd
  refine ⟨e5.dest, e5.val, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fl04.trans (.plain st4_10),
    hstPost.1.trans hfd3.1, hstPost.2.trans hfd3.2⟩
  · rw [e5.other 0 (by decide), e4.regs 0 (by decide) (by decide), e3.regs 0 (by decide) (by decide),
      e2.regs 0 (by decide) (by decide), e1.regs 0 (by decide) (by decide), e0.regs 0 (by decide) (by decide), hrax4]
  · exact (e5.other 3 (by decide)).trans ((e4.regs 3 (by decide) (by decide)).trans
      ((e3.regs 3 (by decide) (by decide)).trans ((e2.regs 3 (by decide) (by decide)).trans
        ((e1.regs 3 (by decide) (by decide)).trans e0.val))))
  · exact (e5.other 12 (by decide)).trans ((e4.regs 12 (by decide) (by decide)).trans
      ((e3.regs 12 (by decide) (by decide)).trans ((e2.regs 12 (by decide) (by decide)).trans e1.val)))
  · exact (e5.other 14 (by decide)).trans ((e4.regs 14 (by decide) (by decide)).trans
      ((e3.regs 14 (by decide) (by decide)).trans e2.val))
  · exact (e5.other 15 (by decide)).trans ((e4.regs 15 (by decide) (by decide)).trans e3.val)
  · exact (e5.other 5 (by decide)).trans e4.val
  · intro j j0 j3 j4 j5 j12 j14 j15
    rw [e5.other j j4, e4.regs j j5 j4, e3.regs j j15 j4, e2.regs j j14 j4, e1.regs j j12 j4,
      e0.regs j j3 j4, s3.other j j0, hregs3 j, hregs2 j, s0.other j j14]

theorem sys_dup2_diff {depth : Nat} (hdepth : 3 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x202df0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 6)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {oldfd newfd : Fin 32} {oldIdx : Fin 128}
    (hne : oldfd ≠ newfd)
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hold : reg (stage r k) 6 = num oldfd.val)
    (hnew : reg (stage r k) 2 = num newfd.val)
    (hof : fdOfile (r.state k).cpu.external slot oldfd = oldIdx.val + 1)
    (hvalid : FdValidTable (r.state k).cpu.external slot)
    (hopen : ofileRefs (r.state k).cpu.external oldIdx ≠ 0#32 ∨
      (ofileKind (r.state k).cpu.external oldIdx ≠ 3#32 ∧ ofileKind (r.state k).cpu.external oldIdx ≠ 4#32))
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (hnonPipe : OfilePutNonPipe r root depth) :
    ∃ l,
      SyscallResult r k l root ret sp (num newfd.val) (FdLifecycleMask sp slot) ∧
      fdOfile (r.state l).cpu.external slot newfd = oldIdx.val + 1 ∧
      fdFlags (r.state l).cpu.external slot newfd = (fdFlags (r.state k).cpu.external slot oldfd &&& 2#8) ∧
      (∀ s' j', (s' ≠ slot ∨ j' ≠ newfd) →
        fdOfile (r.state l).cpu.external s' j' = fdOfile (r.state k).cpu.external s' j' ∧
        fdFlags (r.state l).cpu.external s' j' = fdFlags (r.state k).cpu.external s' j') ∧
      PipeIdxValid (r.state l).cpu.external := by
  have hi := oldIdx.isLt; have holdLt := oldfd.isLt; have hnewLt := newfd.isLt
  have holdB := fdAddr_bounds slot oldfd; have holdFlB := fdFlagsAddr_val slot oldfd
  have hnewB := fdAddr_bounds slot newfd; have hnewFlB := fdFlagsAddr_val slot newfd
  have hidxB := ofileAddr_bounds oldIdx
  have c1 := sub8Bound hspace.fst; have c2 := sub8Bound hspace.rest.fst
  have c3 := sub8Bound hspace.rest.rest.fst; have c4 := sub8Bound hspace.rest.rest.rest.fst
  have c5 := sub8Bound hspace.rest.rest.rest.rest.fst; have c6 := sub8Bound hspace.rest.rest.rest.rest.rest.fst
  have hlo6 := hspace.rest.rest.rest.rest.rest.fst.lo; have hhi := hret.hi
  have hsp_lo : 0x1200000 + 48 ≤ sp.toNat := by omega
  have hsp40 : (sp - 40).toNat = sp.toNat - 40 := sub_word_toNat (by change 40 ≤ sp.toNat; omega)
  have h40le : (sp - 40).toNat ≤ sp.toNat := by omega
  obtain ⟨hd12, _, hkeep12, st12⟩ := sys_dup2_validate_le31 o h live hproc hold
  have hok : 1 ≤ fdOfile (r.state k).cpu.external slot oldfd ∧ fdOfile (r.state k).cpu.external slot oldfd ≤ 128 := by omega
  rw [ite_eq_left hok] at hd12
  have s12 := mov64Imm32Step o hd12 0x48 0xc0 (by decide) rfl rfl 0xfffffff7#32 b202e20
  obtain ⟨s13, hf13⟩ := cmp64Imm8Step o s12.dest 0x48 0xfa 0x1f (by decide) rfl rfl b202e27
  have hja14 : cc (stage r (k + 14)) 7 = false := by
    rw [cc, hf13]; change condHolds 7 (cmpSpec (reg (stage r (k + 13)) 2) 31#64) = false
    rw [s12.other 2 (by decide), hkeep12 2 (by decide) (by decide), hnew, cmpSpec_ja]
    have hn : (num newfd.val).toNat = newfd.val := by unfold num; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by change ¬ (31 < (num newfd.val).toNat); omega)
  have s14 := cond8 o s13.dest 7 0xf2 false hja14 b202e2b (by decide)
  obtain ⟨s15, hf15⟩ := cmp64RRStep o s14.dest 0x48 0xd6 (by decide) rfl b202e2d
  have hne16 : cc (stage r (k + 16)) 5 = true := by
    rw [cc, hf15, condHolds_5, cmpSpec_ZF]
    change (!(reg (stage r (k + 15)) 6 == reg (stage r (k + 15)) 2)) = true
    rw [s14.regs, s13.regs, s12.other 6 (by decide), hkeep12 6 (by decide) (by decide), hold,
      s14.regs, s13.regs, s12.other 2 (by decide), hkeep12 2 (by decide) (by decide), hnew]
    rw [beq_eq_false_iff_ne.mpr (fun e => hne (Fin.ext (by
      have := congrArg BitVec.toNat e; unfold num at this
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this)))]; rfl
  have s16 := cond8 o s15.dest 5 0x04 true hne16 b202e30 (by decide)
  have st0_17 : Still r k (k + 17) :=
    (((st12.trans s12.still).trans s13.still).trans s14.still).trans (s15.still.trans s16.still)
  have keep17 : ∀ j, j ≠ 0 → j ≠ 1 → reg (stage r (k + 17)) j = reg (stage r k) j := fun j j0 j1 => by
    rw [s16.regs, s15.regs, s14.regs, s13.regs, s12.other j j0, hkeep12 j j0 j1]
  have hsp17 : reg (stage r (k + 17)) 4 = sp := (keep17 4 (by decide) (by decide)).trans hsp
  have stk0 : Stack r (k + 17) (depth + 6) [ret] :=
    ⟨by rw [hsp17]; exact hspace.move fun _ c => c.transport st0_17.frame,
     by rw [hsp17]; exact hret.move st0_17.frame, True.intro⟩
  have hd17 : Reached r (k + 17) root 0x202e36 := s16.dest
  have p0 := push o hd17 rfl stk0.free.fst 0x55 (by unfold PushOpcode; decide) b202e36
  have stk1 := stk0.push p0
  have flP0 : Flow r (k + 17) (k + 18) (StackPart sp) := pushFlow p0 (by rw [hsp17]; exact Nat.le_refl _)
  have le18 : (reg (stage r (k + 18)) 4).toNat ≤ sp.toNat := by rw [p0.ptr, hsp17]; exact sub8_le (hspace.fst.transport st0_17.frame) (Nat.le_refl _)
  have hd18 : Reached r (k + 18) root 0x202e37 := p0.dest
  have p1 := mov64RRStep o hd18 0x48 0xe5 (by decide) rfl b202e37
  have stk2 := stk1.still p1.still (p1.other 4 (by decide))
  have le19 : (reg (stage r (k + 19)) 4).toNat ≤ sp.toNat := by rw [p1.other 4 (by decide)]; exact le18
  have hd19 : Reached r (k + 19) root 0x202e3a := p1.dest
  have p2 := pushHi o hd19 rfl stk2.free.fst 0x57 (by unfold PushOpcode; decide) b202e3a
  have stk3 := stk2.push p2
  have flP2 : Flow r (k + 19) (k + 20) (StackPart sp) := pushFlow p2 le19
  have le20 : (reg (stage r (k + 20)) 4).toNat ≤ sp.toNat := by rw [p2.ptr]; exact sub8_le stk2.free.fst le19
  have hd20 : Reached r (k + 20) root 0x202e3c := p2.dest
  have p3 := pushHi o hd20 rfl stk3.free.fst 0x56 (by unfold PushOpcode; decide) b202e3c
  have stk4 := stk3.push p3
  have flP3 : Flow r (k + 20) (k + 21) (StackPart sp) := pushFlow p3 le20
  have le21 : (reg (stage r (k + 21)) 4).toNat ≤ sp.toNat := by rw [p3.ptr]; exact sub8_le stk3.free.fst le20
  have hd21 : Reached r (k + 21) root 0x202e3e := p3.dest
  have p4 := pushHi o hd21 rfl stk4.free.fst 0x54 (by unfold PushOpcode; decide) b202e3e
  have stk5 := stk4.push p4
  have flP4 : Flow r (k + 21) (k + 22) (StackPart sp) := pushFlow p4 le21
  have le22 : (reg (stage r (k + 22)) 4).toNat ≤ sp.toNat := by rw [p4.ptr]; exact sub8_le stk4.free.fst le21
  have hd22 : Reached r (k + 22) root 0x202e40 := p4.dest
  have p5 := push o hd22 rfl stk5.free.fst 0x53 (by unfold PushOpcode; decide) b202e40
  have stk6 := stk5.push p5
  have flP5 : Flow r (k + 22) (k + 23) (StackPart sp) := pushFlow p5 le22
  have flProl : Flow r k (k + 23) (StackPart sp) :=
    (((((Flow.plain st0_17).trans flP0).trans (.plain p1.still)).trans flP2).trans flP3).trans (flP4.trans flP5)
  have hrsp23 : reg (stage r (k + 23)) 4 = sp - 40 := by
    rw [p5.ptr, p4.ptr, p3.ptr, p2.ptr, p1.other 4 (by decide), p0.ptr, hsp17]
    apply BitVec.eq_of_toNat_eq
    rw [sub8_toNat (by omega), sub8_toNat (by omega), sub8_toNat (by omega),
      sub8_toNat (by omega), sub8_toNat (by omega), hsp40]
    change sp.toNat - 8 - 8 - 8 - 8 - 8 = sp.toNat - 40; omega
  have hsaved23 : Words (r.state (k + 23)).cpu.external (sp - 40)
      [reg (stage r k) 3, reg (stage r k) 12, reg (stage r k) 14, reg (stage r k) 15, reg (stage r k) 5, ret] := by
    have w6 := stk6.words; rw [hrsp23] at w6
    change Words (r.state (k + 23)).cpu.external (sp - 40)
      [reg (stage r (k + 22)) 3, reg (stage r (k + 21)) 12, reg (stage r (k + 20)) 14,
       reg (stage r (k + 19)) 15, reg (stage r (k + 17)) 5, ret] at w6
    have e3 : reg (stage r (k + 22)) 3 = reg (stage r k) 3 := by
      rw [p4.regs 3 (by decide), p3.regs 3 (by decide), p2.regs 3 (by decide), p1.other 3 (by decide), p0.regs 3 (by decide), keep17 3 (by decide) (by decide)]
    have e12 : reg (stage r (k + 21)) 12 = reg (stage r k) 12 := by
      rw [p3.regs 12 (by decide), p2.regs 12 (by decide), p1.other 12 (by decide), p0.regs 12 (by decide), keep17 12 (by decide) (by decide)]
    have e14 : reg (stage r (k + 20)) 14 = reg (stage r k) 14 := by
      rw [p2.regs 14 (by decide), p1.other 14 (by decide), p0.regs 14 (by decide), keep17 14 (by decide) (by decide)]
    have e15 : reg (stage r (k + 19)) 15 = reg (stage r k) 15 := by
      rw [p1.other 15 (by decide), p0.regs 15 (by decide), keep17 15 (by decide) (by decide)]
    have e5 : reg (stage r (k + 17)) 5 = reg (stage r k) 5 := keep17 5 (by decide) (by decide)
    rw [e3, e12, e14, e15, e5] at w6; exact w6
  have keep23 : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → j ≠ 5 → reg (stage r (k + 23)) j = reg (stage r k) j := fun j j0 j1 j4 j5 => by
    rw [p5.regs j j4, p4.regs j j4, p3.regs j j4, p2.regs j j4, p1.other j j5, p0.regs j j4, keep17 j j0 j1]
  have hproc23 : reg (stage r (k + 23)) 7 = Roles.procAddr slot := (keep23 7 (by decide) (by decide) (by decide) (by decide)).trans hproc
  have hold23 : reg (stage r (k + 23)) 6 = num oldfd.val := (keep23 6 (by decide) (by decide) (by decide) (by decide)).trans hold
  have hnew23 : reg (stage r (k + 23)) 2 = num newfd.val := (keep23 2 (by decide) (by decide) (by decide) (by decide)).trans hnew
  have hd23 : Reached r (k + 23) root 0x202e41 := p5.dest
  have s23 := mov32RRStep o hd23 0xf0 rfl b202e41
  have hrax24 : reg (stage r (k + 24)) 0 = num oldfd.val := s23.val.trans (by
    change (lo (stage r (k + 23)) 6).setWidth 64 = num oldfd.val
    unfold lo; rw [hold23]; apply BitVec.eq_of_toNat_eq; unfold num
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
  have fl0_24 : Flow r k (k + 24) (StackPart sp) := flProl.trans (.plain s23.still)
  have live24 : LiveTables (r.state (k + 24)).cpu.external := live.flow fl0_24
  have eq24 : (AddrMode.sib 7 (some 0) 2 (.d32 0x308)).addr (stage r (k + 24)) (0x202e43 + num (3 + 5)) = fdAddr slot oldfd := by
    change reg (stage r (k + 24)) 7 + (reg (stage r (k + 24)) 0 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot oldfd
    rw [s23.other 7 (by decide), hproc23, hrax24]; exact fd_sib_addr slot oldfd
  have hd24 : Reached r (k + 24) root 0x202e43 := s23.dest
  have s24 := movzwlStep o hd24 3 (.sib 7 (some 0) 2 (.d32 0x308)) (by decide) rfl rfl b202e43 eq24
    (live24.backed (by omega) (by omega))
  have hrbx25 : reg (stage r (k + 25)) 3 = num (oldIdx.val + 1) := s24.val.trans (by
    apply BitVec.eq_of_toNat_eq; unfold num
    have hlt := (memLoad (r.state (k + 24)).cpu.external (fdAddr slot oldfd) 16).isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact (fdReadPreserved_stack fl0_24 slot oldfd).1.trans hof)
  have fl0_25 : Flow r k (k + 25) (StackPart sp) := fl0_24.trans (.plain s24.still)
  have live25 : LiveTables (r.state (k + 25)).cpu.external := live.flow fl0_25
  have eq25 : (AddrMode.sib 7 (some 0) 2 (.d32 0x30a)).addr (stage r (k + 25)) (0x202e4b + num (4 + 5)) = fdFlagsAddr slot oldfd := by
    change reg (stage r (k + 25)) 7 + (reg (stage r (k + 25)) 0 <<< 2) + (0x30a#32).signExtend 64 = fdFlagsAddr slot oldfd
    rw [s24.other 7 (by decide), s23.other 7 (by decide), hproc23, s24.other 0 (by decide), hrax24]
    exact fdFlags_sib_addr slot oldfd
  have hd25 : Reached r (k + 25) root 0x202e4b := s24.dest
  have s25 := movzblRexStep o hd25 0x44 (by decide) 6 (.sib 7 (some 0) 2 (.d32 0x30a)) (by decide) rfl rfl b202e4b eq25
    (live25.backed (by omega) (by omega))
  have hr14_26 : (reg (stage r (k + 26)) 14).setWidth 8 = fdFlags (r.state k).cpu.external slot oldfd := by
    have hv : reg (stage r (k + 26)) 14 = (memLoad (r.state (k + 25)).cpu.external (fdFlagsAddr slot oldfd) 8).setWidth 64 := s25.val
    rw [hv, BitVec.setWidth_setWidth (by decide), BitVec.setWidth_eq]
    exact (fdReadPreserved_stack fl0_25 slot oldfd).2
  have hd26 : Reached r (k + 26) root 0x202e54 := s25.dest
  have s26 := mov32RRStep o hd26 0xd8 rfl b202e54
  have hrax27 : lo (stage r (k + 27)) 0 = BitVec.ofNat 32 (oldIdx.val + 1) := by
    have hv : reg (stage r (k + 27)) 0 = (lo (stage r (k + 26)) 3).setWidth 64 := s26.val
    unfold lo; rw [hv, lo_of_setWidth64]; unfold lo; rw [s25.other 3 (by decide), hrbx25]
    apply BitVec.eq_of_toNat_eq; unfold num
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hd27 : Reached r (k + 27) root 0x202e56 := s26.dest
  obtain ⟨s27, _⟩ := dec32Step o hd27 0xc8 rfl rfl b202e56
  have hrax28 : reg (stage r (k + 28)) 0 = num oldIdx.val := s27.val.trans (by
    change (lo (stage r (k + 27)) 0 - 1).setWidth 64 = num oldIdx.val; rw [hrax27]
    apply BitVec.eq_of_toNat_eq; unfold num
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega : oldIdx.val + 1 < 2^32),
      Nat.mod_eq_of_lt (by omega : oldIdx.val < 2^64)]
    rw [Nat.mod_eq_of_lt (by omega : (2^32 - 1 + (oldIdx.val + 1)) % 2^32 < 2^64)]; omega)
  have hd28 : Reached r (k + 28) root 0x202e58 := s27.dest
  have s28 := lea64Step o hd28 0x48 (by decide) 0 (.sib 0 (some 0) 1 .none) (by decide) rfl rfl b202e58
  have hrax29 : reg (stage r (k + 29)) 0 = num oldIdx.val + (num oldIdx.val <<< 1) + 0 := s28.val.trans (by
    change reg (stage r (k + 28)) 0 + (reg (stage r (k + 28)) 0 <<< 1) + 0 = _; rw [hrax28])
  have st23_29 : Still r (k + 23) (k + 29) :=
    ((s23.still.trans s24.still).trans (s25.still.trans s26.still)).trans (s27.still.trans s28.still)
  have fl0_29 : Flow r k (k + 29) (StackPart sp) := flProl.trans (.plain st23_29)
  have live29 : LiveTables (r.state (k + 29)).cpu.external := live.flow fl0_29
  have eq29 : (AddrMode.abs (some 0) 3 0x211d60).addr (stage r (k + 29)) (0x202e5c + num (2 + 5)) = ofileAddr oldIdx := by
    change (reg (stage r (k + 29)) 0 <<< 3) + (0x211d60#32).signExtend 64 = ofileAddr oldIdx
    rw [hrax29]; exact ofile_index_addr oldIdx
  have hd29 : Reached r (k + 29) root 0x202e5c := s28.dest
  obtain ⟨hr30, hregs30, hflow30, hafter30⟩ := incMem32Step (P := OfileBytes oldIdx) o hd29
    (.abs (some 0) 3 0x211d60) (by decide) rfl rfl b202e5c eq29
    (live29.writable (by omega) (by omega)) (by omega) (fun j hj => by
      have := small_add (a := ofileAddr oldIdx) (i := j) (by omega); unfold OfileBytes RangeMask; omega)
  have hpv29 : PipeIdxValid (r.state (k + 29)).cpu.external :=
    pipeIdxValid_after_fdFlow (sp := sp) (slot := slot) (fl0_29.allow fun _ => Or.inl) hpv
  have hopen29 : ofileRefs (r.state (k + 29)).cpu.external oldIdx ≠ 0#32 ∨
      (ofileKind (r.state (k + 29)).cpu.external oldIdx ≠ 3#32 ∧ ofileKind (r.state (k + 29)).cpu.external oldIdx ≠ 4#32) := by
    have keepO : ∀ off, off + 4 ≤ 24 →
        memLoad (r.state (k + 29)).cpu.external (ofileAddr oldIdx + BitVec.ofNat 64 off) 32 =
        memLoad (r.state k).cpu.external (ofileAddr oldIdx + BitVec.ofNat 64 off) 32 := fun off ho =>
      flowMemLoadEq fl0_29 (ofileAddr oldIdx + BitVec.ofNat 64 off) 32 (by rw [small_add (by omega)]; omega)
        (fun b hb hs => by have := hs.1; have := small_add (a := ofileAddr oldIdx) (i := off) (by omega)
                           have := small_add (a := ofileAddr oldIdx + BitVec.ofNat 64 off) (i := b) (by omega); omega)
    have hr : ofileRefs (r.state (k + 29)).cpu.external oldIdx = ofileRefs (r.state k).cpu.external oldIdx := by
      have := keepO 0 (by decide); rwa [BitVec.add_zero] at this
    have hk : ofileKind (r.state (k + 29)).cpu.external oldIdx = ofileKind (r.state k).cpu.external oldIdx :=
      keepO 4 (by decide)
    exact hopen.elim (fun h => .inl (hr.symm ▸ h)) (fun h => .inr ⟨hk.symm ▸ h.1, hk.symm ▸ h.2⟩)
  have hpv30 : PipeIdxValid (r.state (k + 30)).cpu.external := pipeIdxValid_after_incRefs hafter30 hopen29 hpv29
  have fl0_30 : Flow r k (k + 30) (fun x => StackPart sp x ∨ OfileBytes oldIdx x) :=
    (fl0_29.allow fun _ => Or.inl).trans (hflow30.allow fun _ => Or.inr)
  have hfd30 : ∀ s' j',
      fdOfile (r.state (k + 30)).cpu.external s' j' = fdOfile (r.state k).cpu.external s' j' ∧
      fdFlags (r.state (k + 30)).cpu.external s' j' = fdFlags (r.state k).cpu.external s' j' := fun s' j' =>
    fdReadPreserved_of_flow (s := s') (j := j') fl0_30 (fun b hb hm => by
      have hfd' := fdAddr_bounds s' j'; have ha := small_add (a := fdAddr s' j') (i := b) (by omega)
      rcases hm with hs | ho
      · have := hs.1; omega
      · unfold OfileBytes RangeMask at ho; omega)
  have hkeep30 : ∀ j, j ≠ 0 → j ≠ 3 → j ≠ 14 → reg (stage r (k + 30)) j = reg (stage r (k + 23)) j := fun j j0 j3 j14 => by
    rw [hregs30 j, s28.other j j0, s27.other j j0, s26.other j j0, s25.other j j14, s24.other j j3, s23.other j j0]
  have hproc30 : reg (stage r (k + 30)) 7 = Roles.procAddr slot := (hkeep30 7 (by decide) (by decide) (by decide)).trans hproc23
  have hnew30 : reg (stage r (k + 30)) 2 = num newfd.val := (hkeep30 2 (by decide) (by decide) (by decide)).trans hnew23
  have hrsp30 : reg (stage r (k + 30)) 4 = sp - 40 := (hkeep30 4 (by decide) (by decide) (by decide)).trans hrsp23
  have hrbx30 : (reg (stage r (k + 30)) 3).setWidth 16 = BitVec.ofNat 16 (oldIdx.val + 1) := by
    rw [hregs30 3, s28.other 3 (by decide), s27.other 3 (by decide), s26.other 3 (by decide), s25.other 3 (by decide), hrbx25]
    apply BitVec.eq_of_toNat_eq; unfold num
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hr14_30 : (reg (stage r (k + 30)) 14).setWidth 8 = fdFlags (r.state k).cpu.external slot oldfd := by
    rw [hregs30 14, s28.other 14 (by decide), s27.other 14 (by decide), s26.other 14 (by decide), hr14_26]
  have hsaved30 : Words (r.state (k + 30)).cpu.external (sp - 40)
      [reg (stage r k) 3, reg (stage r k) 12, reg (stage r k) 14, reg (stage r k) 15, reg (stage r k) 5, ret] :=
    keepSaved6 ((Flow.plain st23_29).trans hflow30) (fun a hge _ ho => by
      unfold OfileBytes RangeMask at ho; omega) hsaved23 (by omega) hhi
  have live30 : LiveTables (r.state (k + 30)).cpu.external := live.flow fl0_30
  have eq30 : (AddrMode.sib 7 (some 2) 2 (.d32 0x308)).addr (stage r (k + 30)) (0x202e63 + num (3 + 5)) = fdAddr slot newfd := by
    change reg (stage r (k + 30)) 7 + (reg (stage r (k + 30)) 2 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot newfd
    rw [hproc30, hnew30]; exact fd_sib_addr slot newfd
  have hd30 : Reached r (k + 30) root 0x202e63 := hr30
  have s30 := movzwlStep o hd30 0 (.sib 7 (some 2) 2 (.d32 0x308)) (by decide) rfl rfl b202e63 eq30
    (live30.backed (by omega) (by omega))
  have hrax31 : lo (stage r (k + 31)) 0 = (memLoad (r.state k).cpu.external (fdAddr slot newfd) 16).setWidth 32 := by
    have hv : reg (stage r (k + 31)) 0 = (memLoad (r.state (k + 30)).cpu.external (fdAddr slot newfd) 16).setWidth 64 := s30.val
    unfold lo; rw [hv, BitVec.setWidth_setWidth (by decide)]
    have heq16 : memLoad (r.state (k + 30)).cpu.external (fdAddr slot newfd) 16 =
        memLoad (r.state k).cpu.external (fdAddr slot newfd) 16 := BitVec.eq_of_toNat_eq (hfd30 slot newfd).1
    rw [heq16]
  obtain ⟨s31, hzf32⟩ := test32SelfStep o s30.dest 0xc0 rfl rfl b202e6b
  have hzf32' : cc (stage r (k + 32)) 4 = decide (fdOfile (r.state k).cpu.external slot newfd = 0) := by
    rw [hzf32]; change decide (lo (stage r (k + 31)) 0 = 0#32) = _; rw [hrax31]; unfold fdOfile
    have hlt := (memLoad (r.state k).cpu.external (fdAddr slot newfd) 16).isLt
    by_cases hz : (memLoad (r.state k).cpu.external (fdAddr slot newfd) 16).toNat = 0
    · rw [decide_eq_true hz, decide_eq_true]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hz]; rfl
    · rw [decide_eq_false hz, decide_eq_false]; intro e; apply hz
      have := congrArg BitVec.toNat e; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at this; exact this
  have s32 := cond8 o s31.dest 4 0x27 (decide (fdOfile (r.state k).cpu.external slot newfd = 0)) hzf32' b202e6d (by decide)
  have st30_33 : Still r (k + 30) (k + 33) := (s30.still.trans s31.still).trans s32.still
  have fl0_33_gen : Flow r k (k + 33) (FdLifecycleMask sp slot) :=
    (fl0_30.allow fun _ hx => hx.elim Or.inl (fun h => .inr (.inr (.inl (ofileBytes_toAll oldIdx h))))).trans (.plain st30_33)
  have finishAt : ∀ (u : Nat) (hu : Reached r u root 0x202e96)
      (flU : Flow r k u (FdLifecycleMask sp slot))
      (hprocU : reg (stage r u) 7 = Roles.procAddr slot)
      (hnewU : reg (stage r u) 2 = num newfd.val)
      (hrbxU : (reg (stage r u) 3).setWidth 16 = BitVec.ofNat 16 (oldIdx.val + 1))
      (hr14U : (reg (stage r u) 14).setWidth 8 = fdFlags (r.state k).cpu.external slot oldfd)
      (hrspU : reg (stage r u) 4 = sp - 40)
      (hsavU : Words (r.state u).cpu.external (sp - 40)
        [reg (stage r k) 3, reg (stage r k) 12, reg (stage r k) 14, reg (stage r k) 15, reg (stage r k) 5, ret])
      (hkeepU : ∀ j, callee j → j ≠ 3 → j ≠ 4 → j ≠ 5 → j ≠ 12 → j ≠ 14 → j ≠ 15 → reg (stage r u) j = reg (stage r k) j)
      (hotherU : ∀ s' j', (s' ≠ slot ∨ j' ≠ newfd) →
        fdOfile (r.state u).cpu.external s' j' = fdOfile (r.state k).cpu.external s' j' ∧
        fdFlags (r.state u).cpu.external s' j' = fdFlags (r.state k).cpu.external s' j')
      (hpvU : PipeIdxValid (r.state u).cpu.external),
      ∃ l,
        SyscallResult r k l root ret sp (num newfd.val) (FdLifecycleMask sp slot) ∧
        fdOfile (r.state l).cpu.external slot newfd = oldIdx.val + 1 ∧
        fdFlags (r.state l).cpu.external slot newfd = (fdFlags (r.state k).cpu.external slot oldfd &&& 2#8) ∧
        (∀ s' j', (s' ≠ slot ∨ j' ≠ newfd) →
          fdOfile (r.state l).cpu.external s' j' = fdOfile (r.state k).cpu.external s' j' ∧
          fdFlags (r.state l).cpu.external s' j' = fdFlags (r.state k).cpu.external s' j') ∧
        PipeIdxValid (r.state l).cpu.external := by
    intro u hu flU hprocU hnewU hrbxU hr14U hrspU hsavU hkeepU hotherU hpvU
    obtain ⟨hrE, hrspE, hraxE, h3E, h12E, h14E, h15E, h5E, hkeepE, flE, hofE, hflE⟩ :=
      sys_dup2_epilogue o hu (live.flow flU) (by omega : oldIdx.val + 1 < 65536)
        hprocU hnewU hrbxU hr14U hrspU (by omega) hhi hsavU hlow
    refine ⟨u + 10, ⟨hrE, hrspE, hraxE, ?_, flU.trans (flE.allow fun _ h => .inr (.inl (fdSlotBytes_toProcFd slot newfd h)))⟩,
      hofE, hflE, ?_, pipeIdxValid_after_fdFlow (sp := sp) (flE.allow fun _ h => .inr (fdSlotBytes_toProcFd slot newfd h)) hpvU⟩
    · intro j hc j4
      by_cases j3 : j = 3; · subst j; exact h3E
      by_cases j12 : j = 12; · subst j; exact h12E
      by_cases j14 : j = 14; · subst j; exact h14E
      by_cases j15 : j = 15; · subst j; exact h15E
      by_cases j5 : j = 5; · subst j; exact h5E
      have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      rw [hkeepE j j0 j3 j4 j5 j12 j14 j15, hkeepU j hc j3 j4 j5 j12 j14 j15]
    · intro s' j' hne'
      have hp := fdReadPreserved_otherFd (s2 := s') (f2 := j') (hne'.elim (fun h => .inl h.symm) (fun h => .inr h.symm)) flE
      exact ⟨hp.1.trans (hotherU s' j' hne').1, hp.2.trans (hotherU s' j' hne').2⟩
  by_cases hz : fdOfile (r.state k).cpu.external slot newfd = 0
  ·
    have hd33 : Reached r (k + 33) root 0x202e96 := by
      have := s32.dest; rw [decide_eq_true hz] at this; exact this
    exact finishAt (k + 33) hd33 fl0_33_gen
      (by rw [s32.regs, s31.regs, s30.other 7 (by decide), hproc30])
      (by rw [s32.regs, s31.regs, s30.other 2 (by decide), hnew30])
      (by rw [s32.regs, s31.regs, s30.other 3 (by decide), hrbx30])
      (by rw [s32.regs, s31.regs, s30.other 14 (by decide), hr14_30])
      (by rw [s32.regs, s31.regs, s30.other 4 (by decide), hrsp30])
      (hsaved30.above (.plain st30_33.frame))
      (fun j hc j3 j4 j5 j12 j14 j15 => by
        have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have j1 : j ≠ 1 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rw [s32.regs, s31.regs, s30.other j j0, hkeep30 j j0 j3 j14, keep23 j j0 j1 j4 j5])
      (fun s' j' _ =>
        let hst := fdReadPreserved_still st30_33 s' j'
        ⟨hst.1.trans (hfd30 s' j').1, hst.2.trans (hfd30 s' j').2⟩)
      (pipeIdxValid_after_fdFlow (sp := sp) (slot := slot) ((Flow.plain st30_33).allow fun _ => False.elim) hpv30)
  ·
    have hd33 : Reached r (k + 33) root 0x202e6f := by
      have := s32.dest; rw [decide_eq_false hz] at this; exact this
    have hleNew := hvalid newfd
    let prevIdx : Fin 128 := ⟨fdOfile (r.state k).cpu.external slot newfd - 1, by omega⟩
    have live33 : LiveTables (r.state (k + 33)).cpu.external := live.flow fl0_33_gen
    have hproc33 : reg (stage r (k + 33)) 7 = Roles.procAddr slot := by
      rw [s32.regs, s31.regs, s30.other 7 (by decide), hproc30]
    have hnew33 : reg (stage r (k + 33)) 2 = num newfd.val := by
      rw [s32.regs, s31.regs, s30.other 2 (by decide), hnew30]
    have eq33 : (AddrMode.sib 7 (some 2) 2 (.d32 0x308)).addr (stage r (k + 33)) (0x202e6f + num (5 + 5)) = fdAddr slot newfd := by
      change reg (stage r (k + 33)) 7 + (reg (stage r (k + 33)) 2 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot newfd
      rw [hproc33, hnew33]; exact fd_sib_addr slot newfd
    obtain ⟨hr34, hregs34, hflow34, _⟩ := store16ImmStep (P := FdSlotBytes slot newfd) o hd33
      (.sib 7 (some 2) 2 (.d32 0x308)) (by decide) rfl rfl 0#16 b202e6f eq33
      (live33.writable (by omega) (by omega)) (by omega) (fun j hj => by
        simpa [BitVec.add_zero] using fdSlotStoreMask slot newfd 0 2 (by decide) j hj)
    have live34 : LiveTables (r.state (k + 34)).cpu.external := live33.flow hflow34
    have eq34 : (AddrMode.sib 7 (some 2) 2 (.d32 0x30a)).addr (stage r (k + 34)) (0x202e79 + num (3 + 5)) = fdFlagsAddr slot newfd := by
      change reg (stage r (k + 34)) 7 + (reg (stage r (k + 34)) 2 <<< 2) + (0x30a#32).signExtend 64 = fdFlagsAddr slot newfd
      rw [hregs34 7, hproc33, hregs34 2, hnew33]; exact fdFlags_sib_addr slot newfd
    obtain ⟨hr35, hregs35, hflow35, _⟩ := store8ImmStep (P := FdSlotBytes slot newfd) o hr34
      (.sib 7 (some 2) 2 (.d32 0x30a)) (by decide) rfl rfl 0#8 b202e79 eq34
      (live34.writable (by omega) (by omega)) (by omega) (fun j hj => by
        rw [fdFlagsAddr_eq]; exact fdSlotStoreMask slot newfd 2 1 (by decide) j hj)
    have hd35 : Reached r (k + 35) root 0x202e81 := hr35
    obtain ⟨s35, _⟩ := dec32Step o hd35 0xc8 rfl rfl b202e81
    have hrax36 : lo (stage r (k + 36)) 0 = BitVec.ofNat 32 prevIdx.val := by
      have hv : reg (stage r (k + 36)) 0 = (lo (stage r (k + 35)) 0 - 1).setWidth 64 := s35.val
      unfold lo; rw [hv, lo_of_setWidth64]
      have hlo35 : lo (stage r (k + 35)) 0 = (memLoad (r.state k).cpu.external (fdAddr slot newfd) 16).setWidth 32 := by
        unfold lo; rw [hregs35 0, hregs34 0, s32.regs, s31.regs]; exact hrax31
      rw [hlo35]; apply BitVec.eq_of_toNat_eq
      have hlt := (memLoad (r.state k).cpu.external (fdAddr slot newfd) 16).isLt
      rw [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega : (memLoad (r.state k).cpu.external (fdAddr slot newfd) 16).toNat < 2^32),
        Nat.mod_eq_of_lt (by omega : prevIdx.val < 2^32)]
      change (2^32 - 1 + fdOfile (r.state k).cpu.external slot newfd) % 2^32 =
        fdOfile (r.state k).cpu.external slot newfd - 1; omega
    have s36 := mov64RRStep o s35.dest 0x49 0xff (by decide) rfl b202e83
    have hr15_37 : reg (stage r (k + 37)) 15 = Roles.procAddr slot := s36.val.trans (by
      change reg (stage r (k + 36)) 7 = Roles.procAddr slot
      rw [s35.other 7 (by decide), hregs35 7, hregs34 7, hproc33])
    have s37 := mov32RRStep o s36.dest 0xc7 rfl b202e86
    have hrdi38 : lo (stage r (k + 38)) 7 = BitVec.ofNat 32 prevIdx.val := by
      have hv : reg (stage r (k + 38)) 7 = (lo (stage r (k + 37)) 0).setWidth 64 := s37.val
      unfold lo; rw [hv, lo_of_setWidth64]; unfold lo; rw [s36.other 0 (by decide)]; exact hrax36
    have s38 := mov64RRStep o s37.dest 0x49 0xd4 (by decide) rfl b202e88
    have hr12_39 : reg (stage r (k + 39)) 12 = num newfd.val := s38.val.trans (by
      change reg (stage r (k + 38)) 2 = num newfd.val
      rw [s37.other 2 (by decide), s36.other 2 (by decide), s35.other 2 (by decide), hregs35 2, hregs34 2, hnew33])
    have fl33_39 : Flow r (k + 33) (k + 39) (FdSlotBytes slot newfd) :=
      (hflow34.trans hflow35).trans (.plain ((s35.still.trans s36.still).trans (s37.still.trans s38.still)))
    have fl23_39 : Flow r (k + 23) (k + 39) (fun x => OfileBytes oldIdx x ∨ FdSlotBytes slot newfd x) :=
      (((Flow.plain st23_29).trans (hflow30.allow fun _ => Or.inl)).trans (.plain st30_33)).trans (fl33_39.allow fun _ => Or.inr)
    have hsp39 : reg (stage r (k + 39)) 4 = sp - 40 := by
      rw [s38.other 4 (by decide), s37.other 4 (by decide), s36.other 4 (by decide), s35.other 4 (by decide),
        hregs35 4, hregs34 4, s32.regs, s31.regs, s30.other 4 (by decide), hrsp30]
    have hsp39Space : Space (r.state (k + 39)).cpu.external (sp - 40) (depth + 1) := by
      have fr := stk6.free; rw [hrsp23] at fr; exact flowSpace fl23_39 fr
    have p39 := call o s38.dest (by rw [hsp39]) hsp39Space.fst 0xfffff350#32 b202e8b (by decide)
    have hsp40' : reg (stage r (k + 40)) 4 = sp - 40 - 8 := p39.ptr
    have hret40 : Contains (r.state (k + 40)).cpu.external (sp - 40 - 8) 0x202e90 :=
      ⟨p39.keep hsp39Space.fst, p39.top⟩
    have hsp40Space : Space (r.state (k + 40)).cpu.external (sp - 40 - 8) depth :=
      hsp39Space.rest.move fun _ c => p39.keep c
    have flP39 : Flow r (k + 39) (k + 40) (StackPart (sp - 40)) := Flow.push p39 (by rw [sub8_toNat (by omega)]; omega)
    have fl0_40 : Flow r k (k + 40) (FdLifecycleMask sp slot) :=
      (fl0_33_gen.trans (fl33_39.allow fun _ h => .inr (.inl (fdSlotBytes_toProcFd slot newfd h)))).trans
        (flP39.allow fun _ hs => .inl ⟨hs.1, Nat.lt_of_lt_of_le hs.2 h40le⟩)
    have hsp48_le : (sp - 40 - 8).toNat ≤ sp.toNat := by rw [sub8_toNat (by omega)]; omega
    have hpv40 : PipeIdxValid (r.state (k + 40)).cpu.external :=
      pipeIdxValid_after_fdFlow (sp := sp) (slot := slot)
        ((((Flow.plain st30_33).allow fun _ => False.elim).trans (fl33_39.allow fun _ h => .inr (fdSlotBytes_toProcFd slot newfd h))).trans
          (flP39.allow fun _ hs => .inl ⟨hs.1, Nat.lt_of_lt_of_le hs.2 h40le⟩)) hpv30
    obtain ⟨m, resPut, hpvM⟩ := ofile_put_any hdepth o p39.dest hsp40' hret40 hsp40Space (by decide)
      (live.flow fl0_40) (by unfold lo; rw [p39.regs 7 (by decide), s38.other 7 (by decide)]; exact hrdi38) hpv40 hnonPipe
    have sM0 := mov64RRStep o resPut.dest 0x4c 0xff (by decide) rfl b202e90
    have sM1 := mov64RRStep o sM0.dest 0x4c 0xe2 (by decide) rfl b202e93
    have flPut : Flow r (k + 40) m (FdLifecycleMask sp slot) :=
      resPut.flow.allow fun _ => fdLifecycleMask_of_ofilePut hsp48_le slot prevIdx
    have flAll : Flow r k (m + 2) (FdLifecycleMask sp slot) :=
      (fl0_40.trans flPut).trans (.plain (sM0.still.trans sM1.still))
    have hsp48_le40 : (sp - 40 - 8).toNat ≤ (sp - 40).toNat := by rw [sub8_toNat (by omega)]; omega
    have fl30_M2 : Flow r (k + 30) (m + 2) (FdLifecycleMask (sp - 40) slot) :=
      ((((Flow.plain st30_33).trans (fl33_39.allow fun _ h => .inr (.inl (fdSlotBytes_toProcFd slot newfd h)))).trans
        (flP39.allow fun _ => Or.inl)).trans
          (resPut.flow.allow fun _ => fdLifecycleMask_of_ofilePut hsp48_le40 slot prevIdx)).trans
            (.plain (sM0.still.trans sM1.still))
    have hsavedM2 : Words (r.state (m + 2)).cpu.external (sp - 40)
        [reg (stage r k) 3, reg (stage r k) 12, reg (stage r k) 14, reg (stage r k) 15, reg (stage r k) 5, ret] :=
      keepSaved6 fl30_M2 (fun _ hge hlt => fdLifecycleMask_offStackAbove (sp - 40) slot hge hlt (by omega))
        hsaved30 (by omega) hhi
    exact finishAt (m + 2) sM1.dest flAll
      (by rw [sM1.other 7 (by decide)]; exact sM0.val.trans (by
            change reg (stage r m) 15 = Roles.procAddr slot
            rw [resPut.callee 15 (by unfold callee; decide) (by decide), p39.regs 15 (by decide),
              s38.other 15 (by decide), s37.other 15 (by decide), hr15_37]))
      (sM1.val.trans (by
        change reg (stage r (m + 1)) 12 = num newfd.val
        rw [sM0.other 12 (by decide), resPut.callee 12 (by unfold callee; decide) (by decide),
          p39.regs 12 (by decide), hr12_39]))
      (by rw [sM1.other 3 (by decide), sM0.other 3 (by decide), resPut.callee 3 (by unfold callee; decide) (by decide),
            p39.regs 3 (by decide), s38.other 3 (by decide), s37.other 3 (by decide), s36.other 3 (by decide),
            s35.other 3 (by decide), hregs35 3, hregs34 3, s32.regs, s31.regs, s30.other 3 (by decide), hrbx30])
      (by rw [sM1.other 14 (by decide), sM0.other 14 (by decide), resPut.callee 14 (by unfold callee; decide) (by decide),
            p39.regs 14 (by decide), s38.other 14 (by decide), s37.other 14 (by decide), s36.other 14 (by decide),
            s35.other 14 (by decide), hregs35 14, hregs34 14, s32.regs, s31.regs, s30.other 14 (by decide), hr14_30])
      (by rw [sM1.other 4 (by decide), sM0.other 4 (by decide), resPut.rsp, BitVec.sub_add_cancel])
      hsavedM2
      (fun j hc j3 j4 j5 j12 j14 j15 => by
        have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have j1 : j ≠ 1 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have j2 : j ≠ 2 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have j7 : j ≠ 7 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rw [sM1.other j j2, sM0.other j j7, resPut.callee j hc j4, p39.regs j j4, s38.other j j12,
          s37.other j j7, s36.other j j15, s35.other j j0, hregs35 j, hregs34 j, s32.regs, s31.regs,
          s30.other j j0, hkeep30 j j0 j3 j14, keep23 j j0 j1 j4 j5])
      (fun s' j' hne' => by
        have h1 := fdReadPreserved_still st30_33 s' j'
        have h2 := fdReadPreserved_otherFd (s2 := s') (f2 := j') (hne'.elim (fun h => .inl h.symm) (fun h => .inr h.symm)) fl33_39
        have h3 := fdReadPreserved_stack flP39 s' j'
        have h4 := fdReadPreserved_ofilePut resPut.flow s' j'
        have h5 := fdReadPreserved_still (sM0.still.trans sM1.still) s' j'
        exact ⟨h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans (h1.1.trans (hfd30 s' j').1)))),
               h5.2.trans (h4.2.trans (h3.2.trans (h2.2.trans (h1.2.trans (hfd30 s' j').2))))⟩)
      (pipeIdxValid_after_fdFlow (sp := sp) (slot := slot) ((Flow.plain (sM0.still.trans sM1.still)).allow fun _ => False.elim) hpvM)

private theorem b202ec0 : Slice 0x202ec0 [0x48, 0xc7, 0xc0, 0xf7, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b202ec7 : Slice 0x202ec7 [0x48, 0x83, 0xfe, 0x1f] := by constructor; decide; decide; kernel_rfl
private theorem b202ecb : Slice 0x202ecb [0x77, 0x1f] := by constructor; decide; decide; kernel_rfl
private theorem b202ecd : Slice 0x202ecd [0xb8, 0x7f, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b202ed2 : Slice 0x202ed2 [0x03, 0x84, 0xb7, 0x08, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202ed9 : Slice 0x202ed9 [0x45, 0x31, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b202edc : Slice 0x202edc [0x66, 0x83, 0xf8, 0x80] := by constructor; decide; decide; kernel_rfl
private theorem b202ee0 : Slice 0x202ee0 [0x41, 0x0f, 0x93, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b202ee4 : Slice 0x202ee4 [0x4b, 0x8d, 0x04, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b202ee8 : Slice 0x202ee8 [0x48, 0x83, 0xc0, 0xf7] := by constructor; decide; decide; kernel_rfl
private theorem b202eec : Slice 0x202eec [0x48, 0x85, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b202eef : Slice 0x202eef [0x74, 0x01] := by constructor; decide; decide; kernel_rfl
private theorem b202ef1 : Slice 0x202ef1 [0xc3] := by constructor; decide; decide; kernel_rfl
private theorem b202ef2 : Slice 0x202ef2 [0x48, 0xc7, 0xc0, 0xea, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b202ef9 : Slice 0x202ef9 [0x48, 0x83, 0xfa, 0x01] := by constructor; decide; decide; kernel_rfl
private theorem b202efd : Slice 0x202efd [0x7f, 0x19] := by constructor; decide; decide; kernel_rfl
private theorem b202eff : Slice 0x202eff [0x48, 0x85, 0xd2] := by constructor; decide; decide; kernel_rfl
private theorem b202f02 : Slice 0x202f02 [0x74, 0x23] := by constructor; decide; decide; kernel_rfl
private theorem b202f04 : Slice 0x202f04 [0x48, 0x83, 0xfa, 0x01] := by constructor; decide; decide; kernel_rfl
private theorem b202f08 : Slice 0x202f08 [0x75, 0xe7] := by constructor; decide; decide; kernel_rfl
private theorem b202f0a : Slice 0x202f0a [0x31, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b202f0c : Slice 0x202f0c [0xf6, 0x84, 0xb7, 0x0a, 0x03, 0x00, 0x00, 0x03] := by constructor; decide; decide; kernel_rfl
private theorem b202f14 : Slice 0x202f14 [0x0f, 0x95, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b202f17 : Slice 0x202f17 [0xc3] := by constructor; decide; decide; kernel_rfl
private theorem b202f18 : Slice 0x202f18 [0x48, 0x83, 0xfa, 0x02] := by constructor; decide; decide; kernel_rfl
private theorem b202f1c : Slice 0x202f1c [0x74, 0x2e] := by constructor; decide; decide; kernel_rfl
private theorem b202f1e : Slice 0x202f1e [0x48, 0x81, 0xfa, 0x06, 0x04, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202f25 : Slice 0x202f25 [0x75, 0xca] := by constructor; decide; decide; kernel_rfl
private theorem b202f27 : Slice 0x202f27 [0x48, 0x83, 0xf9, 0x1f] := by constructor; decide; decide; kernel_rfl
private theorem b202f2b : Slice 0x202f2b [0x77, 0xc4] := by constructor; decide; decide; kernel_rfl
private theorem b202f2d : Slice 0x202f2d [0x0f, 0x1f, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202f30 : Slice 0x202f30 [0x66, 0x83, 0xbc, 0x8f, 0x08, 0x03, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202f39 : Slice 0x202f39 [0x74, 0x2a] := by constructor; decide; decide; kernel_rfl
private theorem b202f3b : Slice 0x202f3b [0x48, 0xff, 0xc1] := by constructor; decide; decide; kernel_rfl
private theorem b202f3e : Slice 0x202f3e [0x83, 0xf9, 0x20] := by constructor; decide; decide; kernel_rfl
private theorem b202f41 : Slice 0x202f41 [0x75, 0xed] := by constructor; decide; decide; kernel_rfl
private theorem b202f43 : Slice 0x202f43 [0x48, 0xc7, 0xc0, 0xe8, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b202f4a : Slice 0x202f4a [0xeb, 0x1c] := by constructor; decide; decide; kernel_rfl
private theorem b202f4c : Slice 0x202f4c [0x0f, 0xb6, 0x84, 0xb7, 0x0a, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202f54 : Slice 0x202f54 [0x24, 0x02] := by constructor; decide; decide; kernel_rfl
private theorem b202f56 : Slice 0x202f56 [0x80, 0xe1, 0x01] := by constructor; decide; decide; kernel_rfl
private theorem b202f59 : Slice 0x202f59 [0x08, 0xc1] := by constructor; decide; decide; kernel_rfl
private theorem b202f5b : Slice 0x202f5b [0x88, 0x8c, 0xb7, 0x0a, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202f62 : Slice 0x202f62 [0x31, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b202f64 : Slice 0x202f64 [0xc3] := by constructor; decide; decide; kernel_rfl
private theorem b202f65 : Slice 0x202f65 [0x48, 0x89, 0xc8] := by constructor; decide; decide; kernel_rfl
private theorem b202f68 : Slice 0x202f68 [0x48, 0x85, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b202f6b : Slice 0x202f6b [0x78, 0x84] := by constructor; decide; decide; kernel_rfl
private theorem b202f6d : Slice 0x202f6d [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b202f6e : Slice 0x202f6e [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b202f71 : Slice 0x202f71 [0x41, 0x57] := by constructor; decide; decide; kernel_rfl
private theorem b202f73 : Slice 0x202f73 [0x41, 0x56] := by constructor; decide; decide; kernel_rfl
private theorem b202f75 : Slice 0x202f75 [0x41, 0x55] := by constructor; decide; decide; kernel_rfl
private theorem b202f77 : Slice 0x202f77 [0x41, 0x54] := by constructor; decide; decide; kernel_rfl
private theorem b202f79 : Slice 0x202f79 [0x53] := by constructor; decide; decide; kernel_rfl
private theorem b202f7a : Slice 0x202f7a [0x50] := by constructor; decide; decide; kernel_rfl
private theorem b202f7b : Slice 0x202f7b [0x48, 0x81, 0xfa, 0x06, 0x04, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202f82 : Slice 0x202f82 [0x41, 0x0f, 0x94, 0xc5] := by constructor; decide; decide; kernel_rfl
private theorem b202f86 : Slice 0x202f86 [0x89, 0xf1] := by constructor; decide; decide; kernel_rfl
private theorem b202f88 : Slice 0x202f88 [0x44, 0x0f, 0xb7, 0xb4, 0x8f, 0x08, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202f91 : Slice 0x202f91 [0x44, 0x0f, 0xb6, 0xbc, 0x8f, 0x0a, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202f9a : Slice 0x202f9a [0x44, 0x89, 0xf1] := by constructor; decide; decide; kernel_rfl
private theorem b202f9d : Slice 0x202f9d [0xff, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b202f9f : Slice 0x202f9f [0x48, 0x8d, 0x0c, 0x49] := by constructor; decide; decide; kernel_rfl
private theorem b202fa3 : Slice 0x202fa3 [0xff, 0x04, 0xcd, 0x60, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202faa : Slice 0x202faa [0x41, 0x89, 0xc4] := by constructor; decide; decide; kernel_rfl
private theorem b202fad : Slice 0x202fad [0x42, 0x0f, 0xb7, 0x8c, 0xa7, 0x08, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202fb6 : Slice 0x202fb6 [0x85, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b202fb8 : Slice 0x202fb8 [0x74, 0x2b] := by constructor; decide; decide; kernel_rfl
private theorem b202fe5 : Slice 0x202fe5 [0x41, 0x80, 0xe7, 0x02] := by constructor; decide; decide; kernel_rfl
private theorem b202fe9 : Slice 0x202fe9 [0x45, 0x08, 0xef] := by constructor; decide; decide; kernel_rfl
private theorem b202fec : Slice 0x202fec [0x66, 0x46, 0x89, 0xb4, 0xa7, 0x08, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202ff5 : Slice 0x202ff5 [0x46, 0x88, 0xbc, 0xa7, 0x0a, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202ffd : Slice 0x202ffd [0x48, 0x83, 0xc4, 0x08] := by constructor; decide; decide; kernel_rfl
private theorem b203001 : Slice 0x203001 [0x5b] := by constructor; decide; decide; kernel_rfl
private theorem b203002 : Slice 0x203002 [0x41, 0x5c] := by constructor; decide; decide; kernel_rfl
private theorem b203004 : Slice 0x203004 [0x41, 0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b203006 : Slice 0x203006 [0x41, 0x5e] := by constructor; decide; decide; kernel_rfl
private theorem b203008 : Slice 0x203008 [0x41, 0x5f] := by constructor; decide; decide; kernel_rfl
private theorem b20300a : Slice 0x20300a [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b20300b : Slice 0x20300b [0xc3] := by constructor; decide; decide; kernel_rfl

private theorem sys_fcntl_validate_le31 (o : Ordinary r) (h : Reached r k root 0x202ec0)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val) :
    let ok := 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128
    Reached r (k + 12) root (if ok then 0x202ef2 else 0x202ef1) ∧
    reg (stage r (k + 12)) 0 = (if ok then 0 else 0xfffffffffffffff7) ∧
    (∀ j, j ≠ 0 → j ≠ 8 → reg (stage r (k + 12)) j = reg (stage r k) j) ∧
    Still r k (k + 12) := by
  have hfLt := fd.isLt; have hfdB := fdAddr_bounds slot fd
  have s0 := mov64Imm32Step o h 0x48 0xc0 (by decide) rfl rfl 0xfffffff7#32 b202ec0
  obtain ⟨s1, hf1⟩ := cmp64Imm8Step o s0.dest 0x48 0xfe 0x1f (by decide) rfl rfl b202ec7
  have hja2 : cc (stage r (k + 2)) 7 = false := by
    rw [cc, hf1]; change condHolds 7 (cmpSpec (reg (stage r (k + 1)) 6) 31#64) = false
    rw [s0.other 6 (by decide), hfd, cmpSpec_ja]
    have hn : (num fd.val).toNat = fd.val := by unfold num; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by change ¬ (31 < (num fd.val).toNat); omega)
  have s2 := cond8 o s1.dest 7 0x1f false hja2 b202ecb (by decide)
  have s3 := mov32Imm32Step o s2.dest 0xb8 (by unfold MovImmOpcode; decide) 0xffffff7f#32 b202ecd
  have hrax4 : lo (stage r (k + 4)) 0 = 0xffffff7f#32 := by
    have hv : reg (stage r (k + 4)) 0 = (0xffffff7f#32).setWidth 64 := s3.val
    unfold lo; rw [hv, lo_of_setWidth64]
  have st04 : Still r k (k + 4) := ((s0.still.trans s1.still).trans s2.still).trans s3.still
  have live4 : LiveTables (r.state (k + 4)).cpu.external := live.flow (P := fun _ => False) (.plain st04)
  have eq4 : (AddrMode.sib 7 (some 6) 2 (.d32 0x308)).addr (stage r (k + 4)) (0x202ed2 + num (2 + 5)) = fdAddr slot fd := by
    change reg (stage r (k + 4)) 7 + (reg (stage r (k + 4)) 6 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot fd
    rw [s3.other 7 (by decide), s2.regs, s1.regs, s0.other 7 (by decide), hproc,
      s3.other 6 (by decide), s2.regs, s1.regs, s0.other 6 (by decide), hfd]
    exact fd_sib_addr slot fd
  have s4 := add32MemStep o s3.dest 0 (.sib 7 (some 6) 2 (.d32 0x308)) (by decide) rfl rfl b202ed2 eq4
    (live4.backed (by omega) (by omega))
  have hw4 : memLoad (r.state (k + 4)).cpu.external (fdAddr slot fd) 32 = fdWord (r.state k).cpu.external slot fd :=
    stillMemLoadEq st04 (fdAddr slot fd) 32 (by omega)
  have hrax5 : reg (stage r (k + 5)) 0 = (0xffffff7f#32 + fdWord (r.state k).cpu.external slot fd).setWidth 64 :=
    s4.val.trans (by change (lo (stage r (k + 4)) 0 + memLoad _ _ 32).setWidth 64 = _; rw [hrax4, hw4])
  have s5 := xor32SelfRexStep o s4.dest 0x45 0xc0 (by decide) rfl rfl b202ed9
  have hr8_6 : reg (stage r (k + 6)) 8 = 0 := s5.val
  obtain ⟨s6, hf6⟩ := cmp16Imm8Step o s5.dest 0xf8 0x80 rfl rfl b202edc
  have hae7 : cc (stage r (k + 7)) 3 =
      decide (1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128) := by
    rw [cc, hf6]
    change condHolds 3 (cmpSpec ((reg (stage r (k + 6)) 0).setWidth 16) ((0x80#8).signExtend 16)) = _
    rw [s5.other 0 (by decide), hrax5, BitVec.setWidth_setWidth (by decide), fd_valid_cond]
    have h16 : (fdWord (r.state k).cpu.external slot fd).setWidth 16 =
        memLoad (r.state k).cpu.external (fdAddr slot fd) 16 := (memLoad16_of_32 _ _).symm
    rw [h16]; rfl
  have s7 := setccRexStep o s6.dest 3 0x41 0xc0 (by decide) rfl _ hae7 b202ee0
  have hr8_8 : reg (stage r (k + 8)) 8 =
      if (1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128)
      then 1 else 0 := by
    have hv : reg (stage r (k + 8)) 8 =
        mergeGPR 8 (if decide (1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128) then 1#8 else 0#8) (reg (stage r (k + 7)) 8) := s7.val
    rw [hv, s6.regs, hr8_6]
    by_cases hok : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128
    · rw [decide_eq_true hok, ite_eq_left hok]; decide
    · rw [decide_eq_false hok, ite_eq_right hok]; decide
  have s8 := lea64Step o s7.dest 0x4b (by decide) 0 (.sib 8 (some 8) 3 .none) (by decide) rfl rfl b202ee4
  have hrax9 : reg (stage r (k + 9)) 0 =
      if (1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128)
      then 9 else 0 := s8.val.trans (by
    change reg (stage r (k + 8)) 8 + (reg (stage r (k + 8)) 8 <<< 3) + 0 = _; rw [hr8_8]
    by_cases hok : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128
    · rw [ite_eq_left hok, ite_eq_left hok]; decide
    · rw [ite_eq_right hok, ite_eq_right hok]; decide)
  have s9 := add64Imm8Step o s8.dest 0x48 0xc0 0xf7 (by decide) rfl rfl b202ee8
  have hrax10 : reg (stage r (k + 10)) 0 =
      if (1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128)
      then 0 else 0xfffffffffffffff7 := s9.val.trans (by
    change reg (stage r (k + 9)) 0 + (0xf7#8).signExtend 64 = _; rw [hrax9]
    by_cases hok : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128
    · rw [ite_eq_left hok, ite_eq_left hok]; decide
    · rw [ite_eq_right hok, ite_eq_right hok]; decide)
  obtain ⟨s10, hzf11, _⟩ := test64SelfStep o s9.dest 0x48 0xc0 (by decide) rfl rfl b202eec
  have hzf11' : cc (stage r (k + 11)) 4 =
      decide (1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128) := by
    rw [hzf11]; change decide (reg (stage r (k + 10)) 0 = 0) = _; rw [hrax10]
    by_cases hok : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128
    · rw [ite_eq_left hok, decide_eq_true hok]; decide
    · rw [ite_eq_right hok, decide_eq_false hok]; decide
  have s11 := cond8 o s10.dest 4 0x01
    (decide (1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128))
    hzf11' b202eef (by decide)
  have stAll : Still r k (k + 12) :=
    (((st04.trans s4.still).trans (s5.still.trans s6.still)).trans (s7.still.trans s8.still)).trans
      ((s9.still.trans s10.still).trans s11.still)
  refine ⟨?_, ?_, ?_, stAll⟩
  · have hd := s11.dest
    by_cases hok : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128
    · rw [decide_eq_true hok] at hd; rw [ite_eq_left hok]; exact hd
    · rw [decide_eq_false hok] at hd; rw [ite_eq_right hok]; exact hd
  · rw [s11.regs, s10.regs, hrax10]
  · intro j j0 j8
    rw [s11.regs, s10.regs, s9.other j j0, s8.other j j0, s7.other j j8, s6.regs, s5.other j j8,
      s4.other j j0, s3.other j j0, s2.regs, s1.regs, s0.other j j0]

theorem sys_fcntl_ebadf (o : Ordinary r) (h : Reached r k root 0x202ec0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {slot : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hbad : 31 < (reg (stage r k) 6).toNat ∨
      ∃ fd : Fin 32, reg (stage r k) 6 = num fd.val ∧
        (fdOfile (r.state k).cpu.external slot fd = 0 ∨ 128 < fdOfile (r.state k).cpu.external slot fd)) :
    ∃ l, SyscallResult r k l root ret sp 0xfffffffffffffff7 (fun _ => False) := by
  rcases hbad with hgt | ⟨fd, hfd, hbadFd⟩
  · have s0 := mov64Imm32Step o h 0x48 0xc0 (by decide) rfl rfl 0xfffffff7#32 b202ec0
    have hrax1 : reg (stage r (k + 1)) 0 = 0xfffffffffffffff7 := s0.val
    obtain ⟨s1, hf1⟩ := cmp64Imm8Step o s0.dest 0x48 0xfe 0x1f (by decide) rfl rfl b202ec7
    have hja2 : cc (stage r (k + 2)) 7 = true := by
      rw [cc, hf1]; change condHolds 7 (cmpSpec (reg (stage r (k + 1)) 6) 31#64) = true
      rw [s0.other 6 (by decide), cmpSpec_ja]; exact decide_eq_true (by change 31 < _; exact hgt)
    have s2 := cond8 o s1.dest 7 0x1f true hja2 b202ecb (by decide)
    obtain ⟨s3, hzf4, _⟩ := test64SelfStep o s2.dest 0x48 0xc0 (by decide) rfl rfl b202eec
    have hzf4' : cc (stage r (k + 4)) 4 = false := by
      rw [hzf4]; change decide (reg (stage r (k + 3)) 0 = 0) = false; rw [s2.regs, s1.regs, hrax1]; decide
    have s4 := cond8 o s3.dest 4 0x01 false hzf4' b202eef (by decide)
    have st05 : Still r k (k + 5) := (((s0.still.trans s1.still).trans s2.still).trans s3.still).trans s4.still
    have s5 := leave o s4.dest (by rw [s4.regs, s3.regs, s2.regs, s1.regs, s0.other 4 (by decide), hsp])
      (hret.move st05.frame) hlow b202ef1
    refine ⟨k + 6, s5.dest, s5.val, by rw [s5.other 0 (by decide), s4.regs, s3.regs, s2.regs, s1.regs, hrax1],
      fun j hc j4 => by
        have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rw [s5.other j j4, s4.regs, s3.regs, s2.regs, s1.regs, s0.other j j0],
      Flow.plain (st05.trans s5.still)⟩
  · obtain ⟨hd12, hrax12, hkeep12, st12⟩ := sys_fcntl_validate_le31 o h live hproc hfd
    have hnotOk : ¬ (1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128) := by omega
    rw [ite_eq_right hnotOk] at hd12 hrax12
    have s12 := leave o hd12 ((hkeep12 4 (by decide) (by decide)).trans hsp) (hret.move st12.frame) hlow b202ef1
    refine ⟨k + 13, s12.dest, s12.val, (s12.other 0 (by decide)).trans hrax12, fun j hc j4 => by
      have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have j8 : j ≠ 8 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (s12.other j j4).trans (hkeep12 j j0 j8), Flow.plain (st12.trans s12.still)⟩

theorem sys_fcntl_einval (o : Ordinary r) (h : Reached r k root 0x202ec0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hof : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128)
    (hcmd : reg (stage r k) 2 ≠ 0 ∧ reg (stage r k) 2 ≠ 1 ∧ reg (stage r k) 2 ≠ 2 ∧ reg (stage r k) 2 ≠ 0x406) :
    ∃ l, SyscallResult r k l root ret sp 0xffffffffffffffea (fun _ => False) := by
  obtain ⟨hd12, _, hkeep12, st12⟩ := sys_fcntl_validate_le31 o h live hproc hfd
  rw [ite_eq_left hof] at hd12
  have s12 := mov64Imm32Step o hd12 0x48 0xc0 (by decide) rfl rfl 0xffffffea#32 b202ef2
  have hrax13 : reg (stage r (k + 13)) 0 = 0xffffffffffffffea := s12.val
  obtain ⟨s13, hf13⟩ := cmp64Imm8Step o s12.dest 0x48 0xfa 0x01 (by decide) rfl rfl b202ef9
  have hcmd13 : reg (stage r (k + 13)) 2 = reg (stage r k) 2 :=
    (s12.other 2 (by decide)).trans (hkeep12 2 (by decide) (by decide))
  have hjg14 : cc (stage r (k + 14)) 15 = decide (1 < (reg (stage r k) 2).toInt) := by
    rw [cc, hf13]; change condHolds 15 (cmpSpec (reg (stage r (k + 13)) 2) 1#64) = _
    rw [hcmd13, cmpSpec_jg]; rfl
  have s14 := cond8 o s13.dest 15 0x19 (decide (1 < (reg (stage r k) 2).toInt)) hjg14 b202efd (by decide)
  by_cases hgt : 1 < (reg (stage r k) 2).toInt
  · have hd15 : Reached r (k + 15) root 0x202f18 := by
      have := s14.dest; rw [decide_eq_true hgt] at this; exact this
    obtain ⟨s15, hf15⟩ := cmp64Imm8Step o hd15 0x48 0xfa 0x02 (by decide) rfl rfl b202f18
    have hzf16 : cc (stage r (k + 16)) 4 = false := by
      rw [cc, hf15]; change (cmpSpec (reg (stage r (k + 15)) 2) 2#64).ZF = false
      rw [s14.regs, s13.regs, hcmd13, cmpSpec_ZF]; exact beq_eq_false_iff_ne.mpr hcmd.2.2.1
    have s16 := cond8 o s15.dest 4 0x2e false hzf16 b202f1c (by decide)
    obtain ⟨s17, hf17⟩ := cmp64Imm32Step o s16.dest 0x48 0xfa 0x406#32 (by decide) rfl rfl b202f1e
    have hne18 : cc (stage r (k + 18)) 5 = true := by
      rw [cc, hf17, condHolds_5, cmpSpec_ZF]
      change (!(reg (stage r (k + 17)) 2 == 0x406#64)) = true
      rw [s16.regs, s15.regs, s14.regs, s13.regs, hcmd13,
        show (reg (stage r k) 2 == 0x406#64) = false from beq_eq_false_iff_ne.mpr hcmd.2.2.2]; rfl
    have s18 := cond8 o s17.dest 5 0xca true hne18 b202f25 (by decide)
    have stAll : Still r k (k + 19) :=
      ((((st12.trans s12.still).trans (s13.still.trans s14.still)).trans (s15.still.trans s16.still)).trans s17.still).trans s18.still
    have s19 := leave o s18.dest
      (by rw [s18.regs, s17.regs, s16.regs, s15.regs, s14.regs, s13.regs, s12.other 4 (by decide),
            hkeep12 4 (by decide) (by decide), hsp])
      (hret.move stAll.frame) hlow b202ef1
    refine ⟨k + 20, s19.dest, s19.val,
      by rw [s19.other 0 (by decide), s18.regs, s17.regs, s16.regs, s15.regs, s14.regs, s13.regs, hrax13],
      fun j hc j4 => by
        have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have j8 : j ≠ 8 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rw [s19.other j j4, s18.regs, s17.regs, s16.regs, s15.regs, s14.regs, s13.regs, s12.other j j0, hkeep12 j j0 j8],
      Flow.plain (stAll.trans s19.still)⟩
  · have hd15 : Reached r (k + 15) root 0x202eff := by
      have := s14.dest; rw [decide_eq_false hgt] at this; exact this
    obtain ⟨s15, hzf16, _⟩ := test64SelfStep o hd15 0x48 0xd2 (by decide) rfl rfl b202eff
    have hzf16' : cc (stage r (k + 16)) 4 = false := by
      rw [hzf16]; change decide (reg (stage r (k + 15)) 2 = 0) = false
      rw [s14.regs, s13.regs, hcmd13]; exact decide_eq_false hcmd.1
    have s16 := cond8 o s15.dest 4 0x23 false hzf16' b202f02 (by decide)
    obtain ⟨s17, hf17⟩ := cmp64Imm8Step o s16.dest 0x48 0xfa 0x01 (by decide) rfl rfl b202f04
    have hne18 : cc (stage r (k + 18)) 5 = true := by
      rw [cc, hf17, condHolds_5, cmpSpec_ZF]
      change (!(reg (stage r (k + 17)) 2 == 1#64)) = true
      rw [s16.regs, s15.regs, s14.regs, s13.regs, hcmd13,
        show (reg (stage r k) 2 == 1#64) = false from beq_eq_false_iff_ne.mpr hcmd.2.1]; rfl
    have s18 := cond8 o s17.dest 5 0xe7 true hne18 b202f08 (by decide)
    have stAll : Still r k (k + 19) :=
      ((((st12.trans s12.still).trans (s13.still.trans s14.still)).trans (s15.still.trans s16.still)).trans s17.still).trans s18.still
    have s19 := leave o s18.dest
      (by rw [s18.regs, s17.regs, s16.regs, s15.regs, s14.regs, s13.regs, s12.other 4 (by decide),
            hkeep12 4 (by decide) (by decide), hsp])
      (hret.move stAll.frame) hlow b202ef1
    refine ⟨k + 20, s19.dest, s19.val,
      by rw [s19.other 0 (by decide), s18.regs, s17.regs, s16.regs, s15.regs, s14.regs, s13.regs, hrax13],
      fun j hc j4 => by
        have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have j8 : j ≠ 8 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rw [s19.other j j4, s18.regs, s17.regs, s16.regs, s15.regs, s14.regs, s13.regs, s12.other j j0, hkeep12 j j0 j8],
      Flow.plain (stAll.trans s19.still)⟩

theorem sys_fcntl_getfd (o : Ordinary r) (h : Reached r k root 0x202ec0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hcmd : reg (stage r k) 2 = 1)
    (hof : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128) :
    SyscallResult r k (k + 23) root ret sp
      (if (fdFlags (r.state k).cpu.external slot fd &&& 3#8) ≠ 0#8 then 1 else 0) (fun _ => False) := by
  have hfdB := fdAddr_bounds slot fd; have hflB := fdFlagsAddr_val slot fd
  obtain ⟨hd12, _, hkeep12, st12⟩ := sys_fcntl_validate_le31 o h live hproc hfd
  rw [ite_eq_left hof] at hd12
  have s12 := mov64Imm32Step o hd12 0x48 0xc0 (by decide) rfl rfl 0xffffffea#32 b202ef2
  obtain ⟨s13, hf13⟩ := cmp64Imm8Step o s12.dest 0x48 0xfa 0x01 (by decide) rfl rfl b202ef9
  have hcmd13 : reg (stage r (k + 13)) 2 = 1 := (s12.other 2 (by decide)).trans ((hkeep12 2 (by decide) (by decide)).trans hcmd)
  have hjg14 : cc (stage r (k + 14)) 15 = false := by
    rw [cc, hf13]; change condHolds 15 (cmpSpec (reg (stage r (k + 13)) 2) 1#64) = false
    rw [hcmd13, cmpSpec_jg]; decide
  have s14 := cond8 o s13.dest 15 0x19 false hjg14 b202efd (by decide)
  obtain ⟨s15, hzf16, _⟩ := test64SelfStep o s14.dest 0x48 0xd2 (by decide) rfl rfl b202eff
  have hzf16' : cc (stage r (k + 16)) 4 = false := by
    rw [hzf16]; change decide (reg (stage r (k + 15)) 2 = 0) = false; rw [s14.regs, s13.regs, hcmd13]; decide
  have s16 := cond8 o s15.dest 4 0x23 false hzf16' b202f02 (by decide)
  obtain ⟨s17, hf17⟩ := cmp64Imm8Step o s16.dest 0x48 0xfa 0x01 (by decide) rfl rfl b202f04
  have hne18 : cc (stage r (k + 18)) 5 = false := by
    rw [cc, hf17, condHolds_5, cmpSpec_ZF]; change (!(reg (stage r (k + 17)) 2 == 1#64)) = false
    rw [s16.regs, s15.regs, s14.regs, s13.regs, hcmd13]; decide
  have s18 := cond8 o s17.dest 5 0xe7 false hne18 b202f08 (by decide)
  have s19 := xor32SelfStep o s18.dest 0xc0 rfl rfl b202f0a
  have hrax20 : reg (stage r (k + 20)) 0 = 0 := s19.val
  have st0_20 : Still r k (k + 20) :=
    (((((st12.trans s12.still).trans (s13.still.trans s14.still)).trans (s15.still.trans s16.still)).trans s17.still).trans s18.still).trans s19.still
  have live20 : LiveTables (r.state (k + 20)).cpu.external := live.flow (P := fun _ => False) (.plain st0_20)
  have eq20 : (AddrMode.sib 7 (some 6) 2 (.d32 0x30a)).addr (stage r (k + 20)) (0x202f0c + num (3 + 5)) = fdFlagsAddr slot fd := by
    change reg (stage r (k + 20)) 7 + (reg (stage r (k + 20)) 6 <<< 2) + (0x30a#32).signExtend 64 = fdFlagsAddr slot fd
    rw [s19.other 7 (by decide), s18.regs, s17.regs, s16.regs, s15.regs, s14.regs, s13.regs, s12.other 7 (by decide),
      hkeep12 7 (by decide) (by decide), hproc,
      s19.other 6 (by decide), s18.regs, s17.regs, s16.regs, s15.regs, s14.regs, s13.regs, s12.other 6 (by decide),
      hkeep12 6 (by decide) (by decide), hfd]
    exact fdFlags_sib_addr slot fd
  obtain ⟨s20, hzf21⟩ := testMem8Imm8Step o s19.dest (.sib 7 (some 6) 2 (.d32 0x30a)) (by decide) rfl rfl 3 b202f0c eq20
    (live20.backed (by omega) (by omega))
  have hne21 : cc (stage r (k + 21)) 5 = decide ((fdFlags (r.state k).cpu.external slot fd &&& 3#8) ≠ 0#8) := by
    rw [cc, condHolds_5, ← condHolds_4, ← cc, hzf21]
    change (!(decide ((fdFlags (r.state (k + 20)).cpu.external slot fd &&& 3#8) = 0#8))) = _
    rw [(fdReadPreserved_still st0_20 slot fd).2]
    by_cases h0 : (fdFlags (r.state k).cpu.external slot fd &&& 3#8) = 0#8
    · rw [decide_eq_true h0, decide_eq_false (not_not_intro h0)]; rfl
    · rw [decide_eq_false h0, decide_eq_true h0]; rfl
  have s21 := setccStep o s20.dest 5 0xc0 rfl (by decide) _ hne21 b202f14
  have hrax22 : reg (stage r (k + 22)) 0 =
      if (fdFlags (r.state k).cpu.external slot fd &&& 3#8) ≠ 0#8 then 1 else 0 := by
    have hv : reg (stage r (k + 22)) 0 =
        mergeGPR 8 (if decide ((fdFlags (r.state k).cpu.external slot fd &&& 3#8) ≠ 0#8) then 1#8 else 0#8) (reg (stage r (k + 21)) 0) := s21.val
    rw [hv, s20.regs, hrax20]
    by_cases hm : (fdFlags (r.state k).cpu.external slot fd &&& 3#8) ≠ 0#8
    · rw [decide_eq_true hm, ite_eq_left hm]; decide
    · rw [decide_eq_false hm, ite_eq_right hm]; decide
  have st0_22 : Still r k (k + 22) := (st0_20.trans s20.still).trans s21.still
  have s22 := leave o s21.dest
    (by rw [s21.other 4 (by decide), s20.regs, s19.other 4 (by decide), s18.regs, s17.regs, s16.regs, s15.regs,
          s14.regs, s13.regs, s12.other 4 (by decide), hkeep12 4 (by decide) (by decide), hsp])
    (hret.move st0_22.frame) hlow b202f17
  refine ⟨s22.dest, s22.val, (s22.other 0 (by decide)).trans hrax22, fun j hc j4 => by
    have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have j8 : j ≠ 8 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [s22.other j j4, s21.other j j0, s20.regs, s19.other j j0, s18.regs, s17.regs, s16.regs, s15.regs,
      s14.regs, s13.regs, s12.other j j0, hkeep12 j j0 j8],
    Flow.plain (st0_22.trans s22.still)⟩

theorem sys_fcntl_setfd (o : Ordinary r) (h : Reached r k root 0x202ec0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hcmd : reg (stage r k) 2 = 2)
    (hof : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128) :
    let m0 := (r.state k).cpu.external
    let m' := (r.state (k + 24)).cpu.external
    SyscallResult r k (k + 24) root ret sp 0 (FdSlotBytes slot fd) ∧
    fdOfile m' slot fd = fdOfile m0 slot fd ∧
    fdFlags m' slot fd = ((reg (stage r k) 1).setWidth 8 &&& 1#8 ||| (fdFlags m0 slot fd &&& 2#8)) ∧
    (fdFlags m' slot fd &&& 2#8) = (fdFlags m0 slot fd &&& 2#8) ∧
    (∀ s' j', (s' ≠ slot ∨ j' ≠ fd) →
      fdOfile m' s' j' = fdOfile m0 s' j' ∧ fdFlags m' s' j' = fdFlags m0 s' j') := by
  have hfdB := fdAddr_bounds slot fd; have hflB := fdFlagsAddr_val slot fd
  obtain ⟨hd12, _, hkeep12, st12⟩ := sys_fcntl_validate_le31 o h live hproc hfd
  rw [ite_eq_left hof] at hd12
  have s12 := mov64Imm32Step o hd12 0x48 0xc0 (by decide) rfl rfl 0xffffffea#32 b202ef2
  obtain ⟨s13, hf13⟩ := cmp64Imm8Step o s12.dest 0x48 0xfa 0x01 (by decide) rfl rfl b202ef9
  have hcmd13 : reg (stage r (k + 13)) 2 = 2 := (s12.other 2 (by decide)).trans ((hkeep12 2 (by decide) (by decide)).trans hcmd)
  have hjg14 : cc (stage r (k + 14)) 15 = true := by
    rw [cc, hf13]; change condHolds 15 (cmpSpec (reg (stage r (k + 13)) 2) 1#64) = true
    rw [hcmd13, cmpSpec_jg]; decide
  have s14 := cond8 o s13.dest 15 0x19 true hjg14 b202efd (by decide)
  obtain ⟨s15, hf15⟩ := cmp64Imm8Step o s14.dest 0x48 0xfa 0x02 (by decide) rfl rfl b202f18
  have hzf16 : cc (stage r (k + 16)) 4 = true := by
    rw [cc, hf15]; change (cmpSpec (reg (stage r (k + 15)) 2) 2#64).ZF = true
    rw [s14.regs, s13.regs, hcmd13, cmpSpec_ZF]; decide
  have s16 := cond8 o s15.dest 4 0x2e true hzf16 b202f1c (by decide)
  have st0_17 : Still r k (k + 17) :=
    ((st12.trans s12.still).trans (s13.still.trans s14.still)).trans (s15.still.trans s16.still)
  have keep17 : ∀ j, j ≠ 0 → j ≠ 8 → reg (stage r (k + 17)) j = reg (stage r k) j := fun j j0 j8 => by
    rw [s16.regs, s15.regs, s14.regs, s13.regs, s12.other j j0, hkeep12 j j0 j8]
  have live17 : LiveTables (r.state (k + 17)).cpu.external := live.flow (P := fun _ => False) (.plain st0_17)
  have eq17 : (AddrMode.sib 7 (some 6) 2 (.d32 0x30a)).addr (stage r (k + 17)) (0x202f4c + num (3 + 5)) = fdFlagsAddr slot fd := by
    change reg (stage r (k + 17)) 7 + (reg (stage r (k + 17)) 6 <<< 2) + (0x30a#32).signExtend 64 = fdFlagsAddr slot fd
    rw [keep17 7 (by decide) (by decide), hproc, keep17 6 (by decide) (by decide), hfd]
    exact fdFlags_sib_addr slot fd
  have s17 := movzblStep o s16.dest 0 (.sib 7 (some 6) 2 (.d32 0x30a)) (by decide) rfl rfl b202f4c eq17
    (live17.backed (by omega) (by omega))
  have hal18 : (reg (stage r (k + 18)) 0).setWidth 8 = fdFlags (r.state k).cpu.external slot fd := by
    have hv : reg (stage r (k + 18)) 0 = (memLoad (r.state (k + 17)).cpu.external (fdFlagsAddr slot fd) 8).setWidth 64 := s17.val
    rw [hv, BitVec.setWidth_setWidth (by decide), BitVec.setWidth_eq]
    exact (fdReadPreserved_still st0_17 slot fd).2
  have s18 := andAlImm8Step o s17.dest 2#8 b202f54
  have hal19 : (reg (stage r (k + 19)) 0).setWidth 8 = (fdFlags (r.state k).cpu.external slot fd &&& 2#8) := by
    have hv : reg (stage r (k + 19)) 0 = mergeGPR 8 ((reg (stage r (k + 18)) 0).setWidth 8 &&& 2#8) (reg (stage r (k + 18)) 0) := s18.val
    rw [hv, setWidth8_mergeGPR8, hal18]
  have s19 := and8Imm8Step o s18.dest 0xe1 1#8 rfl rfl (by decide) b202f56
  have hcl20 : (reg (stage r (k + 20)) 1).setWidth 8 = ((reg (stage r k) 1).setWidth 8 &&& 1#8) := by
    have hv : reg (stage r (k + 20)) 1 = mergeGPR 8 ((reg (stage r (k + 19)) 1).setWidth 8 &&& 1#8) (reg (stage r (k + 19)) 1) := s19.val
    rw [hv, setWidth8_mergeGPR8, s18.other 1 (by decide), s17.other 1 (by decide), keep17 1 (by decide) (by decide)]
  have s20 := or8RRStep o s19.dest 0xc1 rfl (by decide) (by decide) b202f59
  have hcl21 : (reg (stage r (k + 21)) 1).setWidth 8 =
      ((reg (stage r k) 1).setWidth 8 &&& 1#8 ||| (fdFlags (r.state k).cpu.external slot fd &&& 2#8)) := by
    have hv : reg (stage r (k + 21)) 1 =
        mergeGPR 8 ((reg (stage r (k + 20)) 1).setWidth 8 ||| (reg (stage r (k + 20)) 0).setWidth 8) (reg (stage r (k + 20)) 1) := s20.val
    rw [hv, setWidth8_mergeGPR8, hcl20, s19.other 0 (by decide), hal19]
  have st0_21 : Still r k (k + 21) := (((st0_17.trans s17.still).trans s18.still).trans s19.still).trans s20.still
  have live21 : LiveTables (r.state (k + 21)).cpu.external := live.flow (P := fun _ => False) (.plain st0_21)
  have eq21 : (AddrMode.sib 7 (some 6) 2 (.d32 0x30a)).addr (stage r (k + 21)) (0x202f5b + num (2 + 5)) = fdFlagsAddr slot fd := by
    change reg (stage r (k + 21)) 7 + (reg (stage r (k + 21)) 6 <<< 2) + (0x30a#32).signExtend 64 = fdFlagsAddr slot fd
    rw [s20.other 7 (by decide), s19.other 7 (by decide), s18.other 7 (by decide), s17.other 7 (by decide),
      keep17 7 (by decide) (by decide), hproc,
      s20.other 6 (by decide), s19.other 6 (by decide), s18.other 6 (by decide), s17.other 6 (by decide),
      keep17 6 (by decide) (by decide), hfd]
    exact fdFlags_sib_addr slot fd
  obtain ⟨hr22, hregs22, hflow22, hafter22⟩ := store8Step (P := FdSlotBytes slot fd) o s20.dest 1 (by decide)
    (.sib 7 (some 6) 2 (.d32 0x30a)) (by decide) rfl rfl b202f5b eq21
    (live21.writable (by omega) (by omega)) (by omega) (fun j hj => by
      rw [fdFlagsAddr_eq]; exact fdSlotStoreMask slot fd 2 1 (by decide) j hj)
  have s22 := xor32SelfStep o hr22 0xc0 rfl rfl b202f62
  have fl0_23 : Flow r k (k + 23) (FdSlotBytes slot fd) := ((Flow.plain st0_21).trans hflow22).trans (.plain s22.still)
  have hret23 : Contains (r.state (k + 23)).cpu.external sp ret :=
    flowContains fl0_23 hret fun j hj hfs => by
      have := hret.lo; have := hret.hi; have := small_add (a := sp) (i := j) (by omega)
      unfold FdSlotBytes RangeMask at hfs; omega
  have s23 := leave o s22.dest
    (by rw [s22.other 4 (by decide), hregs22 4, s20.other 4 (by decide), s19.other 4 (by decide),
          s18.other 4 (by decide), s17.other 4 (by decide), keep17 4 (by decide) (by decide), hsp])
    hret23 hlow b202f64
  have st22_24 : Still r (k + 22) (k + 24) := s22.still.trans s23.still
  have flAll : Flow r k (k + 24) (FdSlotBytes slot fd) := fl0_23.trans (.plain s23.still)
  have hnewFlags : fdFlags (r.state (k + 24)).cpu.external slot fd =
      ((reg (stage r k) 1).setWidth 8 &&& 1#8 ||| (fdFlags (r.state k).cpu.external slot fd &&& 2#8)) := by
    rw [(fdReadPreserved_still st22_24 slot fd).2]
    unfold fdFlags
    rw [memLoad_after_store_self hafter22 (by omega) (by decide) (by decide)]
    exact hcl21
  have hbit1 : ∀ a b : BitVec 8, ((a &&& 1#8 ||| b &&& 2#8) &&& 2#8) = (b &&& 2#8) := by
    intro a b; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    have h12 : ((1#8).getLsbD i && (2#8).getLsbD i) = false := by
      have hf : ∀ j : Fin 8, ((1#8).getLsbD j.val && (2#8).getLsbD j.val) = false := by decide
      exact hf ⟨i, hi⟩
    cases h2 : (2#8).getLsbD i
    · simp
    · have h1 : (1#8).getLsbD i = false := by rw [h2, Bool.and_true] at h12; exact h12
      simp [h1]
  dsimp only
  refine ⟨⟨s23.dest, s23.val, (s23.other 0 (by decide)).trans s22.val, fun j hc j4 => by
    have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have j1 : j ≠ 1 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have j8 : j ≠ 8 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [s23.other j j4, s22.other j j0, hregs22 j, s20.other j j1, s19.other j j1, s18.other j j0,
      s17.other j j0, keep17 j j0 j8], flAll⟩, ?_, hnewFlags, ?_, ?_⟩
  · rw [(fdReadPreserved_still st22_24 slot fd).1]
    unfold fdOfile
    rw [memLoad_after_store_disjoint 16 hafter22 (by omega) (by omega) (.inl (by omega))]
    exact (fdReadPreserved_still st0_21 slot fd).1
  · rw [hnewFlags]; exact hbit1 _ _
  · intro s' j' hne
    exact fdReadPreserved_otherFd (s2 := s') (f2 := j') (hne.elim (fun h => .inl h.symm) (fun h => .inr h.symm)) flAll

private theorem sys_fcntl_to_dupfd (o : Ordinary r) (h : Reached r k root 0x202ec0)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hof : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128)
    (hcmd : reg (stage r k) 2 = 0 ∨ reg (stage r k) 2 = 0x406) :
    ∃ l,
      Reached r l root 0x202f27 ∧
      reg (stage r l) 0 = 0xffffffffffffffea ∧
      (∀ j, j ≠ 0 → j ≠ 8 → reg (stage r l) j = reg (stage r k) j) ∧
      Still r k l := by
  obtain ⟨hd12, _, hkeep12, st12⟩ := sys_fcntl_validate_le31 o h live hproc hfd
  rw [ite_eq_left hof] at hd12
  have s12 := mov64Imm32Step o hd12 0x48 0xc0 (by decide) rfl rfl 0xffffffea#32 b202ef2
  have hrax13 : reg (stage r (k + 13)) 0 = 0xffffffffffffffea := s12.val
  obtain ⟨s13, hf13⟩ := cmp64Imm8Step o s12.dest 0x48 0xfa 0x01 (by decide) rfl rfl b202ef9
  have hcmd13 : reg (stage r (k + 13)) 2 = reg (stage r k) 2 :=
    (s12.other 2 (by decide)).trans (hkeep12 2 (by decide) (by decide))
  rcases hcmd with h0 | h406
  · have hjg14 : cc (stage r (k + 14)) 15 = false := by
      rw [cc, hf13]; change condHolds 15 (cmpSpec (reg (stage r (k + 13)) 2) 1#64) = false
      rw [hcmd13, h0, cmpSpec_jg]; decide
    have s14 := cond8 o s13.dest 15 0x19 false hjg14 b202efd (by decide)
    obtain ⟨s15, hzf16, _⟩ := test64SelfStep o s14.dest 0x48 0xd2 (by decide) rfl rfl b202eff
    have hzf16' : cc (stage r (k + 16)) 4 = true := by
      rw [hzf16]; change decide (reg (stage r (k + 15)) 2 = 0) = true; rw [s14.regs, s13.regs, hcmd13, h0]; decide
    have s16 := cond8 o s15.dest 4 0x23 true hzf16' b202f02 (by decide)
    exact ⟨k + 17, s16.dest, by rw [s16.regs, s15.regs, s14.regs, s13.regs, hrax13],
      fun j j0 j8 => by rw [s16.regs, s15.regs, s14.regs, s13.regs, s12.other j j0, hkeep12 j j0 j8],
      ((st12.trans s12.still).trans (s13.still.trans s14.still)).trans (s15.still.trans s16.still)⟩
  · have hjg14 : cc (stage r (k + 14)) 15 = true := by
      rw [cc, hf13]; change condHolds 15 (cmpSpec (reg (stage r (k + 13)) 2) 1#64) = true
      rw [hcmd13, h406, cmpSpec_jg]; decide
    have s14 := cond8 o s13.dest 15 0x19 true hjg14 b202efd (by decide)
    obtain ⟨s15, hf15⟩ := cmp64Imm8Step o s14.dest 0x48 0xfa 0x02 (by decide) rfl rfl b202f18
    have hzf16 : cc (stage r (k + 16)) 4 = false := by
      rw [cc, hf15]; change (cmpSpec (reg (stage r (k + 15)) 2) 2#64).ZF = false
      rw [s14.regs, s13.regs, hcmd13, h406, cmpSpec_ZF]; decide
    have s16 := cond8 o s15.dest 4 0x2e false hzf16 b202f1c (by decide)
    obtain ⟨s17, hf17⟩ := cmp64Imm32Step o s16.dest 0x48 0xfa 0x406#32 (by decide) rfl rfl b202f1e
    have hne18 : cc (stage r (k + 18)) 5 = false := by
      rw [cc, hf17, condHolds_5, cmpSpec_ZF]; change (!(reg (stage r (k + 17)) 2 == 0x406#64)) = false
      rw [s16.regs, s15.regs, s14.regs, s13.regs, hcmd13, h406]; decide
    have s18 := cond8 o s17.dest 5 0xca false hne18 b202f25 (by decide)
    exact ⟨k + 19, s18.dest, by rw [s18.regs, s17.regs, s16.regs, s15.regs, s14.regs, s13.regs, hrax13],
      fun j j0 j8 => by rw [s18.regs, s17.regs, s16.regs, s15.regs, s14.regs, s13.regs, s12.other j j0, hkeep12 j j0 j8],
      ((((st12.trans s12.still).trans (s13.still.trans s14.still)).trans (s15.still.trans s16.still)).trans s17.still).trans s18.still⟩

theorem sys_fcntl_dupfd_einval (o : Ordinary r) (h : Reached r k root 0x202ec0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hof : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128)
    (hcmd : reg (stage r k) 2 = 0 ∨ reg (stage r k) 2 = 0x406)
    (hgt : 31 < (reg (stage r k) 1).toNat) :
    ∃ l, SyscallResult r k l root ret sp 0xffffffffffffffea (fun _ => False) := by
  obtain ⟨u, hu, hraxU, hkeepU, stU⟩ := sys_fcntl_to_dupfd o h live hproc hfd hof hcmd
  obtain ⟨s0, hf0⟩ := cmp64Imm8Step o hu 0x48 0xf9 0x1f (by decide) rfl rfl b202f27
  have hja1 : cc (stage r (u + 1)) 7 = true := by
    rw [cc, hf0]; change condHolds 7 (cmpSpec (reg (stage r u) 1) 31#64) = true
    rw [hkeepU 1 (by decide) (by decide), cmpSpec_ja]; exact decide_eq_true (by change 31 < _; exact hgt)
  have s1 := cond8 o s0.dest 7 0xc4 true hja1 b202f2b (by decide)
  have stAll : Still r k (u + 2) := (stU.trans s0.still).trans s1.still
  have s2 := leave o s1.dest (by rw [s1.regs, s0.regs, hkeepU 4 (by decide) (by decide), hsp])
    (hret.move stAll.frame) hlow b202ef1
  refine ⟨u + 3, s2.dest, s2.val, by rw [s2.other 0 (by decide), s1.regs, s0.regs, hraxU], fun j hc j4 => by
    have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have j8 : j ≠ 8 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [s2.other j j4, s1.regs, s0.regs, hkeepU j j0 j8], Flow.plain (stAll.trans s2.still)⟩

private theorem sys_fcntl_scan_loop (o : Ordinary r) {slot : Fin 16} :
    ∀ (n i : Nat) (_hi : i + (n + 1) = 32) (k : Nat),
      Reached r k root 0x202f30 →
      reg (stage r k) 7 = Roles.procAddr slot →
      reg (stage r k) 1 = num i →
      LiveTables (r.state k).cpu.external →
      ∃ l,
        Still r k l ∧
        (∀ j, j ≠ 1 → reg (stage r l) j = reg (stage r k) j) ∧
        ((∃ dst : Fin 32, i ≤ dst.val ∧ fdOfile (r.state k).cpu.external slot dst = 0 ∧
            (∀ j : Fin 32, i ≤ j.val → j.val < dst.val → fdOfile (r.state k).cpu.external slot j ≠ 0) ∧
            Reached r l root 0x202f65 ∧ reg (stage r l) 1 = num dst.val) ∨
         ((∀ j : Fin 32, i ≤ j.val → fdOfile (r.state k).cpu.external slot j ≠ 0) ∧
            Reached r l root 0x202f43)) := by
  intro n
  induction n with
  | zero =>
    intro i hi k h hproc hrcx live
    have hilt : i < 32 := by omega
    have hfdB := fdAddr_bounds slot ⟨i, hilt⟩
    have eq0 : (AddrMode.sib 7 (some 1) 2 (.d32 0x308)).addr (stage r k) (0x202f30 + num (4 + 5)) = fdAddr slot ⟨i, hilt⟩ := by
      change reg (stage r k) 7 + (reg (stage r k) 1 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot ⟨i, hilt⟩
      rw [hproc, hrcx]; exact fd_sib_addr slot ⟨i, hilt⟩
    obtain ⟨s0, hf0⟩ := cmpMem16LowStep o h (.sib 7 (some 1) 2 (.d32 0x308)) (by decide) rfl rfl 0#8 b202f30 eq0
      (live.backed (by omega) (by omega))
    have hzf1 : cc (stage r (k + 1)) 4 = decide (fdOfile (r.state k).cpu.external slot ⟨i, hilt⟩ = 0) := by
      rw [cc, hf0]; change (cmpSpec (memLoad (r.state k).cpu.external (fdAddr slot ⟨i, hilt⟩) 16) 0#16).ZF = _
      rw [cmpSpec_ZF]; unfold fdOfile
      by_cases hz : (memLoad (r.state k).cpu.external (fdAddr slot ⟨i, hilt⟩) 16).toNat = 0
      · rw [decide_eq_true hz, beq_iff_eq.mpr (BitVec.eq_of_toNat_eq hz)]
      · rw [decide_eq_false hz, beq_eq_false_iff_ne.mpr (fun e => hz (congrArg BitVec.toNat e))]
    have s1 := cond8 o s0.dest 4 0x2a (decide (fdOfile (r.state k).cpu.external slot ⟨i, hilt⟩ = 0)) hzf1 b202f39 (by decide)
    by_cases hz : fdOfile (r.state k).cpu.external slot ⟨i, hilt⟩ = 0
    · have hd2 : Reached r (k + 2) root 0x202f65 := by
        have := s1.dest; rw [decide_eq_true hz] at this; exact this
      refine ⟨k + 2, s0.still.trans s1.still, fun j _ => by rw [s1.regs, s0.regs],
        .inl ⟨⟨i, hilt⟩, Nat.le_refl _, hz, fun j hj1 hj2 => by dsimp at hj2; omega, hd2, by rw [s1.regs, s0.regs, hrcx]⟩⟩
    · have hd2 : Reached r (k + 2) root 0x202f3b := by
        have := s1.dest; rw [decide_eq_false hz] at this; exact this
      have s2 := inc64Step o hd2 0x48 0xc1 (by decide) rfl rfl b202f3b
      have hrcx3 : reg (stage r (k + 3)) 1 = 32#64 := s2.val.trans (by
        change reg (stage r (k + 2)) 1 + 1 = 32#64; rw [s1.regs, s0.regs, hrcx, show i = 31 by omega]; decide)
      obtain ⟨s3, hf3⟩ := cmp32Imm8Step o s2.dest 0xf9 0x20 rfl rfl b202f3e
      have hne4 : cc (stage r (k + 4)) 5 = false := by
        rw [cc, hf3, condHolds_5, cmpSpec_ZF]; change (!(lo (stage r (k + 3)) 1 == 32#32)) = false
        unfold lo; rw [hrcx3]; decide
      have s4 := cond8 o s3.dest 5 0xed false hne4 b202f41 (by decide)
      refine ⟨k + 5, (((s0.still.trans s1.still).trans s2.still).trans s3.still).trans s4.still,
        fun j j1 => by rw [s4.regs, s3.regs, s2.other j j1, s1.regs, s0.regs],
        .inr ⟨fun j hge => by have heq : j = ⟨i, hilt⟩ := Fin.ext (by dsimp; have := j.isLt; omega); rwa [heq], s4.dest⟩⟩
  | succ n ih =>
    intro i hi k h hproc hrcx live
    have hilt : i < 32 := by omega
    have hfdB := fdAddr_bounds slot ⟨i, hilt⟩
    have eq0 : (AddrMode.sib 7 (some 1) 2 (.d32 0x308)).addr (stage r k) (0x202f30 + num (4 + 5)) = fdAddr slot ⟨i, hilt⟩ := by
      change reg (stage r k) 7 + (reg (stage r k) 1 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot ⟨i, hilt⟩
      rw [hproc, hrcx]; exact fd_sib_addr slot ⟨i, hilt⟩
    obtain ⟨s0, hf0⟩ := cmpMem16LowStep o h (.sib 7 (some 1) 2 (.d32 0x308)) (by decide) rfl rfl 0#8 b202f30 eq0
      (live.backed (by omega) (by omega))
    have hzf1 : cc (stage r (k + 1)) 4 = decide (fdOfile (r.state k).cpu.external slot ⟨i, hilt⟩ = 0) := by
      rw [cc, hf0]; change (cmpSpec (memLoad (r.state k).cpu.external (fdAddr slot ⟨i, hilt⟩) 16) 0#16).ZF = _
      rw [cmpSpec_ZF]; unfold fdOfile
      by_cases hz : (memLoad (r.state k).cpu.external (fdAddr slot ⟨i, hilt⟩) 16).toNat = 0
      · rw [decide_eq_true hz, beq_iff_eq.mpr (BitVec.eq_of_toNat_eq hz)]
      · rw [decide_eq_false hz, beq_eq_false_iff_ne.mpr (fun e => hz (congrArg BitVec.toNat e))]
    have s1 := cond8 o s0.dest 4 0x2a (decide (fdOfile (r.state k).cpu.external slot ⟨i, hilt⟩ = 0)) hzf1 b202f39 (by decide)
    by_cases hz : fdOfile (r.state k).cpu.external slot ⟨i, hilt⟩ = 0
    · have hd2 : Reached r (k + 2) root 0x202f65 := by
        have := s1.dest; rw [decide_eq_true hz] at this; exact this
      refine ⟨k + 2, s0.still.trans s1.still, fun j _ => by rw [s1.regs, s0.regs],
        .inl ⟨⟨i, hilt⟩, Nat.le_refl _, hz, fun j hj1 hj2 => by dsimp at hj2; omega, hd2, by rw [s1.regs, s0.regs, hrcx]⟩⟩
    · have hd2 : Reached r (k + 2) root 0x202f3b := by
        have := s1.dest; rw [decide_eq_false hz] at this; exact this
      have s2 := inc64Step o hd2 0x48 0xc1 (by decide) rfl rfl b202f3b
      have hrcx3 : reg (stage r (k + 3)) 1 = num (i + 1) := s2.val.trans (by
        change reg (stage r (k + 2)) 1 + 1 = num (i + 1); rw [s1.regs, s0.regs, hrcx]
        apply BitVec.eq_of_toNat_eq; unfold num
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : Word).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
      obtain ⟨s3, hf3⟩ := cmp32Imm8Step o s2.dest 0xf9 0x20 rfl rfl b202f3e
      have hne4 : cc (stage r (k + 4)) 5 = true := by
        rw [cc, hf3, condHolds_5, cmpSpec_ZF]; change (!(lo (stage r (k + 3)) 1 == 32#32)) = true
        unfold lo; rw [hrcx3]
        rw [beq_eq_false_iff_ne.mpr (fun e => by
          have := congrArg BitVec.toNat e; unfold num at this
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
          change i + 1 = 32 at this; omega)]; rfl
      have s4 := cond8 o s3.dest 5 0xed true hne4 b202f41 (by decide)
      have st05 : Still r k (k + 5) := (((s0.still.trans s1.still).trans s2.still).trans s3.still).trans s4.still
      obtain ⟨l, stL, hkeepL, hresL⟩ := ih (i + 1) (by omega) (k + 5) s4.dest
        (by rw [s4.regs, s3.regs, s2.other 7 (by decide), s1.regs, s0.regs, hproc])
        (by rw [s4.regs, s3.regs, hrcx3])
        (live.flow (P := fun _ => False) (.plain st05))
      refine ⟨l, st05.trans stL, fun j j1 => by rw [hkeepL j j1, s4.regs, s3.regs, s2.other j j1, s1.regs, s0.regs], ?_⟩
      rcases hresL with ⟨dst, hge, hdstZ, hmin, hreach, hrcxL⟩ | ⟨hnone, hreach⟩
      · left
        refine ⟨dst, by omega, (fdReadPreserved_still st05 slot dst).1 ▸ hdstZ, ?_, hreach, hrcxL⟩
        intro j hj1 hj2
        by_cases heq : j.val = i
        · have hj : j = ⟨i, hilt⟩ := Fin.ext heq; rwa [hj]
        · exact (fdReadPreserved_still st05 slot j).1 ▸ hmin j (by omega) hj2
      · right
        refine ⟨fun j hge => ?_, hreach⟩
        by_cases heq : j.val = i
        · have hj : j = ⟨i, hilt⟩ := Fin.ext heq; rwa [hj]
        · exact (fdReadPreserved_still st05 slot j).1 ▸ hnone j (by omega)

theorem sys_fcntl_dupfd_emfile (o : Ordinary r) (h : Reached r k root 0x202ec0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external)
    {slot : Fin 16} {fd minfd : Fin 32}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hof : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128)
    (hcmd : reg (stage r k) 2 = 0 ∨ reg (stage r k) 2 = 0x406)
    (hmin : reg (stage r k) 1 = num minfd.val)
    (hfull : ∀ j : Fin 32, minfd.val ≤ j.val → fdOfile (r.state k).cpu.external slot j ≠ 0) :
    ∃ l, SyscallResult r k l root ret sp 0xffffffffffffffe8 (fun _ => False) := by
  have hmLt := minfd.isLt
  obtain ⟨u, hu, _, hkeepU, stU⟩ := sys_fcntl_to_dupfd o h live hproc hfd hof hcmd
  obtain ⟨s0, hf0⟩ := cmp64Imm8Step o hu 0x48 0xf9 0x1f (by decide) rfl rfl b202f27
  have hja1 : cc (stage r (u + 1)) 7 = false := by
    rw [cc, hf0]; change condHolds 7 (cmpSpec (reg (stage r u) 1) 31#64) = false
    rw [hkeepU 1 (by decide) (by decide), hmin, cmpSpec_ja]
    have hn : (num minfd.val).toNat = minfd.val := by unfold num; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by change ¬ (31 < (num minfd.val).toNat); omega)
  have s1 := cond8 o s0.dest 7 0xc4 false hja1 b202f2b (by decide)
  have s2 := nop3Step o s1.dest b202f2d
  have st0_3 : Still r k (u + 3) := ((stU.trans s0.still).trans s1.still).trans s2.still
  obtain ⟨v, stV, hkeepV, hresV⟩ := sys_fcntl_scan_loop o (31 - minfd.val) minfd.val (by omega) (u + 3) s2.dest
    (by rw [s2.regs, s1.regs, s0.regs, hkeepU 7 (by decide) (by decide), hproc])
    (by rw [s2.regs, s1.regs, s0.regs, hkeepU 1 (by decide) (by decide), hmin])
    (live.flow (P := fun _ => False) (.plain st0_3))
  have hv53 : Reached r v root 0x202f43 := by
    rcases hresV with ⟨dst, hge, hdz, _, _, _⟩ | ⟨_, hr⟩
    · exact absurd ((fdReadPreserved_still st0_3 slot dst).1 ▸ hdz) (hfull dst hge)
    · exact hr
  have e0 := mov64Imm32Step o hv53 0x48 0xc0 (by decide) rfl rfl 0xffffffe8#32 b202f43
  have hraxE1 : reg (stage r (v + 1)) 0 = 0xffffffffffffffe8 := e0.val
  have e1 := jump8 o e0.dest 0x1c b202f4a (by decide)
  obtain ⟨e2, _, hsfE3⟩ := test64SelfStep o e1.dest 0x48 0xc0 (by decide) rfl rfl b202f68
  have hsfE3' : cc (stage r (v + 3)) 8 = true := by
    rw [hsfE3]; change (reg (stage r (v + 2)) 0).msb = true; rw [e1.regs, hraxE1]; decide
  have e3 := cond8 o e2.dest 8 0x84 true hsfE3' b202f6b (by decide)
  have stAll : Still r k (v + 4) := (st0_3.trans stV).trans (((e0.still.trans e1.still).trans e2.still).trans e3.still)
  have e4 := leave o e3.dest
    (by rw [e3.regs, e2.regs, e1.regs, e0.other 4 (by decide), hkeepV 4 (by decide),
          s2.regs, s1.regs, s0.regs, hkeepU 4 (by decide) (by decide), hsp])
    (hret.move stAll.frame) hlow b202ef1
  refine ⟨v + 5, e4.dest, e4.val, by rw [e4.other 0 (by decide), e3.regs, e2.regs, e1.regs, hraxE1], fun j hc j4 => by
    have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have j1 : j ≠ 1 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have j8 : j ≠ 8 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [e4.other j j4, e3.regs, e2.regs, e1.regs, e0.other j j0, hkeepV j j1,
      s2.regs, s1.regs, s0.regs, hkeepU j j0 j8], Flow.plain (stAll.trans e4.still)⟩

theorem sys_fcntl_dupfd_ok (o : Ordinary r) (h : Reached r k root 0x202ec0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp 7) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external)
    {slot : Fin 16} {fd minfd : Fin 32} {oldIdx : Fin 128}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hof : fdOfile (r.state k).cpu.external slot fd = oldIdx.val + 1)
    (hcmd : reg (stage r k) 2 = 0 ∨ reg (stage r k) 2 = 0x406)
    (hmin : reg (stage r k) 1 = num minfd.val)
    (hfree : ∃ dst : Fin 32, minfd.val ≤ dst.val ∧ fdOfile (r.state k).cpu.external slot dst = 0) :
    ∃ (l : Nat) (dst : Fin 32),
      minfd.val ≤ dst.val ∧
      fdOfile (r.state k).cpu.external slot dst = 0 ∧
      (∀ j : Fin 32, minfd.val ≤ j.val → j.val < dst.val → fdOfile (r.state k).cpu.external slot j ≠ 0) ∧
      SyscallResult r k l root ret sp (num dst.val)
        (fun x => StackPart sp x ∨ FdSlotBytes slot dst x ∨ OfileBytes oldIdx x) ∧
      ofileRefs (r.state l).cpu.external oldIdx = ofileRefs (r.state k).cpu.external oldIdx + 1 ∧
      fdOfile (r.state l).cpu.external slot dst = oldIdx.val + 1 ∧
      fdFlags (r.state l).cpu.external slot dst =
        ((fdFlags (r.state k).cpu.external slot fd &&& 2#8) ||| (if reg (stage r k) 2 = 0x406 then 1#8 else 0#8)) ∧
      (fdFlags (r.state l).cpu.external slot dst &&& 2#8) = (fdFlags (r.state k).cpu.external slot fd &&& 2#8) ∧
      (∀ s' j', (s' ≠ slot ∨ j' ≠ dst) →
        fdOfile (r.state l).cpu.external s' j' = fdOfile (r.state k).cpu.external s' j' ∧
        fdFlags (r.state l).cpu.external s' j' = fdFlags (r.state k).cpu.external s' j') ∧
      (∀ e : Harness.Pipe, ∀ j, k ≤ j → j < l → Stationary r j e) := by
  have hi := oldIdx.isLt; have hmLt := minfd.isLt; have hfLt := fd.isLt
  have hfdB := fdAddr_bounds slot fd; have hflB := fdFlagsAddr_val slot fd
  have hidxB := ofileAddr_bounds oldIdx
  have c1 := sub8Bound hspace.fst; have c2 := sub8Bound hspace.rest.fst
  have c3 := sub8Bound hspace.rest.rest.fst; have c4 := sub8Bound hspace.rest.rest.rest.fst
  have c5 := sub8Bound hspace.rest.rest.rest.rest.fst
  have c6 := sub8Bound hspace.rest.rest.rest.rest.rest.fst
  have c7 := sub8Bound hspace.rest.rest.rest.rest.rest.rest.fst
  have hlo7 := hspace.rest.rest.rest.rest.rest.rest.fst.lo; have hhi := hret.hi
  have hsp_lo : 0x1200000 + 56 ≤ sp.toNat := by omega
  obtain ⟨u, hu, _, hkeepU, stU⟩ := sys_fcntl_to_dupfd o h live hproc hfd (by omega) hcmd
  obtain ⟨s0, hf0⟩ := cmp64Imm8Step o hu 0x48 0xf9 0x1f (by decide) rfl rfl b202f27
  have hja1 : cc (stage r (u + 1)) 7 = false := by
    rw [cc, hf0]; change condHolds 7 (cmpSpec (reg (stage r u) 1) 31#64) = false
    rw [hkeepU 1 (by decide) (by decide), hmin, cmpSpec_ja]
    have hn : (num minfd.val).toNat = minfd.val := by unfold num; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by change ¬ (31 < (num minfd.val).toNat); omega)
  have s1 := cond8 o s0.dest 7 0xc4 false hja1 b202f2b (by decide)
  have s2 := nop3Step o s1.dest b202f2d
  have st0_3 : Still r k (u + 3) := ((stU.trans s0.still).trans s1.still).trans s2.still
  obtain ⟨v, stV, hkeepV, hresV⟩ := sys_fcntl_scan_loop o (31 - minfd.val) minfd.val (by omega) (u + 3) s2.dest
    (by rw [s2.regs, s1.regs, s0.regs, hkeepU 7 (by decide) (by decide), hproc])
    (by rw [s2.regs, s1.regs, s0.regs, hkeepU 1 (by decide) (by decide), hmin])
    (live.flow (P := fun _ => False) (.plain st0_3))
  have hex : ∃ dst : Fin 32, minfd.val ≤ dst.val ∧ fdOfile (r.state k).cpu.external slot dst = 0 ∧
      (∀ j : Fin 32, minfd.val ≤ j.val → j.val < dst.val → fdOfile (r.state k).cpu.external slot j ≠ 0) ∧
      Reached r v root 0x202f65 ∧ reg (stage r v) 1 = num dst.val := by
    rcases hresV with ⟨dst, hge, hdz, hmin', hreach, hrcxV⟩ | ⟨hnone, _⟩
    · refine ⟨dst, hge, (fdReadPreserved_still st0_3 slot dst).1 ▸ hdz,
        fun j hj1 hj2 => (fdReadPreserved_still st0_3 slot j).1 ▸ hmin' j hj1 hj2, hreach, hrcxV⟩
    · obtain ⟨dst0, hge0, hdz0⟩ := hfree
      exact absurd ((fdReadPreserved_still st0_3 slot dst0).1.trans hdz0) (hnone dst0 hge0)
  obtain ⟨dst, hdstGe, hdstZero, hdstMin, hv75, hrcxV⟩ := hex
  have hdstLt := dst.isLt; have hdstB := fdAddr_bounds slot dst; have hdstFlB := fdFlagsAddr_val slot dst
  have t0 := mov64RRStep o hv75 0x48 0xc8 (by decide) rfl b202f65
  have hraxT1 : reg (stage r (v + 1)) 0 = num dst.val := t0.val.trans hrcxV
  obtain ⟨t1, _, hsfT2⟩ := test64SelfStep o t0.dest 0x48 0xc0 (by decide) rfl rfl b202f68
  have hsfT2' : cc (stage r (v + 2)) 8 = false := by
    rw [hsfT2]; change (reg (stage r (v + 1)) 0).msb = false; rw [hraxT1]
    rw [BitVec.msb_eq_decide]; unfold num
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact decide_eq_false (by omega)
  have t2 := cond8 o t1.dest 8 0x84 false hsfT2' b202f6b (by decide)
  have st0_T3 : Still r k (v + 3) := (st0_3.trans stV).trans ((t0.still.trans t1.still).trans t2.still)
  have keepT3 : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 8 → reg (stage r (v + 3)) j = reg (stage r k) j := fun j j0 j1 j8 => by
    rw [t2.regs, t1.regs, t0.other j j0, hkeepV j j1, s2.regs, s1.regs, s0.regs, hkeepU j j0 j8]
  have hspT3 : reg (stage r (v + 3)) 4 = sp := (keepT3 4 (by decide) (by decide) (by decide)).trans hsp
  have hraxT3 : reg (stage r (v + 3)) 0 = num dst.val := by rw [t2.regs, t1.regs, hraxT1]
  have stk0 : Stack r (v + 3) 7 [ret] :=
    ⟨by rw [hspT3]; exact flowSpace (P := fun _ => False) (Flow.plain st0_T3) hspace,
     by rw [hspT3]; exact hret.move st0_T3.frame, True.intro⟩
  have hdT3 : Reached r (v + 3) root 0x202f6d := t2.dest
  have p0 := push o hdT3 rfl stk0.free.fst 0x55 (by unfold PushOpcode; decide) b202f6d
  have stk1 := stk0.push p0
  have flP0 : Flow r (v + 3) (v + 4) (StackPart sp) := pushFlow p0 (by rw [hspT3]; exact Nat.le_refl _)
  have le4 : (reg (stage r (v + 4)) 4).toNat ≤ sp.toNat := by rw [p0.ptr, hspT3]; exact sub8_le (hspace.fst.transport st0_T3.frame) (Nat.le_refl _)
  have hdT4 : Reached r (v + 4) root 0x202f6e := p0.dest
  have p1 := mov64RRStep o hdT4 0x48 0xe5 (by decide) rfl b202f6e
  have stk2 := stk1.still p1.still (p1.other 4 (by decide))
  have le5 : (reg (stage r (v + 5)) 4).toNat ≤ sp.toNat := by rw [p1.other 4 (by decide)]; exact le4
  have hdT5 : Reached r (v + 5) root 0x202f71 := p1.dest
  have p2 := pushHi o hdT5 rfl stk2.free.fst 0x57 (by unfold PushOpcode; decide) b202f71
  have stk3 := stk2.push p2
  have flP2 : Flow r (v + 5) (v + 6) (StackPart sp) := pushFlow p2 le5
  have le6 : (reg (stage r (v + 6)) 4).toNat ≤ sp.toNat := by rw [p2.ptr]; exact sub8_le stk2.free.fst le5
  have hdT6 : Reached r (v + 6) root 0x202f73 := p2.dest
  have p3 := pushHi o hdT6 rfl stk3.free.fst 0x56 (by unfold PushOpcode; decide) b202f73
  have stk4 := stk3.push p3
  have flP3 : Flow r (v + 6) (v + 7) (StackPart sp) := pushFlow p3 le6
  have le7 : (reg (stage r (v + 7)) 4).toNat ≤ sp.toNat := by rw [p3.ptr]; exact sub8_le stk3.free.fst le6
  have hdT7 : Reached r (v + 7) root 0x202f75 := p3.dest
  have p4 := pushHi o hdT7 rfl stk4.free.fst 0x55 (by unfold PushOpcode; decide) b202f75
  have stk5 := stk4.push p4
  have flP4 : Flow r (v + 7) (v + 8) (StackPart sp) := pushFlow p4 le7
  have le8 : (reg (stage r (v + 8)) 4).toNat ≤ sp.toNat := by rw [p4.ptr]; exact sub8_le stk4.free.fst le7
  have hdT8 : Reached r (v + 8) root 0x202f77 := p4.dest
  have p5 := pushHi o hdT8 rfl stk5.free.fst 0x54 (by unfold PushOpcode; decide) b202f77
  have stk6 := stk5.push p5
  have flP5 : Flow r (v + 8) (v + 9) (StackPart sp) := pushFlow p5 le8
  have le9 : (reg (stage r (v + 9)) 4).toNat ≤ sp.toNat := by rw [p5.ptr]; exact sub8_le stk5.free.fst le8
  have hdT9 : Reached r (v + 9) root 0x202f79 := p5.dest
  have p6 := push o hdT9 rfl stk6.free.fst 0x53 (by unfold PushOpcode; decide) b202f79
  have stk7 := stk6.push p6
  have flP6 : Flow r (v + 9) (v + 10) (StackPart sp) := pushFlow p6 le9
  have le10 : (reg (stage r (v + 10)) 4).toNat ≤ sp.toNat := by rw [p6.ptr]; exact sub8_le stk6.free.fst le9
  have hdT10 : Reached r (v + 10) root 0x202f7a := p6.dest
  have p7 := push o hdT10 rfl stk7.free.fst 0x50 (by unfold PushOpcode; decide) b202f7a
  have stk8 := stk7.push p7
  have flP7 : Flow r (v + 10) (v + 11) (StackPart sp) := pushFlow p7 le10
  have flProl : Flow r k (v + 11) (StackPart sp) :=
    ((((((Flow.plain st0_T3).trans flP0).trans (.plain p1.still)).trans (flP2.trans flP3)).trans (flP4.trans flP5)).trans flP6).trans flP7
  have hsp56 : (sp - 56).toNat = sp.toNat - 56 := sub_word_toNat (by change 56 ≤ sp.toNat; omega)
  have hsp48 : (sp - 48).toNat = sp.toNat - 48 := sub_word_toNat (by change 48 ≤ sp.toNat; omega)
  have hsp40 : (sp - 40).toNat = sp.toNat - 40 := sub_word_toNat (by change 40 ≤ sp.toNat; omega)
  have hsp32 : (sp - 32).toNat = sp.toNat - 32 := sub_word_toNat (by change 32 ≤ sp.toNat; omega)
  have hsp24 : (sp - 24).toNat = sp.toNat - 24 := sub_word_toNat (by change 24 ≤ sp.toNat; omega)
  have hsp16 : (sp - 16).toNat = sp.toNat - 16 := sub_word_toNat (by change 16 ≤ sp.toNat; omega)
  have hsp8 : (sp - 8).toNat = sp.toNat - 8 := sub_word_toNat (by change 8 ≤ sp.toNat; omega)
  have hrsp11 : reg (stage r (v + 11)) 4 = sp - 56 := by
    rw [p7.ptr, p6.ptr, p5.ptr, p4.ptr, p3.ptr, p2.ptr, p1.other 4 (by decide), p0.ptr, hspT3]
    apply BitVec.eq_of_toNat_eq
    rw [sub8_toNat (by omega), sub8_toNat (by omega), sub8_toNat (by omega), sub8_toNat (by omega),
      sub8_toNat (by omega), sub8_toNat (by omega), sub8_toNat (by omega), hsp56]
    change sp.toNat - 8 - 8 - 8 - 8 - 8 - 8 - 8 = sp.toNat - 56; omega
  have h56_48 : sp - 56 + 8 = sp - 48 := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hsp56, hsp48]; change (sp.toNat - 56 + 8) % 2^64 = sp.toNat - 48; omega
  have h48_40 : sp - 48 + 8 = sp - 40 := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hsp48, hsp40]; change (sp.toNat - 48 + 8) % 2^64 = sp.toNat - 40; omega
  have h40_32 : sp - 40 + 8 = sp - 32 := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hsp40, hsp32]; change (sp.toNat - 40 + 8) % 2^64 = sp.toNat - 32; omega
  have h32_24 : sp - 32 + 8 = sp - 24 := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hsp32, hsp24]; change (sp.toNat - 32 + 8) % 2^64 = sp.toNat - 24; omega
  have h24_16 : sp - 24 + 8 = sp - 16 := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hsp24, hsp16]; change (sp.toNat - 24 + 8) % 2^64 = sp.toNat - 16; omega
  have h16_8 : sp - 16 + 8 = sp - 8 := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hsp16, hsp8]; change (sp.toNat - 16 + 8) % 2^64 = sp.toNat - 8; omega
  have h8_0 : sp - 8 + 8 = sp := BitVec.sub_add_cancel sp 8
  have hsaved11 : Words (r.state (v + 11)).cpu.external (sp - 48)
      [reg (stage r k) 3, reg (stage r k) 12, reg (stage r k) 13, reg (stage r k) 14, reg (stage r k) 15, reg (stage r k) 5, ret] := by
    have w8 := stk8.words; rw [hrsp11] at w8
    have wr := w8.rest; rw [h56_48] at wr
    change Words (r.state (v + 11)).cpu.external (sp - 48)
      [reg (stage r (v + 9)) 3, reg (stage r (v + 8)) 12, reg (stage r (v + 7)) 13,
       reg (stage r (v + 6)) 14, reg (stage r (v + 5)) 15, reg (stage r (v + 3)) 5, ret] at wr
    have e3 : reg (stage r (v + 9)) 3 = reg (stage r k) 3 := by
      rw [p5.regs 3 (by decide), p4.regs 3 (by decide), p3.regs 3 (by decide), p2.regs 3 (by decide),
        p1.other 3 (by decide), p0.regs 3 (by decide), keepT3 3 (by decide) (by decide) (by decide)]
    have e12 : reg (stage r (v + 8)) 12 = reg (stage r k) 12 := by
      rw [p4.regs 12 (by decide), p3.regs 12 (by decide), p2.regs 12 (by decide),
        p1.other 12 (by decide), p0.regs 12 (by decide), keepT3 12 (by decide) (by decide) (by decide)]
    have e13 : reg (stage r (v + 7)) 13 = reg (stage r k) 13 := by
      rw [p3.regs 13 (by decide), p2.regs 13 (by decide),
        p1.other 13 (by decide), p0.regs 13 (by decide), keepT3 13 (by decide) (by decide) (by decide)]
    have e14 : reg (stage r (v + 6)) 14 = reg (stage r k) 14 := by
      rw [p2.regs 14 (by decide), p1.other 14 (by decide), p0.regs 14 (by decide), keepT3 14 (by decide) (by decide) (by decide)]
    have e15 : reg (stage r (v + 5)) 15 = reg (stage r k) 15 := by
      rw [p1.other 15 (by decide), p0.regs 15 (by decide), keepT3 15 (by decide) (by decide) (by decide)]
    have e5 : reg (stage r (v + 3)) 5 = reg (stage r k) 5 := keepT3 5 (by decide) (by decide) (by decide)
    rw [e3, e12, e13, e14, e15, e5] at wr; exact wr
  have keep11 : ∀ j, j ≠ 4 → j ≠ 5 → reg (stage r (v + 11)) j = reg (stage r (v + 3)) j := fun j j4 j5 => by
    rw [p7.regs j j4, p6.regs j j4, p5.regs j j4, p4.regs j j4, p3.regs j j4, p2.regs j j4, p1.other j j5, p0.regs j j4]
  have hproc11 : reg (stage r (v + 11)) 7 = Roles.procAddr slot :=
    (keep11 7 (by decide) (by decide)).trans ((keepT3 7 (by decide) (by decide) (by decide)).trans hproc)
  have hfd11 : reg (stage r (v + 11)) 6 = num fd.val :=
    (keep11 6 (by decide) (by decide)).trans ((keepT3 6 (by decide) (by decide) (by decide)).trans hfd)
  have hcmd11 : reg (stage r (v + 11)) 2 = reg (stage r k) 2 :=
    (keep11 2 (by decide) (by decide)).trans (keepT3 2 (by decide) (by decide) (by decide))
  have hrax11 : reg (stage r (v + 11)) 0 = num dst.val := (keep11 0 (by decide) (by decide)).trans hraxT3
  have hd11 : Reached r (v + 11) root 0x202f7b := p7.dest
  obtain ⟨d0, hfD0⟩ := cmp64Imm32Step o hd11 0x48 0xfa 0x406#32 (by decide) rfl rfl b202f7b
  have hzfD1 : cc (stage r (v + 12)) 4 = decide (reg (stage r k) 2 = 0x406) := by
    rw [cc, hfD0]; change (cmpSpec (reg (stage r (v + 11)) 2) 0x406#64).ZF = _
    rw [hcmd11, cmpSpec_ZF]
    by_cases h4 : reg (stage r k) 2 = 0x406
    · rw [h4]; decide
    · rw [show (reg (stage r k) 2 == 0x406#64) = false from beq_eq_false_iff_ne.mpr h4, decide_eq_false h4]
  have d1 := setccRexStep o d0.dest 4 0x41 0xc5 (by decide) rfl _ hzfD1 b202f82
  have hr13_13 : (reg (stage r (v + 13)) 13).setWidth 8 = (if reg (stage r k) 2 = 0x406 then 1#8 else 0#8) := by
    have hv : reg (stage r (v + 13)) 13 =
        mergeGPR 8 (if decide (reg (stage r k) 2 = 0x406) then 1#8 else 0#8) (reg (stage r (v + 12)) 13) := d1.val
    rw [hv, setWidth8_mergeGPR8]
    by_cases h4 : reg (stage r k) 2 = 0x406
    · rw [decide_eq_true h4, ite_eq_left h4]; rfl
    · rw [decide_eq_false h4, ite_eq_right h4]; rfl
  have d2 := mov32RRStep o d1.dest 0xf1 rfl b202f86
  have hrcx14 : reg (stage r (v + 14)) 1 = num fd.val := d2.val.trans (by
    change (lo (stage r (v + 13)) 6).setWidth 64 = num fd.val
    unfold lo; rw [d1.other 6 (by decide), d0.regs, hfd11]
    apply BitVec.eq_of_toNat_eq; unfold num
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
  have fl0_14 : Flow r k (v + 14) (StackPart sp) := flProl.trans (.plain ((d0.still.trans d1.still).trans d2.still))
  have live14 : LiveTables (r.state (v + 14)).cpu.external := live.flow fl0_14
  have eq14 : (AddrMode.sib 7 (some 1) 2 (.d32 0x308)).addr (stage r (v + 14)) (0x202f88 + num (4 + 5)) = fdAddr slot fd := by
    change reg (stage r (v + 14)) 7 + (reg (stage r (v + 14)) 1 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot fd
    rw [d2.other 7 (by decide), d1.other 7 (by decide), d0.regs, hproc11, hrcx14]; exact fd_sib_addr slot fd
  have d3 := movzwlRexStep o d2.dest 0x44 (by decide) 6 (.sib 7 (some 1) 2 (.d32 0x308)) (by decide) rfl rfl b202f88 eq14
    (live14.backed (by omega) (by omega))
  have hr14_15 : reg (stage r (v + 15)) 14 = num (oldIdx.val + 1) := d3.val.trans (by
    apply BitVec.eq_of_toNat_eq; unfold num
    have hlt := (memLoad (r.state (v + 14)).cpu.external (fdAddr slot fd) 16).isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact (fdReadPreserved_stack fl0_14 slot fd).1.trans hof)
  have fl0_15 : Flow r k (v + 15) (StackPart sp) := fl0_14.trans (.plain d3.still)
  have live15 : LiveTables (r.state (v + 15)).cpu.external := live.flow fl0_15
  have eq15 : (AddrMode.sib 7 (some 1) 2 (.d32 0x30a)).addr (stage r (v + 15)) (0x202f91 + num (4 + 5)) = fdFlagsAddr slot fd := by
    change reg (stage r (v + 15)) 7 + (reg (stage r (v + 15)) 1 <<< 2) + (0x30a#32).signExtend 64 = fdFlagsAddr slot fd
    rw [d3.other 7 (by decide), d2.other 7 (by decide), d1.other 7 (by decide), d0.regs, hproc11,
      d3.other 1 (by decide), hrcx14]; exact fdFlags_sib_addr slot fd
  have d4 := movzblRexStep o d3.dest 0x44 (by decide) 7 (.sib 7 (some 1) 2 (.d32 0x30a)) (by decide) rfl rfl b202f91 eq15
    (live15.backed (by omega) (by omega))
  have hr15_16 : (reg (stage r (v + 16)) 15).setWidth 8 = fdFlags (r.state k).cpu.external slot fd := by
    have hv : reg (stage r (v + 16)) 15 = (memLoad (r.state (v + 15)).cpu.external (fdFlagsAddr slot fd) 8).setWidth 64 := d4.val
    rw [hv, BitVec.setWidth_setWidth (by decide), BitVec.setWidth_eq]
    exact (fdReadPreserved_stack fl0_15 slot fd).2
  have d5 := mov32RRRexStep o d4.dest 0x44 0xf1 (by decide) rfl b202f9a
  have hrcx17 : lo (stage r (v + 17)) 1 = BitVec.ofNat 32 (oldIdx.val + 1) := by
    have hv : reg (stage r (v + 17)) 1 = (lo (stage r (v + 16)) 14).setWidth 64 := d5.val
    unfold lo; rw [hv, lo_of_setWidth64]; unfold lo; rw [d4.other 14 (by decide), hr14_15]
    apply BitVec.eq_of_toNat_eq; unfold num
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨d6, _⟩ := dec32Step o d5.dest 0xc9 rfl rfl b202f9d
  have hrcx18 : reg (stage r (v + 18)) 1 = num oldIdx.val := d6.val.trans (by
    change (lo (stage r (v + 17)) 1 - 1).setWidth 64 = num oldIdx.val; rw [hrcx17]
    apply BitVec.eq_of_toNat_eq; unfold num
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega : oldIdx.val + 1 < 2^32),
      Nat.mod_eq_of_lt (by omega : oldIdx.val < 2^64)]
    rw [Nat.mod_eq_of_lt (by omega : (2^32 - 1 + (oldIdx.val + 1)) % 2^32 < 2^64)]; omega)
  have d7 := lea64Step o d6.dest 0x48 (by decide) 1 (.sib 1 (some 1) 1 .none) (by decide) rfl rfl b202f9f
  have hrcx19 : reg (stage r (v + 19)) 1 = num oldIdx.val + (num oldIdx.val <<< 1) + 0 := d7.val.trans (by
    change reg (stage r (v + 18)) 1 + (reg (stage r (v + 18)) 1 <<< 1) + 0 = _; rw [hrcx18])
  have st11_19 : Still r (v + 11) (v + 19) :=
    ((((d0.still.trans d1.still).trans (d2.still.trans d3.still)).trans (d4.still.trans d5.still)).trans d6.still).trans d7.still
  have fl0_19 : Flow r k (v + 19) (StackPart sp) := flProl.trans (.plain st11_19)
  have live19 : LiveTables (r.state (v + 19)).cpu.external := live.flow fl0_19
  have eq19 : (AddrMode.abs (some 1) 3 0x211d60).addr (stage r (v + 19)) (0x202fa3 + num (2 + 5)) = ofileAddr oldIdx := by
    change (reg (stage r (v + 19)) 1 <<< 3) + (0x211d60#32).signExtend 64 = ofileAddr oldIdx
    rw [hrcx19]; exact ofile_index_addr oldIdx
  have hd19 : Reached r (v + 19) root 0x202fa3 := d7.dest
  obtain ⟨hr20, hregs20, hflow20, hafter20⟩ := incMem32Step (P := OfileBytes oldIdx) o hd19
    (.abs (some 1) 3 0x211d60) (by decide) rfl rfl b202fa3 eq19
    (live19.writable (by omega) (by omega)) (by omega) (fun j hj => by
      have := small_add (a := ofileAddr oldIdx) (i := j) (by omega); unfold OfileBytes RangeMask; omega)
  have href20 : ofileRefs (r.state (v + 20)).cpu.external oldIdx = ofileRefs (r.state k).cpu.external oldIdx + 1 := by
    have hpre : ofileRefs (r.state (v + 19)).cpu.external oldIdx = ofileRefs (r.state k).cpu.external oldIdx :=
      flowMemLoadEq fl0_19 (ofileAddr oldIdx) 32 (by omega) (fun b hb hs => by
        have := hs.1; have := small_add (a := ofileAddr oldIdx) (i := b) (by omega); omega)
    rw [← hpre]; exact (ofileKindIdx_after_incRefs hafter20).2.2
  have fl0_20 : Flow r k (v + 20) (fun x => StackPart sp x ∨ OfileBytes oldIdx x) :=
    (fl0_19.allow fun _ => Or.inl).trans (hflow20.allow fun _ => Or.inr)
  have hd20 : Reached r (v + 20) root 0x202faa := hr20
  have d9 := mov32RRRexStep o hd20 0x41 0xc4 (by decide) rfl b202faa
  have hr12_21 : reg (stage r (v + 21)) 12 = num dst.val := d9.val.trans (by
    change (lo (stage r (v + 20)) 0).setWidth 64 = num dst.val
    unfold lo; rw [hregs20 0, d7.other 0 (by decide), d6.other 0 (by decide), d5.other 0 (by decide),
      d4.other 0 (by decide), d3.other 0 (by decide), d2.other 0 (by decide), d1.other 0 (by decide), d0.regs, hrax11]
    apply BitVec.eq_of_toNat_eq; unfold num
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
  have hproc21 : reg (stage r (v + 21)) 7 = Roles.procAddr slot := by
    rw [d9.other 7 (by decide), hregs20 7, d7.other 7 (by decide), d6.other 7 (by decide), d5.other 7 (by decide),
      d4.other 7 (by decide), d3.other 7 (by decide), d2.other 7 (by decide), d1.other 7 (by decide), d0.regs, hproc11]
  have fl0_21 : Flow r k (v + 21) (fun x => StackPart sp x ∨ OfileBytes oldIdx x) := fl0_20.trans (.plain d9.still)
  have live21 : LiveTables (r.state (v + 21)).cpu.external := live.flow fl0_21
  have eq21 : (AddrMode.sib 7 (some 12) 2 (.d32 0x308)).addr (stage r (v + 21)) (0x202fad + num (4 + 5)) = fdAddr slot dst := by
    change reg (stage r (v + 21)) 7 + (reg (stage r (v + 21)) 12 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot dst
    rw [hproc21, hr12_21]; exact fd_sib_addr slot dst
  have d10 := movzwlRexStep o d9.dest 0x42 (by decide) 1 (.sib 7 (some 12) 2 (.d32 0x308)) (by decide) rfl rfl b202fad eq21
    (live21.backed (by omega) (by omega))
  have hrcx22 : lo (stage r (v + 22)) 1 = 0#32 := by
    have hv : reg (stage r (v + 22)) 1 = (memLoad (r.state (v + 21)).cpu.external (fdAddr slot dst) 16).setWidth 64 := d10.val
    unfold lo; rw [hv, BitVec.setWidth_setWidth (by decide)]
    have hz21 : fdOfile (r.state (v + 21)).cpu.external slot dst = 0 :=
      (fdReadPreserved_of_flow (s := slot) (j := dst) fl0_21 (fun b hb hm => by
        have ha := small_add (a := fdAddr slot dst) (i := b) (by omega)
        rcases hm with hs | ho
        · have := hs.1; omega
        · unfold OfileBytes RangeMask at ho; omega)).1.trans hdstZero
    unfold fdOfile at hz21
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hz21]; rfl
  obtain ⟨d11, hzf23⟩ := test32SelfStep o d10.dest 0xc9 rfl rfl b202fb6
  have hzf23' : cc (stage r (v + 23)) 4 = true := by
    rw [hzf23]; change decide (lo (stage r (v + 22)) 1 = 0#32) = true; rw [hrcx22]; decide
  have d12 := cond8 o d11.dest 4 0x2b true hzf23' b202fb8 (by decide)
  have hd24 : Reached r (v + 24) root 0x202fe5 := d12.dest
  have d13 := and8Imm8RexStep o hd24 0x41 0xe7 2#8 (by decide) rfl rfl b202fe5
  have hr15_25 : (reg (stage r (v + 25)) 15).setWidth 8 = (fdFlags (r.state k).cpu.external slot fd &&& 2#8) := by
    have hv : reg (stage r (v + 25)) 15 = mergeGPR 8 ((reg (stage r (v + 24)) 15).setWidth 8 &&& 2#8) (reg (stage r (v + 24)) 15) := d13.val
    rw [hv, setWidth8_mergeGPR8, d12.regs, d11.regs, d10.other 15 (by decide), d9.other 15 (by decide),
      hregs20 15, d7.other 15 (by decide), d6.other 15 (by decide), d5.other 15 (by decide), hr15_16]
  have d14 := or8RRRexStep o d13.dest 0x45 0xef (by decide) rfl b202fe9
  have hr15_26 : (reg (stage r (v + 26)) 15).setWidth 8 =
      ((fdFlags (r.state k).cpu.external slot fd &&& 2#8) ||| (if reg (stage r k) 2 = 0x406 then 1#8 else 0#8)) := by
    have hv : reg (stage r (v + 26)) 15 =
        mergeGPR 8 ((reg (stage r (v + 25)) 15).setWidth 8 ||| (reg (stage r (v + 25)) 13).setWidth 8) (reg (stage r (v + 25)) 15) := d14.val
    rw [hv, setWidth8_mergeGPR8, hr15_25, d13.other 13 (by decide), d12.regs, d11.regs,
      d10.other 13 (by decide), d9.other 13 (by decide), hregs20 13, d7.other 13 (by decide),
      d6.other 13 (by decide), d5.other 13 (by decide), d4.other 13 (by decide), d3.other 13 (by decide),
      d2.other 13 (by decide), hr13_13]
  have st20_26 : Still r (v + 20) (v + 26) :=
    (((d9.still.trans d10.still).trans (d11.still.trans d12.still)).trans d13.still).trans d14.still
  have fl0_26 : Flow r k (v + 26) (fun x => StackPart sp x ∨ OfileBytes oldIdx x) := fl0_20.trans (.plain st20_26)
  have live26 : LiveTables (r.state (v + 26)).cpu.external := live.flow fl0_26
  have hproc26 : reg (stage r (v + 26)) 7 = Roles.procAddr slot := by
    rw [d14.other 7 (by decide), d13.other 7 (by decide), d12.regs, d11.regs, d10.other 7 (by decide), hproc21]
  have hr12_26 : reg (stage r (v + 26)) 12 = num dst.val := by
    rw [d14.other 12 (by decide), d13.other 12 (by decide), d12.regs, d11.regs, d10.other 12 (by decide), hr12_21]
  have eq26 : (AddrMode.sib 7 (some 12) 2 (.d32 0x308)).addr (stage r (v + 26)) (0x202fec + num (4 + 5)) = fdAddr slot dst := by
    change reg (stage r (v + 26)) 7 + (reg (stage r (v + 26)) 12 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot dst
    rw [hproc26, hr12_26]; exact fd_sib_addr slot dst
  have hd26 : Reached r (v + 26) root 0x202fec := d14.dest
  obtain ⟨hr27, hregs27, hflow27, hafter27⟩ := store16RexStep (P := FdSlotBytes slot dst) o hd26
    0x46 (by decide) 6 (.sib 7 (some 12) 2 (.d32 0x308)) (by decide) rfl rfl b202fec eq26
    (live26.writable (by omega) (by omega)) (by omega) (fun j hj => by
      simpa [BitVec.add_zero] using fdSlotStoreMask slot dst 0 2 (by decide) j hj)
  have live27 : LiveTables (r.state (v + 27)).cpu.external := live26.flow hflow27
  have eq27 : (AddrMode.sib 7 (some 12) 2 (.d32 0x30a)).addr (stage r (v + 27)) (0x202ff5 + num (3 + 5)) = fdFlagsAddr slot dst := by
    change reg (stage r (v + 27)) 7 + (reg (stage r (v + 27)) 12 <<< 2) + (0x30a#32).signExtend 64 = fdFlagsAddr slot dst
    rw [hregs27 7, hproc26, hregs27 12, hr12_26]; exact fdFlags_sib_addr slot dst
  have hd27 : Reached r (v + 27) root 0x202ff5 := hr27
  obtain ⟨hr28, hregs28, hflow28, hafter28⟩ := store8RexStep (P := FdSlotBytes slot dst) o hd27
    0x46 (by decide) 7 (.sib 7 (some 12) 2 (.d32 0x30a)) (by decide) rfl rfl b202ff5 eq27
    (live27.writable (by omega) (by omega)) (by omega) (fun j hj => by
      rw [fdFlagsAddr_eq]; exact fdSlotStoreMask slot dst 2 1 (by decide) j hj)
  have hdst28 : fdOfile (r.state (v + 28)).cpu.external slot dst = oldIdx.val + 1 ∧
      fdFlags (r.state (v + 28)).cpu.external slot dst =
        ((fdFlags (r.state k).cpu.external slot fd &&& 2#8) ||| (if reg (stage r k) 2 = 0x406 then 1#8 else 0#8)) := by
    constructor
    · unfold fdOfile
      rw [memLoad_after_store_disjoint 16 hafter28 (by omega) (by omega) (.inl (by omega))]
      rw [memLoad_after_store_self hafter27 (by omega) (by decide) (by decide)]
      change ((reg (stage r (v + 26)) 14).setWidth 16).toNat = oldIdx.val + 1
      rw [d14.other 14 (by decide), d13.other 14 (by decide), d12.regs, d11.regs, d10.other 14 (by decide),
        d9.other 14 (by decide), hregs20 14, d7.other 14 (by decide), d6.other 14 (by decide),
        d5.other 14 (by decide), d4.other 14 (by decide), hr14_15]
      unfold num; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    · unfold fdFlags
      rw [memLoad_after_store_self hafter28 (by omega) (by decide) (by decide)]
      change (reg (stage r (v + 27)) 15).setWidth 8 = _
      rw [hregs27 15, hr15_26]; rfl
  have hd28 : Reached r (v + 28) root 0x202ffd := hr28
  have e0 := add64Imm8Step o hd28 0x48 0xc4 8 (by decide) rfl rfl b202ffd
  have hrsp29 : reg (stage r (v + 29)) 4 = sp - 48 := e0.val.trans (by
    change reg (stage r (v + 28)) 4 + (8#8).signExtend 64 = sp - 48
    rw [hregs28 4, hregs27 4, d14.other 4 (by decide), d13.other 4 (by decide), d12.regs, d11.regs,
      d10.other 4 (by decide), d9.other 4 (by decide), hregs20 4, d7.other 4 (by decide),
      d6.other 4 (by decide), d5.other 4 (by decide), d4.other 4 (by decide), d3.other 4 (by decide),
      d2.other 4 (by decide), d1.other 4 (by decide), d0.regs, hrsp11]
    exact h56_48)
  have fl11_29 : Flow r (v + 11) (v + 29) (fun x => FdSlotBytes slot dst x ∨ OfileBytes oldIdx x) :=
    (((((Flow.plain st11_19).trans (hflow20.allow fun _ => Or.inr)).trans (.plain st20_26)).trans
      (hflow27.allow fun _ => Or.inl)).trans (hflow28.allow fun _ => Or.inl)).trans (.plain e0.still)
  have hsaved29 : Words (r.state (v + 29)).cpu.external (sp - 48)
      [reg (stage r k) 3, reg (stage r k) 12, reg (stage r k) 13, reg (stage r k) 14, reg (stage r k) 15, reg (stage r k) 5, ret] := by
    have keepC : ∀ a w, Contains (r.state (v + 11)).cpu.external a w → Contains (r.state (v + 29)).cpu.external a w :=
      fun a w hc => flowContains fl11_29 hc fun j hj hm => by
        have := hc.lo; have := hc.hi; have ha := small_add (a := a) (i := j) (by omega)
        rcases hm with hfs | ho
        · unfold FdSlotBytes RangeMask at hfs; omega
        · unfold OfileBytes RangeMask at ho; omega
    exact ⟨keepC _ _ hsaved11.1, keepC _ _ hsaved11.2.1, keepC _ _ hsaved11.2.2.1,
      keepC _ _ hsaved11.2.2.2.1, keepC _ _ hsaved11.2.2.2.2.1,
      keepC _ _ hsaved11.2.2.2.2.2.1, keepC _ _ hsaved11.2.2.2.2.2.2.1, True.intro⟩
  have e1 := pop o e0.dest hrsp29 hsaved29.1 0x5b (by unfold PopOpcode; decide) (by decide) b203001
  have hc2 : Contains (r.state (v + 30)).cpu.external (sp - 40) (reg (stage r k) 12) := by
    have := hsaved29.2.1.move e1.below; rwa [h48_40] at this
  have e2 := popHi o e1.dest (e1.ptr.trans h48_40) hc2 0x5c (by unfold PopOpcode; decide) (by decide) b203002
  have hc3 : Contains (r.state (v + 31)).cpu.external (sp - 32) (reg (stage r k) 13) := by
    have := (hsaved29.2.2.1.move e1.below).move e2.below; rw [h48_40, h40_32] at this; exact this
  have e3 := popHi o e2.dest (e2.ptr.trans h40_32) hc3 0x5d (by unfold PopOpcode; decide) (by decide) b203004
  have hc4 : Contains (r.state (v + 32)).cpu.external (sp - 24) (reg (stage r k) 14) := by
    have := ((hsaved29.2.2.2.1.move e1.below).move e2.below).move e3.below; rw [h48_40, h40_32, h32_24] at this; exact this
  have e4 := popHi o e3.dest (e3.ptr.trans h32_24) hc4 0x5e (by unfold PopOpcode; decide) (by decide) b203006
  have hc5 : Contains (r.state (v + 33)).cpu.external (sp - 16) (reg (stage r k) 15) := by
    have := (((hsaved29.2.2.2.2.1.move e1.below).move e2.below).move e3.below).move e4.below
    rw [h48_40, h40_32, h32_24, h24_16] at this; exact this
  have e5 := popHi o e4.dest (e4.ptr.trans h24_16) hc5 0x5f (by unfold PopOpcode; decide) (by decide) b203008
  have hc6 : Contains (r.state (v + 34)).cpu.external (sp - 8) (reg (stage r k) 5) := by
    have := ((((hsaved29.2.2.2.2.2.1.move e1.below).move e2.below).move e3.below).move e4.below).move e5.below
    rw [h48_40, h40_32, h32_24, h24_16, h16_8] at this; exact this
  have e6 := pop o e5.dest (e5.ptr.trans h16_8) hc6 0x5d (by unfold PopOpcode; decide) (by decide) b20300a
  have hc7 : Contains (r.state (v + 35)).cpu.external sp ret := by
    have := (((((hsaved29.2.2.2.2.2.2.1.move e1.below).move e2.below).move e3.below).move e4.below).move e5.below).move e6.below
    rw [h48_40, h40_32, h32_24, h24_16, h16_8, h8_0] at this; exact this
  have e7 := leave o e6.dest (e6.ptr.trans h8_0) hc7 hlow b20300b
  have st28_36 : Still r (v + 28) (v + 36) :=
    (((e0.still.trans e1.still).trans (e2.still.trans e3.still)).trans (e4.still.trans e5.still)).trans (e6.still.trans e7.still)
  have flAll : Flow r k (v + 36) (fun x => StackPart sp x ∨ FdSlotBytes slot dst x ∨ OfileBytes oldIdx x) :=
    ((flProl.allow fun _ => Or.inl).trans (fl11_29.allow fun _ => Or.inr)).trans (.plain ((((e1.still.trans e2.still).trans e3.still).trans (e4.still.trans e5.still)).trans (e6.still.trans e7.still)))
  have hbit1 : ∀ (a : BitVec 8) (b : Bool), (((a &&& 2#8) ||| (if b then 1#8 else 0#8)) &&& 2#8) = (a &&& 2#8) := by
    intro a b; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    have h12 : ((1#8).getLsbD i && (2#8).getLsbD i) = false := by
      have hf : ∀ j : Fin 8, ((1#8).getLsbD j.val && (2#8).getLsbD j.val) = false := by decide
      exact hf ⟨i, hi⟩
    cases b <;> cases h2 : (2#8).getLsbD i
    · simp
    · simp
    · simp
    · have h1 : (1#8).getLsbD i = false := by rw [h2, Bool.and_true] at h12; exact h12
      simp [h1]
  have hstPost := fdReadPreserved_still st28_36 slot dst
  have hflEnd : fdFlags (r.state (v + 36)).cpu.external slot dst =
      ((fdFlags (r.state k).cpu.external slot fd &&& 2#8) ||| (if reg (stage r k) 2 = 0x406 then 1#8 else 0#8)) :=
    hstPost.2.trans hdst28.2
  refine ⟨v + 36, dst, hdstGe, hdstZero, hdstMin, ⟨e7.dest, e7.val, ?_, ?_, flAll⟩, ?_,
    hstPost.1.trans hdst28.1, hflEnd, ?_, ?_, ?_⟩
  · rw [e7.other 0 (by decide), e6.regs 0 (by decide) (by decide), e5.regs 0 (by decide) (by decide),
      e4.regs 0 (by decide) (by decide), e3.regs 0 (by decide) (by decide), e2.regs 0 (by decide) (by decide),
      e1.regs 0 (by decide) (by decide), e0.other 0 (by decide), hregs28 0, hregs27 0,
      d14.other 0 (by decide), d13.other 0 (by decide), d12.regs, d11.regs, d10.other 0 (by decide),
      d9.other 0 (by decide), hregs20 0, d7.other 0 (by decide), d6.other 0 (by decide), d5.other 0 (by decide),
      d4.other 0 (by decide), d3.other 0 (by decide), d2.other 0 (by decide), d1.other 0 (by decide), d0.regs, hrax11]
  · intro j hc j4
    by_cases j3 : j = 3; · subst j; exact (e7.other 3 (by decide)).trans ((e6.regs 3 (by decide) (by decide)).trans ((e5.regs 3 (by decide) (by decide)).trans ((e4.regs 3 (by decide) (by decide)).trans ((e3.regs 3 (by decide) (by decide)).trans ((e2.regs 3 (by decide) (by decide)).trans e1.val)))))
    by_cases j12 : j = 12; · subst j; exact (e7.other 12 (by decide)).trans ((e6.regs 12 (by decide) (by decide)).trans ((e5.regs 12 (by decide) (by decide)).trans ((e4.regs 12 (by decide) (by decide)).trans ((e3.regs 12 (by decide) (by decide)).trans e2.val))))
    by_cases j13 : j = 13; · subst j; exact (e7.other 13 (by decide)).trans ((e6.regs 13 (by decide) (by decide)).trans ((e5.regs 13 (by decide) (by decide)).trans ((e4.regs 13 (by decide) (by decide)).trans e3.val)))
    by_cases j14 : j = 14; · subst j; exact (e7.other 14 (by decide)).trans ((e6.regs 14 (by decide) (by decide)).trans ((e5.regs 14 (by decide) (by decide)).trans e4.val))
    by_cases j15 : j = 15; · subst j; exact (e7.other 15 (by decide)).trans ((e6.regs 15 (by decide) (by decide)).trans e5.val)
    by_cases j5 : j = 5; · subst j; exact (e7.other 5 (by decide)).trans e6.val
    rw [callee_saved_mem] at hc
    rcases hc with h | h | h | h | h | h | h <;>
      first | exact absurd h j3 | exact absurd h j4 | exact absurd h j5 |
              exact absurd h j12 | exact absurd h j13 | exact absurd h j14 | exact absurd h j15
  · have hst1 : ofileRefs (r.state (v + 36)).cpu.external oldIdx = ofileRefs (r.state (v + 28)).cpu.external oldIdx :=
      stillMemLoadEq st28_36 (ofileAddr oldIdx) 32 (by omega)
    have hst2 : ofileRefs (r.state (v + 26)).cpu.external oldIdx = ofileRefs (r.state (v + 20)).cpu.external oldIdx :=
      stillMemLoadEq st20_26 (ofileAddr oldIdx) 32 (by omega)
    rw [hst1, (ofile_after_fdStore (hflow27.trans hflow28) oldIdx).1, hst2, href20]
  · rw [hflEnd]; by_cases h4 : reg (stage r k) 2 = 0x406
    · rw [ite_eq_left h4]; exact hbit1 _ true
    · rw [ite_eq_right h4]; exact hbit1 _ false
  · intro s' j' hne
    have hne' : slot ≠ s' ∨ dst ≠ j' := hne.elim (fun h => .inl h.symm) (fun h => .inr h.symm)
    exact fdReadPreserved_of_flow (s := s') (j := j') flAll (fun b hb hm => by
      have hfd' := fdAddr_bounds s' j'; have ha := small_add (a := fdAddr s' j') (i := b) (by omega)
      rcases hm with hs | hfs | ho
      · have := hs.1; omega
      · have hd := fdAddr_disjoint hne'; unfold FdSlotBytes RangeMask at hfs; omega
      · unfold OfileBytes RangeMask at ho; omega)
  · intro e; exact flowStationary flAll e (fun x h1 h2 hm => by
      have hbp := pipeAddr_bounds (bootPipe e); rw [pipeAddr_bootPipe e] at hbp
      rcases hm with hs | hfs | ho
      · have := hs.1; omega
      · unfold FdSlotBytes RangeMask at hfs; omega
      · unfold OfileBytes RangeMask at ho; omega)

def ConfinedFds (m : Ram) : Prop :=
  ∀ (slot : Fin 16) (j : Fin 32) (d : Harness.Pipe) (wr : Bool),
    fdOfile m slot j = (Pipes.object d wr).val + 1 →
    slot = Pipes.actor d wr ∧ (fdFlags m slot j &&& 2#8) ≠ 0#8

private theorem bit2_of_nat_and2 {b : BitVec 8} (h : (b.toNat &&& 2 != 0) = true) :
    (b &&& 2#8) ≠ 0#8 := by
  intro h0
  have hn : (b &&& 2#8).toNat = 0 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_and] at hn
  change b.toNat &&& 2 = 0 at hn
  rw [hn] at h; exact absurd h (by decide)

private theorem resolve_boot_object (d : Harness.Pipe) (wr : Bool) (flags : Nat) :
    ∃ e : Harness.Isolation.End,
      JobChannel.HTTPS.resolve ((Pipes.object d wr).val + 1) flags =
        some ⟨some e, flags &&& 2 != 0, flags &&& 1 != 0⟩ ∧
      JobChannel.HTTPS.owner e = some (Pipes.actor d wr).val := by
  cases d <;> cases wr
  · exact ⟨.read .request, rfl, rfl⟩
  · exact ⟨.write .request, rfl, rfl⟩
  · exact ⟨.read .reply, rfl, rfl⟩
  · exact ⟨.write .reply, rfl, rfl⟩
  · exact ⟨.read .command, rfl, rfl⟩
  · exact ⟨.write .command, rfl, rfl⟩
  · exact ⟨.read .result, rfl, rfl⟩
  · exact ⟨.write .result, rfl, rfl⟩

theorem confinedFds_of_open {m : Ram} (hopen : JobChannel.HTTPS.Agent.Open m) : ConfinedFds m := by
  intro slot j d wr hof
  have hmark := hopen.marks slot j
  unfold JobChannel.HTTPS.Agent.handle at hmark
  dsimp only at hmark
  rw [← fdOfile_eq_number_mod, ← fdFlags_eq_number_div, hof] at hmark
  obtain ⟨e, hres, hown⟩ := resolve_boot_object d wr (fdFlags m slot j).toNat
  rw [hres] at hmark
  obtain ⟨e', he', hmk⟩ := Option.map_eq_some_iff.mp hmark.symm
  unfold JobChannel.HTTPS.marked at hmk
  have hkeq : ((fdFlags m slot j).toNat &&& 2 != 0) = true :=
    (congrArg Harness.Isolation.Handle.kernel hmk).symm
  have heeq : some e' = some e := congrArg Harness.Isolation.Handle.endpoint hmk
  have h1 := ((JobChannel.HTTPS.port_iff slot.val j.val e').mp he').1
  rw [Option.some.inj heeq, hown] at h1
  exact ⟨Fin.ext (Option.some.inj h1).symm, bit2_of_nat_and2 hkeq⟩

theorem confinedFds_atFirst {r : Harness.Spec.Runtime.Run large} {k : Nat} {out : NicResult}
    (h : First cuts r k out) :
    ConfinedFds (r.state k).cpu.external :=
  confinedFds_of_open (JobChannel.HTTPS.Agent.atFirst h)

theorem sys_fcntl_setfd_preserves_confined (o : Ordinary r) (h : Reached r k root 0x202ec0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hcmd : reg (stage r k) 2 = 2)
    (hof : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128)
    (hconf : ConfinedFds (r.state k).cpu.external) :
    SyscallResult r k (k + 24) root ret sp 0 (FdSlotBytes slot fd) ∧
    (fdFlags (r.state (k + 24)).cpu.external slot fd &&& 2#8) =
      (fdFlags (r.state k).cpu.external slot fd &&& 2#8) ∧
    ConfinedFds (r.state (k + 24)).cpu.external := by
  obtain ⟨res, hofEq, _, hbit1, hother⟩ := sys_fcntl_setfd o h hsp hret hlow live hproc hfd hcmd hof
  refine ⟨res, hbit1, fun s' j' d wr hof' => ?_⟩
  by_cases hsame : s' = slot ∧ j' = fd
  · rcases hsame with ⟨rfl, rfl⟩
    rw [hofEq] at hof'; rw [hbit1]; exact hconf s' j' d wr hof'
  · have hne : s' ≠ slot ∨ j' ≠ fd := by
      by_cases hs : s' = slot
      · exact .inr (fun hj => hsame ⟨hs, hj⟩)
      · exact .inl hs
    have hp := hother s' j' hne
    rw [hp.1] at hof'; rw [hp.2]; exact hconf s' j' d wr hof'

theorem sys_dup2_preserves_confined {depth : Nat} (hdepth : 3 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x202df0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 6)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {oldfd newfd : Fin 32} {oldIdx : Fin 128}
    (hne : oldfd ≠ newfd)
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hold : reg (stage r k) 6 = num oldfd.val)
    (hnew : reg (stage r k) 2 = num newfd.val)
    (hof : fdOfile (r.state k).cpu.external slot oldfd = oldIdx.val + 1)
    (hvalid : FdValidTable (r.state k).cpu.external slot)
    (hopen : ofileRefs (r.state k).cpu.external oldIdx ≠ 0#32 ∨
      (ofileKind (r.state k).cpu.external oldIdx ≠ 3#32 ∧ ofileKind (r.state k).cpu.external oldIdx ≠ 4#32))
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (hnonPipe : OfilePutNonPipe r root depth)
    (hconf : ConfinedFds (r.state k).cpu.external) :
    ∃ l,
      SyscallResult r k l root ret sp (num newfd.val) (FdLifecycleMask sp slot) ∧
      (fdFlags (r.state l).cpu.external slot newfd &&& 2#8) =
        (fdFlags (r.state k).cpu.external slot oldfd &&& 2#8) ∧
      ConfinedFds (r.state l).cpu.external := by
  obtain ⟨l, res, hofNew, hflNew, hother, _⟩ :=
    sys_dup2_diff hdepth o h hsp hret hspace hlow live hne hproc hold hnew hof hvalid hopen hpv hnonPipe
  have hbit : (fdFlags (r.state l).cpu.external slot newfd &&& 2#8) =
      (fdFlags (r.state k).cpu.external slot oldfd &&& 2#8) := by
    rw [hflNew, BitVec.and_assoc, show (2#8 &&& 2#8) = 2#8 from rfl]
  refine ⟨l, res, hbit, fun s' j' d wr hof' => ?_⟩
  by_cases hsame : s' = slot ∧ j' = newfd
  · rcases hsame with ⟨rfl, rfl⟩
    rw [hofNew, ← hof] at hof'
    rw [hbit]; exact hconf s' oldfd d wr hof'
  · have hne' : s' ≠ slot ∨ j' ≠ newfd := by
      by_cases hs : s' = slot
      · exact .inr (fun hj => hsame ⟨hs, hj⟩)
      · exact .inl hs
    have hp := hother s' j' hne'
    rw [hp.1] at hof'; rw [hp.2]; exact hconf s' j' d wr hof'

theorem sys_fcntl_dupfd_preserves_confined (o : Ordinary r) (h : Reached r k root 0x202ec0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp 7) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external)
    {slot : Fin 16} {fd minfd : Fin 32} {oldIdx : Fin 128}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hof : fdOfile (r.state k).cpu.external slot fd = oldIdx.val + 1)
    (hcmd : reg (stage r k) 2 = 0 ∨ reg (stage r k) 2 = 0x406)
    (hmin : reg (stage r k) 1 = num minfd.val)
    (hfree : ∃ dst : Fin 32, minfd.val ≤ dst.val ∧ fdOfile (r.state k).cpu.external slot dst = 0)
    (hconf : ConfinedFds (r.state k).cpu.external) :
    ∃ (l : Nat) (dst : Fin 32),
      SyscallResult r k l root ret sp (num dst.val)
        (fun x => StackPart sp x ∨ FdSlotBytes slot dst x ∨ OfileBytes oldIdx x) ∧
      (fdFlags (r.state l).cpu.external slot dst &&& 2#8) =
        (fdFlags (r.state k).cpu.external slot fd &&& 2#8) ∧
      ConfinedFds (r.state l).cpu.external := by
  obtain ⟨l, dst, _, _, _, res, _, hofDst, _, hbit, hother, _⟩ :=
    sys_fcntl_dupfd_ok o h hsp hret hspace hlow live hproc hfd hof hcmd hmin hfree
  refine ⟨l, dst, res, hbit, fun s' j' d wr hof' => ?_⟩
  by_cases hsame : s' = slot ∧ j' = dst
  · rcases hsame with ⟨rfl, rfl⟩
    rw [hofDst, ← hof] at hof'
    rw [hbit]; exact hconf s' fd d wr hof'
  · have hne' : s' ≠ slot ∨ j' ≠ dst := by
      by_cases hs : s' = slot
      · exact .inr (fun hj => hsame ⟨hs, hj⟩)
      · exact .inl hs
    have hp := hother s' j' hne'
    rw [hp.1] at hof'; rw [hp.2]; exact hconf s' j' d wr hof'

theorem fd_close_on_exec_clears_boot_pipes_and_preserves_confined {depth : Nat} (hdepth : 3 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x202310)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 4)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hvalid : FdValidTable (r.state k).cpu.external slot)
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (hnonPipe : OfilePutNonPipe r root depth)
    (hconf : ConfinedFds (r.state k).cpu.external) :
    ∃ l,
      OfilePutResult r k l root ret sp (FdLifecycleMask sp slot) ∧
      (∀ j : Fin 32, ∀ d : Harness.Pipe, ∀ wr : Bool,
        fdOfile (r.state l).cpu.external slot j ≠ (Pipes.object d wr).val + 1) ∧
      ConfinedFds (r.state l).cpu.external := by
  obtain ⟨l, res, hspec, hother, _⟩ :=
    fd_close_on_exec hdepth o h hsp hret hspace hlow live hproc hvalid hpv hnonPipe
  have bit2_implies_bit3 : ∀ b : BitVec 8, (b &&& 2#8) ≠ 0#8 → (b &&& 3#8) ≠ 0#8 := by
    intro b h2 h3; apply h2
    have hmask : (b &&& 3#8) &&& 2#8 = (b &&& 2#8) := by
      rw [BitVec.and_assoc, show (3#8 &&& 2#8) = 2#8 from rfl]
    rw [← hmask, h3]; rfl
  have hcleared : ∀ j d wr, fdOfile (r.state l).cpu.external slot j ≠ (Pipes.object d wr).val + 1 := by
    intro j d wr heq
    have hs := hspec j
    by_cases hm : (fdFlags (r.state k).cpu.external slot j &&& 3#8) ≠ 0#8
    · rw [ite_eq_left hm] at hs; omega
    · rw [ite_eq_right hm] at hs
      rw [hs.1] at heq
      exact hm (bit2_implies_bit3 _ (hconf slot j d wr heq).2)
  refine ⟨l, res, hcleared, fun s' j' d wr hof' => ?_⟩
  by_cases hs : s' = slot
  · subst hs; exact absurd hof' (hcleared j' d wr)
  · have hp := hother s' hs j'
    rw [hp.1] at hof'; rw [hp.2]; exact hconf s' j' d wr hof'

theorem sys_close_preserves_confined {depth : Nat} (hdepth : 3 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x202ac0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 2)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32} {idx : Fin 128}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hof : fdOfile (r.state k).cpu.external slot fd = idx.val + 1)
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (hnonPipe : OfilePutNonPipe r root depth)
    (hconf : ConfinedFds (r.state k).cpu.external) :
    ∃ l,
      SyscallResult r k l root ret sp 0 (FdLifecycleMask sp slot) ∧
      ConfinedFds (r.state l).cpu.external := by
  obtain ⟨l, res, hzero, _, hother, _⟩ :=
    sys_close_any hdepth o h hsp hret hspace hlow live hproc hfd hof hpv hnonPipe
  refine ⟨l, res, fun s' j' d wr hof' => ?_⟩
  by_cases hsame : s' = slot ∧ j' = fd
  · rcases hsame with ⟨rfl, rfl⟩; omega
  · have hne : s' ≠ slot ∨ j' ≠ fd := by
      by_cases hs : s' = slot
      · exact .inr (fun hj => hsame ⟨hs, hj⟩)
      · exact .inl hs
    have hp := hother s' j' hne
    rw [hp.1] at hof'; rw [hp.2]; exact hconf s' j' d wr hof'

theorem fd_close_all_preserves_confined {depth : Nat} (hdepth : 3 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x2022c0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 4)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hvalid : FdValidTable (r.state k).cpu.external slot)
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (hnonPipe : OfilePutNonPipe r root depth)
    (hconf : ConfinedFds (r.state k).cpu.external) :
    ∃ l,
      OfilePutResult r k l root ret sp (FdLifecycleMask sp slot) ∧
      (∀ j : Fin 32, fdOfile (r.state l).cpu.external slot j = 0) ∧
      ConfinedFds (r.state l).cpu.external := by
  obtain ⟨l, res, hall, hother, _⟩ :=
    fd_close_all hdepth o h hsp hret hspace hlow live hproc hvalid hpv hnonPipe
  refine ⟨l, res, fun j => (hall j).1, fun s' j' d wr hof' => ?_⟩
  by_cases hs : s' = slot
  · subst hs; have := (hall j').1; omega
  · have hp := hother s' hs j'
    rw [hp.1] at hof'; rw [hp.2]; exact hconf s' j' d wr hof'

end Channel
end JobChannel.HTTPS.Agent.Low

import Kernel.Proofs.FsSyscallPipe2Head
import Kernel.Proofs.ChildCreateReplySpec
import Kernel.Proofs.FsSyscallPipe2Final
import Kernel.Proofs.ChildCreateOutcomeSpec

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open SlotModel.FsRun.Pipe2
open RunGuardCold.Fresh (boot_keep Pipe2Keep)
variable {i : Fin 16} {x y : View} {m : Ram} {a : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem front (pc : x.pc = 0x202cc0) (sp : x.regs[4] = 0x123ff18)
    (top : memLoad x.ram 0x123ff18 64 = 0x200cae) (good : flagsOk x) :
    ACert (3 + (7 + 6)) x (fun y => Front x y ∧ y.regs[6] = x.regs[6]) := by
  refine (flagsGood pc good).bind fun y1 ⟨p1,_,keep1,ram1⟩ => ?_
  have sp1 : y1.regs[4] = 0x123ff18 := (keep1 4 (by decide) (by decide)).trans sp
  refine (save p1 sp1).bind fun y2 h2 => ?_
  have p2 : y2.pc = 0x202cde := h2.pc.trans (by decide)
  refine (setup p2 h2.sp).weaken fun y3 h3 => ?_
  have k1 (t : Nat) (ht : t < 32) (ne : t ≠ 0) : y1.regs[t] = x.regs[t] :=
    keep1 t ht (by simp [ne])
  have k2 (t : Nat) (ht : t < 32) (n4 : t ≠ 4) (n5 : t ≠ 5) : y2.regs[t] = y1.regs[t] :=
    h2.regs t ht (by simp [n4,n5])
  have top1 : memLoad y1.ram (0x123fee8 + 48) 64 = 0x200cae := by
    rw [ram1]
    exact top
  have array : y2.regs[6] = x.regs[6] :=
    (k2 6 (by decide) (by decide) (by decide)).trans (k1 6 (by decide) (by decide))
  have proc : y2.regs[7] = x.regs[7] :=
    (k2 7 (by decide) (by decide) (by decide)).trans (k1 7 (by decide) (by decide))
  refine ⟨⟨h3.pc,h3.sp,h3.array.trans array,h3.proc.trans proc,
    (h3.keep 7 (by decide) (by decide)).trans proc,?_,h3.len,h3.mode,
    (h3.keep 5 (by decide) (by decide)).trans (h2.bp.trans (by decide)),
    y1,keep1,ram1,?_,?_⟩,(h3.keep 6 (by decide) (by decide)).trans array⟩
  · rw [h3.flags,k2 2 (by decide) (by decide) (by decide),k1 2 (by decide) (by decide)]
  · rw [h3.ram,h2.mem]
  · rw [h3.ram,h2.mem]
    exact Direct.UserCopy.saved_words saved_area top1

def Writable (m : Ram) (i : Fin 16) (a : Addr) : Prop :=
  UserCopy.Access.result m true i a 8 = 0

omit [Kernel.Proofs.NetworkConfig] in
private theorem pages {n : Ram} (fr : Frame (Pipe2Keep i) m n) :
    Frame (SlotInit.pages i) m n :=
  fr.mono fun p hp => boot_keep (UserState.pages_area i p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem writable (acc : access i x.ram x = 0) (reg : x.regs[6] = a)
    (fr : Frame (Pipe2Keep i) m x.ram) : Writable m i a := by
  unfold access at acc
  rw [reg,UserCopy.Access.result_frame (pages fr)] at acc
  exact acc

omit [Kernel.Proofs.NetworkConfig] in
theorem Writable.copied (ok : Writable m i a) (atCopy : AtCopy i x)
    (fr : Frame (Pipe2Keep i) m x.ram) (reg : x.regs[6] = a)
    (res : UserCopy.Bulk.Result true i x.regs[6] 0x123fed8 8 0x123fe80 0x202de3
      (copyCalled x) y) : y.regs[0] = 0 := by
  have keep : Frame (SlotInit.pages i) m (copyCalled x).ram :=
    (pages fr).trans ((copy_frameA atCopy).mono fun _ hp => (pages_low i hp).2)
  rw [res.result,UserCopy.Access.result_frame keep,reg]
  exact ok

end Kernel.Proofs.Direct.ChildCreate

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.FdPipe (slotAddr procAddr firstFree)
open SlotModel.FsRun.Pipe2 (slot_fd ofNat64)
open ProcessView (link)
variable {m n : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem Available.frame (h : Available m) (fr : Frame FsRun.TableBytes m n) :
    Available n := by
  have same (f : Fin 32) : ramReadU16 n (Transport.fdAddr link 1 f) =
      ramReadU16 m (Transport.fdAddr link 1 f) := by
    rw [FsRun.fd_low,LoaderSpan.word32 fr _ (FsRun.TableBytes.fd 1 f).byte,← FsRun.fd_low]
  dsimp only [Available]
  rw [same,same,same,same]
  exact h

omit [Kernel.Proofs.NetworkConfig] in
private theorem free (m : Ram) (f : Fin 32) :
    memLoad m (slotAddr (procAddr 1) (BitVec.ofNat 64 f.val)) 16 = 0 ↔
      ramReadU16 m (Transport.fdAddr link 1 f) = 0 := by
  rw [slot_fd,(FsRecovery.descriptor_reads m 1 f).1]
  exact ⟨fun h => UInt16.toBitVec_inj.mp h,congrArg UInt16.toBitVec⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Available.found (h : Available m) {f g : Nat} (hf : f < 32) (hg : g < 32)
    (first : firstFree m (procAddr 1) 0 32 = BitVec.ofNat 64 f)
    (second : firstFree m (procAddr 1) (f+1) (32-(f+1)) = BitVec.ofNat 64 g) :
    f = 2 ∧ g = 3 := by
  obtain ⟨busy0,busy1,idle2,idle3⟩ := h
  have h0 := mt (free m 0).mp busy0
  have h1 := mt (free m 1).mp busy1
  have h2 := (free m 2).mpr idle2
  have h3 := (free m 3).mpr idle3
  have fst : firstFree m (procAddr 1) 0 32 = BitVec.ofNat 64 2 := by
    rw [firstFree]
    split
    · next hit => exact (h0 hit).elim
    rw [firstFree]
    split
    · next hit => exact (h1 hit).elim
    rw [firstFree]
    split
    · rfl
    next miss => exact (miss h2).elim
  have ef := congrArg BitVec.toNat (first.symm.trans fst)
  rw [ofNat64 hf,ofNat64 (by decide : 2 < 32)] at ef
  rw [ef] at second
  have snd : firstFree m (procAddr 1) 3 29 = BitVec.ofNat 64 3 := by
    rw [firstFree]
    split
    · rfl
    next miss => exact (miss h3).elim
  have eg := congrArg BitVec.toNat (second.symm.trans snd)
  rw [ofNat64 hg,ofNat64 (by decide : 3 < 32)] at eg
  exact ⟨ef,eg⟩

end Kernel.Proofs.Direct.ChildCreate

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold.Fresh

structure Start (w : InitialWorld) (src h : PlatformState) (x : View) : Prop where
  entry : Frame FsRun.TableBytes src.cpu.external h.cpu.external
  pointer : x.regs[6] = src.cpu.GPR[7]
  flags : x.regs[2] = 0
  free : Available src.cpu.external
  tables : FsRun.RuntimeTables w h.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c0 src : PlatformState} {l l0 : Nat} {U : Fin 4 → Prop} {x u y : View}

def Done (src : PlatformState) (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) (l : Nat) (h : PlatformState)
    (x : View) (t : Nat) (c : PlatformState) : Prop :=
  Pipe2Done U w e sig b 1 l h x t c ∧ Outcome src c ∧
    (0 ≤ c.cpu.GPR[0].toInt → Inheritable c 1 2 ∧ Inheritable c 1 3)

omit [Kernel.Proofs.NetworkConfig] in
theorem Start.failed (st : Start w src h x) {c : PlatformState}
    (fr : Frame FsRun.Records h.cpu.external c.cpu.external)
    (neg : (view c).regs[0] = 0xffffffffffffffea ∨ (view c).regs[0] = 0xfffffffffffffff2 ∨
      (view c).regs[0] = 0xffffffffffffffe8) :
    Outcome src c ∧ (0 ≤ c.cpu.GPR[0].toInt → Inheritable c 1 2 ∧ Inheritable c 1 3) := by
  have bad : c.cpu.GPR[0].toInt < 0 := by
    change (view c).regs[0].toInt < 0
    rcases neg with hax | hax | hax <;> rw [hax] <;> decide
  exact ⟨.inl ⟨bad,st.entry.trans (fr.mono fun _ => FsRun.TableBytes.records)⟩,
    fun ok => (Int.not_lt.mpr ok bad).elim⟩

theorem errorReturn (st : Start w src h x) (ctx : Pipe2Ctx w e 1 a h x) (mid : Pipe2Mid U w e sig b 1 l h x u l0 c0)
    (my : Matches y (view c0)) (pc : y.pc = 0x202d09) (sp : y.regs[4] = 0x123fed0)
    (rax : y.regs[0] = 0xffffffffffffffea ∨ y.regs[0] = 0xfffffffffffffff2 ∨
      y.regs[0] = 0xffffffffffffffe8) :
    ∃ m, Resume.PlanCost e sig (Pipe2Tick U w e sig b) m l0 c0
      (fun l2 c => Done src U w e sig b l h x l2 c) := by
  obtain ⟨ready,hm,root,_,_⟩ := ctx.at mid.seg mid.keep
  have r (t : Nat) (ht : t < 32) : (view c0).regs[t] = y.regs[t] := by rw [my.regs]
  have pc0 : (view c0).pc = 0x202d09 := my.pc.trans pc
  have sp0 : (view c0).regs[4] = 0x123fed0 := (r 4 (by decide)).trans sp
  have cert := SlotModel.FsRun.Pipe2.epilogueK pc0 sp0 mid.words
  refine ⟨8,(Pipe2Seg.widen (U := U) (pipe2StackSeg (b := b) (l := l0) (i := 1) ctx.he ctx.hw
    ready mid.seg.kernel hm root cert)).weaken ?_⟩
  rintro l2 c ⟨seg2,z,⟨v,keep4,ram,ret⟩,mem,pcz,regsz⟩
  have zr (t : Nat) (ht : t < 32) : (view c).regs[t] = z.regs[t] := by rw [regsz]
  have back (q : Addr) : peek z.ram q = peek c0.cpu.external q :=
    congrArg (fun m => peek m q) (ret.mem.trans ram)
  have keepC : Frame (Pipe2Keep 1) c0.cpu.external c.cpu.external :=
    fun q hq => (mem q hq.1).trans (back q)
  have recC : Frame FsRun.Records c0.cpu.external c.cpu.external :=
    fun q hq => (mem q (FsRun.Records.input hq)).trans (back q)
  have ax : (view c).regs[0] = y.regs[0] := by
    rw [zr 0 (by decide),ret.regs 0 (by decide) (by decide),keep4 0 (by decide) (by decide),
      r 0 (by decide)]
  refine ⟨?_,st.failed (mid.recs.trans recC) (by rw [ax]; exact rax)⟩
  refine ⟨mid.seg.trans seg2,pcz.trans ret.pc,?_,?_,?_,mid.keep.trans keepC,
    fun rt => rt.frame (mid.recs.trans recC),?_,
    .inl (FsRun.TableBytes.channels ((mid.recs.trans recC).mono fun _ => FsRun.TableBytes.records))⟩
  · exact (zr 4 (by decide)).trans (ret.sp.trans (by decide))
  · rw [zr 3 (by decide),ret.bx]
    exact mid.saves 3 (by decide) (by decide)
  · rw [zr 15 (by decide),ret.r15]
    exact mid.saves 15 (by decide) (by decide)
  · rw [ax]
    rcases rax with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h1))

end Kernel.Proofs.Direct.ChildCreate

import Harness.Proofs.IrqFiniteSimulation
import Harness.Proofs.IrqErasedView
import Harness.Proofs.IrqMaskedPrefix
import Harness.Proofs.IrqReleaseCopies

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Harness.Spec.Runtime
open Channel RamfsPath Ramfs IrqMemory
open _root_.JobChannel.HTTPS.Agent.Low.Direct (StackPart Seen)
open Sched (M)
open _root_.JobChannel.Harness (chunkMax)
open Transfer.HybridCopy
open _root_.JobChannel.Harness.Workspace (fragment applyEdit)

theorem Ramfs.FileEntry.covered {r : KernelRun} {k depth : Nat} {root ret buf asked : Word}
    {wr : Bool} {slot : Fin 16} {fd : Fin 32} {idx : Fin 128}
    (a : Ramfs.FileEntry r k root ret wr depth slot fd idx buf asked) : r.Covered k := by
  letI := binding r k
  exact a.dest.covered

derive_irq Ramfs.FileEntry.covered

namespace CopyCuts

structure Prefixes (v : Irq.View) : Prop where
  kernel : ScheduledKernel v.real
  through : ∀ i, v.Covered i → Irq.FiniteSimulation v i

variable {v : Irq.View} {k l n : Nat} {sp ret root pa buf dst : Word}
  {who : Fin 16} {pipe : Harness.Pipe}
  {asked ans : Word} {slot : Fin 16} {d : Harness.Pipe} {idx : Fin 128}
  {fd : Fin 32} {i : Ramfs.Slot}

theorem Prefixes.copy {src dst : Nat → Word} (s : Prefixes v)
    (back : Irq.Pipes.Back v k l root ret sp) (ok : reg (Irq.Low.stage v l) 0 = 0)
    (mv : Irq.Low.Direct.Moved v k l src dst n (StackPart sp))
    (fromPlace : ∀ j < n, (src j).toNat < 0x1208fd8 ∨ 2^32 ≤ (src j).toNat)
    (toPlace : ∀ j < n, (dst j).toNat < 0x1208fd8 ∨ 2^32 ≤ (dst j).toNat)
    (lo : ∀ j < n, 0x211d60 ≤ (dst j).toNat) :
    IrqCopy v.real (v.cut k) (v.cut l) root ret sp src dst n := by
  letI := Irq.Low.binding v l
  have sim := s.through l (Irq.Pipes.Back.dest back).covered
  have ord := Irq.Low.Direct.Flow.order (Irq.Low.Direct.Moved.flow mv)
  exact ⟨⟨sim.reached (Irq.Pipes.Back.dest back),
    (sim.registers l (Nat.le_refl _) 4).trans (Irq.Pipes.Back.ptr back),
    fun j cal ne => sim.saved ord (Irq.Pipes.Back.keep back j cal ne),
    sim.flow (Irq.Low.Direct.Moved.flow mv)⟩,
    (sim.registers l (Nat.le_refl _) 0).trans ok,
    (sim.agree k ord).copy (sim.agree l (Nat.le_refl _)) fromPlace toPlace (Irq.Low.Direct.Moved.copied mv),
    (sim.flow (Irq.Low.Direct.Moved.flow mv)).toIrqFootprint.global (by
      intro who x hx hit
      unfold ProcRange at hx
      rcases hit with st | ⟨j,hj,rfl⟩
      · have := st.1
        omega
      · have := lo j hj
        omega)⟩

private theorem scratchAddr (cap : n ≤ chunkMax) (i : Nat) (hi : i < n) :
    (Pipes.scratch i).toNat < 0x1208fd8 := by
  rw [Pipes.scratchVal (Nat.lt_of_lt_of_le hi cap)]
  unfold chunkMax at cap
  omega

theorem copy_from_user_irq (s : Prefixes v)
    (a : Irq.Low.AtCall v k root 0x205970 ret sp (Roles.procAddr who) 0x629980 buf (num n))
    (low : ret.toNat < 2^32) (room : Space (v.state k).cpu.external sp 11)
    (ctx : Irq.Low.Transfer.HybridCopy.Context v k root who buf n false pa)
    (area : Pipes.Area (v.state k).cpu.external pipe) (pos : 0 < n) (cap : n ≤ chunkMax) :
    IrqCopy v.real (v.cut k) (v.cut (k+copyCost buf n)) root ret sp (Transfer.HybridCopy.bytes pa) Pipes.scratch n := by
  obtain ⟨back,ok,mv⟩ := Irq.Low.Transfer.HybridCopy.copy_from_user
    ⟨s.kernel.booted⟩ a low room ctx area pos cap
  have span := Irq.Low.Transfer.HybridCopy.Context.span ctx
  exact s.copy back ok mv (fun _ hi => .inr (span.bounds hi).1)
    (fun j hi => .inl (scratchAddr cap j hi))
    (fun j hi => by rw [Pipes.scratchVal (Nat.lt_of_lt_of_le hi cap)]; omega)

theorem copy_to_user_irq (s : Prefixes v)
    (a : Irq.Low.AtCall v k root 0x205b90 ret sp (Roles.procAddr who) buf 0x629980 (num n))
    (low : ret.toNat < 2^32) (room : Space (v.state k).cpu.external sp 11)
    (ctx : Irq.Low.Transfer.HybridCopy.Context v k root who buf n true pa)
    (area : Pipes.Area (v.state k).cpu.external pipe) (pos : 0 < n) (cap : n ≤ chunkMax) :
    IrqCopy v.real (v.cut k) (v.cut (k+copyCost buf n)) root ret sp Pipes.scratch (Transfer.HybridCopy.bytes pa) n := by
  obtain ⟨back,ok,mv⟩ := Irq.Low.Transfer.HybridCopy.copy_to_user
    ⟨s.kernel.booted⟩ a low room ctx area pos cap
  have span := Irq.Low.Transfer.HybridCopy.Context.span ctx
  exact s.copy back ok mv (fun j hi => .inl (scratchAddr cap j hi))
    (fun _ hi => .inr (span.bounds hi).1)
    (fun _ hi => Nat.le_trans (by decide) (span.bounds hi).1)

private theorem physicalString (sim : Irq.FiniteSimulation v l) (ord : k ≤ l)
    (span : Transfer.HybridCopy.Span (v.state k).cpu.external who buf n false pa)
    (dest : CharBuffer (v.state k).cpu.external dst n)
    {count : Nat} {ans : Word}
    (reply : StringOutcome (v.state k).cpu.external (v.state l).cpu.external pa dst n count ans) :
    StringOutcome (M v.real (v.cut k)) (M v.real (v.cut l)) pa dst n count ans := by
  have read (i : Nat) (hi : i < n) :
      memLoad (M v.real (v.cut k)) (Transfer.HybridCopy.bytes pa i) 8 =
        memLoad (v.state k).cpu.external (Transfer.HybridCopy.bytes pa i) 8 := by
    apply Sched.loadEq
    intro j hj
    have eq : j = 0 := by omega
    subst j
    rw [show Transfer.HybridCopy.bytes pa i + BitVec.ofNat 64 0 = Transfer.HybridCopy.bytes pa i from BitVec.add_zero _]
    exact (sim.agree k ord).high _ (.inr (span.bounds hi).1)
  have write (i : Nat) (hi : i < n) :
      memLoad (M v.real (v.cut l)) (dst + num i) 8 =
        memLoad (v.state l).cpu.external (dst + num i) 8 :=
    (sim.agree l (Nat.le_refl _)).load _ _ (by rw [dest.addr hi]; have := dest.hi; omega)
  have prefixOk {i : Nat} (le : i ≤ n)
      (pre : CopiedChars (v.state k).cpu.external (v.state l).cpu.external pa dst i) :
      CopiedChars (M v.real (v.cut k)) (M v.real (v.cut l)) pa dst i := by
    intro j hj
    rw [read j (by omega),write j (by omega)]
    exact pre j hj
  cases reply with
  | done hi pre term written =>
    exact .done hi (prefixOk (Nat.le_of_lt hi) pre) ((read _ hi).trans term)
      ((write _ hi).trans written)
  | exhausted pre => exact .exhausted (prefixOk (Nat.le_refl _) pre)

theorem copy_str_from_user_irq (s : Prefixes v)
    (a : Irq.Low.AtCall v k root 0x205db0 ret sp (Roles.procAddr who) dst buf (num n))
    (low : ret.toNat < 2^32) (room : Space (v.state k).cpu.external sp 9)
    (ctx : Irq.Low.Transfer.HybridCopy.Context v k root who buf n false pa)
    (dest : CharBuffer (v.state k).cpu.external dst n) :
    ∃ l count, count ≤ n ∧
      IrqSyscallResult v.real (v.cut k) (v.cut l) root ret sp (irqReg v.real (v.cut l) 0)
        (StrMask sp dst count) ∧
      StringOutcome (M v.real (v.cut k)) (M v.real (v.cut l)) pa dst n count
        (irqReg v.real (v.cut l) 0) := by
  obtain ⟨l,count,le,ret,reply⟩ := Irq.Low.Transfer.HybridCopy.copy_str_from_user
    ⟨s.kernel.booted⟩ a low room ctx dest
  letI := Irq.Low.binding v l
  have sim := s.through l (Irq.Low.Channel.SyscallResult.dest ret).covered
  have ord := Irq.Low.Direct.Flow.order (Irq.Low.Channel.SyscallResult.flow ret)
  refine ⟨l,count,le,?_⟩
  rw [sim.registers l (Nat.le_refl _)]
  exact ⟨sim.syscallResult ret,physicalString sim ord (Irq.Low.Transfer.HybridCopy.Context.span ctx)
    dest reply⟩

theorem crossing_from_user_irq (s : Prefixes v)
    (c : Irq.Low.Transfer.HybridCopy.Crossing v k root who buf n)
    (a : Irq.Low.AtCall v k root 0x205970 ret sp (Roles.procAddr who) 0x629980 buf (num n))
    (low : ret.toNat < 2^32) (room : Space (v.state k).cpu.external sp 11)
    (area : Pipes.Area (v.state k).cpu.external pipe) :
    IrqCopy v.real (v.cut k) (v.cut (k+(295+5*n))) root ret sp
      (Transfer.HybridCopy.bytes (Transfer.HybridCopy.physical who buf.toNat)) Pipes.scratch n := by
  have parts := Irq.Low.Transfer.HybridCopy.Crossing.parts c
  have count := crossCost (Irq.Low.Transfer.HybridCopy.Crossing.low c)
    (Irq.Low.Transfer.HybridCopy.Crossing.cross c)
  rw [←count.2.2]
  exact copy_from_user_irq s a low room (Irq.Low.Transfer.HybridCopy.Crossing.context c)
    area (Nat.lt_trans parts.1 parts.2.1) (Irq.Low.Transfer.HybridCopy.Crossing.cap c)

theorem crossing_to_user_irq (s : Prefixes v)
    (c : Irq.Low.Transfer.HybridCopy.Crossing v k root who buf n)
    (a : Irq.Low.AtCall v k root 0x205b90 ret sp (Roles.procAddr who) buf 0x629980 (num n))
    (low : ret.toNat < 2^32) (room : Space (v.state k).cpu.external sp 11)
    (area : Pipes.Area (v.state k).cpu.external pipe) :
    IrqCopy v.real (v.cut k) (v.cut (k+(295+5*n))) root ret sp
      Pipes.scratch (Transfer.HybridCopy.bytes (Transfer.HybridCopy.physical who buf.toNat)) n := by
  have parts := Irq.Low.Transfer.HybridCopy.Crossing.parts c
  have count := crossCost (Irq.Low.Transfer.HybridCopy.Crossing.low c)
    (Irq.Low.Transfer.HybridCopy.Crossing.cross c)
  rw [←count.2.2]
  exact copy_to_user_irq s a low room (Irq.Low.Transfer.HybridCopy.Crossing.context c)
    area (Nat.lt_trans parts.1 parts.2.1) (Irq.Low.Transfer.HybridCopy.Crossing.cap c)

theorem crossing_string_irq (s : Prefixes v)
    (c : Irq.Low.Transfer.HybridCopy.Crossing v k root who buf n)
    (a : Irq.Low.AtCall v k root 0x205db0 ret sp (Roles.procAddr who) dst buf (num n))
    (low : ret.toNat < 2^32) (room : Space (v.state k).cpu.external sp 9)
    (dest : CharBuffer (v.state k).cpu.external dst n)
    (firstNZ : ∀ j < cut buf,
      memLoad (M v.real (v.cut k)) (Transfer.HybridCopy.bytes (Transfer.HybridCopy.physical who buf.toNat) j) 8 ≠ 0) :
    ∃ l count, cut buf < count ∧ count ≤ n ∧
      IrqSyscallResult v.real (v.cut k) (v.cut l) root ret sp (irqReg v.real (v.cut l) 0)
        (StrMask sp dst count) ∧
      StringOutcome (M v.real (v.cut k)) (M v.real (v.cut l))
        (Transfer.HybridCopy.physical who buf.toNat) dst n count (irqReg v.real (v.cut l) 0) := by
  obtain ⟨l,count,le,back,out⟩ := copy_str_from_user_irq s a low room
    (Irq.Low.Transfer.HybridCopy.Crossing.context c) dest
  refine ⟨l,count,?_,le,back,out⟩
  generalize irqReg v.real (v.cut l) 0 = val at out
  cases out with
  | done _ _ term _ =>
    exact Nat.lt_succ_of_le (Nat.le_of_not_lt fun lt => firstNZ _ lt term)
  | exhausted _ => exact (Irq.Low.Transfer.HybridCopy.Crossing.parts c).2.1

private theorem fileReturn (a : Irq.FiniteSimulation v k) (b : Irq.FiniteSimulation v l)
    (dest : Irq.Low.Reached v l root ret)
    (ptr : reg (Irq.Low.stage v l) 4 = reg (Irq.Low.stage v k) 4+8)
    (rax : reg (Irq.Low.stage v l) 0 = ans)
    (saved : ∀ j, callee j → j ≠ 4 → reg (Irq.Low.stage v l) j = reg (Irq.Low.stage v k) j)
    (frame : ∀ x : Word, x.toNat < 0x222ae0 → ¬RangeMask (positionAddr idx) 8 x →
      (v.state l).cpu.external[x]? = (v.state k).cpu.external[x]?) :
    IrqFileReturn v.real (v.cut k) (v.cut l) root ret ans := by
  refine ⟨b.reached dest,?_,(b.registers l (Nat.le_refl _) 0).trans rax,
    fun j c ne => (b.registers l (Nat.le_refl _) j).trans
      ((saved j c ne).trans (a.registers k (Nat.le_refl _) j).symm),?_⟩
  · rw [b.registers l (Nat.le_refl _),a.registers k (Nat.le_refl _),ptr]
  · intro x low
    have := ofileAddr_bounds idx
    have := position_val idx
    exact ((b.agree l (Nat.le_refl _)).low x (by omega)).trans
      ((frame x (by omega) (by unfold RangeMask; omega)).trans ((a.agree k (Nat.le_refl _)).low x (by omega)).symm)

theorem sysRead_refines_read_irq (s : Prefixes v)
    (a : Irq.Low.Ramfs.FileEntry v k root ret false 12 slot fd idx buf asked)
    (ok : flagsWord (v.state k).cpu.external idx &&& 3 ≠ 1)
    (which : ofileIdx (v.state k).cpu.external idx = BitVec.ofNat 32 i.val)
    (ctx : Irq.Low.Transfer.HybridCopy.Context v k root slot buf (amount asked) true pa)
    (area : Pipes.Area (v.state k).cpu.external d)
    (res : Ramfs.Resident (v.state k).cpu.external)
    (pages : ReadPool (M v.real (v.cut k))) (inv : RamfsInvariants (M v.real (v.cut k))) :
    let m := M v.real (v.cut k)
    let n := requestedRead m idx i (amount asked)
    ∃ l, IrqFileReturn v.real (v.cut k) (v.cut l) root ret (num n) ∧
      filePosition (M v.real (v.cut l)) idx = filePosition m idx + num n ∧
      buffer (M v.real (v.cut l)) (Transfer.HybridCopy.bytes pa) n =
        ((inodeBytes m i).drop (filePosition m idx).toNat).take (amount asked) := by
  have init := s.through k (Irq.Low.Ramfs.FileEntry.covered a)
  have start := init.agree k (Nat.le_refl _)
  obtain ⟨inv',pages',same⟩ := start.symm.filesystem inv pages
  obtain ⟨l,h,contents,_⟩ := Irq.Low.Transfer.HybridCopy.sysRead_refines_read
    ⟨s.kernel.booted⟩ a ok which ctx area res pages' inv'
  have span := Irq.Low.Transfer.HybridCopy.Context.span ctx
  letI := Irq.Low.binding v l
  have dest := Irq.Low.Transfer.HybridCopy.FileReadResult.dest h
  have endSim := s.through l dest.covered
  have out := fileReturn (idx := idx) init endSim dest
    (Irq.Low.Transfer.HybridCopy.FileReadResult.rsp h)
    (Irq.Low.Transfer.HybridCopy.FileReadResult.rax h)
    (Irq.Low.Transfer.HybridCopy.FileReadResult.saved h)
    (fun x low => Irq.Low.Transfer.HybridCopy.FileReadResult.frame h x (by omega))
  dsimp only
  unfold requestedRead readLen
  rw [start.position,start.disk.filesystem.size]
  refine ⟨l,out,?_,?_⟩
  · rw [(endSim.agree l (Nat.le_refl _)).position]
    exact Irq.Low.Transfer.HybridCopy.FileReadResult.cursor h
  · rw [←same i]
    refine Eq.trans ((endSim.agree l (Nat.le_refl _)).buffer ?_) contents
    intro j hj
    exact .inr (span.bounds (Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _))).1

theorem sysWrite_file_refines_patch_irq (s : Prefixes v)
    (a : Irq.Low.Ramfs.FileEntry v k root ret true 18 slot fd idx buf asked)
    (ok : flagsByte (v.state k).cpu.external idx &&& 3 ≠ 0)
    (which : ofileIdx (v.state k).cpu.external idx = BitVec.ofNat 32 i.val)
    (ctx : Irq.Low.Transfer.HybridCopy.Context v k root slot buf (amount asked) false pa)
    (area : Pipes.Area (v.state k).cpu.external d)
    (res : Ramfs.Resident (v.state k).cpu.external) (pos : 0 < amount asked)
    (spec : CanWrite (v.state k).cpu.external i
      (writePosition (v.state k).cpu.external idx i).toNat (amount asked))
    (files : Harness.Workspace.Store) (id : Harness.Workspace.Inode)
    (same : files id = inodeBytes (M v.real (v.cut k)) i) :
    let m := M v.real (v.cut k)
    let off := (writePosition m idx i).toNat
    let data := buffer m (Transfer.HybridCopy.bytes pa) (amount asked)
    ∃ l done, IrqFileReturn v.real (v.cut k) (v.cut l) root ret
        (if done = 0 then noSpace else num done) ∧
      filePosition (M v.real (v.cut l)) idx =
        (let value := if done = 0 then noSpace else num done
         if value.toInt ≤ 0 then writePosition m idx i else writePosition m idx i + value) ∧
      done ≤ amount asked ∧ (done < amount asked → Exhausted (M v.real (v.cut l))) ∧
      RamfsInvariants (M v.real (v.cut l)) ∧ ReadPool (M v.real (v.cut l)) ∧
      inodeBytes (M v.real (v.cut l)) i = (if done = 0 then files id
        else applyEdit files (.patch id off (fragment data done)) id) ∧
      ∀ j, j ≠ i → inodeBytes (M v.real (v.cut l)) j = inodeBytes m j := by
  have init := s.through k (Irq.Low.Ramfs.FileEntry.covered a)
  have start := init.agree k (Nat.le_refl _)
  have before := start.disk.filesystem.contents spec.inv spec.pages
  obtain ⟨l,done,h,le,short,post,pages,patch,other⟩ :=
    Irq.Low.Transfer.HybridCopy.sysWrite_file_refines_patch ⟨s.kernel.booted⟩ a ok which ctx
      area res pos spec files id (same.trans (before i))
  have span := Irq.Low.Transfer.HybridCopy.Context.span ctx
  letI := Irq.Low.binding v l
  have dest := Irq.Low.Ramfs.FileWriteResult.dest h
  have endSim := s.through l dest.covered
  have out := fileReturn init endSim dest
    (Irq.Low.Ramfs.FileWriteResult.rsp h) (Irq.Low.Ramfs.FileWriteResult.rax h)
    (Irq.Low.Ramfs.FileWriteResult.saved h) (Irq.Low.Ramfs.FileWriteResult.frame h)
  have stop := endSim.agree l (Nat.le_refl _)
  obtain ⟨inv',pages',after⟩ := stop.filesystem post pages
  refine ⟨l,done,out,?_,le,fun lt => stop.disk.filesystem.exhausted (short lt),inv',pages',?_,
    fun j ne => (after j).trans ((other j ne).trans (before j).symm)⟩
  · rw [stop.position,start.offset]
    exact Irq.Low.Ramfs.FileWriteResult.cursor h
  have payload := start.buffer (f := Transfer.HybridCopy.bytes pa) (len := amount asked)
    (fun _ h => .inr (span.bounds h).1)
  rw [after,patch,payload,start.offset]

theorem Prefixes.scheduledCopies (sim : Prefixes v) : Release.ScheduledCopies v := by
  constructor
  · intro k n sp ret root pa buf who pipe a low room ctx area pos cap
    exact copy_from_user_irq sim a low room ctx area pos cap
  · intro k n sp ret root pa buf who pipe a low room ctx area pos cap
    exact copy_to_user_irq sim a low room ctx area pos cap
  · intro k n sp ret root pa buf dst who a low room ctx dest
    exact copy_str_from_user_irq sim a low room ctx dest
  · intro k n sp ret root buf who pipe c a low room area
    exact crossing_from_user_irq sim c a low room area
  · intro k n sp ret root buf who pipe c a low room area
    exact crossing_to_user_irq sim c a low room area
  · intro k n sp ret root buf dst who c a low room dest firstNZ
    exact crossing_string_irq sim c a low room dest firstNZ

theorem Prefixes.scheduledFiles (sim : Prefixes v) : Release.ScheduledFiles v := by
  constructor
  · intro k ret root pa buf asked slot d idx fd i a ok which ctx area res pages inv
    exact sysRead_refines_read_irq sim a ok which ctx area res pages inv
  · intro k ret root pa buf asked slot d idx fd i a ok which ctx area res pos spec files id same
    exact sysWrite_file_refines_patch_irq sim a ok which ctx area res pos spec files id same

end CopyCuts

end JobChannel.HTTPS.Agent.Low

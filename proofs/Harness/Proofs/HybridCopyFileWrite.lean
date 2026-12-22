import Harness.Proofs.HybridCopyBridge
import Harness.Proofs.FileReadWrite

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
variable {r : KernelRun} {k l n j : Nat} {root buf sp ret va pa hub : Word}
variable {who : Fin 16} {mem mem' : Ram}

open Channel Startup Startup.Window Ramfs
variable {t len : Nat} {asked value : Word} {slot : Fin 16} {d : Harness.Pipe}
  {idx : Fin 128} {i : Ramfs.Slot} {fd : Fin 32}

structure WriteInput (r : KernelRun) (k n : Nat) (root ret pa : Word)
    (idx : Fin 128) (len : Nat) : Prop where
  dest : Reached r (k+n) root 0x20280c
  stack : Returning r k (k+n) true ret
  count : reg (stage r (k+n)) 3 = num len
  ptr : reg (stage r (k+n)) 14 = ofileAddr idx
  bytes : ∀ j < len, (r.state (k+n)).cpu.external[Pipes.scratch j]? =
    (r.state k).cpu.external[HybridCopy.bytes pa j]?
  lower : ∀ x : Word, x.toNat < 0x629980 →
    (r.state (k+n)).cpu.external[x]? = (r.state k).cpu.external[x]?
  high : High (r.state (k+n)).cpu.external (r.state k).cpu.external
  fixed : fixedPart (stage r (k+n)) = fixedPart (stage r k)
  room : Space (r.state (k+n)).cpu.external (reg (stage r (k+n)) 4) 18
  waits : Pipes.Frames r k 0 → Pipes.Waits r k 0 n

theorem sys_write_input {d : Harness.Pipe} (o : Ordinary r)
    (s : FileEntry r k root ret true 18 slot fd idx buf asked)
    (ok : flagsByte (r.state k).cpu.external idx &&& 3 ≠ 0) (pos : 0 < amount asked)
    (ctx : Context r k root slot buf (amount asked) false pa)
    (area : Pipes.Area (r.state k).cpu.external d) :
    WriteInput r k (30 + copyCost buf (amount asked) + 4) root ret pa idx (amount asked) := by
  have a := fileWriteCall (depth := 17) o s ok
  have cap := amount_bound asked
  have copy := ctx.move (fun x _ => a.over.frame x (by omega)) a.high
  obtain ⟨bk,ax,mv⟩ := copy_from_user (buf:=buf) (n:=amount asked) o a.seen (by decide) (a.room.limit (by decide))
    copy (a.over.frame.area area) pos cap
  have res := Ramfs.afterCheck true o bk.dest
  rw [ite_eq_left ax] at res
  constructor <;> try rw [← Nat.add_assoc k (30 + copyCost buf (amount asked)), ← Nat.add_assoc k 30]
  · exact res.dest
  · exact Ramfs.checkRestore (a.resume _ bk) res
  · rw [res.regs 3 (by decide),bk.keep 3 (by decide) (by decide),a.count]
  · rw [res.regs 14 (by decide),bk.keep 14 (by decide) (by decide)]
    exact a.ptr
  · intro j hj
    have loc := Pipes.scratchVal (Nat.lt_of_lt_of_le hj cap)
    unfold Harness.chunkMax at cap
    rw [res.still.frame _ (by omega),mv.copied j hj]
    exact a.high.ram _ (.inr (ctx.span.bounds hj).1)
  · intro x hx
    rw [res.still.frame _ (by omega),mv.flow.frame _ (.inl (by omega)) ?_,a.over.frame _ (by omega)]
    rintro (hs | ⟨j,hj,rfl⟩)
    · have := hs.1; omega
    · have := Pipes.scratchVal (Nat.lt_of_lt_of_le hj cap); omega
  · intro x hx
    rw [res.still.high.ram x hx,mv.flow.frame x (.inr hx) ?_,a.high.ram x hx]
    have top := a.seen.cell.hi
    unfold remoteByte at hx
    rintro (stk | ⟨j,hj,rfl⟩)
    · have := stk.2; omega
    · have := Pipes.scratchVal (Nat.lt_of_lt_of_le hj cap)
      unfold Harness.chunkMax at cap
      omega
  · exact res.still.high.fixed.trans (mv.flow.fixed.trans a.high.fixed)
  · rw [res.regs 4 (by decide),bk.ptr,BitVec.sub_add_cancel]
    have mem := fun x (c : Cell (r.state (k+30)).cpu.external x) =>
      (mv.flow.cell c).transport res.still.frame
    exact ⟨mem _ a.seen.cell,a.room.move mem⟩
  · intro start
    have head := Pipes.Over.wait (k:=k) (n:=0) (t:=30) a.over start
    have mid : Pipes.Waits r k 30 (30 + copyCost buf (amount asked)) := by
      refine flowWaits (P := fun x => StackPart (reg (stage r (k+27)) 4 - 8) x ∨ Direct.Seen Pipes.scratch (amount asked) x) ?_ ?_ head.frames
      · rw [← Nat.add_assoc]; exact mv.flow
      · intro e x _ hx
        have bound := Pipes.baseLow e
        rintro (hs | ⟨j,hj,rfl⟩)
        · have := hs.1; omega
        · have := Pipes.scratchVal (Nat.lt_of_lt_of_le hj cap); omega
    exact (head.trans mid).trans (Pipes.Waits.plain mid.frames (by rw [← Nat.add_assoc k (30 + copyCost buf (amount asked)), ← Nat.add_assoc k 30]; exact res.still))
theorem WriteInput.disk (s : WriteInput r k n root ret pa idx len) :
    SameDisk (r.state (k+n)).cpu.external (r.state k).cpu.external := ⟨s.lower,s.high⟩

theorem WriteInput.position (s : WriteInput r k n root ret pa idx len) (i : Slot) :
    writePosition (r.state (k+n)).cpu.external idx i = writePosition (r.state k).cpu.external idx i := by
  have := ofileAddr_bounds idx
  have := position_val idx
  have u : (ofileAddr idx+13).toNat = (ofileAddr idx).toNat+13 :=
    Pipes.small_add (a:=ofileAddr idx) (i:=13) (by omega)
  have := inodeAt_val i
  have := i.isLt
  have z : (inodeAt i+8).toNat = (inodeAt i).toNat+8 :=
    Pipes.small_add (a:=inodeAt i) (i:=8) (by omega)
  unfold writePosition appendByte filePosition sizeWord
  rw [s.disk.load _ 8 (by omega),s.disk.load _ 64 (by omega),s.disk.load _ 64 (by omega)]

structure WriteEntry (r : KernelRun) (k n l : Nat) (root ret pa : Word)
    (idx : Fin 128) (i : Slot) (len : Nat) : Prop where
  input : WriteInput r k n root ret pa idx len
  call : WriteCall r (k+n) l root ret idx i len (reg (stage r (k+n)) 4)
  offset : reg (stage r l) 6 = writePosition (r.state k).cpu.external idx i
  tables : LiveTables (r.state l).cpu.external
  bytes : ∀ j < len, (r.state l).cpu.external[Pipes.scratch j]? =
    (r.state k).cpu.external[HybridCopy.bytes pa j]?
  cap : len ≤ 4096
  waits : Pipes.Frames r k 0 → Pipes.Waits r k 0 (l-k)

theorem sys_write_enter (o : Ordinary r) (s : FileEntry r k root ret true 18 slot fd idx buf asked)
    (ok : flagsByte (r.state k).cpu.external idx &&& 3 ≠ 0)
    (which : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 i.val)
    (ctx : Context r k root slot buf (amount asked) false pa)
    (area : Pipes.Area (r.state k).cpu.external d)
    (res : Ramfs.Resident (r.state k).cpu.external) (pos : 0 < amount asked) :
    ∃ n l, WriteEntry r k n l root ret pa idx i (amount asked) := by
  have input : ∃ n, WriteInput r k n root ret pa idx (amount asked) := by
    exact ⟨_,sys_write_input o s ok pos ctx area⟩
  obtain ⟨n,a⟩ := input
  have tables : LiveTables (r.state (k+n)).cpu.external := by
    intro x lo hi; rw [a.lower x (by omega)]; exact s.tables x lo hi
  have mem : Ramfs.Resident (r.state (k+n)).cpu.external := by
    intro x lo hi; rw [a.lower x (by omega)]; exact res x lo hi
  have := ofileAddr_bounds idx
  have := ofile8_toNat idx
  have which' : ofileIdx (r.state (k+n)).cpu.external idx = BitVec.ofNat 32 i.val :=
    (a.disk.load (ofileAddr idx+8) 32 (by omega)).trans which
  obtain ⟨l,atCall⟩ := sys_write_call (ret:=ret) o a.dest a.ptr a.count tables mem which' (a.room.limit (by decide))
  have cap := amount_bound asked
  have loc := position_val idx
  refine ⟨n,l,a,atCall,atCall.offset.trans (a.position i),tables.flow atCall.flow,?_,cap,?_⟩
  · intro j hj
    have := Pipes.scratchVal (i:=j) (Nat.lt_of_lt_of_le hj cap)
    exact (atCall.flow.frame _ (.inl (by omega)) (by unfold StackPart RangeMask; omega)).trans (a.bytes j hj)
  · intro frames
    refine QuietPipes.extend (.ofFlow atCall.flow ?_) (a.waits frames)
    intro e x lo hi
    have := Pipes.baseVal e
    have := Pipes.baseLow e
    unfold StackPart RangeMask
    omega

theorem WriteEntry.finish (a : WriteEntry r k n l root ret pa idx i len) (o : Ordinary r)
    (back : SyscallResult r l t root 0x20283e (reg (stage r l) 4) value
      (WriteKernelMask (reg (stage r l) 4))) :
    ∃ u, FileWriteResult r k u root ret idx i value ∧
      Flow r t u (RangeMask (positionAddr idx) 8) := by
  have mem := a.call.entry.stack.words.first.toCell
  have lo := mem.lo
  have hi := mem.hi
  have restore : Pipes.Back r l t root 0x20283e (reg (stage r l) 4) := by
    refine ⟨back.dest,back.rsp,back.callee,?_⟩
    intro x low high
    rw [stepUp mem] at low
    exact back.flow.frame x (.inl high) (by unfold WriteKernelMask StackPart RamfsBytes; omega)
  rw [a.call.stack] at restore
  have stack := a.call.resume k t a.input.stack restore
  have bd := ofileAddr_bounds idx
  have loc := position_val idx
  have old : filePosition (r.state t).cpu.external idx = writePosition (r.state k).cpu.external idx i := by
    refine (flowMemLoadEq back.flow (positionAddr idx) 64 (by omega) ?_).trans
      (a.call.cursor.trans (a.input.position i))
    intro j hj
    have := Pipes.small_add (a:=positionAddr idx) (i:=j) (by omega)
    unfold WriteKernelMask StackPart RamfsBytes; omega
  obtain ⟨u,exit,tail,eq⟩ := sys_write_finish o back.dest stack
    ((back.callee 14 (by decide) (by decide)).trans a.call.file) (a.tables.flow back.flow)
  rw [back.rax] at exit
  rw [back.rax,old] at eq
  refine ⟨_,⟨exit.dest,exit.ptr,exit.answer,exit.saved,?_,eq,?_⟩,tail⟩
  · intro frames
    have quiet : QuietPipes r l (u+4) := by
      refine (QuietPipes.ofFlow back.flow ?_).trans (.ofFlow tail ?_)
      · intro e x _ hx
        have v := Pipes.baseVal e
        have b := (Pipes.index e).isLt
        have := Pipes.baseLow e
        unfold WriteKernelMask StackPart RamfsBytes; omega
      · intro e x hx _
        have := Pipes.baseVal e
        unfold RangeMask; omega
    have le := a.call.flow.order
    have eq : k+(l-k) = l := by omega
    exact QuietPipes.extend (l:=u+4) (k:=k) (n:=l-k) (by rw [eq]; exact quiet) (a.waits frames)
  · intro x hx away
    rw [tail.frame x (.inl (by omega)) away,
      back.flow.frame x (.inl (by omega)) (by unfold WriteKernelMask StackPart RamfsBytes; omega),
      a.call.flow.frame x (.inl (by omega)) (by
        rintro (hit|hit)
        · have := hit.1; omega
        · exact away hit)]
    exact a.input.lower _ (by omega)

theorem WriteEntry.initial (a : WriteEntry r k n l root ret pa idx i len) :
    SameFilesystem (r.state l).cpu.external (r.state k).cpu.external := by
  have hi := a.input.stack.cells.first.hi
  have s := fs_position a.call.flow (by omega)
  exact ⟨fun x hx loc => (s.low x hx loc).trans (a.input.lower x hx),s.high.trans a.input.high⟩

theorem WriteEntry.run (a : WriteEntry r k n l root ret pa idx i len)
    (o : Ordinary r) (ctx : Context r k root slot buf len false pa)
    (res : Ramfs.Resident (r.state k).cpu.external) (pos : 0 < len)
    (spec : CanWrite (r.state k).cpu.external i (writePosition (r.state k).cpu.external idx i).toNat len) :
    ∃ t done, KernelWrite syscallBuffer r l t root 0x20283e i
      (writePosition (r.state k).cpu.external idx i).toNat len done := by
  let off := (writePosition (r.state k).cpu.external idx i).toNat
  have same := a.initial
  have space : Space (r.state l).cpu.external (reg (stage r l) 4) 17 := by
    rw [a.call.stack]
    exact (flowSpace a.call.flow a.input.room).rest
  have old : Ramfs.Resident (r.state l).cpu.external := by
    intro x lo hi
    rw [same.low _ (by omega) (.inr lo)]
    exact res x lo hi
  have map : Direct.Mapped r l root := ctx.map.keep ⟨same.high,a.call.flow.fixed.trans a.input.fixed⟩
  have scratch : Clearable (r.state l).cpu.external 0x629980 len := by
    have cap := a.cap
    refine ⟨by decide,by change 0x629980+len ≤ 0x1600000; omega,?_⟩
    intro j hj
    change ((r.state l).cpu.external[Pipes.scratch j]?).isSome
    rw [a.bytes j hj]; exact ctx.resident j hj
  have si : reg (stage r l) 6 = num off := by
    rw [a.offset]
    simp [num,off]
  have aligned : (pool (r.state l).cpu.external).toNat%4096 = 0 := by
    rw [pool,same.load _ _ (by decide) (by decide)]
    exact spec.aligned
  have running : generation (r.state l).cpu.external i ≠ 0 := by
    have := inodeAt_val i; have := i.isLt
    rw [generation,same.load _ _ (by omega) (by omega)]
    exact spec.live
  exact ramfs_write_kernel (io:=syscallBuffer) o a.call.entry space old a.tables map scratch
    a.call.ino si a.call.src a.call.count pos
    ⟨same.inv spec.inv,same.pages spec.pages,aligned,running,spec.index,spec.limit⟩

theorem sys_write_file (o : Ordinary r)
    (s : FileEntry r k root ret true 18 slot fd idx buf asked)
    (ok : flagsByte (r.state k).cpu.external idx &&& 3 ≠ 0)
    (which : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 i.val)
    (ctx : Context r k root slot buf (amount asked) false pa)
    (area : Pipes.Area (r.state k).cpu.external d) (res : Ramfs.Resident (r.state k).cpu.external)
    (pos : 0 < amount asked)
    (spec : CanWrite (r.state k).cpu.external i (writePosition (r.state k).cpu.external idx i).toNat
      (amount asked)) :
    ∃ u done, FileWriteResult r k u root ret idx i (if done = 0 then noSpace else num done) ∧
      done ≤ amount asked ∧ (done < amount asked → Exhausted (r.state u).cpu.external) := by
  obtain ⟨n,l,a⟩ := sys_write_enter o s ok which ctx area res pos
  obtain ⟨t,done,w⟩ := a.run o ctx res pos spec
  obtain ⟨u,exit,flow⟩ := a.finish o w.result
  have final := fs_position (sp:=0x1200000) (idx:=idx)
    (flow.allow (fun _ hx => .inr hx)) (by decide)
  exact ⟨u,done,exit,w.le,fun lt => final.exhausted (w.exhausted lt)⟩

end JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy

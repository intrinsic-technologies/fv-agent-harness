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

theorem sys_read_input (o : Ordinary r)
    (s : FileEntry r k root ret false 12 slot fd idx buf asked)
    (ok : flagsWord (r.state k).cpu.external idx &&& 3 ≠ 1) (pos : 0 < amount asked)
    (ctx : Context r k root slot buf (amount asked) true pa) :
    ReadInput r k (k+38+checkCost buf (amount asked)+4) root ret slot idx buf (amount asked) := by
  have a := fileReadCall (depth:=11) o s ok
  have ready := ctx.move (fun x _ => a.over.frame x (by omega)) a.high
  obtain ⟨back,zero,fl⟩ := uaccess_ok (d:=true) (buf:=buf) (n:=amount asked) o a.seen (by decide)
    a.room.fst ready.words ready.span pos (amount_bound asked)
  have high := stackHigh fl (by have := a.seen.cell.hi; omega)
  have res := Ramfs.afterCheck false o back.dest
  rw [ite_eq_left zero] at res
  have mem := fun x (c : Cell (r.state (k+38)).cpu.external x) => (fl.cell c).transport res.still.frame
  refine ⟨res.dest,Ramfs.checkRestore (a.resume _ back) res,(a.over.trans (stackStatic fl)).trans (.plain res.still),
    res.still.high.trans (high.trans a.high),?_,?_,?_,?_,?_⟩
  · rw [res.regs 4 (by decide),back.ptr,BitVec.sub_add_cancel]
    exact ⟨mem _ a.seen.cell,a.room.move mem⟩
  · rw [res.regs 3 (by decide),back.keep 3 (by decide) (by decide),a.count]
  · rw [res.regs 12 (by decide),back.keep 12 (by decide) (by decide)]
    exact a.ptr
  · rw [res.regs 14 (by decide),back.keep 14 (by decide) (by decide)]
    exact a.dest rfl
  · rw [res.regs 15 (by decide),back.keep 15 (by decide) (by decide)]
    exact a.process rfl

structure ReadBuffer (r : KernelRun) (k t : Nat) (root ret : Word) (slot : Fin 16)
    (idx : Fin 128) (i : Slot) (buf : Word) (n : Nat) (pa : Word) (d : Harness.Pipe) : Prop where
  pc : Reached r t root 0x2026d1
  stack : Returning r k t false ret
  room : Space (r.state t).cpu.external (reg (stage r t) 4) 12
  result : reg (stage r t) 0 = num n
  file : reg (stage r t) 12 = ofileAddr idx
  proc : reg (stage r t) 15 = Roles.procAddr slot
  address : reg (stage r t) 14 = buf
  cap : n ≤ 4096
  same : SameDisk (r.state t).cpu.external (r.state k).cpu.external
  quiet : QuietPipes r k t
  ctx : Context r t root slot buf n true pa
  area : Pipes.Area (r.state t).cpu.external d
  bytes : ∀ j < n, (r.state t).cpu.external[Pipes.scratch j]? =
    some (ramfsByte (r.state k).cpu.external i ((filePosition (r.state k).cpu.external idx).toNat+j))

theorem sys_read_buffer (o : Ordinary r) (a : ReadCall r k l root ret slot idx i buf n)
    (ctx : Context r k root slot buf n true pa) (area : Pipes.Area (r.state k).cpu.external d)
    (cap : n ≤ 4096) (res : Ramfs.Resident (r.state k).cpu.external)
    (pages : ReadPool (r.state k).cpu.external) (inv : RamfsInvariants (r.state k).cpu.external) :
    ∃ t, ReadBuffer r k t root ret slot idx i buf (requestedRead (r.state k).cpu.external idx i n) pa d := by
  let off := (filePosition (r.state k).cpu.external idx).toNat
  let len := requestedRead (r.state k).cpu.external idx i n
  have disk : SameDisk (r.state l).cpu.external (r.state k).cpu.external :=
    ⟨fun x hx => a.over.frame x (by omega),a.high.ram⟩
  have eq : readLen (r.state l).cpu.external i off (num n).toNat = len := by
    rw [readLen,disk.filesystem.size,num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; rfl
  have le : len ≤ n := Nat.min_le_left _ _
  have less : len ≤ 4096 := by omega
  have mem : Ramfs.Resident (r.state l).cpu.external := by
    intro x lo hi
    rw [disk.low x (by omega)]
    exact res x lo hi
  have ar := a.over.frame.area area
  have dst : Clearable (r.state l).cpu.external 0x629980 len := by
    refine ⟨by decide,by change 0x629980+len ≤ 0x1600000; omega,?_⟩
    intro j hj
    have x := Pipes.scratchVal (i:=j) (by unfold Harness.chunkMax; omega)
    exact ar (Pipes.scratch j) (.inr ⟨by omega,by unfold Harness.chunkMax; omega⟩)
  have run := ramfs_read_kernel_scratch o a.entry (a.room.limit (by decide)) mem (ctx.map.keep a.high) (disk.filesystem.pages pages)
    (disk.filesystem.inv inv) a.ino a.offset a.target a.count
  rw [show readLen (r.state l).cpu.external i (filePosition (r.state k).cpu.external idx).toNat
    (num n).toNat = len from eq] at run
  obtain ⟨t,endAt,copied⟩ := run dst less
  have f := endAt.flow
  have top := a.entry.stack.words.first.hi
  have high : Held r l t := by
    refine ⟨fun x hx => f.frame x (.inr hx) ?_,f.fixed⟩
    unfold remoteByte at hx
    unfold ReadMask StackPart
    omega
  have allHigh := high.trans a.high
  have same : SameDisk (r.state t).cpu.external (r.state k).cpu.external :=
    ⟨fun x hx => (f.frame x (.inl (by omega)) (by unfold ReadMask StackPart; omega)).trans
      (disk.low x hx),allHigh.ram⟩
  refine ⟨t,endAt.dest,a.resume t _ len less endAt,?_,endAt.rax,?_,?_,?_,less,same,?_,?_,?_,?_⟩
  · rw [endAt.rsp]
    change Cell _ (_+8-8) ∧ Space _ (_+8-8) 11
    rw [BitVec.add_sub_cancel]
    exact ⟨f.cell a.entry.stack.words.first.toCell,flowSpace f a.room⟩
  · rw [endAt.callee 12 (by decide) (by decide),a.ptr]
  · rw [endAt.callee 15 (by decide) (by decide),a.proc]
  · rw [endAt.callee 14 (by decide) (by decide),a.address]
  · refine (QuietPipes.over a.over).trans (.ofFlow f ?_)
    intro e x _ hi
    have := Pipes.baseLow e
    unfold ReadMask StackPart; omega
  · exact (ctx.take le).move (fun x _ => same.low x (by omega)) allHigh
  · exact fun x hx => f.live x (.inl hx.bounds.2) (ar x hx)
  · intro j hj
    have byte := copied.byte j hj
    rw [Nat.zero_add] at byte
    have size : off+j < fileSize (r.state k).cpu.external i := by
      change j < min n (fileSize (r.state k).cpu.external i-off) at hj
      omega
    exact byte.trans (congrArg some (disk.filesystem.byte inv pages i size))

private theorem copyEmpty (o : Ordinary r)
    (a : AtCall r k root 0x205b90 0x2026e7 sp (Roles.procAddr slot) buf 0x629980 (num 0))
    (room : Space (r.state k).cpu.external sp 11) :
    ∃ t, Pipes.Back r k t root 0x2026e7 sp ∧ reg (stage r t) 0 = 0 ∧
      Direct.Moved r k t Pipes.scratch (HybridCopy.bytes pa) 0 (StackPart sp) := by
  obtain ⟨back,zero,fl⟩ := Transfer.emptyProcedure (d := true) (hub := 0x629980) (buf := buf)
    o a (by decide) room
  exact ⟨_,back,zero,fl.allow (fun _ hx => .inl hx),fun _ hj => False.elim (by omega)⟩

theorem copyFileBytes (o : Ordinary r)
    (a : AtCall r k root 0x205b90 0x2026e7 sp (Roles.procAddr slot) buf 0x629980 (num n))
    (room : Space (r.state k).cpu.external sp 11)
    (ctx : Context r k root slot buf n true pa)
    (area : Pipes.Area (r.state k).cpu.external d) (cap : n ≤ 4096) :
    ∃ t, Pipes.Back r k t root 0x2026e7 sp ∧ reg (stage r t) 0 = 0 ∧
      Direct.Moved r k t Pipes.scratch (HybridCopy.bytes pa) n (StackPart sp) := by
  by_cases zero : n = 0
  · subst n
    exact copyEmpty o a room
  exact ⟨_,copy_to_user o a (by decide) room ctx area (Nat.pos_of_ne_zero zero) cap⟩

structure FileOutput (r : KernelRun) (k t : Nat) (root ret pa : Word)
    (idx : Fin 128) (i : Slot) (n : Nat) : Prop where
  pc : Reached r t root 0x2026f6
  stack : Returning r k t false ret
  result : reg (stage r t) 3 = num n
  file : reg (stage r t) 12 = ofileAddr idx
  quiet : QuietPipes r k t
  bounds : ∀ j < n, 2^32 ≤ (HybridCopy.bytes pa j).toNat
  low : ∀ x : Word, x.toNat < 0x629980 → (r.state t).cpu.external[x]? = (r.state k).cpu.external[x]?
  bytes : ∀ j < n, (r.state t).cpu.external[HybridCopy.bytes pa j]? =
    some (ramfsByte (r.state k).cpu.external i ((filePosition (r.state k).cpu.external idx).toNat+j))

theorem sys_read_output (o : Ordinary r) (s : ReadBuffer r k l root ret slot idx i buf n pa d) :
    ∃ t, FileOutput r k t root ret pa idx i n := by
  have a : Changed r l root 0x2026d4 3 (reg (stage r l) 0) :=
    mov64RRStep o s.pc 0x48 0xc3 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have b : Changed r (l+1) root 0x2026d9 2 0x629980 :=
    mov32Imm32Step o a.dest 0xba (by unfold MovImmOpcode; decide) 0x629980 (by constructor; decide; decide; kernel_rfl)
  have c : Changed r (l+2) root 0x2026dc 7 (reg (stage r (l+2)) 15) :=
    mov64RRStep o b.dest 0x4c 0xff (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have e : Changed r (l+3) root 0x2026df 6 (reg (stage r (l+3)) 14) :=
    mov64RRStep o c.dest 0x4c 0xf6 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have f : Changed r (l+4) root 0x2026e2 1 (reg (stage r (l+4)) 0) :=
    mov64RRStep o e.dest 0x48 0xc1 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have st := (((a.still.trans b.still).trans c.still).trans e.still).trans f.still
  have space := s.room.move (mem':=(r.state (l+5)).cpu.external) (fun _ x => x.transport st.frame)
  have keep (j : BitVec 5) (j1 : j ≠ 1) (j6 : j ≠ 6) (j7 : j ≠ 7) (j2 : j ≠ 2) :
      reg (stage r (l+5)) j = reg (stage r (l+1)) j := by
    rw [f.other j j1,e.other j j6,c.other j j7,b.other j j2]
  have push : Pushed r (l+5) root 0x205b90 (reg (stage r l) 4-8) 0x2026e7 :=
    call o f.dest (by rw [keep 4 (by decide) (by decide) (by decide) (by decide),a.other 4 (by decide)])
      space.fst 0x34a9 (by constructor; decide; decide; kernel_rfl) (by decide)
  have seen : AtCall r (l+6) root 0x205b90 0x2026e7 (reg (stage r l) 4-8)
      (Roles.procAddr slot) buf 0x629980 (num n) := by
    refine ⟨push.dest,push.ptr,push.keep space.fst,push.top,?_,?_,?_,?_⟩
    · rw [push.regs 7 (by decide),f.other 7 (by decide),e.other 7 (by decide),c.val,
        b.other 15 (by decide),a.other 15 (by decide),s.proc]
    · rw [push.regs 6 (by decide),f.other 6 (by decide),e.val,c.other 14 (by decide),
        b.other 14 (by decide),a.other 14 (by decide),s.address]
    · rw [push.regs 2 (by decide),f.other 2 (by decide),e.other 2 (by decide),c.other 2 (by decide),b.val]
    · rw [push.regs 1 (by decide),f.val,e.other 0 (by decide),c.other 0 (by decide),
        b.other 0 (by decide),a.other 0 (by decide),s.result]
  have pre := (Pipes.Over.plain st).trans push.over
  have high := push.high.trans st.high
  have ctx := s.ctx.move (fun x _ => pre.frame x (by omega)) high
  obtain ⟨t,back,zero,mv⟩ := copyFileBytes o seen (space.rest.move (fun _ x => push.keep x))
    ctx (pre.frame.area s.area) s.cap
  have body : Pipes.Over r (l+6) t := by
    refine ⟨mv.flow.order,fun j lo hi x low => mv.flow.tick j lo hi x low ?_,mv.flow.quiet⟩
    rintro (stk|⟨v,hv,rfl⟩)
    · have := stk.1; omega
    · have := (ctx.span.bounds hv).1; omega
  have last := Ramfs.readCopied o back.dest zero
  have tail := (pre.trans body).trans (.plain last.still)
  have restored := Ramfs.restoreCaller s.stack (spillAway push st) (by intro w; cases w) back
  refine ⟨t+4,last.dest,Ramfs.checkRestore restored last,?_,?_,s.quiet.trans (.over tail),
    (fun _ hj => (s.ctx.span.bounds hj).1),fun x hx => (tail.frame _ (by omega)).trans (s.same.low x hx),?_⟩
  · rw [last.regs 3 (by decide),back.keep 3 (by decide) (by decide),push.regs 3 (by decide),
      keep 3 (by decide) (by decide) (by decide) (by decide),a.val,s.result]
  · rw [last.regs 12 (by decide),back.keep 12 (by decide) (by decide),push.regs 12 (by decide),
      keep 12 (by decide) (by decide) (by decide) (by decide),a.other 12 (by decide),s.file]
  · intro j hj
    have loc := Pipes.scratchVal (i:=j) (Nat.lt_of_lt_of_le hj s.cap)
    have cap := s.cap
    rw [last.still.high.ram _ (.inr (ctx.span.bounds hj).1),mv.copied j hj,
      pre.frame _ (by omega),s.bytes j hj]

structure FileReadResult (r : KernelRun) (k t : Nat) (root ret pa : Word)
    (idx : Fin 128) (i : Slot) (n : Nat) : Prop where
  dest : Reached r t root ret
  rsp : reg (stage r t) 4 = reg (stage r k) 4+8
  rax : reg (stage r t) 0 = num n
  saved : ∀ j, callee j → j ≠ 4 → reg (stage r t) j = reg (stage r k) j
  quiet : QuietPipes r k t
  cursor : filePosition (r.state t).cpu.external idx = filePosition (r.state k).cpu.external idx + num n
  frame : ∀ x : Word, x.toNat < 0x629980 → ¬RangeMask (positionAddr idx) 8 x →
    (r.state t).cpu.external[x]? = (r.state k).cpu.external[x]?
  bytes : ∀ j < n, (r.state t).cpu.external[HybridCopy.bytes pa j]? =
    some (ramfsByte (r.state k).cpu.external i ((filePosition (r.state k).cpu.external idx).toNat+j))

theorem sys_read_finish (o : Ordinary r) (s : FileOutput r k l root ret pa idx i n)
    (tables : LiveTables (r.state k).cpu.external) :
    FileReadResult r k (l+11) root ret pa idx i n := by
  have bd := ofileAddr_bounds idx
  have loc := position_val idx
  have liveAt : LiveTables (r.state l).cpu.external := by
    intro x lo hi
    rw [s.low x (by omega)]
    exact tables x lo hi
  have old : filePosition (r.state l).cpu.external idx = filePosition (r.state k).cpu.external idx := by
    apply memLoad_eq_of_bytes
    intro j hj
    exact s.low _ (by rw [Pipes.small_add (by omega)]; omega)
  obtain ⟨h,regs,f,update⟩ := sys_read_commit o s.pc s.file liveAt
  have mv := readAnswer o h
  have go : Retained r (l+2) root 0x202686 := jump8 o mv.dest 0x86 (by constructor; decide; decide; kernel_rfl) (by decide)
  have st := mv.still.trans go.still
  have frame : Pipes.Above (r.state (l+1)).cpu.external (r.state l).cpu.external (reg (stage r l) 4) := by
    intro x lo hi
    have := s.stack.cells.first.lo
    exact f.frame x (.inl hi) (by unfold RangeMask; omega)
  have ptr := (go.regs 4).trans ((mv.other 4 (by decide)).trans (regs 4))
  have back := (s.stack.keep ⟨frame.trans (.plain st.frame),ptr⟩ (by intro bad; cases bad)).read o go.dest
  have tail := st.trans back.steps
  have quiet : QuietPipes r l (l+1) := by
    refine .ofFlow f ?_
    intro e x lo _
    have := Pipes.baseVal e
    unfold RangeMask; omega
  refine ⟨back.dest,back.ptr,back.answer.trans ?_,back.saved,
    (s.quiet.trans quiet).trans (.over (.plain tail)),?_,?_,?_⟩
  · rw [go.regs,mv.val,regs,s.result]
  · exact (stillMemLoadEq tail (positionAddr idx) 64 (by omega)).trans
      (update.trans (by rw [old,s.result]))
  · intro x lo ne
    exact (tail.frame x (by omega)).trans ((f.frame x (.inl (by omega)) ne).trans (s.low x lo))
  · intro j hj
    have hi := s.bounds j hj
    exact (tail.high.ram _ (.inr hi)).trans
      ((f.frame _ (.inr (.inr hi)) (by unfold RangeMask; omega)).trans (s.bytes j hj))

theorem sys_read_file (o : Ordinary r)
    (s : FileEntry r k root ret false 12 slot fd idx buf asked)
    (ok : flagsWord (r.state k).cpu.external idx &&& 3 ≠ 1)
    (which : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 i.val)
    (ctx : Context r k root slot buf (amount asked) true pa)
    (area : Pipes.Area (r.state k).cpu.external d)
    (res : Ramfs.Resident (r.state k).cpu.external)
    (pages : ReadPool (r.state k).cpu.external) (inv : RamfsInvariants (r.state k).cpu.external) :
    ∃ t, FileReadResult r k t root ret pa idx i
      (requestedRead (r.state k).cpu.external idx i (amount asked)) ∧
      (Pipes.Frames r k 0 → Pipes.Waits r k 0 (t-k)) := by
  have checked : ∃ l, ReadInput r k l root ret slot idx buf (amount asked) := by
    by_cases zero : amount asked = 0
    · exact ⟨_,sys_read_input_zero o s ok zero⟩
    exact ⟨_,sys_read_input o s ok (Nat.pos_of_ne_zero zero) ctx⟩
  obtain ⟨l,input⟩ := checked
  have a := sys_read_call o input s.tables which
  obtain ⟨u,filled⟩ := sys_read_buffer o a ctx area (amount_bound asked) res pages inv
  obtain ⟨v,copied⟩ := sys_read_output o filled
  have result := sys_read_finish o copied s.tables
  exact ⟨_,result,result.quiet.waits⟩

end JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
